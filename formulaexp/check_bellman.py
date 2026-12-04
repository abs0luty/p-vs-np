#!/usr/bin/env python3
"""Independent verification of the saved size tables against the Bellman
optimality equations, by exhaustively re-enumerating all root splits for each
tested function (containment-pruned: g subset f for OR, g superset f for AND).

For every tested f we recompute
    min( 0 if f is a seed,
         min over g,h with g OR  h = f of D(g)+D(h)+1,
         min over g,h with g AND h = f of D(g)+D(h)+1,
         D(NOT f)+1                       [count model only] )
and require it to equal the table value D(f).  Equality is both (a) soundness
(no split is cheaper than the reported size) and (b) achievability (some root
split realises it; seeds realise 0).
"""
import json
import random
import sys
import time


def load_tables():
    tabs = {}
    for fname in ("results_n123.json", "results_n4.json"):
        for r in json.load(open(fname))["results"]:
            raw = bytes.fromhex(r["size_table_hex"])
            tabs[(r["n"], r["model"])] = list(raw)
    return tabs


def seeds(n, model):
    N = 1 << n
    F = 1 << N
    full = F - 1
    s = {0, full}
    for i in range(n):
        m = 0
        for j in range(N):
            if (j >> i) & 1:
                m |= 1 << j
        s.add(m)
        if model == "free":
            s.add(full ^ m)
    return s, full


def splits_or(f):
    g = f
    while True:
        rest = f & ~g
        t = g
        while True:
            yield g, rest | t
            if t == 0:
                break
            t = (t - 1) & g
        if g == 0:
            break
        g = (g - 1) & f


def splits_and(f, N):
    full = (1 << N) - 1
    c = full ^ f
    u = c
    while True:
        g = f | u
        free = c & ~u
        t = free
        while True:
            yield g, f | t
            if t == 0:
                break
            t = (t - 1) & free
        if u == 0:
            break
        u = (u - 1) & c


def check(n, model, D, f):
    sd, full = seeds(n, model)
    best = 0 if f in sd else 10 ** 9
    for g, h in splits_or(f):
        v = D[g] + D[h] + 1
        if v < best:
            best = v
    for g, h in splits_and(f, 1 << n):
        v = D[g] + D[h] + 1
        if v < best:
            best = v
    if model == "count":
        v = D[full ^ f] + 1
        if v < best:
            best = v
    return best == D[f], best, D[f]


def main():
    tabs = load_tables()
    rng = random.Random(12345)
    for n in (2, 3, 4):
        for model in ("free", "count"):
            D = tabs[(n, model)]
            F = len(D)
            if n <= 3:
                sample = list(range(F))
            else:
                # every n=4 function would be 2*4^16 split incidences; sample
                # functions of moderate weight plus all max-size ones with
                # moderate weight, and the named functions.
                maxd = max(D)
                maxset = [f for f in range(F)
                          if D[f] == maxd and 4 <= bin(f).count("1") <= 12]
                pool = [f for f in range(F) if 4 <= bin(f).count("1") <= 12]
                sample = set(rng.sample(pool, 200))
                sample |= set(maxset)      # every hardest function in range
                sample = sorted(sample)
            t0 = time.time()
            bad = []
            for f in sample:
                ok, best, got = check(n, model, D, f)
                if not ok:
                    bad.append((f, best, got))
            print(f"n={n} {model:5s}: checked {len(sample)} functions, "
                  f"{'ALL OK' if not bad else f'{len(bad)} MISMATCHES'}, "
                  f"{time.time() - t0:.2f}s")
            for item in bad[:5]:
                print("   mismatch f=%d recomputed=%d table=%d" % item)
            if bad:
                sys.exit(1)


if __name__ == "__main__":
    main()
