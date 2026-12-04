#!/usr/bin/env python3
"""Exact minimal De Morgan formula sizes for ALL Boolean functions on n variables.

Two gate models (truth tables are bitmasks over the 2^n inputs, bit j = value on
input assignment j, variable i = bit i of j):

  'free'  -- leaf-negation / De Morgan model.
             Leaves are literals x_i and NOT x_i, each of size 0.
             Constants 0,1 are leaves of size 0 (as specified by the task).
             Each AND / OR gate costs 1.
             Recurrence:
                 D(f) = 0                         if f is a literal or constant
                 D(f) <= D(g)+D(h)+1              if f = g AND h
                 D(f) <= D(g)+D(h)+1              if f = g OR  h

  'count' -- NOT is a gate and costs 1.
             Leaves are variables x_i (size 0); constants 0,1 size 0.
             AND / OR / NOT each cost 1.
                 D(f) = 0                         if f is a variable or constant
                 D(f) <= D(g)+D(h)+1              if f = g AND h
                 D(f) <= D(g)+D(h)+1              if f = g OR  h
                 D(f) <= D(g)+1                   if f = NOT g

Both are computed as the least fixed point of a monotone system of inequalities
starting from the size-0 seeds.  This is exact: every finite value has a finite
derivation whose tree is a genuine formula (soundness), and every formula is
decomposed at its root into one of these rules (completeness).  All rules add a
positive integer cost, so a level-by-level BFS over sizes is a valid shortest
-derivation search (Dijkstra with unit/positive costs).

Because formulas are fanout-free (trees), each subtree is an independent
subformula, so minimising over the child truth tables is valid: the DP state is
just the function computed by the subtree.

Usage:  python3 dp.py [n ...] [--budget-seconds S] [--out FILE]
"""
import argparse
import json
import sys
import time

import numpy as np


def variable_masks(n):
    N = 1 << n
    pos = []
    for i in range(n):
        m = 0
        for j in range(N):
            if (j >> i) & 1:
                m |= 1 << j
        pos.append(m)
    return pos


def solve(n, model, max_level=1000, time_budget=None, chunk_elems=1 << 21,
          verbose=False):
    """Level-by-level BFS over exact sizes.  Returns dict + final dist array."""
    assert model in ("free", "count")
    N = 1 << n
    F = 1 << N                    # number of Boolean functions
    full = F - 1                  # all-ones truth table
    pos = variable_masks(n)

    seeds = {0, full}
    for i in range(n):
        seeds.add(pos[i])
        if model == "free":
            seeds.add(full ^ pos[i])

    dist = np.full(F, 255, dtype=np.uint8)
    b0 = np.array(sorted(seeds), dtype=np.uint16)
    dist[b0] = 0
    buckets = [b0]
    assigned = int(b0.size)
    level = 0
    t0 = time.time()
    level_stats = []

    while assigned < F and level <= max_level:
        if time_budget is not None and time.time() - t0 > time_budget:
            if verbose:
                print(f"  [time budget hit at level {level}]", file=sys.stderr)
            break
        tlevel = time.time()
        parts = []
        # pairs of already-finalised sizes a+b = level -> new size level+1
        for a in range(level // 2 + 1):
            b = level - a
            if a >= len(buckets) or b >= len(buckets):
                continue
            A, B = buckets[a], buckets[b]
            if A.size == 0 or B.size == 0:
                continue
            if A.size < B.size:            # chunk along the larger side
                A, B = B, A
            m = B.size
            chunk = max(1, chunk_elems // m)
            for s in range(0, A.size, chunk):
                Ac = A[s:s + chunk]
                for op in (np.bitwise_and, np.bitwise_or):
                    M = op.outer(Ac, B).ravel()
                    sel = M[dist[M] == 255]
                    if sel.size:
                        dist[sel] = level + 1
                        parts.append(sel)
        # NOT rule (only in the counted-NOT model)
        if model == "count":
            comp = np.bitwise_xor(buckets[level], np.uint16(full))
            sel = comp[dist[comp] == 255]
            if sel.size:
                dist[sel] = level + 1
                parts.append(sel)
        if parts:
            new = np.unique(np.concatenate(parts)).astype(np.uint16)
            assert np.all(dist[new] == level + 1)
            buckets.append(new)
            assigned += int(new.size)
        else:
            buckets.append(np.empty(0, dtype=np.uint16))
        level_stats.append({
            "level": level,
            "new": int(buckets[-1].size),
            "assigned": assigned,
            "secs": round(time.time() - tlevel, 3),
        })
        if verbose:
            print(f"  level {level}: +{buckets[-1].size} "
                  f"(total {assigned}/{F}, {time.time() - tlevel:.2f}s)",
                  flush=True)
        level += 1

    elapsed = time.time() - t0
    complete = bool(assigned == F)
    hist = {}
    for v in dist.tolist():
        hist[v] = hist.get(v, 0) + 1
    assigned_vals = dist[dist != 255]
    res = {
        "n": n,
        "model": model,
        "num_functions": F,
        "complete": complete,
        "assigned": assigned,
        "unassigned": F - assigned,
        "max_size": int(assigned_vals.max()) if assigned_vals.size else None,
        "histogram": {str(k): hist[k] for k in sorted(hist)},
        "levels": level_stats,
        "elapsed_sec": round(elapsed, 3),
    }
    return res, dist


# ----------------------------------------------------------------------------
# Independent (non-numpy, priority-queue) implementation, used as a cross-check
# for n <= 3.  Same recurrence, different search strategy.
# ----------------------------------------------------------------------------
def solve_dijkstra(n, model):
    import heapq
    N = 1 << n
    F = 1 << N
    full = F - 1
    pos = variable_masks(n)
    seeds = {0, full}
    for i in range(n):
        seeds.add(pos[i])
        if model == "free":
            seeds.add(full ^ pos[i])
    INF = 10 ** 9
    dist = [INF] * F
    pq = []
    for s in seeds:
        dist[s] = 0
        heapq.heappush(pq, (0, s))
    done = [False] * F
    done_list = []
    while pq:
        d, f = heapq.heappop(pq)
        if done[f]:
            continue
        done[f] = True
        for g in done_list:
            nd = d + dist[g] + 1
            h = f & g
            if not done[h] and nd < dist[h]:
                dist[h] = nd
                heapq.heappush(pq, (nd, h))
            h = f | g
            if not done[h] and nd < dist[h]:
                dist[h] = nd
                heapq.heappush(pq, (nd, h))
        if model == "count":
            h = full ^ f
            if not done[h] and d + 1 < dist[h]:
                dist[h] = d + 1
                heapq.heappush(pq, (d + 1, h))
        done_list.append(f)
    return dist


# ----------------------------------------------------------------------------
def parity_mask(n):
    N = 1 << n
    m = 0
    for j in range(N):
        if bin(j).count("1") & 1:
            m |= 1 << j
    return m


def majority_mask(n, strict=True):
    """strict=True: at least floor(n/2)+1 ones (for odd n: majority).
       strict=False: at least n/2 ones (for even n: >= n/2, one of two ties)."""
    N = 1 << n
    m = 0
    need = n // 2 + 1 if strict else (n + 1) // 2
    for j in range(N):
        if bin(j).count("1") >= need:
            m |= 1 << j
    return m


def summarize(n, model, res, dist, verbose=True):
    N = 1 << n
    full = (1 << N) - 1
    out = dict(res)
    # parity: XOR of all n variables
    out["parity_mask"] = parity_mask(n)
    out["parity_size"] = int(dist[parity_mask(n)]) if dist[parity_mask(n)] != 255 else None
    # majority (for even n use >= n/2 as one tie-break, and the complement)
    mm = majority_mask(n, strict=True)
    out["majority_mask"] = mm
    out["majority_size"] = int(dist[mm]) if dist[mm] != 255 else None
    if n % 2 == 0:
        mm2 = majority_mask(n, strict=False)
        out["majority_tie_mask"] = mm2
        out["majority_tie_size"] = int(dist[mm2]) if dist[mm2] != 255 else None
    # full per-function size table (one byte per function, hex encoded)
    out["size_table_hex"] = dist.tobytes().hex()
    # free model must be complement-symmetric
    if model == "free":
        d = dist.astype(np.int16)
        sym_ok = bool(np.all(d == d[full ^ np.arange(1 << N, dtype=np.uint16)]))
        out["complement_symmetric"] = sym_ok
    # count model: D(not f) <= D(f)+1 must hold
    if model == "count" and out["complete"]:
        perm = full ^ np.arange(1 << N, dtype=np.uint16)
        d = dist.astype(np.int16)
        out["complement_plus1_ok"] = bool(np.all(d[perm] <= d + 1))
    # model count >= model free pointwise is checked separately when both exist
    if verbose:
        print(f"n={n} model={model}: complete={out['complete']} "
              f"max={out['max_size']} parity={out['parity_size']} "
              f"majority={out['majority_size']} "
              f"({out['elapsed_sec']}s)")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("ns", nargs="*", type=int, default=[1, 2, 3])
    ap.add_argument("--budget-seconds", type=float, default=None)
    ap.add_argument("--out", type=str, default=None)
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--numpy-only", action="store_true")
    args = ap.parse_args()

    all_res = []
    for n in args.ns:
        dists = {}
        for model in ("free", "count"):
            if not args.quiet:
                print(f"=== n={n} model={model} ===", flush=True)
            res, dist = solve(n, model, time_budget=args.budget_seconds,
                              verbose=not args.quiet)
            summary = summarize(n, model, res, dist, verbose=not args.quiet)
            # cross-check with independent Dijkstra for small n
            if n <= 3 and not args.numpy_only:
                t = time.time()
                d2 = solve_dijkstra(n, model)
                ok = all((dist[f] == 255) == (d2[f] >= 10 ** 9) and
                         (dist[f] == 255 or dist[f] == d2[f])
                         for f in range(1 << N_OF(n)))
                summary["dijkstra_crosscheck_ok"] = bool(ok)
                summary["dijkstra_sec"] = round(time.time() - t, 3)
                if not args.quiet:
                    print(f"  dijkstra cross-check: {'OK' if ok else 'MISMATCH'} "
                          f"({summary['dijkstra_sec']}s)", flush=True)
            dists[model] = dist
            all_res.append(summary)
        # pointwise model comparison (count >= free)
        if "free" in dists and "count" in dists:
            df, dc = dists["free"], dists["count"]
            ok = bool(np.all(dc.astype(np.int16) >= df.astype(np.int16)))
            if not args.quiet:
                print(f"  pointwise count >= free: {'OK' if ok else 'VIOLATED'}",
                      flush=True)
            all_res[-1]["count_ge_free_pointwise"] = ok

    payload = {"results": all_res}
    text = json.dumps(payload, indent=2)
    if args.out:
        with open(args.out, "w") as fh:
            fh.write(text + "\n")
        print(f"wrote {args.out}")
    else:
        print(text)


def N_OF(n):
    return 1 << n


if __name__ == "__main__":
    main()
