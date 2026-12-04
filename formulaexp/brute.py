#!/usr/bin/env python3
"""Independent brute force: enumerate ALL formula trees (with multiplicity, no
deduplication) up to K gates over the appropriate basis, and record the first
(hence minimal) size at which each Boolean function appears.

This re-derives sizes from the *definition* of a formula (a tree of gates over
leaves) rather than from the DP recurrence.  Run:
    n=2: K=5 (covers every function, since DP max is 3 free / 4 count)
    n=3: K=4 (covers every function with DP size <= 4)
"""
import json
import math
import time

import numpy as np

CASES = ((2, 5), (3, 4))


def var_mask(n, i):
    N = 1 << n
    m = 0
    for j in range(N):
        if (j >> i) & 1:
            m |= 1 << j
    return m


def leaves_for(n, model):
    N = 1 << n
    F = 1 << N
    full = F - 1
    if model == "free":
        out = []
        for i in range(n):
            v = var_mask(n, i)
            out += [v, full ^ v]
        return out
    return [var_mask(n, i) for i in range(n)] + [0, full]


def enumerate_multisets(n, model, K):
    """lists[k] = truth tables of ALL formulas with exactly k gates (each
    labelled tree counted separately)."""
    leaves = leaves_for(n, model)
    F = 1 << (1 << n)
    full = F - 1
    lists = [np.array(leaves, dtype=np.uint16)]
    for k in range(1, K + 1):
        parts = []
        for i in range(k):
            A, B = lists[i], lists[k - 1 - i]
            parts.append(np.bitwise_and.outer(A, B).ravel())
            parts.append(np.bitwise_or.outer(A, B).ravel())
        if model == "count":
            parts.append(np.bitwise_xor(lists[k - 1], np.uint16(full)))
        lists.append(np.concatenate(parts))
    return lists


def expected_counts(n, model, K):
    L = 2 * n if model == "free" else n + 2
    if model == "free":
        return [math.comb(2 * k, k) // (k + 1) * (2 ** k) * (L ** (k + 1))
                for k in range(K + 1)]
    T = [L]
    for k in range(1, K + 1):
        T.append(2 * sum(T[i] * T[k - 1 - i] for i in range(k)) + T[k - 1])
    return T


def brute(n, model, K, dp):
    t0 = time.time()
    F = 1 << (1 << n)
    full = F - 1
    lists = enumerate_multisets(n, model, K)
    best = np.full(F, 255, dtype=np.uint8)
    # stated convention: constants have size 0 in both models.  For 'free' the
    # leaves are literals only; constant leaves never help a non-constant
    # function (c AND s in {0,s}, c OR s in {1,s}), so seed the constants.
    best[0] = 0
    best[full] = 0
    for k, arr in enumerate(lists):
        unset = arr[best[arr] == 255]
        if unset.size:
            vals = np.unique(unset)
            best[vals[best[vals] == 255]] = k
    exp = expected_counts(n, model, K)
    sizes = [int(a.size) for a in lists]
    counts_ok = sizes == exp
    # compare against DP table
    mism = []
    for f in range(F):
        b = int(best[f])
        d = int(dp[f])
        if b != 255 and b != d:
            mism.append((f, b, d))
        if b == 255 and d <= K:
            mism.append((f, "missing", d))
    return best, sizes, exp, counts_ok, mism, time.time() - t0


def main():
    tabs = {}
    for fn in ("results_n123.json", "results_n4.json"):
        for r in json.load(open(fn))["results"]:
            tabs[(r["n"], r["model"])] = list(bytes.fromhex(r["size_table_hex"]))
    out = {}
    ok_all = True
    for n, K in CASES:
        for model in ("free", "count"):
            dp = tabs[(n, model)]
            best, sizes, exp, counts_ok, mism, secs = brute(n, model, K, dp)
            F = len(dp)
            h = {}
            for v in best[best != 255].tolist():
                h[v] = h.get(v, 0) + 1
            rec = {
                "n": n, "model": model, "K": K,
                "tree_counts_match": counts_ok,
                "tree_counts": sizes, "expected_counts": exp,
                "brute_sec": round(secs, 3),
                "histogram_up_to_K": {str(k): h[k] for k in sorted(h)},
                "assigned": int(np.count_nonzero(best != 255)),
                "dp_mismatches": mism[:20],
                "dp_match": not mism,
            }
            out[f"n{n}_{model}"] = rec
            ok_all &= counts_ok and not mism
            print(f"n={n} {model:5s}: K={K}, {rec['assigned']}/{F} functions "
                  f"reached, tree counts match={counts_ok}, "
                  f"DP match={not mism} ({len(mism)} discrepancies), "
                  f"{secs:.2f}s")
    with open("brute_results.json", "w") as fh:
        json.dump(out, fh, indent=2)
    print("wrote brute_results.json")
    print("OVERALL:", "ALL OK" if ok_all else "FAILURES")
    return 0 if ok_all else 1


if __name__ == "__main__":
    raise SystemExit(main())
