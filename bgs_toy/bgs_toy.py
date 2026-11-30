#!/usr/bin/env python3
"""
BGS toy model: oracle separation with a restricted, exhaustively checkable
oracle-Turing-machine model.  NOT a proof of P != NP.  See --scope output.

MODEL (all of it is fixed before any computation)
-------------------------------------------------
Alphabet {0,1}.  Oracle O is a finite set of bitstrings (O subset of {0,1}^{<=8});
membership B(q) = 1 iff q in O, else 0.

A machine is a straight-line program over this instruction set.  State:
  acc in {0,1}          (accumulator)
  p   in [0,len(x))     (input head; READ advances, wraps)
  q   in {0,1}^{<=8}    (query tape contents)
  pc                    (program counter)
Instructions (each costs 1 step):
  READ            acc := int(x[p]); p := (p+1) mod len(x)
  SET b           acc := b
  QAPP b          q := q + str(b)             (malformed if len(q) would exceed 8)
  QAPPACC         q := q + str(acc)
  QCLEAR          q := ""
  QUERY           acc := O(q); record q in the query log
  BRANCH b,lab    if acc == b: pc := lab else pc := pc+1
  JMP lab         pc := lab
  HALT b          halt, accept iff b == 1
  HALTACC         halt, accept iff acc == 1
  FLIP            acc := 1 - acc
  GUESSAPP        nondeterministic: branch, appending 0 or 1 to q  (NP machines)
Running off the end of the program, a malformed query, or exceeding the step
budget t(n) all mean "reject" (output 0).

Time bound t(n) = n^k.  RESTRICTION R1 (used only for the separation side):
a machine that is diagonalised at input length n only ever queries strings of
length <= n.  We CHECK this at run time; it is what makes the construction sound
without unbounded lengths.

Scope of n and k: n <= 8.  k in {1,2,3} is allowed by the model, but the
pigeonhole 2^n > n^k that the construction needs holds for NO n <= 8 when k=3
(2^8=256 < 8^3=512), so the separated machines below use k in {1,2}, chosen per
length so that 2^n > n^k.  This is a limitation of the toy, stated, not hidden.
"""

import itertools
import sys

MAXQ = 8

# ----------------------------------------------------------------------------
# Deterministic interpreter
# ----------------------------------------------------------------------------
def run(prog, x, oracle, t, enforce_r1=False):
    n = len(x)
    acc, p, q, pc, steps = 0, 0, "", 0, 0
    queries = []
    status = "halt"
    accept = False
    while True:
        if steps >= t:
            status = "timeout"; accept = False; break
        if pc < 0 or pc >= len(prog):
            status = "felloff"; accept = False; break
        ins = prog[pc]; op = ins[0]
        if op == "READ":
            acc = int(x[p]) if n > 0 else 0
            if n > 0:
                p = (p + 1) % n
            pc += 1
        elif op == "SET":
            acc = ins[1]; pc += 1
        elif op == "QAPP":
            if len(q) >= MAXQ: status = "malformed"; accept = False; break
            q += str(ins[1]); pc += 1
        elif op == "QAPPACC":
            if len(q) >= MAXQ: status = "malformed"; accept = False; break
            q += str(acc); pc += 1
        elif op == "QCLEAR":
            q = ""; pc += 1
        elif op == "QUERY":
            if enforce_r1 and len(q) > n:
                return dict(accept=False, steps=steps, queries=queries,
                            status="R1_violation", out=0)
            queries.append(q)
            acc = 1 if q in oracle else 0
            pc += 1
        elif op == "BRANCH":
            pc = ins[2] if acc == ins[1] else pc + 1
        elif op == "JMP":
            pc = ins[1]
        elif op == "HALT":
            accept = (ins[1] == 1); status = "halt"; break
        elif op == "HALTACC":
            accept = (acc == 1); status = "halt"; break
        elif op == "FLIP":
            acc ^= 1; pc += 1
        elif op == "GUESSAPP":
            raise RuntimeError("GUESSAPP needs run_nondet")
        else:
            raise RuntimeError("bad instruction %r" % (ins,))
        steps += 1
    return dict(accept=accept, steps=steps, queries=queries, status=status,
                out=1 if accept else 0)


# ----------------------------------------------------------------------------
# Nondeterministic interpreter (for the NP^B and NP^A machines)
# ----------------------------------------------------------------------------
def run_nondet(prog, x, oracle, t):
    """True iff SOME nondeterministic branch accepts within t steps.
    Returns (accepts, witness_query_or_None, n_accepting_leaves)."""
    n = len(x)
    best_witness = None
    accept_count = 0
    # stack of (pc, acc, p, q, steps, queries)
    stack = [(0, 0, 0, "", 0, ())]
    while stack:
        pc, acc, p, q, steps, queries = stack.pop()
        if steps >= t:
            continue
        if pc < 0 or pc >= len(prog):
            continue
        ins = prog[pc]; op = ins[0]
        nxt = None
        if op == "READ":
            acc = int(x[p]) if n > 0 else 0
            if n > 0: p = (p + 1) % n
            nxt = (pc + 1, acc, p, q, steps + 1, queries)
        elif op == "SET":
            nxt = (pc + 1, ins[1], p, q, steps + 1, queries)
        elif op == "QAPP":
            if len(q) < MAXQ:
                nxt = (pc + 1, acc, p, q + str(ins[1]), steps + 1, queries)
        elif op == "QAPPACC":
            if len(q) < MAXQ:
                nxt = (pc + 1, acc, p, q + str(acc), steps + 1, queries)
        elif op == "QCLEAR":
            nxt = (pc + 1, acc, p, "", steps + 1, queries)
        elif op == "QUERY":
            a = 1 if q in oracle else 0
            nxt = (pc + 1, a, p, q, steps + 1, queries + (q,))
        elif op == "BRANCH":
            tgt = ins[2] if acc == ins[1] else pc + 1
            nxt = (tgt, acc, p, q, steps + 1, queries)
        elif op == "JMP":
            nxt = (ins[1], acc, p, q, steps + 1, queries)
        elif op == "HALT":
            if ins[1] == 1:
                accept_count += 1
                if best_witness is None:
                    best_witness = queries[-1] if queries else None
            continue
        elif op == "HALTACC":
            if acc == 1:
                accept_count += 1
                if best_witness is None:
                    best_witness = queries[-1] if queries else None
            continue
        elif op == "FLIP":
            nxt = (pc + 1, acc ^ 1, p, q, steps + 1, queries)
        elif op == "GUESSAPP":
            if len(q) < MAXQ:
                stack.append((pc + 1, acc, p, q + "0", steps + 1, queries))
                stack.append((pc + 1, acc, p, q + "1", steps + 1, queries))
            continue
        if nxt is not None:
            stack.append(nxt)
    return accept_count > 0, best_witness, accept_count


# ----------------------------------------------------------------------------
# Convenience program builders
# ----------------------------------------------------------------------------
def qprog(s):
    """QCLEAR; QAPP bits of s; QUERY; HALTACC"""
    p = [("QCLEAR",)]
    for c in s:
        p.append(("QAPP", int(c)))
    p.append(("QUERY",))
    p.append(("HALTACC",))
    return p


def readqprog(L):
    """READ/QAPPACC x L  (build a query equal to the whole input), QUERY, HALTACC"""
    p = []
    for _ in range(L):
        p.append(("READ",)); p.append(("QAPPACC",))
    p.append(("QUERY",)); p.append(("HALTACC",))
    return p


# ----------------------------------------------------------------------------
# PART B: build the oracle, stage by stage
# ----------------------------------------------------------------------------
def build_B(machines):
    """machines: list of dicts {n,k,prog,name}.  Lengths must be distinct.
    Returns (B, evidence list)."""
    B = set()
    ev = []
    for M in machines:
        n, k, prog, name = M["n"], M["k"], M["prog"], M["name"]
        t = n ** k
        res = run(prog, "0" * n, B, t, enforce_r1=True)
        assert res["status"] != "R1_violation", "R1 violated by %s" % name
        out = res["out"]
        len_n_queries = sorted({qq for qq in res["queries"] if len(qq) == n})
        if out == 0:
            # need L_B(0^n)=1 : add an UNQUERIED length-n string
            assert 2 ** n > len(len_n_queries), "no unqueried string exists"
            cand = None
            for s in (bin(i)[2:].zfill(n) for i in range(2 ** n)):
                if s not in len_n_queries:
                    cand = s; break
            assert cand is not None
            B.add(cand)
            action = "out=0 -> add unqueried y=%s" % cand
        else:
            cand = None
            action = "out=1 -> add nothing (leave slice empty)"
        LB = 1 if any(len(s) == n for s in B) else 0
        ev.append(dict(n=n, k=k, t=t, name=name, prog=prog,
                       queries=list(res["queries"]), status=res["status"],
                       steps=res["steps"], out=out, action=action, y=cand, LB=LB))
    return B, ev


def L_B(B, n):
    return 1 if any(len(s) == n for s in B) else 0


# ----------------------------------------------------------------------------
# PART A: an "easy" oracle (tiny TQBF fragment), P^A = NP^A demonstration
# ----------------------------------------------------------------------------
def tqbf_eval(code):
    """code: 6-bit string.  bits 0..3 = truth table of phi(x1,x2),
    bits 4,5 = quantifiers over x1,x2 (0 = exists, 1 = forall).  True/False."""
    assert len(code) == 6
    tt = [int(c) for c in code[:4]]         # index x1*2 + x2
    q1, q2 = int(code[4]), int(code[5])
    def val(x1, x2): return tt[x1 * 2 + x2]
    # inner: Q2 x2
    def inner(x1):
        vals = [val(x1, x2) for x2 in (0, 1)]
        return all(vals) if q2 == 1 else any(vals)
    outer = [inner(x1) for x1 in (0, 1)]
    return all(outer) if q1 == 1 else any(outer)


# ----------------------------------------------------------------------------
# Main
# ----------------------------------------------------------------------------
def main():
    print("=" * 72)
    print("MODEL: n<=8, t(n)=n^k, query tape <=8 bits, oracle = finite set.")
    print("Output convention: timeout / falloff / malformed => reject (0).")
    print("=" * 72)

    # ---- Designated finite machine class: one machine per length 1..8 -------
    machines = [
        dict(n=1, k=1, name="M1 (halt 1 -> add nothing)",
             prog=[("HALT", 1)]),
        dict(n=2, k=1, name="M2 (query '')",
             prog=[("QUERY",), ("HALTACC",)]),
        dict(n=3, k=1, name="M3 (query '')",
             prog=[("QCLEAR",), ("QUERY",), ("HALTACC",)]),
        dict(n=4, k=1, name="M4 (query '10')",
             prog=[("QAPP", 1), ("QAPP", 0), ("QUERY",), ("HALTACC",)]),
        dict(n=5, k=2, name="M5 (query '00000')",
             prog=qprog("00000")),
        dict(n=6, k=2, name="M6 (query input 0^6)",
             prog=readqprog(6)),
        dict(n=7, k=2, name="M7 (query '0'*7)",
             prog=qprog("0" * 7)),
        dict(n=8, k=2, name="M8 (query input 0^8)",
             prog=readqprog(8)),
    ]
    # sanity: t(n) < 2^n for each (needed for the pigeonhole)
    print("\n[class] finitely many machines, one per length; checking 2^n > n^k:")
    ok = True
    for M in machines:
        n, k = M["n"], M["k"]
        good = (n ** k) < (2 ** n)
        ok = ok and good
        print("   n=%d k=%d t=%3d  2^n=%3d  %s" %
              (n, k, n ** k, 2 ** n, "OK" if good else "FAIL"))
    assert ok, "pigeonhole fails"

    # ---- Stage-by-stage construction ---------------------------------------
    B, ev = build_B(machines)
    print("\n[B construction] stage-by-stage (diagonalisation):")
    for e in ev:
        ql = ", ".join("'%s'->%d" % (qq, 1 if qq in B else 0)
                       for qq in e["queries"]) if e["queries"] else "(none)"
        print("  stage n=%-2d t=%-3d %s" % (e["n"], e["t"], e["name"]))
        print("     queries: %s" % ql)
        print("     output=%d  [%s, %s]  -> L_B(0^n)=%d" %
              (e["out"], e["status"], e["action"], e["LB"]))
        assert e["out"] != e["LB"], "stage did not diagonalise!"

    print("\n[B final] B = %s" % sorted(B, key=lambda s: (len(s), s)))
    print("           L_B(0^n) for n=1..8: %s"
          % [L_B(B, n) for n in range(1, 9)])

    # ---- Verification (a): L_B in NP^B trivially ---------------------------
    print("\n[verify a] L_B(x) = [ x is in B ]  is in NP^B by guessing x.")
    # conceptual NP^B witness search
    all_ok = True
    for n in range(1, 9):
        witness_accept = 1 if any(len(s) == n for s in B) else 0
        all_ok = all_ok and (witness_accept == L_B(B, n))
    # concrete nondet run of the NP^B machine on 0^4: guess 4 bits, query, accept
    np_prog = [("GUESSAPP",)] * 4 + [("QUERY",), ("HALTACC",)]
    acc4, wit, cnt = run_nondet(np_prog, "0000", B, 13)
    print("   witness-search agrees with L_B on n=1..8: %s" % all_ok)
    print("   concrete NP^B run on 0^4: accepts=%s (witness %r), "
          "L_B(0^4)=%d, accepting leaves=%d"
          % (acc4, wit, L_B(B, 4), cnt))
    assert all_ok and acc4 == (L_B(B, 4) == 1)

    # ---- Verification (b): no machine in the class decides L_B -------------
    print("\n[verify b] replay each class machine against FINAL B on its 0^n:")
    all_fail = True
    for M in machines:
        n, k = M["n"], M["k"]
        t = n ** k
        res = run(M["prog"], "0" * n, B, t, enforce_r1=True)
        out = res["out"]
        truth = L_B(B, n)
        fails = (out != truth)
        all_fail = all_fail and fails
        print("   %-28s n=%d  machine says %d, truth %d  -> %s"
              % (M["name"], n, out, truth,
                 "WRONG (diagonalised)" if fails else "CORRECT (!)"))
    print("   every class machine fails on its diagonal string: %s" % all_fail)
    assert all_fail

    # ---- Extra robustness: enumerate many small programs exhaustively ------
    print("\n[extra] enumerate ALL programs of length<=3 over a 12-op subset;")
    print("        run each on 0^n (n=1..8) against FINAL B; require it to HALT")
    print("        (not time out) and agree with L_B on ALL n=1..8:")
    OP_POOL = [("QUERY",), ("HALTACC",), ("QCLEAR",), ("FLIP",),
               ("SET", 0), ("SET", 1), ("QAPP", 0), ("QAPP", 1),
               ("HALT", 0), ("HALT", 1), ("READ",), ("QAPPACC",)]
    survivors = 0
    total = 0
    for L in range(1, 4):
        for prog in itertools.product(OP_POOL, repeat=L):
            total += 1
            decided = True
            for n in range(1, 9):
                res = run(list(prog), "0" * n, B, n ** 2)
                if res["status"] != "halt" or res["out"] != L_B(B, n):
                    decided = False; break
            if decided:
                survivors += 1
    print("        %d programs tested; %d halt AND agree on all of n=1..8"
          % (total, survivors))

    # ---- PART A: easy oracle -----------------------------------------------
    print("\n" + "=" * 72)
    print("PART A (easy direction).  FACT: SAT is NP-complete, NOT PSPACE-")
    print("complete; the correct easy oracle is PSPACE-complete (TQBF), where")
    print("P^A=NP^A=PSPACE.  Toy A = true 6-bit tiny-QBF codes: a FINITE")
    print("fragment, so it is NOT itself PSPACE-complete.  The toy therefore")
    print("checks only the checkable piece L_A=A in P^A (one query), not the")
    print("class equality, which rests on Savitch/PSPACE-completeness.")
    print("=" * 72)
    A = {bin(i)[2:].zfill(6) for i in range(64) if tqbf_eval(bin(i)[2:].zfill(6))}
    print("   |A| = %d of 64 codes; sample true codes:" % len(A),
          sorted(A)[:6])
    # P^A machine: on input x (6 bits) query x, accept iff x in A.  t=6^2=36.
    Pprog = readqprog(6)
    agree = 0
    for i in range(64):
        code = bin(i)[2:].zfill(6)
        res = run(Pprog, code, A, 36)
        truth = 1 if code in A else 0
        assert res["out"] == truth, (code, res, truth)
        agree += 1
    print("   P^A one-query machine decides L_A=A on all 64 codes: %d/64 agree"
          % agree)
    # concrete NP^A machine: guess a bit (irrelevant), then query A; must agree
    npA = [("GUESSAPP",), ("QCLEAR",)] + [op for _ in range(6)
          for op in (("READ",), ("QAPPACC",))] + [("QUERY",), ("HALTACC",)]
    np_agree = 0
    for i in range(64):
        code = bin(i)[2:].zfill(6)
        acc_, wit, cnt = run_nondet(npA, code, A, 64)
        truth = (code in A)
        assert acc_ == truth, (code, acc_, truth)
        np_agree += 1
    print("   NP^A machine (guess then query A) agrees with truth: %d/64"
          % np_agree)
    print("   So L_A=A is in P^A (hence NP^A), and the NP^A machine for L_A")
    print("   has a poly-time equivalent (this same one-query machine):")
    print("   verified, NOT the class equality P^A=NP^A.  That equality is the")
    print("   real theorem's A-side (NP^{TQBF} subset PSPACE=P^{TQBF}, Savitch)")
    print("   and is cited, not simulated.")

    print("\n" + "=" * 72)
    print("SCOPE: This is a toy. It demonstrates the BGS *mechanism* on a")
    print("finite machine class and verifies each step. It does NOT formalise")
    print("BGS: only 8 machines (one per length 1..8) are separated, because")
    print("each diagonalisation consumes a distinct input length and n<=8;")
    print("k=3 is infeasible here (2^n < n^k for all n<=8). The real theorem")
    print("separates ALL poly-time machines using unbounded lengths.")
    print("=" * 72)
    return 0


if __name__ == "__main__":
    sys.exit(main())
