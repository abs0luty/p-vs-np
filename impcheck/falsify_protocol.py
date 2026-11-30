"""
Check 4 (the concrete falsification protocol), with a runnable harness.

Claimed poly-time SAT algorithm A. Cheapest consequence to test is NOT
factoring and NOT the PH collapse: it is the correctness of A itself on SAT
instances, because a single *certified* counterexample falsifies the claim and
needs no theory.

Protocol (one hour, 'X'):
  1. Generate instances of two kinds:
     (a) planted: pick a hidden assignment x*, emit clauses each satisfied by
         x* -> formula is satisfiable with x* as a checkable certificate;
     (b) random 3-CNF at ratio ~4.3; obtain a certificate x if SAT from a
         trusted complete solver (Glucose), then *verify* x satisfies it.
  2. Run A on each instance with a wall-clock timeout.
  3. Falsify on any of:
     - A says SAT but its returned assignment does not satisfy the formula;
     - A says SAT but returns no assignment and self-reduction from A's
       decisions cannot be completed to a satisfying assignment;
     - A says UNSAT although we hold a verified satisfying assignment.
  4. Halt on the first counterexample and print the certificate. A clean run
     is necessary, not sufficient (A could be correct-but-slow, or fail only
     at larger n); pass then means "survived the sampled n", not "correct".
Every falsification below rests only on a *verified assignment* (a certificate
checked in-process), never on trusting another solver's UNSAT answer.

We run the harness on (i) a correct solver (Glucose) -- expect 0
falsifications; (ii) a defective 'claimed' solver (majority-greedy, claims SAT
with an unverified assignment) -- expect it falsified at once.

Run:  python3 -I falsify_protocol.py
"""
import random
from pysat.solvers import Glucose3

random.seed(20261130)


def lit_true(l, pos):
    return (l > 0 and l in pos) or (l < 0 and -l not in pos)


def satisfies(model, clauses):
    pos = set(l for l in model if l > 0)
    return all(any(lit_true(l, pos) for l in cl) for cl in clauses)


def glucose(clauses, n):
    with Glucose3(bootstrap_with=clauses) as s:
        if s.solve():
            return True, s.get_model()
        return False, None


def greedy(clauses, n):
    pos = [0] * (n + 1); neg = [0] * (n + 1)
    for cl in clauses:
        for l in cl:
            if l > 0: pos[l] += 1
            else: neg[-l] += 1
    model = [v if pos[v] >= neg[v] else -v for v in range(1, n + 1)]
    return True, model          # claims SAT, does not verify


def planted(n, ratio=4.3):
    xstar = [random.random() < 0.5 for _ in range(n)]
    m = int(ratio * n)
    clauses = []
    for _ in range(m):
        vs = random.sample(range(1, n + 1), 3)
        lits = [v if random.random() < 0.5 else -v for v in vs]
        if not any((l > 0) == xstar[abs(l) - 1] for l in lits):
            lits[0] = -lits[0]                       # make x* satisfy it
        clauses.append(lits)
    cert = [v if xstar[v - 1] else -v for v in range(1, n + 1)]
    assert satisfies(cert, clauses)
    return clauses, n, cert


def random3(n, ratio=4.3):
    m = int(ratio * n)
    clauses = []
    for _ in range(m):
        vs = random.sample(range(1, n + 1), 3)
        clauses.append([v if random.random() < 0.5 else -v for v in vs])
    sat, model = glucose(clauses, n)
    cert = model if (sat and model and satisfies(model, clauses)) else None
    return clauses, n, cert


def audit(cand, instances, tag):
    for k, (clauses, n, cert) in enumerate(instances):
        claimed_sat, model = cand(clauses, n)
        if claimed_sat:
            if model is None or not satisfies(model, clauses):
                return "FALSIFIED at instance %d (n=%d): SAT claimed, assignment invalid" % (k, n)
        else:
            if cert is not None:      # we hold a verified satisfying assignment
                return "FALSIFIED at instance %d (n=%d): UNSAT claimed, certificate contradicts" % (k, n)
    return "no falsification on %d instances" % len(instances)


def main():
    insts = []
    for _ in range(40):
        insts.append(planted(random.choice([18, 24, 30, 36])))
    for _ in range(40):
        insts.append(random3(random.choice([18, 24, 30])))
    n_sat = sum(1 for (_, _, c) in insts if c is not None)
    print("instances: %d (%d satisfiable with a verified certificate, %d UNSAT)"
          % (len(insts), n_sat, len(insts) - n_sat))

    print("\n[correct solver = Glucose]")
    print("  ->", audit(glucose, insts, "glucose"))

    print("\n[defective claimed solver = majority-greedy, claims SAT always]")
    print("  ->", audit(greedy, insts, "greedy"))


if __name__ == "__main__":
    main()
