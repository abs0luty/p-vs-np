"""
Check 1: FACTORING reduces to SAT.

We bit-blast the equation p * q == N into CNF:
  - p, q are Boolean bit-vectors (LSB first);
  - the product is computed by a shift-and-add binary multiplier built from
    Tseitin-encoded AND / XOR / MAJ (full-adder) gates, then equated to N
    bit by bit;
  - p >= 2 and q >= 2 are enforced by one clause each ("some bit above bit 0
    is set"), which excludes the trivial factorisation N = 1 * N.

This is a genuine Cook-Levin style many-one reduction: every p,q with
p*q == N gives a satisfying assignment, and vice versa.

We then (a) validate the encoder end-to-end against trial division on all
N in [4, 300], (b) factor a curated list of semiprimes and verify p*q == N,
and (c) demonstrate decision->search (self-reduction): rebuild the factors
from a decision-only SAT oracle by fixing variables one at a time.

Run:  python3 -I check_factoring.py
"""
import time
from pysat.solvers import Glucose3


class Enc:
    """Tseitin encoder. A 'bit' is either an int (SAT variable >= 1)
    or a Python bool (constant)."""

    def __init__(self):
        self.n = 0
        self.cls = []

    def v(self):
        self.n += 1
        return self.n

    @staticmethod
    def isc(x):
        return isinstance(x, bool)

    def AND(self, a, b):
        if self.isc(a):
            return b if a else False
        if self.isc(b):
            return a if b else False
        if a == b:
            return a
        w = self.v()
        self.cls += [[-w, a], [-w, b], [w, -a, -b]]
        return w

    def OR(self, a, b):
        if self.isc(a):
            return True if a else b
        if self.isc(b):
            return True if b else a
        if a == b:
            return a
        w = self.v()
        self.cls += [[w, -a], [w, -b], [-w, a, b]]
        return w

    def XOR(self, a, b):
        if self.isc(a) and self.isc(b):
            return bool(a) ^ bool(b)
        if self.isc(a):
            return self.NOT(b) if a else b
        if self.isc(b):
            return self.NOT(a) if b else a
        if a == b:
            return False
        w = self.v()
        # w <-> a XOR b
        self.cls += [[-a, -b, -w], [a, b, -w], [a, -b, w], [-a, b, w]]
        return w

    def NOT(self, a):
        if self.isc(a):
            return not a
        w = self.v()
        self.cls += [[w, a], [-w, -a]]
        return w

    def MAJ(self, a, b, c):
        # majority(a,b,c) = carry of a full adder
        return self.OR(self.AND(a, b), self.OR(self.AND(a, c), self.AND(b, c)))

    def add(self, A, B):
        # ripple-carry add two bit-lists (LSB first)
        res, carry = [], False
        for i in range(max(len(A), len(B))):
            a = A[i] if i < len(A) else False
            b = B[i] if i < len(B) else False
            s = self.XOR(self.XOR(a, b), carry)   # uses OLD carry
            carry = self.MAJ(a, b, carry)          # uses OLD carry
            res.append(s)
        if not self.isc(carry):
            res.append(carry)
        elif carry:
            res.append(True)
        return res

    def mul(self, pbits, qbits):
        acc = [False]
        for i, pi in enumerate(pbits):
            row = [self.AND(pi, qj) for qj in qbits]   # p_i * q
            acc = self.add(acc, [False] * i + row)     # shift by i
        return acc


def build(N):
    """CNF for: exists p,q >= 2 with p*q == N. Returns (cls, nvars, pbits, qbits)."""
    h = N.bit_length()
    bp = max(2, (h + 1) // 2)   # smaller factor needs ceil(h/2) bits (spf <= sqrt(N))
    bq = h                      # cofactor needs h bits
    e = Enc()
    pbits = [e.v() for _ in range(bp)]
    qbits = [e.v() for _ in range(bq)]
    e.cls.append([pbits[i] for i in range(1, bp)])   # p >= 2
    e.cls.append([qbits[i] for i in range(1, bq)])   # q >= 2
    prod = e.mul(pbits, qbits)
    for t in range(max(len(prod), h)):
        bit = prod[t] if t < len(prod) else False
        want = (N >> t) & 1
        if e.isc(bit):
            if bool(bit) != bool(want):
                e.cls.append([])        # forced contradiction -> UNSAT
        else:
            e.cls.append([bit] if want else [-bit])
    return e.cls, e.n, pbits, qbits


def decode(model, pbits, qbits):
    pos = set(l for l in model if l > 0)
    p = sum(1 << i for i, b in enumerate(pbits) if b in pos)
    q = sum(1 << i for i, b in enumerate(qbits) if b in pos)
    return p, q


def factor(N):
    cls, nv, pb, qb = build(N)
    with Glucose3(bootstrap_with=cls) as s:
        if not s.solve():
            return None
        p, q = decode(s.get_model(), pb, qb)
    return p, q


def is_composite(N):
    d = 2
    while d * d <= N:
        if N % d == 0:
            return True
        d += 1
    return False


def factor_via_decisions(N):
    """Use a decision-only oracle + self-reduction (no model returned)."""
    cls, nv, pb, qb = build(N)
    with Glucose3(bootstrap_with=cls) as s:
        if not s.solve():
            return None, 0
        fixed, asg = [], {}
        for v in range(1, nv + 1):
            if s.solve(assumptions=fixed + [-v]):
                fixed.append(-v); asg[v] = False
            else:
                fixed.append(v); asg[v] = True
    model = [v if asg[v] else -v for v in range(1, nv + 1)]
    # verify assignment really satisfies the CNF
    ok = all(any((l > 0) == asg[abs(l)] for l in cl) for cl in cls)
    p, q = decode(model, pb, qb)
    return (p, q, ok), nv


def main():
    print("=== (a) encoder validation vs trial division, N in [4,300] ===")
    bad = 0
    for N in range(4, 301):
        r = factor(N)
        comp = is_composite(N)
        if (r is not None) != comp:
            bad += 1; print("  MISMATCH N=%d r=%s composite=%s" % (N, r, comp))
        elif r is not None:
            p, q = r
            if not (p * q == N and p >= 2 and q >= 2):
                bad += 1; print("  BAD FACTORS N=%d p=%d q=%d" % (N, p, q))
    print("  checked 297 composites/primes, mismatches =", bad)

    print("\n=== (b) factor curated semiprimes; verify p*q == N ===")
    semis = [15, 21, 35, 143, 187, 221, 247, 323, 391, 437, 527, 667, 899,
             1147, 1517, 1763, 2021, 2491, 3599, 4087, 9409,        # 97^2
             10403, 23707, 1022117, 1030301, 1065023]                # incl. 101^3, 1009*1019, 1031*1033
    allok = True
    for N in semis:
        t0 = time.time(); r = factor(N); dt = time.time() - t0
        p, q = r if r else (0, 0)
        ok = (p * q == N and p >= 2 and q >= 2)
        allok &= ok
        print("  N=%-8d -> p=%-6d q=%-6d p*q==N:%s  %.4fs" % (N, p, q, ok, dt))
    print("  all semiprimes factored correctly:", allok)

    print("\n=== (c) decision->search: factors from a *decision-only* oracle ===")
    for N in [143, 221, 323, 3599, 23707]:
        t0 = time.time(); res = factor_via_decisions(N); dt = time.time() - t0
        (p, q, ok), nv = res
        print("  N=%-6d oracle-calls(=vars)=%-4d p=%-5d q=%-5d valid=%s selfreduced=%s %.3fs"
              % (N, nv, p, q, p * q == N, ok, dt))


if __name__ == "__main__":
    main()
