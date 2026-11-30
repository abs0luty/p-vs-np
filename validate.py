import itertools

def popcount(x): return bin(x).count("1")

def flip(f, v, N):
    # flip variable v in a truth table of N=2^n bits
    g = 0
    for idx in range(N):
        if (idx >> v) & 1 == 0:
            continue
        # bit at idx moves to idx without bit v, but we build by copying values
    # simpler: g[idx] = f[idx ^ (1<<v)]
    for idx in range(N):
        if (f >> (idx ^ (1 << v))) & 1:
            g |= (1 << idx)
    return g

def AS(f, n):
    N = 1 << n
    I = sum(popcount(f ^ flip(f, v, N)) for v in range(n))
    return I / N

# --- validate n = 2,3,4 against the C++ output ---
for n in (2, 3, 4):
    N = 1 << n
    tot = 1 << N
    cnt = {t: 0 for t in range(1, n + 1)}
    for f in range(tot):
        a = AS(f, n)
        for t in range(1, n + 1):
            if a >= t - 1e-9:
                cnt[t] += 1
    print("n=%d total=%d" % (n, tot), cnt)

# --- affine class for n=5: f(x)=a.x xor b, AS = popcount(a) ---
n = 5; N = 1 << n
aff = []
for a in range(1 << n):
    for b in (0, 1):
        f = 0
        for x in range(N):
            if (popcount(a & x) & 1) ^ b:
                f |= (1 << x)
        aff.append((a, b, f, AS(f, n)))
print("affine count:", len(aff))
print("affine AS distribution:", {w: sum(1 for t in aff if abs(t[3]-w)<1e-9) for w in range(n+1)})
for t in range(1, n+1):
    print("  affine with AS>=%d: %d / %d" % (t, sum(1 for z in aff if z[3] >= t - 1e-9), len(aff)))
# parity is a=31,b=0
print("parity(a=31) AS =", [z[3] for z in aff if z[0]==31 and z[1]==0][0])

# --- exact count of functions depending on <=1 variable (1-juntas), n=5 ---
# constants (2) + literals (2n) = 2+10 = 12; verify by direct dependence test on small n
def support_size(f, n):
    N = 1 << n
    s = 0
    for v in range(n):
        dep = any(((f >> i) & 1) != ((f >> (i ^ (1 << v))) & 1) for i in range(N))
        s += dep
    return s
for n2 in (3, 4):
    N2 = 1 << n2
    dist = {}
    for f in range(1 << N2):
        k = support_size(f, n2)
        dist[k] = dist.get(k, 0) + 1
    print("n=%d support-size distribution:" % n2, dict(sorted(dist.items())))
