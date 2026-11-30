// Exact enumeration of average sensitivity (total influence) over ALL Boolean
// functions on n variables, for n = 2..5.  Truth table = 2^n-bit word.
// I(f) = sum_i popcount(f XOR f_i), so I = 2^n * AS(f). Integer only.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <thread>
#include <vector>
#include <array>
#include <algorithm>

static inline uint32_t flipvar(uint32_t f, int v) {
    switch (v) {
        case 0: return ((f & 0x55555555u) << 1) | ((f >> 1) & 0x55555555u);
        case 1: return ((f & 0x33333333u) << 2) | ((f >> 2) & 0x33333333u);
        case 2: return ((f & 0x0F0F0F0Fu) << 4) | ((f >> 4) & 0x0F0F0F0Fu);
        case 3: return ((f & 0x00FF00FFu) << 8) | ((f >> 8) & 0x00FF00FFu);
        case 4: return (f << 16) | (f >> 16);
    }
    return f;
}

int main(int argc, char** argv) {
    int n = (argc > 1) ? atoi(argv[1]) : 5;
    if (n < 2 || n > 5) { fprintf(stderr, "n in 2..5\n"); return 1; }
    uint64_t total = 1ULL << (1u << n);       // 2^(2^n) functions, n=5 -> 2^32
    int maxI = n << n;                         // max total influence = n * 2^n
    unsigned nthreads = std::max(1u, std::min(16u, std::thread::hardware_concurrency()));
    std::vector<std::vector<uint64_t>> hists(nthreads, std::vector<uint64_t>(maxI + 1, 0));
    std::vector<std::thread> pool;

    uint64_t chunk = (total + nthreads - 1) / nthreads;
    for (unsigned t = 0; t < nthreads; ++t) {
        uint64_t lo = t * chunk, hi = std::min(total, lo + chunk);
        pool.emplace_back([=, &hists]() {
            auto& H = hists[t];
            for (uint64_t i = lo; i < hi; ++i) {
                uint32_t f = (uint32_t)i;
                int I = 0;
                for (int v = 0; v < n; ++v) I += __builtin_popcount(f ^ flipvar(f, v));
                ++H[I];
            }
        });
    }
    for (auto& th : pool) th.join();

    std::vector<uint64_t> H(maxI + 1, 0);
    for (auto& h : hists) for (int k = 0; k <= maxI; ++k) H[k] += h[k];

    // sanity: counts sum to total
    uint64_t s = 0; for (uint64_t c : H) s += c;
    printf("n=%d total=%llu (sum=%llu %s)\n", n, (unsigned long long)total,
           (unsigned long long)s, s == total ? "OK" : "MISMATCH");
    printf("AS thresholds (AS = I / 2^n = I/%d):\n", 1 << n);
    double meanI = 0;
    for (int k = 0; k <= maxI; ++k) meanI += (double)k * (double)H[k];
    meanI /= (double)total;
    for (int t = 1; t <= n; ++t) {
        int thr = t << n;                     // I >= t*2^n  <=> AS >= t
        uint64_t c = 0; for (int k = thr; k <= maxI; ++k) c += H[k];
        printf("  AS >= %d : count=%llu  frac=%.12f  (2^-n=%.12f)\n",
               t, (unsigned long long)c, (double)c / (double)total,
               1.0 / (double)(1u << n));
    }
    printf("  mean AS = %.9f\n", meanI / (double)(1u << n));
    // full histogram in units of AS (I / 2^n)
    printf("histogram (I:count): ");
    for (int k = 0; k <= maxI; ++k) if (H[k]) printf("%d:%llu ", k, (unsigned long long)H[k]);
    printf("\n");
    return 0;
}
