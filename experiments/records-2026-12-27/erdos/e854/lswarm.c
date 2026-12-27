/* Erdős #854 / A389839: search for a gap of length G between consecutive totatives of p_K# (product of first K primes).
   Equivalent covering problem (exact): choose for every odd prime p <= p_K a class c_p in [1,p) with c_p != G mod p so
   that every even offset i in [2, G-2] has i == c_p (mod p) for some p. Then x == -c_p (mod p), x odd, gives
   gcd(x, p_K#) = gcd(x+G, p_K#) = 1 and every x+i (0<i<G) shares a prime with p_K#.  (Odd offsets are covered by 2.)
   Method: focused local search with breakout clause weighting and a tabu list (a screen: finding nothing proves nothing).
   Usage: ./lsgap K G SECONDS SEED      prints FOUND and "p:c" pairs, or NOTFOUND with the best count of uncovered offsets. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>

static uint64_t rs = 88172645463325252ULL;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

#define MAXP 128
#define MAXO 4096
static int P[MAXP], NP, G, N;
static int cls[MAXP], bestcls[MAXP];
static int cnt[MAXO], unc[MAXO], pos[MAXO], nunc;
static long w[MAXO];
static long tabu[MAXP][512];

static void cover(int pi, int c, int d) {
    int p = P[pi], i = c;
    if (i & 1) i += p;
    for (; i <= G - 2; i += 2 * p) {
        int j = i / 2 - 1;
        if (d > 0) {
            if (cnt[j]++ == 0) { int k = pos[j], last = unc[--nunc]; unc[k] = last; pos[last] = k; pos[j] = -1; }
        } else {
            if (--cnt[j] == 0) { pos[j] = nunc; unc[nunc++] = j; }
        }
    }
}
static long gain(int pi, int cn) {
    int p = P[pi], co = cls[pi], i;
    long g = 0;
    i = cn; if (i & 1) i += p;
    for (; i <= G - 2; i += 2 * p) { int j = i / 2 - 1; if (cnt[j] == 0) g += w[j]; }
    i = co; if (i & 1) i += p;
    for (; i <= G - 2; i += 2 * p) { int j = i / 2 - 1; if (cnt[j] == 1) g -= w[j]; }
    return g;
}
static int allowed(int pi, int c) { int p = P[pi]; return c != 0 && c != G % p; }

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: lsgap K G SECONDS SEED\n"); return 2; }
    int K = atoi(argv[1]); G = atoi(argv[2]); double secs = atof(argv[3]); rs ^= (uint64_t)atoll(argv[4]) * 0x9E3779B97F4A7C15ULL;
    if (G % 2 || G < 2) { fprintf(stderr, "G must be even >= 2\n"); return 2; }
    int found = 0;
    for (int q = 2; found < K; q++) { int ok = 1; for (int d = 2; d * d <= q; d++) if (q % d == 0) { ok = 0; break; }
        if (ok) { if (q > 2) P[NP++] = q; found++; } }
    N = G / 2 - 1;
    if (N > MAXO || NP > MAXP || P[NP - 1] >= 512) { fprintf(stderr, "too large\n"); return 2; }
    for (int j = 0; j < N; j++) { cnt[j] = 0; w[j] = 1; pos[j] = j; unc[j] = j; }
    nunc = N;
    /* warm start from a witness x given as a decimal string: c_p = -x mod p; a class the new G forbids is re-drawn below */
    int warm = argc > 5;
    if (warm) for (int pi = 0; pi < NP; pi++) {
        int p = P[pi], r = 0; for (const char *s = argv[5]; *s; s++) r = (r * 10 + (*s - '0')) % p;
        int c = (p - r) % p;
        if (allowed(pi, c)) { cls[pi] = c; cover(pi, c, +1); } else cls[pi] = -1;
    }
    /* greedy start, small primes first (only the primes the warm start left open) */
    for (int pi = 0; pi < NP; pi++) {
        if (warm && cls[pi] >= 0) continue;
        int p = P[pi], bc = -1; long bg = -1;
        for (int c = 1; c < p; c++) if (allowed(pi, c)) {
            long g = 0; int i = c; if (i & 1) i += p;
            for (; i <= G - 2; i += 2 * p) if (cnt[i / 2 - 1] == 0) g++;
            if (g > bg || (g == bg && (rnd() & 1))) { bg = g; bc = c; }
        }
        cls[pi] = bc; cover(pi, bc, +1);
    }
    int best = nunc; memcpy(bestcls, cls, sizeof cls);
    long it = 0; clock_t t0 = clock();
    int tenure = 7;
    while (nunc > 0) {
        if ((it & 4095) == 0 && (double)(clock() - t0) / CLOCKS_PER_SEC > secs) break;
        int j = unc[rnd() % nunc], i = 2 * (j + 1);
        long bg = -(1L << 60); int bp = -1, bc = -1, nb = 0;
        for (int pi = 0; pi < NP; pi++) {
            int c = i % P[pi];
            if (!allowed(pi, c) || c == cls[pi]) continue;
            if (tabu[pi][c] > it) continue;
            long g = gain(pi, c);
            if (g > bg) { bg = g; bp = pi; bc = c; nb = 1; }
            else if (g == bg && (rnd() % (++nb)) == 0) { bp = pi; bc = c; }
        }
        if (bp < 0 || rnd() % 1000 < 5) { /* random walk among moves covering offset i */
            int tries = 0;
            do { bp = rnd() % NP; bc = i % P[bp]; tries++; } while ((!allowed(bp, bc) || bc == cls[bp]) && tries < 1000);
            if (!allowed(bp, bc) || bc == cls[bp]) { it++; continue; }
        } else if (bg <= 0) {
            for (int k = 0; k < nunc; k++) w[unc[k]]++;
        }
        tabu[bp][cls[bp]] = it + tenure + (long)(rnd() % 5);
        cover(bp, cls[bp], -1); cls[bp] = bc; cover(bp, bc, +1);
        if (nunc < best) { best = nunc; memcpy(bestcls, cls, sizeof cls); }
        it++;
    }
    double el = (double)(clock() - t0) / CLOCKS_PER_SEC;
    if (nunc == 0) {
        printf("FOUND K=%d G=%d iters=%ld seconds=%.1f\n", K, G, it, el);
        for (int pi = 0; pi < NP; pi++) printf("%d:%d%c", P[pi], cls[pi], pi + 1 < NP ? ' ' : '\n');
        return 0;
    }
    printf("NOTFOUND K=%d G=%d iters=%ld seconds=%.1f best_uncovered=%d\n", K, G, it, el, best);
    for (int pi = 0; pi < NP; pi++) printf("%d:%d%c", P[pi], bestcls[pi], pi + 1 < NP ? ' ' : '\n');
    return 1;
}
