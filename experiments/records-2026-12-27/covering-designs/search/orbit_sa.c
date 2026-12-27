/* orbit_sa.c - simulated annealing for covering designs C(v,k,t) that are unions of orbits of a
 * cyclic permutation group <s>, plus a few free blocks.
 *
 * Usage: orbit_sa v k t cycles R F seconds seed temp cool [outprefix]
 *   cycles: cycle lengths of s, e.g. "30,1" (a 30-cycle and a fixed point), "15,15,1", "31".
 *           Points are numbered cycle by cycle; s maps i -> next point of its cycle.
 *   R: number of orbit representatives; F: number of free (unsymmetric) blocks.
 * Blocks = union over reps of all images s^j(rep) (duplicates removed when written), plus free blocks.
 * Annealing on the number of uncovered t-sets. A move: pick an uncovered t-set T; pick a random block
 * image (or free block) meeting T in t-1 points; swap one of its other points for the missing point;
 * for an image, the swap is pulled back to the representative and applied to the whole orbit.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <math.h>

typedef uint64_t u64;
static int V, K, T, N; /* N = order of s */
static u64 binom[70][14];
static int *cov, *upos, *ulist, ucnt;
static int perm[64], pw[256][64]; /* pw[j][p] = s^j(p) */
static u64 rng_s;
static inline u64 rnd(void) { rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; return rng_s; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }
static inline int rank_of_mask(u64 m) { int r = 0, i = 1; while (m) { r += (int)binom[__builtin_ctzll(m)][i++]; m &= m - 1; } return r; }
static void unrank(int r, int *out) { int x = V - 1; for (int i = T; i >= 1; i--) { while (binom[x][i] > (u64)r) x--; out[i - 1] = x; r -= (int)binom[x][i]; x--; } }
static inline void uadd(int r) { if (upos[r] < 0) { upos[r] = ucnt; ulist[ucnt++] = r; } }
static inline void udel(int r) { int p = upos[r]; if (p >= 0) { int l = ulist[--ucnt]; ulist[p] = l; upos[l] = p; upos[r] = -1; } }
static u64 img(u64 m, int j) { u64 o = 0; for (; m; m &= m - 1) o |= 1ULL << pw[j][__builtin_ctzll(m)]; return o; }
static void subsets_apply(u64 m, int p, int delta) { /* t-subsets of m containing p (p in m), or all if p<0 */
    int pts[64], n = 0; u64 rest = p >= 0 ? (m & ~(1ULL << p)) : m;
    for (u64 x = rest; x; x &= x - 1) pts[n++] = __builtin_ctzll(x);
    int s = p >= 0 ? T - 1 : T; u64 base = p >= 0 ? 1ULL << p : 0; int idx[16];
    if (s == 0) { int r = rank_of_mask(base); cov[r] += delta; if (cov[r]) udel(r); else uadd(r); return; }
    for (int i = 0; i < s; i++) idx[i] = i;
    while (1) {
        u64 sm = base; for (int i = 0; i < s; i++) sm |= 1ULL << pts[idx[i]];
        int r = rank_of_mask(sm); cov[r] += delta; if (cov[r]) udel(r); else uadd(r);
        int i = s - 1; while (i >= 0 && idx[i] == n - s + i) i--;
        if (i < 0) break; idx[i]++; for (int j = i + 1; j < s; j++) idx[j] = idx[j - 1] + 1;
    }
}
static u64 random_block(void) { u64 m = 0; int c = 0; while (c < K) { int p = rnd() % V; if (!(m >> p & 1)) { m |= 1ULL << p; c++; } } return m; }

int main(int argc, char **argv) {
    if (argc < 11) { fprintf(stderr, "usage: orbit_sa v k t cycles R F seconds seed temp cool [outprefix]\n"); return 1; }
    V = atoi(argv[1]); K = atoi(argv[2]); T = atoi(argv[3]);
    int R = atoi(argv[5]), F = atoi(argv[6]); double secs = atof(argv[7]);
    rng_s = (u64)atoll(argv[8]) * 0x9E3779B97F4A7C15ULL + 1234567; double temp = atof(argv[9]), cool = atof(argv[10]);
    const char *pre = argc > 11 ? argv[11] : "orb";
    /* build permutation */
    int cyc[64], nc = 0; { char buf[256]; strcpy(buf, argv[4]); for (char *tok = strtok(buf, ","); tok; tok = strtok(NULL, ",")) cyc[nc++] = atoi(tok); }
    int p0 = 0; N = 1;
    for (int c = 0; c < nc; c++) { for (int i = 0; i < cyc[c]; i++) perm[p0 + i] = p0 + (i + 1) % cyc[c]; p0 += cyc[c];
        int a = N, b = cyc[c]; while (b) { int tt = a % b; a = b; b = tt; } N = N / a * cyc[c]; }
    if (p0 != V || N > 256) { fprintf(stderr, "cycles must sum to v and order <= 256 (sum %d, order %d)\n", p0, N); return 1; }
    for (int p = 0; p < V; p++) pw[0][p] = p;
    for (int j = 1; j < N; j++) for (int p = 0; p < V; p++) pw[j][p] = perm[pw[j - 1][p]];
    for (int n = 0; n < 70; n++) { binom[n][0] = 1; for (int r = 1; r < 14; r++) binom[n][r] = n ? binom[n - 1][r - 1] + binom[n - 1][r] : 0; }
    int NT = (int)binom[V][T];
    cov = calloc(NT, sizeof(int)); upos = malloc(NT * sizeof(int)); ulist = malloc(NT * sizeof(int));
    for (int i = 0; i < NT; i++) { upos[i] = i; ulist[i] = i; } ucnt = NT;
    int NB = R + F; u64 *rep = malloc(NB * sizeof(u64));
    for (int i = 0; i < NB; i++) rep[i] = random_block();
    for (int i = 0; i < R; i++) for (int j = 0; j < N; j++) subsets_apply(img(rep[i], j), -1, +1);
    for (int i = R; i < NB; i++) subsets_apply(rep[i], -1, +1);
    int best = ucnt; clock_t t0 = clock(); long it; int tp[16];
    fprintf(stderr, "order %d, nominal blocks %d, NT %d, start unc %d\n", N, R * N + F, NT, ucnt);
    int *cb = malloc((size_t)NB * N * sizeof(int)), *cj = malloc((size_t)NB * N * sizeof(int));
    for (it = 1; ucnt > 0; it++) {
        if ((it & 1023) == 0) { double el = (double)(clock() - t0) / CLOCKS_PER_SEC; if (el > secs) break;
            if ((it & ((1 << 22) - 1)) == 0) fprintf(stderr, "it=%ld unc=%d best=%d temp=%.3f %.0fs\n", it, ucnt, best, temp, el); }
        int r = ulist[rnd() % ucnt]; unrank(r, tp); u64 tm = 0; for (int i = 0; i < T; i++) tm |= 1ULL << tp[i];
        int ncand = 0;
        for (int i = 0; i < R; i++) for (int j = 0; j < N; j++) if (__builtin_popcountll(img(rep[i], j) & tm) == T - 1) { cb[ncand] = i; cj[ncand++] = j; }
        for (int i = R; i < NB; i++) if (__builtin_popcountll(rep[i] & tm) == T - 1) { cb[ncand] = i; cj[ncand++] = 0; }
        if (!ncand) continue;
        int c = rnd() % ncand, bi = cb[c], j = cj[c];
        u64 m = bi < R ? img(rep[bi], j) : rep[bi];
        int y = __builtin_ctzll(tm & ~m); int xs[64], nx = 0; for (u64 q = m & ~tm; q; q &= q - 1) xs[nx++] = __builtin_ctzll(q);
        int x = xs[rnd() % nx];
        int before = ucnt; u64 old = rep[bi], neu;
        if (bi < R) { /* pull back: x = s^j(x0) => x0 = s^{-j}(x) */
            int jinv = (N - j) % N; int x0 = pw[jinv][x], y0 = pw[jinv][y];
            neu = (old & ~(1ULL << x0)) | (1ULL << y0);
            for (int q = 0; q < N; q++) subsets_apply(img(old, q), pw[q][x0], -1);
            for (int q = 0; q < N; q++) { u64 im = img(neu, q); subsets_apply(im, pw[q][y0], +1); }
        } else {
            neu = (old & ~(1ULL << x)) | (1ULL << y);
            subsets_apply(old, x, -1); subsets_apply(neu, y, +1);
        }
        /* note: applying removal per image then addition per image is exact because each image's
           change touches only t-sets containing the moved point of that image */
        int d = before - ucnt;
        if (d >= 0 || urand() < exp(d / temp)) { rep[bi] = neu; if (ucnt < best) best = ucnt; }
        else { /* revert */
            if (bi < R) { int jinv = (N - j) % N; int x0 = pw[jinv][x], y0 = pw[jinv][y];
                for (int q = 0; q < N; q++) subsets_apply(img(neu, q), pw[q][y0], -1);
                for (int q = 0; q < N; q++) subsets_apply(img(old, q), pw[q][x0], +1);
            } else { subsets_apply(neu, y, -1); subsets_apply(old, x, +1); }
        }
        temp *= cool; if (temp < 0.02) temp = 0.02;
    }
    /* collect distinct blocks */
    u64 *all = malloc((size_t)(R * N + F) * sizeof(u64)); int na = 0;
    for (int i = 0; i < R; i++) for (int j = 0; j < N; j++) all[na++] = img(rep[i], j);
    for (int i = R; i < NB; i++) all[na++] = rep[i];
    int nd = 0; for (int i = 0; i < na; i++) { int dup = 0; for (int q = 0; q < nd; q++) if (all[q] == all[i]) { dup = 1; break; } if (!dup) all[nd++] = all[i]; }
    printf("%d %d %d cycles=%s R=%d F=%d distinct_blocks=%d unc=%d best=%d iters=%ld\n", V, K, T, argv[4], R, F, nd, ucnt, best, it);
    if (ucnt == 0) {
        char fn[256]; sprintf(fn, "%s_C_%d_%d_%d_%d.txt", pre, V, K, T, nd); FILE *f = fopen(fn, "w");
        for (int i = 0; i < nd; i++) { int first = 1; for (int p = 0; p < V; p++) if (all[i] >> p & 1) { fprintf(f, first ? "%d" : " %d", p + 1); first = 0; } fprintf(f, "\n"); }
        fclose(f); fprintf(stderr, "wrote %s\n", fn);
    }
    return 0;
}
