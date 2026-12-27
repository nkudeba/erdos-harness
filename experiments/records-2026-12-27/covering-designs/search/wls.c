/* wls.c - weighted local search for covering designs C(v,k,t), v <= 64.
 *
 * Usage: wls v k t b seconds seed [init_file] [shrink]
 *   Searches for b blocks covering every t-subset of {0..v-1}. If init_file is given, its blocks
 *   (points 1..v, one block per line) are used as the start (truncated/padded to b).
 *   If shrink=1: after a cover is found it is written, one block is deleted, and search goes on.
 * Output: best covers written to C_v_k_t_<b>.found (points 1..v).
 *
 * Move (after van Staden's weighted local search, written from the idea, not his code): take an
 * uncovered t-set T (heaviest of a small sample); among blocks meeting T in t-1 points, swap one
 * point outside T for the missing point; choose the swap with the best weighted gain, with a tabu
 * on undoing recent swaps. After each move every uncovered t-set gains weight 1.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <math.h>

typedef uint64_t u64;
static int V, K, T, B;
static u64 binom[70][12];
static int *cov;            /* cover count per t-set rank */
static int64_t *wt;         /* weight per t-set rank */
static int *upos;           /* position in uncovered list or -1 */
static int *ulist; static int ucnt;
static u64 *blk;            /* block bitmasks */
static long *tabu;          /* tabu[b*V+p]: iteration until which p may not re-enter block b */
static u64 rng_s;
static long iter;

static inline u64 rnd(void) { rng_s ^= rng_s << 13; rng_s ^= rng_s >> 7; rng_s ^= rng_s << 17; return rng_s; }

static inline int rank_of_mask(u64 m) {
    int r = 0, i = 1;
    while (m) { int a = __builtin_ctzll(m); r += (int)binom[a][i]; i++; m &= m - 1; }
    return r;
}
static void unrank(int r, int *out) { /* colex unrank */
    int x = V - 1;
    for (int i = T; i >= 1; i--) {
        while (binom[x][i] > (u64)r) x--;
        out[i - 1] = x; r -= (int)binom[x][i]; x--;
    }
}
static inline void uadd(int r) { if (upos[r] < 0) { upos[r] = ucnt; ulist[ucnt++] = r; } }
static inline void udel(int r) { int p = upos[r]; if (p >= 0) { int l = ulist[--ucnt]; ulist[p] = l; upos[l] = p; upos[r] = -1; } }

/* iterate over t-subsets of mask m that contain point p: callback via macro-ish function pointer */
static int pts_buf[64];
/* enumerate (t-1)-subsets of the points of m (excluding p), add p, compute rank */
static int64_t eval_remove(u64 m, int p) { /* weight lost if p removed from block m */
    u64 rest = m & ~(1ULL << p); int n = 0;
    for (u64 x = rest; x; x &= x - 1) pts_buf[n++] = __builtin_ctzll(x);
    int idx[12]; int64_t loss = 0; int s = T - 1;
    if (s == 0) { int r = rank_of_mask(1ULL << p); return cov[r] == 1 ? wt[r] : 0; }
    for (int i = 0; i < s; i++) idx[i] = i;
    while (1) {
        u64 sm = 1ULL << p; for (int i = 0; i < s; i++) sm |= 1ULL << pts_buf[idx[i]];
        int r = rank_of_mask(sm); if (cov[r] == 1) loss += wt[r];
        int i = s - 1; while (i >= 0 && idx[i] == n - s + i) i--;
        if (i < 0) break; idx[i]++; for (int j = i + 1; j < s; j++) idx[j] = idx[j - 1] + 1;
    }
    return loss;
}
static int64_t eval_add(u64 m, int p) { /* weight gained if p added to block m (m excludes p) */
    int n = 0; for (u64 x = m; x; x &= x - 1) pts_buf[n++] = __builtin_ctzll(x);
    int idx[12]; int64_t gain = 0; int s = T - 1;
    if (s == 0) { int r = rank_of_mask(1ULL << p); return cov[r] == 0 ? wt[r] : 0; }
    for (int i = 0; i < s; i++) idx[i] = i;
    while (1) {
        u64 sm = 1ULL << p; for (int i = 0; i < s; i++) sm |= 1ULL << pts_buf[idx[i]];
        int r = rank_of_mask(sm); if (cov[r] == 0) gain += wt[r];
        int i = s - 1; while (i >= 0 && idx[i] == n - s + i) i--;
        if (i < 0) break; idx[i]++; for (int j = i + 1; j < s; j++) idx[j] = idx[j - 1] + 1;
    }
    return gain;
}
static void apply_point(u64 m, int p, int delta) { /* change cover counts of t-sets in m containing p */
    u64 rest = m & ~(1ULL << p); int n = 0;
    for (u64 x = rest; x; x &= x - 1) pts_buf[n++] = __builtin_ctzll(x);
    int idx[12]; int s = T - 1;
    if (s == 0) { int r = rank_of_mask(1ULL << p); cov[r] += delta; if (cov[r] == 0) uadd(r); else udel(r); return; }
    for (int i = 0; i < s; i++) idx[i] = i;
    while (1) {
        u64 sm = 1ULL << p; for (int i = 0; i < s; i++) sm |= 1ULL << pts_buf[idx[i]];
        int r = rank_of_mask(sm); cov[r] += delta; if (cov[r] == 0) uadd(r); else udel(r);
        int i = s - 1; while (i >= 0 && idx[i] == n - s + i) i--;
        if (i < 0) break; idx[i]++; for (int j = i + 1; j < s; j++) idx[j] = idx[j - 1] + 1;
    }
}
static void add_block(u64 m, int delta) { /* all t-subsets of m */
    int n = 0; for (u64 x = m; x; x &= x - 1) pts_buf[n++] = __builtin_ctzll(x);
    int idx[12];
    for (int i = 0; i < T; i++) idx[i] = i;
    while (1) {
        u64 sm = 0; for (int i = 0; i < T; i++) sm |= 1ULL << pts_buf[idx[i]];
        int r = rank_of_mask(sm); cov[r] += delta; if (cov[r] == 0) uadd(r); else udel(r);
        int i = T - 1; while (i >= 0 && idx[i] == n - T + i) i--;
        if (i < 0) break; idx[i]++; for (int j = i + 1; j < T; j++) idx[j] = idx[j - 1] + 1;
    }
}
static u64 random_block(void) {
    u64 m = 0; int c = 0;
    while (c < K) { int p = rnd() % V; if (!(m >> p & 1)) { m |= 1ULL << p; c++; } }
    return m;
}
static void write_cover(const char *tag) {
    char fn[256]; sprintf(fn, "C_%d_%d_%d_%d%s.found", V, K, T, B, tag);
    FILE *f = fopen(fn, "w");
    for (int b = 0; b < B; b++) {
        int first = 1;
        for (int p = 0; p < V; p++) if (blk[b] >> p & 1) { fprintf(f, first ? "%d" : " %d", p + 1); first = 0; }
        fprintf(f, "\n");
    }
    fclose(f);
    fprintf(stderr, "wrote %s\n", fn);
}

int main(int argc, char **argv) {
    if (argc < 7) { fprintf(stderr, "usage: wls v k t b seconds seed [init|-] [shrink] [tabu] [sample]\n"); return 1; }
    V = atoi(argv[1]); K = atoi(argv[2]); T = atoi(argv[3]); B = atoi(argv[4]);
    double secs = atof(argv[5]); rng_s = (u64)atoll(argv[6]) * 2654435761ULL + 88172645463325252ULL;
    const char *init = argc > 7 ? argv[7] : "-";
    int shrink = argc > 8 ? atoi(argv[8]) : 0;
    int tabu_len = argc > 9 ? atoi(argv[9]) : 5;
    int sample = argc > 10 ? atoi(argv[10]) : 4;
    int wmode = getenv("WLS_WMODE") ? atoi(getenv("WLS_WMODE")) : 1;
    long wdecay = getenv("WLS_DECAY") ? atol(getenv("WLS_DECAY")) : 0;
    double noise = getenv("WLS_NOISE") ? atof(getenv("WLS_NOISE")) : 0.0;
    int samode = getenv("WLS_SA") != NULL; double temp = samode ? atof(getenv("WLS_SA")) : 0, cool = getenv("WLS_COOL") ? atof(getenv("WLS_COOL")) : 0.9999999, tmin = 0.05;
    if (V > 64 || K > 12 + 8 || T > 11 || T > K || K > V) { fprintf(stderr, "bad params\n"); return 1; }
    for (int n = 0; n < 70; n++) { binom[n][0] = 1; for (int r = 1; r < 12; r++) binom[n][r] = n ? binom[n - 1][r - 1] + binom[n - 1][r] : 0; }
    int NT = (int)binom[V][T];
    cov = calloc(NT, sizeof(int)); wt = malloc(NT * sizeof(int64_t)); upos = malloc(NT * sizeof(int)); ulist = malloc(NT * sizeof(int));
    for (int i = 0; i < NT; i++) { wt[i] = 1; upos[i] = i; ulist[i] = i; } ucnt = NT;
    int cap = B + 16; blk = calloc(cap, sizeof(u64)); tabu = calloc((size_t)cap * V, sizeof(long));
    int nb = 0;
    if (strcmp(init, "-")) {
        FILE *f = fopen(init, "r"); char line[1024];
        while (nb < B && fgets(line, sizeof line, f)) {
            u64 m = 0; int c = 0; char *s = line, *e;
            while (1) { long x = strtol(s, &e, 10); if (e == s) break; s = e; m |= 1ULL << (x - 1); c++; }
            if (c == K) blk[nb++] = m;
        }
        fclose(f);
    }
    while (nb < B) blk[nb++] = random_block();
    for (int b = 0; b < B; b++) add_block(blk[b], +1);
    fprintf(stderr, "start: NT=%d uncovered=%d\n", NT, ucnt);
    clock_t t0 = clock(); int best_unc = ucnt; int tp[16];
    for (iter = 1;; iter++) {
        if (ucnt == 0) {
            fprintf(stderr, "COVER b=%d iter=%ld time=%.1fs\n", B, iter, (double)(clock() - t0) / CLOCKS_PER_SEC);
            write_cover("");
            if (!shrink) break;
            /* delete the block whose removal loses the least weight */
            int64_t bestl = -1; int bb = 0;
            for (int b = 0; b < B; b++) {
                int64_t l = 0; int n = 0; for (u64 x = blk[b]; x; x &= x - 1) pts_buf[n++] = __builtin_ctzll(x);
                int idx[12]; for (int i = 0; i < T; i++) idx[i] = i;
                while (1) {
                    u64 sm = 0; for (int i = 0; i < T; i++) sm |= 1ULL << pts_buf[idx[i]];
                    int r = rank_of_mask(sm); if (cov[r] == 1) l += wt[r];
                    int i = T - 1; while (i >= 0 && idx[i] == n - T + i) i--;
                    if (i < 0) break; idx[i]++; for (int j = i + 1; j < T; j++) idx[j] = idx[j - 1] + 1;
                }
                if (bestl < 0 || l < bestl) { bestl = l; bb = b; }
            }
            add_block(blk[bb], -1); blk[bb] = blk[B - 1]; memcpy(&tabu[(size_t)bb * V], &tabu[(size_t)(B - 1) * V], V * sizeof(long));
            B--; best_unc = ucnt;
            continue;
        }
        if ((iter & 1023) == 0) {
            double el = (double)(clock() - t0) / CLOCKS_PER_SEC;
            if (el > secs) break;
            if ((iter & ((1 << 20) - 1)) == 0) fprintf(stderr, "it=%ld unc=%d best=%d b=%d %.0fs\n", iter, ucnt, best_unc, B, el);
        }

        if (getenv("WLS_DEBUG") && (iter % 100000) == 0) {
            int *c2 = calloc(NT, sizeof(int)); int u2 = 0;
            for (int b = 0; b < B; b++) { int n = 0; for (u64 x = blk[b]; x; x &= x - 1) pts_buf[n++] = __builtin_ctzll(x);
                if (n != K) { fprintf(stderr, "block %d has %d points\n", b, n); exit(2); }
                int idx[12]; for (int i = 0; i < T; i++) idx[i] = i;
                while (1) { u64 sm = 0; for (int i = 0; i < T; i++) sm |= 1ULL << pts_buf[idx[i]]; c2[rank_of_mask(sm)]++;
                    int i = T - 1; while (i >= 0 && idx[i] == n - T + i) i--; if (i < 0) break; idx[i]++; for (int j = i + 1; j < T; j++) idx[j] = idx[j - 1] + 1; } }
            for (int i = 0; i < NT; i++) { if (c2[i] != cov[i]) { fprintf(stderr, "cov mismatch at %d: %d vs %d\n", i, c2[i], cov[i]); exit(2); } if (!c2[i]) u2++; }
            if (u2 != ucnt) { fprintf(stderr, "ucnt mismatch %d vs %d\n", u2, ucnt); exit(2); }
            free(c2); fprintf(stderr, "debug ok it=%ld\n", iter);
        }

        if (samode) { /* Nurmela-Ostergard style annealing, unweighted */
            int r = ulist[rnd() % ucnt]; unrank(r, tp); u64 tm = 0; for (int i = 0; i < T; i++) tm |= 1ULL << tp[i];
            int cands[4096]; int nc = 0;
            for (int b = 0; b < B && nc < 4096; b++) if (__builtin_popcountll(blk[b] & tm) == T - 1) cands[nc++] = b;
            if (!nc) continue;
            int b = cands[rnd() % nc]; u64 m = blk[b]; int y = __builtin_ctzll(tm & ~m);
            int xs[64], nx = 0; for (u64 q = m & ~tm; q; q &= q - 1) xs[nx++] = __builtin_ctzll(q);
            int x = xs[rnd() % nx];
            int64_t l = eval_remove(m, x); u64 m2 = m & ~(1ULL << x); int64_t g = eval_add(m2, y);
            int64_t d = g - l;
            if (d >= 0 || (double)(rnd() >> 11) * (1.0 / 9007199254740992.0) < exp((double)d / temp)) {
                apply_point(m, x, -1); m2 |= 1ULL << y; apply_point(m2, y, +1); blk[b] = m2;
                if (ucnt < best_unc) best_unc = ucnt;
            }
            temp *= cool; if (temp < tmin) temp = tmin;
            continue;
        }
        /* choose uncovered t-set: heaviest of a sample */
        int r = ulist[rnd() % ucnt];
        for (int s = 1; s < sample; s++) { int r2 = ulist[rnd() % ucnt]; if (wt[r2] > wt[r]) r = r2; }
        unrank(r, tp); u64 tm = 0; for (int i = 0; i < T; i++) tm |= 1ULL << tp[i];
        int64_t bestd = INT64_MIN; int bb = -1, bx = -1, by = -1, nties = 0;
        for (int b = 0; b < B; b++) {
            u64 m = blk[b];
            if (__builtin_popcountll(m & tm) != T - 1) continue;
            int y = __builtin_ctzll(tm & ~m);
            if (tabu[(size_t)b * V + y] > iter) continue;
            int64_t g = 0; int gdone = 0;
            for (u64 xs = m & ~tm; xs; xs &= xs - 1) {
                int x = __builtin_ctzll(xs);
                int64_t l = eval_remove(m, x);
                u64 m2 = m & ~(1ULL << x);
                g = eval_add(m2, y); gdone = 1;
                int64_t d = g - l;
                if (d > bestd) { bestd = d; bb = b; bx = x; by = y; nties = 1; }
                else if (d == bestd && (rnd() % (++nties)) == 0) { bb = b; bx = x; by = y; }
            }
            (void)gdone;
        }
        if (noise > 0 && (double)(rnd() % 1000000) < noise * 1e6) { /* random-walk step */
            int cands[4096]; int nc = 0;
            for (int b = 0; b < B && nc < 4096; b++) if (__builtin_popcountll(blk[b] & tm) == T - 1) cands[nc++] = b;
            if (nc) { bb = cands[rnd() % nc]; u64 mm = blk[bb]; by = __builtin_ctzll(tm & ~mm);
                int xs2[64], nx2 = 0; for (u64 q = mm & ~tm; q; q &= q - 1) xs2[nx2++] = __builtin_ctzll(q);
                bx = xs2[rnd() % nx2]; bestd = INT64_MIN; }
        }
        if (bb < 0) { /* all tabu: random block random swap */
            bb = rnd() % B; u64 m = blk[bb];
            int y = -1; for (int i = 0; i < T; i++) if (!(m >> tp[i] & 1)) { y = tp[i]; break; }
            if (y < 0) continue;
            int cand[64], nc = 0; for (u64 xs = m & ~tm; xs; xs &= xs - 1) cand[nc++] = __builtin_ctzll(xs);
            if (!nc) continue; bx = cand[rnd() % nc]; by = y;
        }
        if (getenv("WLS_HIST") && bestd != INT64_MIN) { static long h[41]; static long hn; long dd = bestd; if (dd < -20) dd = -20; if (dd > 20) dd = 20; h[dd + 20]++; hn++;
            if (hn == 200000) { for (int i = 0; i < 41; i++) if (h[i]) fprintf(stderr, "d=%d:%ld ", i - 20, h[i]); fprintf(stderr, "\n"); } }
        if (wmode == 2 && bestd != INT64_MIN && (bestd < 0 || (bestd == 0 && (rnd() & 1)))) { /* breakout: no improving move, raise weights instead */
            if (bestd < 0) { for (int i = 0; i < ucnt; i++) wt[ulist[i]]++; }
            continue;
        }
        /* apply swap bx -> by in block bb */
        u64 m = blk[bb];
        int64_t wb = 0; int dbg = getenv("WLS_DEBUG") != NULL;
        if (dbg) for (int i = 0; i < ucnt; i++) wb += wt[ulist[i]];
        apply_point(m, bx, -1);
        u64 m2 = (m & ~(1ULL << bx)) | (1ULL << by);
        apply_point(m2, by, +1);
        blk[bb] = m2;
        if (dbg && bestd != INT64_MIN) { int64_t wa = 0; for (int i = 0; i < ucnt; i++) wa += wt[ulist[i]];
            if (wb - wa != bestd) { fprintf(stderr, "delta mismatch it=%ld pred=%lld real=%lld\n", iter, (long long)bestd, (long long)(wb - wa)); exit(3); } }
        tabu[(size_t)bb * V + bx] = iter + tabu_len;
        if (wmode == 1) { for (int i = 0; i < ucnt; i++) wt[ulist[i]]++; }
        if (wdecay > 0 && (iter % wdecay) == 0) { for (int i = 0; i < NT; i++) wt[i] = 1 + (wt[i] - 1) / 2; }
        if (ucnt < best_unc) best_unc = ucnt;
    }
    fprintf(stderr, "end: b=%d unc=%d best_unc=%d iters=%ld\n", B, ucnt, best_unc, iter);
    printf("%d %d %d b=%d unc=%d best_unc=%d\n", V, K, T, B, ucnt, best_unc);
    return 0;
}
