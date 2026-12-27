// repair3 (27 Dec 2026) = repair2 plus LINE SACRIFICE: at each restart, with probability psac, k = 1..K lines are
// chosen at random among the M lines that meet the start set least; their points are forbidden until the next restart
// (start points on them are dropped), so every other line gains free capacity at once.  Motivation: the arcs found
// on 25 Dec all have 2-4 (nearly) empty lines that the symmetric starts lack, and single swaps cannot empty a line.
// extra args after rsec: K M psac
// repair2: point-level local search (no symmetry) for an n-set with at most r points on every line of PG(2,q).
// Successor of the colleague's repair.c (same input/output conventions), for any q <= 32, with
//   - dynamic line weights (PAWS-style breakout): at a local minimum the weights of overloaded lines go up,
//     every SMOOTH bumps all weights > 1 go down by 1;
//   - plateau moves with probability PFLAT, short tabu tenure on both sides of a swap;
//   - perturbation from the best state after KICK iterations without improvement of the true violation.
// usage: repair2 inc.txt r start.idx|- target secs seed soldir tag [w=1] [pflat=0.1] [smooth=40] [kick=200000] [stop1=0]
//   w=0 gives the plain swap tabu (as repair.c).  stop1=1 stops at the first success (calibration).
// Objective: F = sum_L w_L * max(0, cnt_L - r); true violation V = sum_L max(0, cnt_L - r).
// On success writes soldir/q<q>_r<r>_n<n>_<tag>.idx and continues with n+1.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int q, N, R, Q1;
static int *pon, *lth;            // pon[L*Q1+t], lth[p*Q1+t]
static short *join;               // join[a*N+b]
static int *inS, *cnt, *S, *posS, nS;
static int *forb;                 // forbidden points (on sacrificed lines)
static long *w, *remw, *addw;     // weighted
static int *rem1, *add1;          // unweighted
static long V, F;
static unsigned long long rs = 0x2545F4914F6CDD1DULL;
static inline unsigned long long rnd(void){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static double now(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
#define PON(L,t) pon[(L)*Q1+(t)]
#define LTH(p,t) lth[(p)*Q1+(t)]

static void recompute(void){
    V = 0; F = 0;
    for (int L = 0; L < N; L++){ cnt[L] = 0; for (int t = 0; t < Q1; t++) cnt[L] += inS[PON(L,t)];
        if (cnt[L] > R){ V += cnt[L] - R; F += w[L] * (cnt[L] - R); } }
    for (int p = 0; p < N; p++){ remw[p] = addw[p] = 0; rem1[p] = add1[p] = 0;
        for (int t = 0; t < Q1; t++){ int L = LTH(p,t);
            if (cnt[L] > R){ remw[p] += w[L]; rem1[p]++; }
            if (cnt[L] >= R){ addw[p] += w[L]; add1[p]++; } } }
}
static void bump(int L, int d){
    int c = cnt[L], c2 = c + d;
    if (c > R){ V -= c - R; F -= w[L] * (c - R); }
    if (c2 > R){ V += c2 - R; F += w[L] * (c2 - R); }
    cnt[L] = c2;
    int dov = (c2 > R) - (c > R), dge = (c2 >= R) - (c >= R);
    if (dov || dge){
        long wl = w[L];
        for (int t = 0; t < Q1; t++){ int p = PON(L,t); remw[p] += dov * wl; rem1[p] += dov; addw[p] += dge * wl; add1[p] += dge; }
    }
}
static void addp(int p){ inS[p] = 1; posS[p] = nS; S[nS++] = p; for (int t = 0; t < Q1; t++) bump(LTH(p,t), +1); }
static void remp(int p){ inS[p] = 0; int i = posS[p]; S[i] = S[--nS]; posS[S[i]] = i; for (int t = 0; t < Q1; t++) bump(LTH(p,t), -1); }
static void addweight(int L, long dw){
    if (cnt[L] > R) F += dw * (cnt[L] - R);
    w[L] += dw;
    int ov = cnt[L] > R, ge = cnt[L] >= R;
    if (ov || ge) for (int t = 0; t < Q1; t++){ int p = PON(L,t); if (ov) remw[p] += dw; if (ge) addw[p] += dw; }
}

static void save(const char *soldir, const char *tag){
    char fn[600]; snprintf(fn, sizeof fn, "%s/q%d_r%d_n%d_%s.idx", soldir, q, R, nS, tag);
    FILE *g = fopen(fn, "w"); if (!g) return;
    for (int i = 0; i < nS; i++) fprintf(g, "%d\n", S[i]);
    fclose(g);
}

int main(int argc, char **argv){
    if (argc < 9){ fprintf(stderr, "usage: repair2 inc.txt r start.idx|- target secs seed soldir tag [w] [pflat] [smooth] [kick] [stop1]\n"); return 1; }
    FILE *f = fopen(argv[1], "r"); if (!f){ perror(argv[1]); return 1; }
    if (fscanf(f, "%d %d", &q, &N) != 2) return 1;
    Q1 = q + 1;
    pon = malloc(sizeof(int) * N * Q1); lth = malloc(sizeof(int) * N * Q1);
    int *nl = calloc(N, sizeof(int));
    for (int L = 0; L < N; L++) for (int t = 0; t < Q1; t++) if (fscanf(f, "%d", &PON(L,t)) != 1) return 1;
    fclose(f);
    for (int L = 0; L < N; L++) for (int t = 0; t < Q1; t++){ int p = PON(L,t); LTH(p, nl[p]++) = L; }
    join = malloc(sizeof(short) * N * N);
    for (int L = 0; L < N; L++) for (int a = 0; a < Q1; a++) for (int b = 0; b < Q1; b++) join[PON(L,a) * N + PON(L,b)] = L;
    inS = calloc(N, sizeof(int)); cnt = calloc(N, sizeof(int)); S = calloc(N, sizeof(int)); posS = calloc(N, sizeof(int));
    w = calloc(N, sizeof(long)); remw = calloc(N, sizeof(long)); addw = calloc(N, sizeof(long));
    rem1 = calloc(N, sizeof(int)); add1 = calloc(N, sizeof(int));
    for (int L = 0; L < N; L++) w[L] = 1;
    R = atoi(argv[2]); int target = atoi(argv[4]); double secs = atof(argv[5]);
    rs ^= (unsigned long long)atoll(argv[6]) * 0x9E3779B97F4A7C15ULL; for (int i = 0; i < 10; i++) rnd();
    const char *soldir = argv[7], *tag = argv[8];
    int useW = argc > 9 ? atoi(argv[9]) : 1;
    double pflat = argc > 10 ? atof(argv[10]) : 0.1;
    int smooth = argc > 11 ? atoi(argv[11]) : 40;
    long kick = argc > 12 ? atol(argv[12]) : 200000;
    int stop1 = argc > 13 ? atoi(argv[13]) : 0;
    double rsec = argc > 14 ? atof(argv[14]) : 0;   // restart from the start set every rsec seconds (0 = never)
    int K = argc > 15 ? atoi(argv[15]) : 0;
    int M = argc > 16 ? atoi(argv[16]) : 20;
    double psac = argc > 17 ? atof(argv[17]) : 0.5;
    forb = calloc(N, sizeof(int));
    long nsac = 0;
    recompute();
    if (strcmp(argv[3], "-")){
        FILE *g = fopen(argv[3], "r"); int p;
        while (g && fscanf(g, "%d", &p) == 1) if (p >= 0 && p < N && !inS[p]) addp(p);
        if (g) fclose(g);
    }
    int startN = nS;
    int *startS = calloc(N, sizeof(int)); int startSn = nS; memcpy(startS, S, sizeof(int) * nS);
    long nrestart = 0; double tlast;
    double t0 = now();
    long *tabuAdd = calloc(N, sizeof(long)), *tabuRem = calloc(N, sizeof(long));
    int *bestS = calloc(N, sizeof(int)); int bestSn = 0;
    long it = 0, bestVall = 1L << 40; int bestN = 0, n = target; long nbump = 0, nflat = 0, nkick = 0;
    while (nS > n){ int bp = -1, bv = -1; for (int i = 0; i < nS; i++){ int p = S[i]; if (rem1[p] > bv){ bv = rem1[p]; bp = p; } } remp(bp); }
    while (1){
        while (nS < n){
            int bp = -1, bv = 1 << 30, nb = 0;
            for (int p = 0; p < N; p++) if (!inS[p] && !forb[p]){ int v = add1[p]; if (v < bv){ bv = v; bp = p; nb = 1; } else if (v == bv){ nb++; if (rnd() % nb == 0) bp = p; } }
            addp(bp);
        }
        if (V == 0){
            save(soldir, tag);
            printf("FOUND q=%d r=%d n=%d start=%d it=%ld secs=%.2f bumps=%ld kicks=%ld\n", q, R, nS, startN, it, now() - t0, nbump, nkick); fflush(stdout);
            if (nS > bestN) bestN = nS;
            if (stop1) break;
            n++;
            for (int L = 0; L < N; L++) w[L] = 1;
            recompute();
            memcpy(startS, S, sizeof(int) * nS); startSn = nS;
            bestVall = 1L << 40;   // report the best violation of the current target only
            continue;
        }
        if (now() - t0 > secs) break;
        long bestV = V, lastImp = it; int restart = 0; tlast = now();
        memcpy(bestS, S, sizeof(int) * nS); bestSn = nS;
        while (V > 0){
            it++;
            if ((it & 255) == 0){ double tn = now(); if (tn - t0 > secs) break;
                if (rsec > 0 && tn - tlast > rsec){ restart = 1; break; } }
            int bp = -1, bq = -1, nb = 0; long bd = 1L << 60; long bdv = 0;
            for (int i = 0; i < nS; i++){
                int p = S[i]; if (rem1[p] == 0) continue;
                long rp = useW ? remw[p] : rem1[p];
                int tp = tabuRem[p] > it;
                for (int x = 0; x < N; x++){
                    if (inS[x] || forb[x]) continue;
                    int J = join[p * N + x];
                    int eq = cnt[J] == R;
                    long d = useW ? (-rp + addw[x] - (eq ? w[J] : 0)) : (-rp + add1[x] - eq);
                    if (tp || tabuAdd[x] > it){
                        long dv = -rem1[p] + add1[x] - eq;
                        if (V + dv > 0) continue;   // aspiration: a tabu move is allowed only if it solves
                    }
                    if (d < bd){ bd = d; bp = p; bq = x; nb = 1; }
                    else if (d == bd){ nb++; if (rnd() % nb == 0){ bp = p; bq = x; } }
                }
            }
            (void)bdv;
            if (bp < 0){ for (int L = 0; L < N; L++) if (cnt[L] > R) addweight(L, 1); continue; }
            int domove = 1;
            if (useW && bd >= 0){
                if (bd == 0 && (rnd() % 1000000) < (unsigned long long)(pflat * 1e6)){ nflat++; }
                else {
                    domove = 0; nbump++;
                    for (int L = 0; L < N; L++) if (cnt[L] > R) addweight(L, 1);
                    if (smooth > 0 && nbump % smooth == 0){
                        for (int L = 0; L < N; L++) if (w[L] > 1) addweight(L, -1);
                    }
                }
            }
            if (domove){
                remp(bp); addp(bq);
                tabuAdd[bp] = it + 3 + rnd() % 8; tabuRem[bq] = it + 2 + rnd() % 4;
            }
            if (V < bestVall) bestVall = V;
            if (V < bestV){ bestV = V; lastImp = it; memcpy(bestS, S, sizeof(int) * nS); bestSn = nS; }
            if (it - lastImp > kick){
                // perturb from the best state: restore it, reset weights, swap a few random points
                while (nS) remp(S[nS - 1]);
                for (int L = 0; L < N; L++) w[L] = 1;
                recompute();
                for (int i = 0; i < bestSn; i++) addp(bestS[i]);
                int kk = 2 + rnd() % 4;
                for (int j = 0; j < kk; j++){ int a = S[rnd() % nS]; int b; do { b = rnd() % N; } while (inS[b] || forb[b]); remp(a); addp(b); }
                lastImp = it; nkick++;
            }
        }
        if (restart){
            while (nS) remp(S[nS - 1]);
            for (int L = 0; L < N; L++) w[L] = 1;
            recompute();
            memset(forb, 0, sizeof(int) * N);
            if (K > 0 && (rnd() % 1000000) < (unsigned long long)(psac * 1e6)){
                // lines of the start set sorted by how many start points they hold; pick k among the M lowest
                static int *ord = NULL, *sc = NULL; if (!ord){ ord = malloc(sizeof(int) * N); sc = malloc(sizeof(int) * N); }
                for (int L = 0; L < N; L++){ ord[L] = L; sc[L] = 0; }
                for (int i = 0; i < startSn; i++) for (int t = 0; t < Q1; t++) sc[LTH(startS[i], t)]++;
                // partial selection sort with random tie-break key
                for (int a = 0; a < M && a < N; a++){
                    int bi = a; unsigned long long bk = ~0ULL;
                    for (int b2 = a; b2 < N; b2++){ unsigned long long key = ((unsigned long long)sc[ord[b2]] << 32) | (rnd() & 0xffffffffULL);
                        if (key < bk){ bk = key; bi = b2; } }
                    int tmp = ord[a]; ord[a] = ord[bi]; ord[bi] = tmp;
                }
                int k = 1 + rnd() % K;
                for (int j = 0; j < k; j++){ int L = ord[rnd() % (M < N ? M : N)]; for (int t = 0; t < Q1; t++) forb[PON(L,t)] = 1; }
                nsac++;
            }
            for (int i = 0; i < startSn; i++) if (!forb[startS[i]]) addp(startS[i]);
            memset(tabuAdd, 0, sizeof(long) * N); memset(tabuRem, 0, sizeof(long) * N);
            nrestart++;
            continue;
        }
        if (V > 0) break;
    }
    printf("END q=%d r=%d start=%d bestN=%d lastTarget=%d bestV=%ld it=%ld bumps=%ld flats=%ld kicks=%ld restarts=%ld sacrifices=%ld secs=%.1f\n",
           q, R, startN, bestN, n, bestVall, it, nbump, nflat, nkick, nrestart, nsac, now() - t0);
    return 0;
}
