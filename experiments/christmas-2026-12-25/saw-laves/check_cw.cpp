// check_cw.cpp: independent check of a certificate written by laves_saw (no shared code).
//
// Input: a lattice table, the expected degree sequence round every face (e.g. 33434), a certificate.
// The certificate is a list of (walk code, value X > 0); a walk code is the number of the walk among the non-backtracking
// walks, ordered by length, then start class, then steps.
// Checked, all in exact integer arithmetic:
//  1. The table is a planar periodic tiling: every edge has its reverse, every face closes up with zero total shift, Euler
//     number 0, connected cover, and all faces have the expected degree sequence.
//  2. For every stored state S = (s_0..s_m) and every step v from s_m to a vertex outside S, let W = S.v. If v or s_0 has no
//     infinite path avoiding W, the step contributes 0. Otherwise it contributes the least X found among: W; and the longest
//     stored suffix of W and of the walks made from W by one or two short cuts (over an edge, or over a vertex u that is free,
//     has at most one free neighbour and touches neither v nor s_0). At least one must be stored.
//     The sum of the contributions must be <= lambda * X(S).
//  3. Every admissible walk of the least stored length, from every vertex class, is stored.
// With the word plain as last argument, no step is refused and short cuts go over edges only. The bound then rests on visited
// vertices alone and needs no theorem about extendable walks.
// usage: check_cw table faces cert threads [plain]
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <thread>
#include <vector>
using namespace std;
typedef unsigned long long ull;
typedef unsigned __int128 big;

[[noreturn]] static void fail(const string& s) { printf("REJECTED: %s\n", s.c_str()); exit(1); }

struct Nb { int c, dx, dy, back; };
static vector<vector<Nb>> G;
struct Sym { vector<int> to, shift; int sgn; };      // class c -> to[c], neighbour i -> shift[c] + sgn*i mod degree
static vector<Sym> syms;
static vector<int> orbitRep;

static int md(int a, int n) { return ((a % n) + n) % n; }

static void readTable(const char* fn) {
  FILE* f = fopen(fn, "r"); if (!f) fail("no table");
  int n; if (fscanf(f, "%d", &n) != 1 || n < 1 || n > 12) fail("table");
  G.resize(n);
  for (auto& l : G) { int d; if (fscanf(f, "%d", &d) != 1 || d < 2 || d > 12) fail("table"); l.resize(d);
    for (auto& e : l) if (fscanf(f, "%d %d %d", &e.c, &e.dx, &e.dy) != 3 || e.c < 0 || e.c >= n) fail("table"); }
  fclose(f);                                           // the group part of the table is not used
  for (int c = 0; c < n; c++) for (auto& e : G[c]) { e.back = -1; int hits = 0;
      for (int k = 0; k < (int)G[e.c].size(); k++) { auto& b = G[e.c][k]; if (b.c == c && b.dx == -e.dx && b.dy == -e.dy) { e.back = k; hits++; } }
      if (hits != 1) fail("edge without a unique reverse"); }
}
static void checkTiling(string want) {
  int n = G.size(), darts = 0, faces = 0; for (auto& l : G) darts += l.size();
  set<string> ok; string w = want; for (int r = 0; r < 2; r++) { for (size_t i = 0; i < w.size(); i++) { rotate(w.begin(), w.begin() + 1, w.end()); ok.insert(w); } reverse(w.begin(), w.end()); }
  set<pair<int, int>> seen;
  for (int c = 0; c < n; c++) for (int i = 0; i < (int)G[c].size(); i++) { if (seen.count({c, i})) continue;
      int a = c, k = i, x = 0, y = 0; string s; faces++;
      do { if (!seen.insert({a, k}).second) fail("face"); s += "0123456789abc"[G[a].size()]; auto& e = G[a][k]; x += e.dx; y += e.dy; int b = e.back; a = e.c; k = md(b + 1, G[a].size()); } while (a != c || k != i);
      if (x || y) fail("a face does not close"); if (!ok.count(s)) fail("face with degrees " + s); }
  if (n - darts / 2 + faces != 0) fail("Euler number");
  // the cover is connected: spanning-tree shifts generate Z^2
  vector<int> px(n), py(n), vis(n); vector<int> st{0}; vis[0] = 1; long g11 = 0, det = 0; vector<pair<long, long>> gen;
  while (!st.empty()) { int c = st.back(); st.pop_back(); for (auto& e : G[c]) { if (!vis[e.c]) { vis[e.c] = 1; px[e.c] = px[c] + e.dx; py[e.c] = py[c] + e.dy; st.push_back(e.c); } } }
  for (int c = 0; c < n; c++) { if (!vis[c]) fail("disconnected"); for (auto& e : G[c]) gen.push_back({px[c] + e.dx - px[e.c], py[c] + e.dy - py[e.c]}); }
  for (auto& a : gen) for (auto& b : gen) det = __gcd(det, labs(a.first * b.second - a.second * b.first)); (void)g11;
  if (det != 1) fail("cover not connected");
}
static void findSymmetries() {
  int n = G.size();
  for (int sg : {1, -1}) for (int c1 = 0; c1 < n; c1++) if (G[c1].size() == G[0].size()) for (int s0 = 0; s0 < (int)G[c1].size(); s0++) {
        Sym S; S.sgn = sg; S.to.assign(n, -1); S.shift.assign(n, 0); S.to[0] = c1; S.shift[0] = s0; vector<int> q{0}; bool ok = true;
        for (size_t h = 0; h < q.size() && ok; h++) { int c = q[h], d = S.to[c];
          for (int i = 0; i < (int)G[c].size() && ok; i++) { auto& e = G[c][i]; auto& f = G[d][md(S.shift[c] + sg * i, G[d].size())];
            if (G[e.c].size() != G[f.c].size()) { ok = false; break; }
            int sh = md(f.back - sg * e.back, G[f.c].size());
            if (S.to[e.c] < 0) { S.to[e.c] = f.c; S.shift[e.c] = sh; q.push_back(e.c); } else if (S.to[e.c] != f.c || S.shift[e.c] != sh) ok = false; } }
        if (ok) syms.push_back(S); }
  orbitRep.assign(n, 0); for (int c = 0; c < n; c++) { orbitRep[c] = c; for (auto& S : syms) orbitRep[c] = min(orbitRep[c], S.to[c]); }
}

// numbering of the non-backtracking walks
static const int ML = 60;
static vector<vector<array<ull, 14>>> cntw;              // cntw[r][c][b]: walks with r steps from c whose first step is not b (13 = no condition)
static vector<vector<ull>> base;
static void numbering(int maxlen) {
  int n = G.size(); cntw.assign(maxlen + 1, vector<array<ull, 14>>(n)); base.assign(maxlen + 2, vector<ull>(n, 0));
  for (int r = 0; r <= maxlen; r++) for (int c = 0; c < n; c++) for (int b = 0; b < 14; b++) { ull s = r == 0;
        if (r) for (int i = 0; i < (int)G[c].size(); i++) if (i != b) s += cntw[r - 1][G[c][i].c][G[c][i].back];
        cntw[r][c][b] = s; }
  ull o = 0; for (int r = 0; r <= maxlen; r++) for (int c = 0; c < n; c++) if (orbitRep[c] == c) { base[r][c] = o; o += cntw[r][c][13]; }
  base[maxlen + 1].assign(n, o);
}

struct Walk { int m; signed char c[ML], s[ML]; short x[ML], y[ML]; };      // vertices 0..m, steps s[0..m-1]
static ull number(const Walk& w, int from) {                        // least number over the symmetries that send the start to its representative
  int c0 = w.c[from], m = w.m - from; ull best = ~0ull;
  for (auto& S : syms) { if (S.to[c0] != orbitRep[c0]) continue; ull r = base[m][S.to[c0]]; int b = 13;
    for (int k = 0; k < m; k++) { int c = w.c[from + k], d = S.to[c], i = md(S.shift[c] + S.sgn * w.s[from + k], G[d].size()); 
      for (int j = 0; j < i; j++) if (j != b) r += cntw[m - k - 1][G[d][j].c][G[d][j].back];
      if (r >= best) break; b = G[d][i].back; }
    best = min(best, r); }
  return best;
}
static bool decode(ull r, int maxlen, Walk& w) {
  int m = 0, c = -1; for (int l = 0; l <= maxlen && c < 0; l++) for (int k = 0; k < (int)G.size(); k++) if (orbitRep[k] == k && r >= base[l][k] && r - base[l][k] < cntw[l][k][13]) { m = l; c = k; break; }
  if (c < 0) return false; r -= base[m][c]; int b = 13; w.m = m; w.c[0] = c; w.x[0] = w.y[0] = 0;
  for (int k = 0; k < m; k++) { int i = 0; for (;; i++) { if (i == b) continue; ull t = cntw[m - k - 1][G[c][i].c][G[c][i].back]; if (r < t) break; r -= t; }
    auto& e = G[c][i]; w.s[k] = i; w.x[k + 1] = w.x[k] + e.dx; w.y[k + 1] = w.y[k] + e.dy; w.c[k + 1] = c = e.c; b = e.back; }
  return true;
}

static bool plain;
static vector<ull> code; static vector<float> val; static big P, Q; static int maxLen, minLen;
static ull exactValue(float f) { int e; double m = frexp((double)f, &e); return (ull)ldexp(m, 24) << (e + 34); }   // f * 2^58, exact for 2^-34 < f <= 2^5
static ull lookup(ull k) { auto it = lower_bound(code.begin(), code.end(), k); return it != code.end() && *it == k ? exactValue(val[it - code.begin()]) : 0; }

struct Board {                                           // occupied vertices around the origin
  static const int H = 64; vector<signed char> a; vector<int> seen; int t = 0;
  Board() : a(4 * H * H * 12, -1), seen(4 * H * H * 12, 0) {}
  int at(int c, int x, int y) const { return ((x + H) * 2 * H + y + H) * 12 + c; }
  // is there an infinite path from vertex j of w to infinity that avoids the walk?
  bool free(const Walk& w, int j) {
    if (plain) return true;
    int lx = 0, hx = 0, ly = 0, hy = 0; for (int k = 0; k <= w.m; k++) { lx = min<int>(lx, w.x[k]); hx = max<int>(hx, w.x[k]); ly = min<int>(ly, w.y[k]); hy = max<int>(hy, w.y[k]); }
    struct T { int c, x, y; }; static thread_local vector<T> st; st.clear(); st.push_back({w.c[j], w.x[j], w.y[j]}); t++; int cx = lx + hx, cy = ly + hy;
    while (!st.empty()) { T p = st.back(); st.pop_back(); if (p.x < lx - 2 || p.x > hx + 2 || p.y < ly - 2 || p.y > hy + 2) return true;
      int bestd = -1, bi = -1, n = st.size();
      for (auto& e : G[p.c]) { int X = p.x + e.dx, Y = p.y + e.dy, k = at(e.c, X, Y); if (a[k] >= 0 || seen[k] == t) continue; seen[k] = t;
        int d = max(abs(2 * X - cx), abs(2 * Y - cy)); st.push_back({e.c, X, Y}); if (d > bestd) { bestd = d; bi = st.size() - 1; } }
      if (bi >= n) swap(st[bi], st.back()); }
    return false; }
};

struct Cut { int i, j, s1, s2; Nb via; int vx, vy; };      // replaces w_i..w_j by an edge (s2 < 0) or by w_i, via, w_j
static void listCuts(const Board& B, const Walk& w, vector<Cut>& out) {
  out.clear(); int m = w.m;
  for (int i = 0; i <= m; i++) { auto& L = G[(int)w.c[i]];
    for (int k = 0; k < (int)L.size(); k++) { int c = L[k].c, x = w.x[i] + L[k].dx, y = w.y[i] + L[k].dy, o = B.a[B.at(c, x, y)];
      if (o > i + 1) out.push_back({i, o, k, -1, L[k], 0, 0});
      if (o >= 0 || plain) continue;
      int nfree = 0; bool touch = false; for (auto& e : G[c]) { int o2 = B.a[B.at(e.c, x + e.dx, y + e.dy)]; if (o2 < 0) nfree++; if (o2 == 0 || o2 == m) touch = true; }
      if (nfree > 1 || touch) continue;
      for (int h = 0; h < (int)G[c].size(); h++) { auto& e = G[c][h]; int o2 = B.a[B.at(e.c, x + e.dx, y + e.dy)]; if (o2 > i + 2) out.push_back({i, o2, k, h, L[k], x, y}); } } }
}
static bool applyCut(const Walk& w, const Cut& q, Walk& r) {       // r = w with the cut applied; indices refer to w
  int n = 0; for (int k = 0; k <= q.i; k++, n++) { r.c[n] = w.c[k]; r.x[n] = w.x[k]; r.y[n] = w.y[k]; r.s[n] = w.s[k]; }
  r.s[n - 1] = q.s1; if (q.s2 >= 0) { r.c[n] = q.via.c; r.x[n] = q.vx; r.y[n] = q.vy; r.s[n] = q.s2; n++; }
  for (int k = q.j; k <= w.m; k++, n++) { r.c[n] = w.c[k]; r.x[n] = w.x[k]; r.y[n] = w.y[k]; r.s[n] = w.s[k]; }
  r.m = n - 1;
  for (int k = 0; k < r.m; k++) { auto& e = G[(int)r.c[k]][(int)r.s[k]]; if (e.c != r.c[k + 1] || r.x[k] + e.dx != r.x[k + 1] || r.y[k] + e.dy != r.y[k + 1]) fail("internal: a short cut is not a path"); }
  for (int a = 0; a <= r.m; a++) for (int b = a + 1; b <= r.m; b++) if (r.c[a] == r.c[b] && r.x[a] == r.x[b] && r.y[a] == r.y[b]) return false;
  return true;
}
static ull suffixValue(const Walk& w, int most) {                // value of the longest stored suffix (at most `most` misses)
  for (int a = 0; w.m - a >= minLen; a++) { if (w.m - a > maxLen) continue; ull v = lookup(number(w, a)); if (v) return v; if (--most < 0) break; }
  return 0;
}
static int misses = 14;
static ull contribution(Board& B, const Walk& W) {
  if (!B.free(W, W.m) || !B.free(W, 0)) return 0;
  ull v = W.m <= maxLen ? lookup(number(W, 0)) : 0; if (v) return v;
  ull best = suffixValue(W, 99); if (!best) return ~0ull;
  static thread_local vector<Cut> cu; listCuts(B, W, cu); Walk a, b;
  for (size_t p = 0; p < cu.size(); p++) { if (!applyCut(W, cu[p], a)) continue; v = suffixValue(a, misses); if (v && v < best) best = v;
    for (size_t q = 0; q < cu.size(); q++) if (cu[q].j <= cu[p].i) { if (!applyCut(a, cu[q], b)) continue; v = suffixValue(b, misses); if (v && v < best) best = v; } }
  return best;
}
static atomic<ull> done_, bad_, steps_, dead_;
static double worst; 
static bool checkState(Board& B, ull k, float x) {
  Walk w; if (!decode(k, maxLen, w) || number(w, 0) != k) return false; bool ok = true; int n = 0;   // the code must be the walk's own
  for (; n <= w.m; n++) { int p = B.at(w.c[n], w.x[n], w.y[n]); if (B.a[p] >= 0) { ok = false; break; } B.a[p] = n; }
  big sum = 0;
  if (ok) for (int i = 0; i < (int)G[(int)w.c[w.m]].size(); i++) { auto& e = G[(int)w.c[w.m]][i]; int m = w.m, X = w.x[m] + e.dx, Y = w.y[m] + e.dy, p = B.at(e.c, X, Y); if (B.a[p] >= 0) continue;
      w.s[m] = i; w.c[m + 1] = e.c; w.x[m + 1] = X; w.y[m + 1] = Y; w.m = m + 1; B.a[p] = m + 1; ull v = contribution(B, w); B.a[p] = -1; w.m = m; steps_++;
      if (v == ~0ull) { ok = false; break; } if (!v) dead_++; sum += v; }
  for (int j = 0; j < n; j++) B.a[B.at(w.c[j], w.x[j], w.y[j])] = -1;
  bool good = ok && sum * Q <= P * (big)exactValue(x);
  if (!good) { static atomic<int> shown(0); double rt = ok ? (double)(sum * Q) / (double)(P * (big)exactValue(x)) : -1;   // report only
    if (rt > worst) worst = rt; if (shown++ < 12) { printf("  violated by the walk"); for (int j = 0; j <= w.m; j++) printf(" %d(%d,%d)", w.c[j], w.x[j], w.y[j]); printf("  ratio %.9f\n", rt); } }
  return good;
}
static ull startWalks(Board& B, Walk& w, int len) {               // admissible walks of length len; each must be stored
  if (w.m == len) { if (!lookup(number(w, 0))) fail("a start walk is not stored"); return 1; }
  ull t = 0; int m = w.m; auto& L = G[(int)w.c[m]];
  for (int i = 0; i < (int)L.size(); i++) { int X = w.x[m] + L[i].dx, Y = w.y[m] + L[i].dy, p = B.at(L[i].c, X, Y); if (B.a[p] >= 0) continue;
    w.s[m] = i; w.c[m + 1] = L[i].c; w.x[m + 1] = X; w.y[m + 1] = Y; w.m = m + 1; B.a[p] = m + 1; if (B.free(w, w.m) && B.free(w, 0)) t += startWalks(B, w, len); B.a[p] = -1; w.m = m; }
  return t;
}
int main(int ac, char** av) {
  if (ac < 5) { puts("usage: check_cw table faces cert threads [plain]"); return 2; }
  plain = ac > 5 && string(av[5]) == "plain"; if (ac > 5 && !plain) fail("unknown option"); if (plain) puts("plain rules");
  readTable(av[1]); checkTiling(av[2]); findSymmetries();
  FILE* f = fopen(av[3], "rb"); if (!f) fail("no certificate"); char line[500], nm[300]; ull p, q; unsigned L; if (!fgets(line, 500, f)) fail("header");
  if (sscanf(line, "%299s lambda %llu / %llu states %u", nm, &p, &q, &L) != 4) fail("header");
  P = p; Q = q; code.resize(L); val.resize(L);
  { vector<char> buf(12 << 20); size_t n = 0, r; while ((r = fread(buf.data(), 12, 1 << 20, f)) > 0) for (size_t i = 0; i < r; i++, n++) { if (n >= L) fail("too many states"); memcpy(&code[n], &buf[12 * i], 8); memcpy(&val[n], &buf[12 * i + 8], 4); } if (n != L) fail("too few states"); }
  fclose(f);
  for (unsigned i = 0; i < L; i++) { if (i && code[i] <= code[i - 1]) fail("order"); if (!(val[i] > ldexp(1.0, -33) && val[i] <= 4)) fail("value out of range"); }
  numbering(47); Walk w; if (!decode(code[0], 47, w)) fail("code"); minLen = w.m; if (!decode(code[L - 1], 47, w)) fail("code"); maxLen = w.m;
  { long double tot = 0; vector<array<long double, 14>> A(G.size()), N(G.size()); int ms = 0;      // no overflow in the numbering, no walk leaves the board
    for (int r = 0; r <= maxLen + 1; r++) { for (int c = 0; c < (int)G.size(); c++) for (int b = 0; b < 14; b++) { long double s = r == 0; if (r) for (int i = 0; i < (int)G[c].size(); i++) if (i != b) s += A[G[c][i].c][G[c][i].back]; N[c][b] = s; } A = N; for (auto& z : A) tot += z[13]; }
    for (auto& l : G) for (auto& e : l) ms = max(ms, max(abs(e.dx), abs(e.dy)));
    if (tot > 9e18L) fail("walk codes too long for 64 bits"); if (ms * (maxLen + 5) > 60) fail("walks too long for the board"); }
  printf("table %s: tiling with faces %s, %zu vertex classes, symmetry group %zu; states %u, walk lengths %d to %d\n", av[1], av[2], G.size(), syms.size(), L, minLen, maxLen);
  { Board B; for (int c = 0; c < (int)G.size(); c++) { w.m = 0; w.c[0] = c; w.x[0] = w.y[0] = 0; B.a[B.at(c, 0, 0)] = 0; ull t = startWalks(B, w, minLen); B.a[B.at(c, 0, 0)] = -1; if (c < 3) printf("class %d: %llu start walks, all stored\n", c, t); } }
  int T = atoi(av[4]); vector<thread> th; atomic<ull> next(0); atomic<ull> firstBad(~0ull);
  for (int t = 0; t < T; t++) th.emplace_back([&] { Board B; for (;;) { ull a = next.fetch_add(4096); if (a >= L) break;
        for (ull i = a; i < min<ull>(L, a + 4096); i++) { if (!checkState(B, code[i], val[i])) { bad_++; ull z = firstBad; while (i < z && !firstBad.compare_exchange_weak(z, i)); } } } });
  for (auto& t : th) t.join();
  if (bad_) { printf("REJECTED: %llu of %u states violate the inequality, first at %llu, worst ratio about %.9f\n", (ull)bad_, L, (ull)firstBad, worst); return 1; }
  ull g = __gcd(p, q); printf("ACCEPTED: M x <= lambda x holds for all %u states (%llu steps, %llu refused); mu <= %llu/%llu = %.7f\n", L, (ull)steps_, (ull)dead_, p / g, q / g, (double)p / q);
  return 0;
}
