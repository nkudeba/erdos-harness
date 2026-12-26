// bridges_rev.cpp: counts the same irreducible bridges as bridges.c by a different search, from the last vertex downwards. No shared code.
// With the word all: all bridges.
// Reversed bridge t_0..t_n: no vertex is higher than t_0, and t_n is strictly lower than all others. The result is booked under
// An index j is a cut if t_j is strictly lower than all earlier vertices and no later vertex is higher than t_j; t_0 and t_n do not count.
// (class of t_n, class of t_0, n), so the two output files must agree line for line after sorting.
// usage: bridges_rev table heights N threads out    (finished end classes are kept on a restart)
#include <atomic>
#include <climits>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <thread>
#include <vector>
using namespace std;
struct Arc { int to, x, y; long rise; };
struct Lat { vector<vector<Arc>> arcs; vector<vector<long>> drop; } L;      // drop[r][c]: lowest level reachable from class c in at most r steps
static Arc flat[16][16]; static int valence[16]; static long fall[64][16], climb[64][16], fallAny[64]; static bool every;    // the same data, for speed
struct Mark { long level; const Mark* before; long first; };               // chain of possible cuts; first = the highest one
struct Search {
  int N, half, side; vector<uint64_t> grid; uint64_t cnt[64][16] = {};    // grid: one bit per class and cell
  explicit Search(int n) : N(n), half(n + 1), side(2 * n + 3), grid(side * side, 0) {}
  uint64_t& cell(int x, int y) { return grid[(x + half) * side + y + half]; }
  // the walk stands at (c,x,y) on level z <= 0; low is the lowest level so far; m the last possible cut
  template <class F> void go(int c, int x, int y, long z, long low, const Mark* m, int used, int stop, F& leaf) {
    if (used == stop) { leaf(c, x, y, z, low, m); return; }
    const int rest = N - used - 1;
    for (const Arc *q = flat[c], *end = q + valence[c]; q < end; q++) { const Arc& a = *q; const long nz = z + a.rise; if (nz > 0) continue;
      const int nx = x + a.x, ny = y + a.y; uint64_t& w = cell(nx, ny); const uint64_t bit = uint64_t(1) << a.to; if (w & bit) continue;
      const Mark* k = m; while (k && k->level < nz) k = k->before;           // a later vertex is higher: not a cut
      const bool newLow = nz < low; if (newLow && (every || !k)) cnt[used + 1][a.to]++;
      if (rest == 0) continue;
      const long nl = newLow ? nz : low;
      if (!k || every) { if (nz + fall[rest][a.to] >= nl) continue; }        // cannot get below the lowest level any more
      else {                                                                // must first climb above the highest possible cut, then fall below the lowest level
        int u = 1; while (u < rest && nz + climb[u][a.to] <= k->first) u++;
        const long peak = nz + climb[u][a.to]; if (peak <= k->first || u >= rest || k->first + 1 + fallAny[rest - u] >= nl) continue; }
      const Mark own{nz, k, k ? k->first : nz};
      w |= bit; go(a.to, nx, ny, nz, nl, newLow ? &own : k, used + 1, stop, leaf); w &= ~bit; } }
};
int main(int argc, char** argv) {
  if (argc < 6) { cerr << "usage: bridges_rev table heights N threads out [all]\n"; return 2; } every = argc > 6;
  ifstream t(argv[1]), hf(argv[2]); int k; t >> k; L.arcs.resize(k); for (auto& v : L.arcs) { int d; t >> d; v.resize(d); for (auto& a : v) t >> a.to >> a.x >> a.y; }
  long ax, ay; hf >> ax >> ay; vector<long> lev(k); for (long& v : lev) hf >> v; if (!t || !hf) { cerr << "input\n"; return 2; }
  for (int c = 0; c < k; c++) for (auto& a : L.arcs[c]) { a.rise = ax * a.x + ay * a.y + lev[a.to] - lev[c]; if (a.x * a.x > 1 || a.y * a.y > 1) { cerr << "shift\n"; return 2; } }
  const int N = stoi(argv[3]), T = stoi(argv[4]); L.drop.assign(N + 1, vector<long>(k, 0));
  for (int r = 1; r <= N; r++) for (int c = 0; c < k; c++) for (auto& a : L.arcs[c]) L.drop[r][c] = min(L.drop[r][c], a.rise + L.drop[r - 1][a.to]);
  if (N > 60 || k > 12) { cerr << "size\n"; return 2; }
  for (int c = 0; c < k; c++) { valence[c] = L.arcs[c].size(); for (int i = 0; i < valence[c]; i++) flat[c][i] = L.arcs[c][i]; for (int r = 0; r <= N; r++) fall[r][c] = L.drop[r][c]; }
  for (int r = 1; r <= N; r++) for (int c = 0; c < k; c++) { for (auto& a : L.arcs[c]) climb[r][c] = max(climb[r][c], a.rise + climb[r - 1][a.to]); fallAny[r] = min(fallAny[r], fall[r][c]); }
  vector<bool> have(k, false); { ifstream old(argv[5]); string s, a; int c; while (getline(old, s)) { istringstream is(s); if (is >> a >> c && a == "done") have[c] = true; } }
  for (int e = 0; e < k; e++) { if (have[e]) continue;
    const int cutAt = N > 14 ? 6 : 1; atomic<int> turn(0); vector<Search> S(T, Search(N)); vector<thread> pool;
    for (int id = 0; id < T; id++) pool.emplace_back([&, id] { Search& s = S[id]; Search top(N); int idx = 0, mine = turn.fetch_add(1); s.cell(0, 0) |= uint64_t(1) << e; top.cell(0, 0) = s.cell(0, 0);
        auto none = [](int, int, int, long, long, const Mark*) {}; auto task = [&](int c, int x, int y, long z, long low, const Mark* m) { if (idx++ != mine) return; mine = turn.fetch_add(1);
            s.grid = top.grid; s.go(c, x, y, z, low, m, cutAt, N + 1, none); }; top.go(e, 0, 0, 0, 0, nullptr, 0, cutAt, task);
        if (id == 0) for (int n = 0; n <= N; n++) for (int c = 0; c < k; c++) s.cnt[n][c] += top.cnt[n][c]; });      // the short walks are counted once
    for (auto& th : pool) th.join();
    ofstream o(argv[5], ios::app); for (int n = 1; n <= N; n++) for (int c = 0; c < k; c++) { uint64_t s = 0; for (auto& q : S) s += q.cnt[n][c]; if (s) o << c << ' ' << e << ' ' << n << ' ' << s << '\n'; }
    o << "done " << e << " N " << N << endl; }
}
