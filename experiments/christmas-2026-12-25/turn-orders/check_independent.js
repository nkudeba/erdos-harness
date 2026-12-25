// Second check of examples B and A in RESULTS.md.  Shares no code and no language with counterexamples.py.
// Run:  node check_independent.js
// All values are integers (BigInt): each game is multiplied by a common denominator, which leaves ratios unchanged.
// The gains are kept as one sorted list. A round adds the values, largest to the smallest gain, and sorts again,
// so player names and ties never enter.

function play(v, n) {                       // v: BigInt values, already in decreasing order
  let g = Array(n).fill(0n);
  for (let k = 0; k < v.length; k += n) {
    g = g.map((x, i) => x + v[k + i]).sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  }
  return g[n - 1] - g[0];
}
const need = (ok, what) => { if (!ok) throw new Error("FAILED: " + what); };
const show = (num, den) => (Number((num * 1000n) / den) / 1000).toString();

// A. M v_k = M - k, plus M for k = 0.
for (const n of [2, 3, 4, 5, 10]) {
  const out = [];
  for (const R of [2, 3, 10, 40, 160, 640]) {
    const M = n * R;
    const v = Array.from({ length: M }, (_, k) => BigInt(M - k + (k === 0 ? M : 0)));
    const D = play(v, n), last = v[M - n] - v[M - 1];
    need(D * BigInt(n - 1) >= last * BigInt(R), `A n=${n} R=${R}`);
    if (n === 2) need(D === last * BigInt(R + 2), `A exact n=2 R=${R}`);
    out.push(`R=${R}: ${show(D, last)}`);
  }
  console.log(`A n=${n}  ${out.join("  ")}`);
}

// B. The flat profile, rebuilt from its definition in RESULTS.md for the drop positions z_{j+1} = 2/R_j,
//    R_{j+1} = ceil(3 R_j / 2) = 3, 5, 8, 12, 18, 27, ... (this script does not choose them, it only tests the result).
//    14 stages are built and the first 6 games are played: all their picks have y >= 1/M, above the last drop.
//    psi is known at its corners; f(1-y) - 1 is the area under psi, summed by trapezoids between the corners.
const Rs = [3];
while (Rs.length < 14) Rs.push(Math.ceil((3 * Rs[Rs.length - 1]) / 2));
for (const n of [2, 3, 5]) {
  const L = 2n ** 196n;                                      // psi is stored as an integer multiple of 1/L
  const eps = (j) => L / 2n ** BigInt(j * j);
  // corners [numerator, denominator, psi], from y = 0 up to y = 1
  const c = [[0n, 1n, 0n]];
  for (let j = Rs.length - 1; j >= 0; j--) {
    const M = BigInt(n * Rs[j]);
    c.push([2n * BigInt(n), M, eps(j + 1)], [2n * BigInt(n) + 1n, M, eps(j)]);
  }
  c.push([1n, 1n, eps(0)]);
  const out = [];
  Rs.slice(0, 6).forEach((R, j) => {
    need(2 * n * R <= Rs[Rs.length - 1], "the last drop lies below the picks of this game");
    const M = BigInt(n * R);
    let U = M;                                               // common denominator of all corners and picks
    const gcd = (a, b) => (b ? gcd(b, a % b) : a);
    for (const [, q] of c) U = (U / gcd(U, q)) * q;
    const X = c.map(([p, q, s]) => [(p * U) / q, s]);
    // twice the area under psi over [0, y], times the product W of all drop widths, stays an integer
    let W = 1n;
    for (let i = 1; i < X.length; i++) if (X[i][1] !== X[i - 1][1]) W *= X[i][0] - X[i - 1][0];
    const area = (y) => {
      let s = 0n;
      for (let i = 1; i < X.length && X[i - 1][0] < y; i++) {
        const [x0, s0] = X[i - 1], [x1, s1] = X[i], t = (y < x1 ? y : x1) - x0;
        s += 2n * s0 * t * W + (s1 === s0 ? 0n : ((s1 - s0) * t * t * W) / (x1 - x0));
      }
      return s;
    };
    const v = [];
    for (let k = 0n; k < M; k++) v.push(area(((M - k) * U) / M));
    for (let k = 1; k < v.length; k++) need(v[k - 1] > v[k] && v[k] > 0n, "decreasing");
    const D = play(v, n), last = v[v.length - n] - v[v.length - 1];
    need(D >= last * (4n ** BigInt(j) - 2n), `B n=${n} stage ${j}`);
    out.push(`R=${R}: ${show(D, last)}`);
  });
  console.log(`B n=${n}  ${out.join("  ")}`);
}
console.log("all checks passed");
