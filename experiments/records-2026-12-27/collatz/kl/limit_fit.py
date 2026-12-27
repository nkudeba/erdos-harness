"""Exploratory only (not evidence about the limit): fit lambda_k = L - b k^(-c) to the bisection values and report L.
A finite fit cannot decide whether lambda_k -> 2; this shows how far the data are from saying anything."""
import numpy as np
lam = {2:1.353400093,3:1.527595102,4:1.612287393,5:1.662759898,6:1.694452049,7:1.720190942,8:1.744963492,9:1.761532469,
       10:1.777126342,11:1.792231012,12:1.806423629,13:1.818823796,14:1.830772357,15:1.841968449,16:1.852234802,17:1.861688756}
import sys
if len(sys.argv) > 1: lam[18] = float(sys.argv[1])
for lo in (6, 9, 11):
    ks = np.array([k for k in lam if k >= lo], float); ys = np.array([lam[int(k)] for k in ks])
    best = None
    for c in np.linspace(0.2, 3.0, 2801):
        A = np.vstack([np.ones_like(ks), -ks**(-c)]).T
        sol, res, *_ = np.linalg.lstsq(A, ys, rcond=None)
        r = float(np.sum((A @ sol - ys)**2))
        if best is None or r < best[0]: best = (r, c, sol)
    r, c, (L, b) = best
    print(f"k>={lo}: L={L:.4f} b={b:.4f} c={c:.3f} rms={np.sqrt(r/len(ks)):.2e}   (2-lambda_k)*k: " +
          " ".join(f"{(2-lam[int(k)])*k:.3f}" for k in ks if k >= 11))
# Local exponent c_k = -dlog(2-lambda)/dlog k between consecutive depths (c_k -> 1 would fit 2 - lambda_k ~ C/k;
# c_k > 1 means faster than 1/k locally). Note lambda_k <= 2 for every k (KL's averaged inequality), so L > 2 fits above are artefacts.
ks = sorted(lam)
print("local exponents:", " ".join(f"{k}-{k2}:{-np.log((2-lam[k2])/(2-lam[k]))/np.log(k2/k):.3f}" for k, k2 in zip(ks, ks[1:]) if k >= 8))
