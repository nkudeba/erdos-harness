#!/bin/bash
# For each k: lambda_k from the bisection run (klsolve), then an exact feasibility certificate at floor_7(lambda_k)
# and an exact infeasibility certificate at floor_7(lambda_k)+1e-7, both re-checked by klcheck.py.
# usage: certify_all.sh "k1 k2 ..."   (run in ~/rec-collatz, nice -n 19, one core)
set -u
Q=10000000
for k in $1; do
  lam=$(timeout 3600 nice -n 19 ./klsolve $k 1.2 1.999 1e-10 c$k.bin 2>/dev/null | sed -E 's/.*lambda_feasible=([0-9.]+).*/\1/')
  Plo=$(python3 -c "import math;print(math.floor($lam*$Q))")
  Phi=$((Plo+1))
  lo=$(python3 -c "print($Plo/$Q)"); hi=$(python3 -c "print($Phi/$Q)")
  timeout 3600 nice -n 19 ./klsolve $k $lo $lo -1e-12 f$k.bin 2000000 | tr '\n' ' '
  timeout 3600 nice -n 19 ./klsolve $k $hi $hi -1e-12 g$k.inf 2000000 | tr '\n' ' '
  echo
  python3 makecert.py $k f$k.bin $Plo $Q cert_k$k.feas.gz >/dev/null && timeout 3600 nice -n 19 python3 klcheck.py cert_k$k.feas.gz
  python3 makecert.py $k g$k.inf $Phi $Q cert_k$k.inf.gz >/dev/null && timeout 3600 nice -n 19 python3 klcheck.py cert_k$k.inf.gz
done
