#!/bin/bash
# multiplicative lookahead: window [K, (1+alpha)K], commit the first beta*K
cd "$(dirname "$0")"
for a in 0.5 1 2; do
  echo "--- W=x$a STEP=x0.05 PROTECT=1"
  timeout 500 python3 rolling.py x$a x0.05 30000 out/rolling_mult_$a.txt 1
done
