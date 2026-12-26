#!/bin/bash
# lookahead experiment: window W, commit step STEP, up to NMAX
cd "$(dirname "$0")"
for W in 10 20 40 80; do
  echo "--- W=$W STEP=$((W/2))"
  timeout 300 python3 rolling.py $W $((W/2)) 20000 out/rolling_W$W.txt
done
