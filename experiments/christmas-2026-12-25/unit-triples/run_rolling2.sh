#!/bin/bash
# lookahead experiment with prime protection
cd "$(dirname "$0")"
for W in 10 20 40 80; do
  echo "--- PROTECT W=$W STEP=$((W/2))"
  timeout 400 python3 rolling.py $W $((W/2)) 20000 out/rolling_protect_W$W.txt 1
done
