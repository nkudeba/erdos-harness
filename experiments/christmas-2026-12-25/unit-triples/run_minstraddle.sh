#!/bin/bash
# least number of straddling triples over covers of [4,A], growing A
cd "$(dirname "$0")"
for A in 500 1000 2000 4000; do
  timeout 300 python3 minstraddle.py $A out/minstraddle_$A.txt
done
