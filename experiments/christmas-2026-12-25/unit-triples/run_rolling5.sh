#!/bin/bash
# window [K,3K] with progress output (the first x2 run hit its 500 s timeout silently)
cd "$(dirname "$0")"
timeout 1300 python3 rolling.py x2 x0.05 30000 out/rolling_mult_2.txt 1 v
