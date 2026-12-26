#!/bin/bash
# rerun window [K,2K] with the fast failure diagnostic
cd "$(dirname "$0")"
timeout 900 python3 rolling.py x1 x0.05 30000 out/rolling_mult_1.txt 1
