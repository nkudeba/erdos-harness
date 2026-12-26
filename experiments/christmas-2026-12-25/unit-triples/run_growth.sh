#!/bin/bash
# SAT growth series: cover [4,N] for growing N; timing per N.
cd "$(dirname "$0")"
for N in 10000 20000 40000 80000; do
  /usr/bin/time -f "N=$N wall=%es maxrss=%MkB" python3 cover_sat.py $N 4 out/cover_$N.txt
done
