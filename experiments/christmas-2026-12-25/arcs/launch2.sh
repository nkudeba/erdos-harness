#!/bin/bash
cd ~/arcsC
cp /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/arcs/{repairall.sh,summarize.py} .
chmod +x *.sh
cut -d" " -f2,3,5 prob16/index.txt | tr "\n" ";"
echo
PAR=1 nohup ./sweep.sh 16 prob16 sol16 2 1 sweep16a.log 60 20000000 > /dev/null 2>&1 &
