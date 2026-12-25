#!/bin/bash
cd ~/arcsC
cp /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/arcs/{sweep.sh,gen16.sh} .
chmod +x *.sh
rm -f sweep19a.log sol19/*
PAR=2 nohup ./sweep.sh 19 prob19 sol19 2 1 sweep19a.log 60 20000000 > /dev/null 2>&1 &
nohup ./gen16.sh > /dev/null 2>&1 &
sleep 1
ps aux | grep -E "orbsolve|groups" | grep -v grep | wc -l
