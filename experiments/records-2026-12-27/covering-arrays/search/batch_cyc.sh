#!/bin/bash
# usage: batch_cyc.sh v per_job_seconds "n fr b fc" ...
D=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/records-2026-12-27/covering-arrays/search
v=$1; T=$2; shift 2
for a in "$@"; do
  name=cyc${v}_$(echo $a | tr " " _)
  timeout $T nice -n 19 python3 -u $D/cyc_starter.py $a $v $name.json > $name.log 2>&1
  ex=$?; [ $ex = 124 ] && echo "TIMEOUT after ${T}s" >> $name.log
  tail -1 $name.log | sed "s/^/$a : /"
done
