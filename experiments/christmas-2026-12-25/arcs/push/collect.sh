#!/bin/bash
# collect.sh jobs par : orbsolve4 collect pass (up to 30 orbit unions within 1 of the group optimum) per (problem, r); restartable
jobs=$1; par=${2:-1}; touch collect.log
while read pf r t q; do
  grep -q "^$pf r=$r " collect.log || echo "$pf $r $t $q"
done < $jobs | xargs -P $par -L 1 bash -c 'mkdir -p coll$3; d=$(basename $(dirname $0)); nice -n 10 ./orbsolve4 $0 "$1:$2" 2 1 coll$3/$d 80 20000000 12 40 0 40 200000 - 30 1 2>/dev/null | grep COLLECT | sed "s|^|$0 r=$1 |" >> collect.log'
echo "COLLECT DONE $jobs" >> collect.log
