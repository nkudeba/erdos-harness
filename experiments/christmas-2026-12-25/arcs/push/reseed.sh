#!/bin/bash
# reseed.sh q maxorder seeds rlist secs : extra tabu runs (different seeds) on the groups of order <= maxorder, to get many
# different near-optimal orbit unions as repair starts; solutions in sol<q>s<seed>/ ; restartable via reseed<q>.log
q=$1; maxo=$2; seeds=$3; RL=$4; secs=$5
touch reseed$q.log
for s in $(seq 2 $((seeds+1))); do
  mkdir -p sol${q}s$s
  for g in $(awk -v m=$maxo '{split($2,a,"="); if (a[2]+0 <= m) print $1}' prob$q/index.txt); do
    grep -q "^$g s=$s$" reseed$q.log && continue
    nice -n 10 ./orbsolve3 prob$q/$g.txt "$RL" $secs $s sol${q}s$s 0 1000 >> reseed${q}_res.log 2>/dev/null
    echo "$g s=$s" >> reseed$q.log
  done
done
echo "RESEED DONE" >> reseed$q.log
