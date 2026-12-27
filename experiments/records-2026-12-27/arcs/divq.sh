#!/bin/bash
# divq.sh Q "RL" "GLIST" seed_from seed_to repair_secs : div.sh for any q. For each seed and group: tabu-solve the orbit
# problem (2 s per r, no exact phase), then repair every orbit union within 4 of table.txt with repair2 and repair3,
# target climbing from table-1. RL holds the r:value pairs that decide which unions orbsolve3 writes (within 3).
# GLIST entries are set/group with set a = prob<Q>, s = prob<Q>s.  (GROUPS is a bash builtin: never use it as a name.)
cd ~/rec-arcs
Q=$1; RL=$2; GLIST=$3; S0=$4; S1=$5; RS=${6:-12}
for seed in $(seq $S0 $S1); do
  for sg in $GLIST; do
    set=${sg%/*}; g=${sg#*/}; P=prob$Q; [ $set = s ] && P=prob${Q}s
    D=div$Q/${set}${seed}; mkdir -p $D
    grep -q "^$P/$g seed=$seed " div$Q.log 2>/dev/null && continue
    nice -n 19 timeout 300 ./orbsolve3 $P/$g.txt "$RL" 2 $seed $D 0 1 | sed "s|^|$P/$g seed=$seed |" >> div$Q.log
    for f in $D/q${Q}_r*_n*_$g.txt.idx; do
      [ -e "$f" ] || continue
      r=$(echo $f | sed -E 's/.*_r([0-9]+)_.*/\1/'); n=$(echo $f | sed -E 's/.*_n([0-9]+)_.*/\1/')
      tab=$(awk -v q=$Q -v r=$r '$1==q && $2==r{print $3}' table.txt)
      [ -n "$tab" ] || continue
      if [ $n -ge $((tab-4)) ]; then
        tg=$((tab-1)); [ $tg -le $n ] && tg=$((n+1))
        ./job.sh $Q $r $f $tg $RS $seed D$Q${set}${seed}${g}n$n 0.5 repair2
        ./job.sh $Q $r $f $tg $RS $((seed+100)) D$Q${set}${seed}${g}n$n 0.5 repair3 "4 30 0.5"
      fi
      mv $f $f.done
    done
  done
done
echo DIVQ-DONE $Q >> div$Q.log
