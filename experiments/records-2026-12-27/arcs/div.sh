#!/bin/bash
# div.sh : seed diversity. For each seed, tabu-solve (no exact phase, 2 s per r) the orbit problems of the groups that gave
# the (292,14) and (293,14) arcs and their neighbours, then point-repair every orbit solution within 4 of the table
# (repair2 and repair3, 12 s each). One core. Waits for the q=29 sweep to finish first. First pushes the 293s to 294.
cd ~/rec-arcs
while pgrep -f "sweepl2.sh 29" > /dev/null; do sleep 10; done
for f in NONE; do [ -e "$f" ] || continue
  t=$(basename $f .idx); t=${t#q23_r14_n293_}
  ./job.sh 23 14 $f 294 60 41 P293$t 0.5 repair2
  ./job.sh 23 14 $f 294 60 51 P293$t 0.5 repair3 "4 30 0.5"
done
RL="14:291,15:313,16:336,17:361,18:387,9:169,10:195,11:223"
GLIST="a/g00030 a/g00032 a/g00029 a/g00031 a/g00033 a/g00035 s/g00021 a/g00027 a/g00028 a/g00034 a/g00036"
for seed in $(seq 4 60); do
  for sg in $GLIST; do
    set=${sg%/*}; g=${sg#*/}; P=prob23; [ $set = s ] && P=prob23s
    D=div/${set}${seed}; mkdir -p $D
    grep -q "^$P/$g seed=$seed " div.log 2>/dev/null && continue
    nice -n 19 timeout 120 ./orbsolve3 $P/$g.txt "$RL" 2 $seed $D 0 1 | sed "s|^|$P/$g seed=$seed |" >> div.log
    for f in $D/q23_r*_n*_$g.txt.idx; do
      [ -e "$f" ] || continue
      r=$(echo $f | sed -E 's/.*_r([0-9]+)_.*/\1/'); n=$(echo $f | sed -E 's/.*_n([0-9]+)_.*/\1/')
      tab=$(awk -v r=$r '$1==23 && $2==r{print $3}' table.txt)
      [ -n "$tab" ] || continue
      if [ $n -ge $((tab-4)) ]; then
        tg=$((tab-1)); [ $tg -le $n ] && tg=$((n+1))   # climb: repair raises its target by one after each success
        ./job.sh 23 $r $f $tg 12 $seed D${set}${seed}${g}n$n 0.5 repair2
        ./job.sh 23 $r $f $tg 12 $((seed+100)) D${set}${seed}${g}n$n 0.5 repair3 "4 30 0.5"
      fi
      mv $f $f.done; mv ${f%.idx} ${f%.idx}.done 2>/dev/null
    done
  done
done
echo DIV-DONE >> div.log
