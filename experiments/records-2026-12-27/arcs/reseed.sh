#!/bin/bash
# reseed.sh : extra tabu seeds (no exact phase) on the many-orbit groups of prob23 and prob23s, mid r only,
# separate soldirs per (set, seed) so that solutions of different seeds do not overwrite each other.
cd ~/rec-arcs
RL="5:79,7:124,9:169,10:195,11:223,14:292,15:313,16:336,17:361,18:387"
for seed in 2 3; do
  for set in a s; do
    P=prob23; [ $set = s ] && P=prob23s
    D=sol23r_${set}${seed}; mkdir -p $D
    awk '{split($3,a,"="); if (a[2]+0 >= 40) print $1}' $P/index.txt | while read g; do
      grep -q "^$P/$g seed=$seed " reseed.log 2>/dev/null && continue
      nice -n 19 timeout 600 ./orbsolve3 $P/$g.txt "$RL" 3 $seed $D 0 1 | sed "s|^|$P/$g seed=$seed |" >> reseed.log
    done
  done
done
echo RESEED-DONE >> reseed.log
