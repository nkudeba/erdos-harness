bash /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation/sh/build.sh; cd ~/percA
for m in lower upper; do TR=1 ./subst2 TR_a $m 6 .5 0 > log/TR_a_$m.txt 2>/dev/null;  tail -n 1 log/TR_a_$m.txt; done
