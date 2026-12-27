#!/bin/bash
# Witness chain for #854 at level K: for every even g in [2, GMAX], run lsgap (per-g limit S seconds, seeds 1..3)
# and append "K G x" to witnesses_k<K>.txt when found (x rebuilt and checked by check_gap.py); log misses.
K=$1; GMAX=$2; S=$3
cd /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/records-2026-12-27/erdos/e854
out=witnesses_k${K}.txt; : > $out; : > runs/sweep_k${K}_misses.txt
for ((g=2; g<=GMAX; g+=2)); do
  ok=0
  for seed in 1 2 3; do
    r=$(timeout $((S+10)) nice -n 19 ~/rec-erdos/lsgap2 $K $g $S $seed)
    if echo "$r" | head -1 | grep -q '^FOUND'; then
      v=$(echo "$r" | tail -1 | python3 check_gap.py $K $g) || { echo "CHECK FAILED $K $g" >> runs/sweep_k${K}_misses.txt; continue; }
      x=$(echo "$v" | sed -n 's/^VERIFIED: x=\([0-9]*\) .*/\1/p'); echo "$K $g $x" >> $out; ok=1; break
    fi
  done
  [ $ok = 1 ] || echo "$K $g NOTFOUND $(echo "$r" | head -1)" >> runs/sweep_k${K}_misses.txt
done
echo "sweep K=$K done: $(wc -l < $out) witnesses, $(wc -l < runs/sweep_k${K}_misses.txt) misses"
