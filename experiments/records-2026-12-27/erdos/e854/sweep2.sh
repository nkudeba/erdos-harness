#!/bin/bash
# Extend a witness chain: for even g in [GMIN, GMAX] at level K, run lsgap2 (per-g limit S CPU-seconds, seeds 1..3);
# append "K G x" (x checked by check_gap.py) to witnesses_k<K>.txt; log misses to runs/sweep_k<K>_g<GMIN>_misses.txt.
K=$1; GMIN=$2; GMAX=$3; S=$4
cd /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/records-2026-12-27/erdos/e854
out=witnesses_k${K}.txt; miss=runs/sweep_k${K}_g${GMIN}_misses.txt; : > $miss
for ((g=GMIN; g<=GMAX; g+=2)); do
  ok=0
  for seed in 1 2 3; do
    r=$(timeout $((2*S+30)) nice -n 19 ~/rec-erdos/lsgap2 $K $g $S $seed)
    if echo "$r" | head -1 | grep -q '^FOUND'; then
      v=$(echo "$r" | tail -1 | python3 check_gap.py $K $g) || { echo "CHECK FAILED $K $g" >> $miss; continue; }
      x=$(echo "$v" | sed -n 's/^VERIFIED: x=\([0-9]*\) .*/\1/p'); echo "$K $g $x" >> $out; echo "found $K $g seed $seed: $(echo "$r" | head -1)"; ok=1; break
    fi
  done
  [ $ok = 1 ] || { echo "$K $g NOTFOUND $(echo "$r" | head -1)" >> $miss; echo "miss $K $g"; }
done
echo "sweep2 K=$K [$GMIN,$GMAX] done"
