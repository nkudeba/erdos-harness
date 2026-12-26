bash /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation/sh/build.sh >/dev/null; cd ~/percA; cp subst2 subst2a; mkdir -p log
for m in lower upper; do
VB=1 TR=1 nohup ./subst2a SS_12 $m 4 .5 0 > log/SS_12_$m.txt 2>&1 &
VB=1 TR=1 nohup ./subst2a EU_10 $m 4 .47 .53 .2846446 > log/EU_10_$m.txt 2>&1 &
done; wait
