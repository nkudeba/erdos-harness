# validation certificates on lattices with a known threshold
cd "/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation"
sp(){ python -I -c "print(','.join('%.4f:$1:0'%((i+1)/$2) for i in range($2)))"; }
for m in lower upper; do
 [ -n "$1" ] && [ "$1" != $m ] && continue
 bash chain.sh 4e-4 none V_square_$m TQ $m TQ_a_$m.txt 0.004 "$(sp TQ_a 16)" 1
 bash chain.sh 4e-4 none V_honeycomb_$m HC $m HC_4_$m.txt 0.004 "$(sp HC_4 16)" 1
 bash chain.sh 4e-4 none V_triangular_$m TR $m TR_a_$m.txt 0.004 "$(sp TR_a 16)" 1
done
