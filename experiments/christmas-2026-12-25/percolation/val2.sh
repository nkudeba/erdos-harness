cd "/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation"
sp(){ python -I -c "print(','.join('%.4f:$1:0'%((i+1)/$2) for i in range($2)))"; }
bash chain.sh 4e-4 none V_triangular_lower TR lower TR_a_lower.txt 0.004 "$(sp TR_a 16)" 1
bash chain.sh 4e-4 none V_square_upper TQ upper TQ_a_upper.txt 0.004 "$(sp TQ_a 16)" 1
bash chain.sh 4e-4 none V_honeycomb_upper HC upper HC_4_upper.txt 0.004 "$(sp HC_4 16)" 1
