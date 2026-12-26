cd ~/percA; P=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation
cp -r $P/*.c $P/reg .; gcc -O2 -march=native -o subst2n subst2.c -lm 2>&1 | grep -E "error" | head; mv -f subst2n subst2
