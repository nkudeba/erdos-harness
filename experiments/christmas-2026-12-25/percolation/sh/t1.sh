cd ~/percA; P=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation
cp -r $P/subst.c $P/reg .; gcc -O2 -march=native -o subst subst.c -lm 2>/dev/null
for r in TR_0 TR_a TR_b; do echo "== $r"; time ./subst reg/$r.reg lower 0.3473 5 0.5 0; ./subst reg/$r.reg upper 0.3473 5 0.5 0; done
