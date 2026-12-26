cd ~/percA; P=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation
cp -r $P/subst.c $P/reg .; gcc -O2 -march=native -o subst subst.c -lm 2>&1 | grep error
q(){ timeout 250 ./subst "$@" 2>/dev/null; }
(for r in TR_0 TR_a TR_b; do for s in lower upper; do q reg/$r.reg $s ode 8 0.5 0; done; done)&
(for r in SS_a SS_c SS_b; do for s in lower upper; do q reg/$r.reg $s ode 8 0.5 0; done; done)&
(for r in SH_a SH_b SH_e; do for s in lower upper; do q reg/$r.reg $s ode 8 0.347296 0.347296 0.347296 0.347296; done; done)&
(for r in EU_0 EU_a EU_g EU_b EU_t EU_3; do for s in lower upper; do q reg/$r.reg $s ode 8 0.45 0.55 0.294508; done; done)&
wait
