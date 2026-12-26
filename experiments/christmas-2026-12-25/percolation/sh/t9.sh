bash /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation/sh/build.sh >/dev/null; cd ~/percA
(VB=2 ./subst2 SS_4 lower 1 .457 .207 2>&1 | tail -12) &
(VB=1 ./subst2 SS_7 upper 4 .5 0 2>&1 | tail -12) &
(VB=1 ./subst2 EU_6a lower 5 .47 .53 .2846446 2>&1 | tail -12) &
(VB=1 ./subst2 SU_6b lower 5  .6527036 .3472964 0 2>&1 | tail -12) &
wait
