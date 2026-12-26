bash /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation/sh/build.sh; cd ~/percA
q(){ s=$(date +%s); timeout 170 ./subst2 "$@" 2>/dev/null; e=$(date +%s); echo "   $((e-s))s"; }
(q SS_b lower 6 .5 0; q SS_a,SS_c lower 6 .5 0;q SS_a,SS_c upper 6 .5 0;)&
(q EU_g,EU_t lower 6 0.45 0.55 0.294508; q EU_g,EU_t upper 6 0.45 0.55 0.294508; q EU_g,EU_t,EU_b lower 6 0.45 0.55 0.294508; )&
(q EU_r,EU_g lower 6 0.45 0.55 0.294508; q EU_r,EU_g upper 6 0.45 0.55 0.294508; )&
(q EU_r,EU_3 lower 6 0.45 0.55 0.294508; q EU_r,EU_3 upper 6 0.45 0.55 0.294508; )&
wait
