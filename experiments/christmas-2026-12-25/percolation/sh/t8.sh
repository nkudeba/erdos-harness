bash /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation/sh/build.sh >/dev/null; cd ~/percA
job(){ s=$(date +%s); timeout 150 ./subst2 "$@" 2>/dev/null | sed "s/reg.*reg//"; e=$(date +%s); echo "   $1 $2 $((e-s))s"; }
export -f job
(for m in lower upper; do for r in SU_3 SU_6a SU_6b SU_6c SU_6a,SU_6b,SU_6c; do echo $r $m 5 .6527036 .3472964 0; done; for r in SS_4 SS_a,SS_4 ; do echo $r $m 5 .5 0; done; for r in EU_5a EU_5b EU_6a EU_6b EU_s; do echo $r $m 5 .47 .53 .2846446; done;  done; echo SS_7 lower 4 .5 0; echo SS_7 upper 4 .5 0) | xargs -P4 -L1 bash -c 'job $0 $@'
