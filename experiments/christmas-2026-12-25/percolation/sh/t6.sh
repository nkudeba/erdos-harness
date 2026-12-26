bash /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation/sh/build.sh; cd ~/percA
job(){ h=$1; s=$2; V=$(echo "1-$h"|bc -l); D=$(echo "(1-$h-$s)/(1-$h*$s)"|bc -l); for m in lower upper; do timeout 60 ./subst2 EV_r $m 5 $h $V $s $D 2>/dev/null | sed "s/.*p=/h=$h s=$s d=${D:0:6} $m p=/"; done; }
export -f job
for h in .42 .45 .48 .5 .53; do for f in 1 .85 .7 .5 ; do s=$(echo "(1-$h)*$f"|bc -l); echo $h ${s:0:7}; done; t=$(echo "(2-sqrt(4-4*$h*(1-$h)))/(2*$h)"|bc -l); echo $h ${t:0:7}; done | xargs -P4 -L1 bash -c 'job $0 $1'
