cd ~/percA
job(){ y=$1; r=$2; read s d < <(awk -v y=$y 'function p(u){u=u*atan2(0,-1)/180;c=sqrt(3)*cos(u)/sin(u);return (c-1)/(c+1)} BEGIN{printf "%.8f %.8f",p(40-y),p(40+2*y)}'); for m in lower upper; do timeout 100 ./subst2 $r $m 5 $s $d $d 2>/dev/null | sed "s/.*p=/$r y=$y s=$s d=$d $m p=/"; done; }
export -f job
(for r in ST_a ST_b; do for y in 0 2.5 5 7.5 10; do echo $y $r; done; done) | xargs -P4 -L1 bash -c 'job $0 $1'
for m in lower upper; do ./subst2 SS_b $m 5 .5 0 2>/dev/null; done
