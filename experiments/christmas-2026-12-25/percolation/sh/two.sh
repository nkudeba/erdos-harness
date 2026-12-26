# two.sh NAME SMALL BIG side N0 N w1...   first step (of N0) with the small patch, then N steps with the big one
cd ~/percA; n=$1; a=$2; b=$3; m=$4; n0=$5; N=$6; shift 6
(echo "START $@"; TR=1 timeout 400 ./subst2 $a $m $n0 "$@" 2>&1 | grep -a -m1 "tau=") > log/$n.s.txt
w=$(grep -a -o "w:.*" log/$n.s.txt | sed 's/w://'); cp subst2 subst2_$n; VB=1 TR=1 setsid nohup nice -n 10 ./subst2_$n $b $m $N $w > log/$n.txt 2>&1 < /dev/null & sleep ${SL:-60}; cat ~/percA/log/$n.s.txt
