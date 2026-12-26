cd ~/percA; l=$1; shift; r=$1; m=$2; n=$3; shift 3; TR=1 nice -n 10 ./subst2 $r $m $n "$@" > log/$l.txt 2>/dev/null; tail -n 1 log/$l.txt
