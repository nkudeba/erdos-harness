cd ~/percA; ex(){ TR=1 nice -n 10 ./subst2 $2 $3 8 $4 > log/$1.txt 2>/dev/null; tail -n 1 log/$1.txt; }
for m in lower upper; do ex TQ_a_$m TQ_a $m ".3472964 .3472964"; ex HC_4_$m HC_4 $m ".5 .5 .5"; ex TR_a_$m TR_a $m ".5 0"; done
