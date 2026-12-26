cd ~/percA; for m in upper lower; do TR=1 ./subst2 SS_7 $m 6 .5 0 > log/SS_7_$m.txt 2>/dev/null; tail -n 1 log/SS_7_$m.txt; done
