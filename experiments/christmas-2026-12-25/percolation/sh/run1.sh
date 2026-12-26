# run1.sh LOG args...   one exploratory path in the background
cd ~/percA; l=$1; shift; cp subst2 subst2_$l; VB=1 TR=1 setsid nohup nice -n 10 ./subst2_$l "$@" > log/$l.txt 2>&1 < /dev/null & sleep 1
