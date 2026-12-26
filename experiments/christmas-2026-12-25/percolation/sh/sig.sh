# sig.sh STOP|CONT NAME : pause or resume one of my own certificate processes
pkill -$1 -f "^./subst2_$2_"; ps -eo pid,stat,args | grep "subst2_$2" | grep -v grep | cut -c1-60
