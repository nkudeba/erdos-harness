#!/bin/bash
# sweep.sh q probdir soldir secs seed log [exmax] [nodelimit]
q=$1; pd=$2; sd=$3; secs=$4; seed=$5; log=$6; exmax=${7:-60}; nl=${8:-20000000}
if [ "$q" = 19 ]; then RL="2:20,3:31,4:52,5:68,6:87,7:105,8:126,9:147,10:172,11:191,12:204,13:225,14:244,15:267,16:286,17:305,18:325"; fi
if [ "$q" = 16 ]; then RL="2:18,3:28,4:52,5:65,6:78,7:93,8:120,9:129,10:144,11:159,12:180,13:195,14:210,15:231"; fi
[ -n "$RLIST" ] && RL="$RLIST"
mkdir -p "$sd"
ls "$pd"/g*.txt | xargs -P ${PAR:-3} -I{} ./${SOLVER:-orbsolve} {} "$RL" "$secs" "$seed" "$sd" "$exmax" "$nl" $EXTRA >> "$log" 2>/dev/null
echo DONE >> "$log"
