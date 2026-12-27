#!/bin/bash
# sweepl.sh q listfile secs exmax nodelimit tag : orbsolve3 on the problems in listfile (one path per line), skipping finished ones
q=$1; lst=$2; secs=$3; exmax=$4; nl=$5; tag=$6
RL=$(awk -v q=$q '$1==q{printf "%s%s:%s", (n++?",":""), $2, $3}' table.txt)
[ -n "$RLIST" ] && RL="$RLIST"
last=${RL##*,}; last=${last%%:*}
SOL=${SOL:-sol$q}; LOG=${LOG:-$LOG}; mkdir -p $SOL; touch $LOG
while read g; do b=$(basename $g); grep -aq "RES $b r=$last " $LOG && continue
  nice -n 19 timeout 1200 ./orbsolve3 $g "$RL" $secs 1 $SOL $exmax $nl >> $LOG 2>/dev/null
done < $lst
echo "DONE $tag" >> $LOG
