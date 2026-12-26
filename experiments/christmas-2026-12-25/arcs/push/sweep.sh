#!/bin/bash
# sweep.sh q par secs exmax nodelimit : orbsolve3 on every group problem of prob<q> not yet finished in sweep<q>.log
q=$1; par=$2; secs=$3; exmax=$4; nl=$5
case $q in
 11) RL="2:12,3:21,4:32,5:43,6:56,7:67,8:78,9:89,10:100";;
 13) RL="2:14,3:23,4:38,5:49,6:64,7:79,8:92,9:105,10:118,11:132,12:145";;
 17) RL="3:28,4:48,5:61,6:79,7:95,8:114,9:137,10:154,11:167,12:185,13:205,14:221,15:239,16:256";;
 19) RL="3:31,4:52,5:68,6:87,7:105,8:126,9:147,12:204,13:225,14:244,15:267,16:286,17:305,18:325";;
esac
[ -n "$RLIST" ] && RL="$RLIST"
last=${RL##*,}; last=${last%%:*}
mkdir -p sol$q; touch sweep$q.log
for g in prob$q/g*.txt; do b=$(basename $g); grep -aq "RES $b r=$last " sweep$q.log || echo $g; done |
  xargs -P $par -I{} nice -n 10 ./orbsolve3 {} "$RL" $secs 1 sol$q $exmax $nl >> sweep$q.log 2>/dev/null
echo DONE >> sweep$q.log
