#!/bin/bash
# job.sh q r start target secs seed tag rsec : one repair2 run; any arc above the table is converted, checked and copied at once
q=$1; r=$2; st=$3; tgt=$4; secs=$5; seed=$6; tag=$7; rsec=${8:-0}
W=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/arcs/push
case $q in 19|16) P=~/arcsC/prob$q;; *) P=~/arcsP/prob$q;; esac
declare -A T
T[19]="3:31 4:52 5:68 6:87 7:105 8:126 9:147 12:204 13:225 14:244 15:267 16:286 17:305 18:325"
T[16]="6:78 7:93 9:129 10:144 11:159 12:180 13:195 14:210"
T[17]="3:28 4:48 5:61 6:79 7:95 8:115 11:167 12:185 13:205 14:221 15:239 16:256"
T[13]="4:38 5:49 6:64 10:118 11:132 12:145"
T[11]="5:43 9:89 10:100"
tab=$(for kv in ${T[$q]}; do [ "${kv%%:*}" = "$r" ] && echo ${kv##*:}; done)
mkdir -p raw found
out=$(nice -n 10 ./repair2 $P/inc.txt $r $st $tgt $secs $seed raw ${tag}_s$seed 0 0.1 40 200000 0 $rsec | tr '\n' ' ')
echo "JOB q=$q r=$r tag=$tag seed=$seed rsec=$rsec $out" >> campaign.log
for f in raw/q${q}_r${r}_n*_${tag}_s$seed.idx; do
  [ -e "$f" ] || continue
  n=$(echo $f | sed -E 's/.*_n([0-9]+)_.*/\1/')
  if [ -n "$tab" ] && [ "$n" -gt "$tab" ]; then
    o=found/q${q}_r${r}_n${n}_${tag}_s$seed.txt
    [ -e "$o" ] && continue
    python3 to_coords.py $P/pts.txt $f $o "($n,$r)-arc in PG(2,$q) by repair2 from $(basename $st), seed $seed"
    if python3 check_arc.py $q $r $o > $o.check 2>&1; then
      cp $o $o.check $W/found/
      echo "ABOVE q=$q r=$r n=$n table=$tab file=$o $(date +%H:%M:%S)" >> found.log
    else
      echo "CHECKFAIL $o" >> found.log
    fi
  fi
done
