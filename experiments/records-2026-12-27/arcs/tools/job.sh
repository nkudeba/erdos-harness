#!/bin/bash
# job.sh q r start target secs seed tag rsec : one repair2 run; any arc above the table is converted, checked and copied at once
q=$1; r=$2; st=$3; tgt=$4; secs=$5; seed=$6; tag=$7; rsec=${8:-0}; bin=${9:-repair2}; extra="${10:-}"
W=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/records-2026-12-27/arcs
P=~/rec-arcs/prob$q
tab=$(awk -v q=$q -v r=$r '$1==q && $2==r{print $3}' table.txt)
mkdir -p raw found
out=$(nice -n 19 timeout $((secs+30)) ./$bin $P/inc.txt $r $st $tgt $secs $seed raw ${tag}_s$seed 0 0.1 40 200000 0 $rsec $extra | tr '\n' ' ')
echo "JOB q=$q r=$r tag=$tag seed=$seed rsec=$rsec bin=$bin $out" >> campaign.log
for f in raw/q${q}_r${r}_n*_${tag}_s$seed.idx; do
  [ -e "$f" ] || continue
  n=$(echo $f | sed -E 's/.*_n([0-9]+)_.*/\1/')
  if [ -n "$tab" ] && [ "$n" -gt "$tab" ]; then
    o=found/q${q}_r${r}_n${n}_${tag}_s$seed.txt
    [ -e "$o" ] && continue
    python3 to_coords.py $P/pts.txt $f $o "($n,$r)-arc in PG(2,$q) by repair2 from $(basename $st), seed $seed"
    if python3 check_arc.py $q $r $o > $o.check 2>&1 && python3 $W/verify_arc2.py $q $r $n $o >> $o.check 2>&1; then
      cp $o $o.check $W/found/
      echo "ABOVE q=$q r=$r n=$n table=$tab file=$o $(date +%H:%M:%S)" >> found.log
    else
      echo "CHECKFAIL $o" >> found.log
    fi
  fi
done
