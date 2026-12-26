#!/bin/bash
# liftjob.sh probfile r table init.idx : partial symmetry. Builds the cyclic subgroups H of the problem's group G (lift.py),
# then for every H: tabu on unions of H-orbits started from the G-optimum (init.idx), and the exact optimum when H has
# <= 80 orbits. Solutions >= table-3 go to liftsol<q>/, results to lift.log (restartable by problem+r).
pf=$1; r=$2; tab=$3; init=$4
q=$(head -1 $pf | awk '{print $1}')
name=$(basename $(dirname $pf))_$(basename $pf .txt)
grep -q "^LIFTDONE $name r=$r " lift.log 2>/dev/null && exit 0
d=liftprob/$name
[ -e $d/done ] || { mkdir -p $d && nice -n 10 python3 lift.py $pf $d > $d/lift.out 2>&1 && touch $d/done; }
mkdir -p liftsol$q
for h in $d/h*.txt; do
  nice -n 10 ./orbsolve3 $h "$r:$tab" 6 1 liftsol$q 80 5000000 12 40 0 40 200000 $init 2>/dev/null | sed "s|^|$name |" >> lift.log
done
echo "LIFTDONE $name r=$r $(date +%H:%M:%S)" >> lift.log
