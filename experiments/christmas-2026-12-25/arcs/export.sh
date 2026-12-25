#!/bin/bash
# export.sh : best arc per (q,r) as coordinates in arcs/best/, checked by the independent checker; logs copied to arcs/logs/
cd ~/arcsC
D=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/arcs
mkdir -p $D/best $D/logs best
rm -f best/*
python3 findbetter.py sol19 sol16 rep19 rep16 > findbetter.out
grep "^best" findbetter.out | while read _ qq rr nn tt f; do
  q=${qq#q=}; r=${rr#r=}; n=${nn#n=}
  python3 to_coords.py prob$q/pts.txt $f best/q${q}_r${r}_n${n}.txt "best orbit solution for (n,$r) in PG(2,$q), $f"
done
for f in best/q19_*.txt; do r=$(echo $f | sed -E 's/.*_r([0-9]+)_.*/\1/'); python3 check_arc.py 19 $r $f; done > best/check.txt
for f in best/q16_*.txt; do r=$(echo $f | sed -E 's/.*_r([0-9]+)_.*/\1/'); python3 check_arc.py 16 $r $f; done >> best/check.txt
cp best/* $D/best/
cp findbetter.out sweep19a.log sweep19b.log deep19a.log exact19.log sweep19new.log sweep16a.log sweep16b.log replast.log gen16.log gen19b.log $D/logs/ 2>/dev/null
cat best/check.txt | sed -E 's/hist=.*->/->/'
grep BETTER findbetter.out || echo "no solution above the table"
