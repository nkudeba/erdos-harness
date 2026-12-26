#!/bin/bash
# run_lower.sh LIST: lower bounds from bridges. Lines of the list: table N height-direction-A height-direction-B.
# Needs bridges and bridges_rev in the current folder, SRC = the folder with lower_bound.py and lattices/. Counts go to SRC/lower/ after each vertex class;
# a stopped run resumes there. Threads: TH (3 if not set).
SRC=${SRC:-.}; mkdir -p $SRC/lower
th(){ echo ${TH:-3}; }
while read -r l n a b; do [ -z "$l" ] && continue; h=$SRC/lower/$l.heights; o=$SRC/lower/$l-N$n
  [ -s $h ] || python3 $SRC/lower_bound.py heights $SRC/lattices/$l.txt $a $b $h > /dev/null
  grep -q "^$l-N$n .*both programs agree" $SRC/logs/lower.txt 2>/dev/null && continue
  s=$(date +%s); nice -n 10 ./bridges $SRC/lattices/$l.txt $h $n $(th) $o.fwd < /dev/null; m=$(date +%s); nice -n 10 ./bridges_rev $SRC/lattices/$l.txt $h $n $(th) $o.rev < /dev/null; e=$(date +%s)
  echo "$l-N$n $(python3 $SRC/lower_bound.py bound $n $o.fwd $o.rev 2>&1 | tail -1 | sed 's/^[^ ]* //')" | tee -a $SRC/logs/lower.txt
  echo "   $(date +%H:%M) forward $((m-s)) s, backward $((e-m)) s"
done < "$1"
echo lower list done
