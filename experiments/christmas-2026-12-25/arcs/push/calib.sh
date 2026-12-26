#!/bin/bash
# calib.sh name secs seeds "repair2 extra args" : time-to-target from table-1 (or table-2) starts, q=19.
# extra args "OLD" runs the colleague's repair binary instead.
name=$1; secs=$2; seeds=$3; extra=$4
C=~/arcsC; inc=$C/prob19/inc.txt
mkdir -p calib/$name
jobs=calib/$name/jobs.txt; : > $jobs
add(){ r=$1; n=$2; tgt=$3; for f in $(ls $C/sol19/q19_r${r}_n${n}_*.idx | head -4); do for s in $(seq 1 $seeds); do echo "$r $f $tgt $s" >> $jobs; done; done; }
add 3 30 31; add 12 204 205; add 7 103 105; add 9 145 147; add 17 303 305; add 14 242 244
if [ "$extra" = OLD ]; then
  cat $jobs | xargs -P 3 -L 1 bash -c 'timeout '"$((secs+2))"' nice -n 10 ./repair '"$inc"' $0 $1 $2 '"$secs"' $3 calib/'"$name"' x | head -1 | sed "s|^|$0 $(basename $1) $3 |"' > calib/$name/out.txt
else
  cat $jobs | xargs -P 3 -L 1 bash -c 'nice -n 10 ./repair2 '"$inc"' $0 $1 $2 '"$secs"' $3 calib/'"$name"' x '"$extra"' 1 | grep -m1 -E "FOUND|END" | sed "s|^|$0 $(basename $1) $3 |"' > calib/$name/out.txt
fi
echo "$name secs=$secs seeds=$seeds extra=[$extra] runs=$(wc -l < $jobs) found=$(grep -c FOUND calib/$name/out.txt)"
for r in 3 12 7 9 17 14; do echo "  r=$r found $(grep "^$r .*FOUND" calib/$name/out.txt | wc -l)/$(grep -c "^$r " calib/$name/out.txt) times: $(grep "^$r .*FOUND" calib/$name/out.txt | sed -E 's/.*secs=([0-9.]+).*/\1/' | sort -n | tr '\n' ' ')"; done
