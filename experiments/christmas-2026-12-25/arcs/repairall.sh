#!/bin/bash
# repairall.sh q probdir soldir secs log : for every orbit solution with n >= table-3, point-level repair to table+1
q=$1; pd=$2; sd=$3; secs=$4; log=$5
declare -A T
if [ "$q" = 19 ]; then T=([2]=20 [3]=31 [4]=52 [5]=68 [6]=87 [7]=105 [8]=126 [9]=147 [10]=172 [11]=191 [12]=204 [13]=225 [14]=244 [15]=267 [16]=286 [17]=305 [18]=325); fi
if [ "$q" = 16 ]; then T=([2]=18 [3]=28 [4]=52 [5]=65 [6]=78 [7]=93 [8]=120 [9]=129 [10]=144 [11]=159 [12]=180 [13]=195 [14]=210 [15]=231); fi
mkdir -p rep$q
jobs=()
for f in "$sd"/q${q}_r*_n*.idx; do
  b=$(basename "$f" .idx)
  r=$(echo "$b" | sed -E 's/q[0-9]+_r([0-9]+)_n([0-9]+)_.*/\1/')
  n=$(echo "$b" | sed -E 's/q[0-9]+_r([0-9]+)_n([0-9]+)_.*/\2/')
  t=${T[$r]}
  [ -z "$t" ] && continue
  if [ "$n" -ge $((t-3)) ] && [ "$r" -ge 3 ]; then
    echo "$r $f $((t+1)) $b"
  fi
done | sort -u | xargs -P ${PAR:-3} -L 1 bash -c './repair '"$pd"'/inc.txt $0 $1 $2 '"$secs"' 7 rep'"$q"' rep_$3 | sed "s|^|$3 |"' >> "$log"
echo DONE >> "$log"
