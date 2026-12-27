#!/bin/bash
# test_checker.sh v k t FILE B : the checker must accept FILE and refuse every corrupted copy.
set -u
V=$1; K=$2; T=$3; F=$4; B=$5
D=$(dirname "$0"); C="python3 $D/check_cover.py"
tmp=$(mktemp -d)
pass=0; failn=0
expect() { # expect ok|bad description file [B]
  local want=$1 desc=$2 file=$3 b=${4:-$B}
  out=$($C $V $K $T "$file" $b 2>&1); rc=$?
  if { [ "$want" = ok ] && [ $rc -eq 0 ]; } || { [ "$want" = bad ] && [ $rc -ne 0 ]; }; then
    pass=$((pass+1)); echo "ok   [$want] $desc :: ${out:0:90}"
  else
    failn=$((failn+1)); echo "FAIL [$want] $desc :: ${out:0:90}"
  fi
}
expect ok "original" "$F"
# 1. drop the first block (claimed count adjusted, so only coverage can catch it)
tail -n +2 "$F" > $tmp/drop1; expect bad "first block removed" $tmp/drop1 $((B-1))
# 2. drop the last block
head -n -1 "$F" > $tmp/dropl; expect bad "last block removed" $tmp/dropl $((B-1))
# 3. claimed count wrong
expect bad "claimed count B-1 on full file" "$F" $((B-1))
# 4. a point out of range (v+1)
awk -v v=$V 'NR==3{$1=v+1}1' "$F" > $tmp/oor; expect bad "point v+1 in block 3" $tmp/oor
# 5. point 0
awk 'NR==2{$1=0}1' "$F" > $tmp/zero; expect bad "point 0 in block 2" $tmp/zero
# 6. repeated point inside a block
awk 'NR==4{$2=$1}1' "$F" > $tmp/rep; expect bad "repeated point in block 4" $tmp/rep
# 7. block too short
awk 'NR==5{$NF=""}1' "$F" > $tmp/short; expect bad "block 5 shortened" $tmp/short
# 8. block too long
awk -v v=$V 'NR==6{print $0" "v; next}1' "$F" > $tmp/long; expect bad "block 6 lengthened" $tmp/long
# 9. garbage token
awk 'NR==7{$1="x"}1' "$F" > $tmp/garb; expect bad "non-numeric token" $tmp/garb
# 10. negative number
awk 'NR==8{$1="-"$1}1' "$F" > $tmp/neg; expect bad "negative point" $tmp/neg
# 11. replace one block by a copy of another (count unchanged, coverage should drop)
awk 'NR==1{first=$0} NR==2{print first; next}1' "$F" > $tmp/dupblk; expect bad "block 2 replaced by block 1" $tmp/dupblk
# 12. relabel: swap two points in one block for other points (random corruption of one block)
awk -v v=$V -v k=$K 'NR==9{ n=split($0,a," "); for(i=1;i<=n;i++) s[a[i]]=1; out=""; c=0; for(p=1;p<=v&&c<k;p++) if(!(p in s)){out=out (c?" ":"") p; c++} print out; next}1' "$F" > $tmp/swapblk
expect bad "block 9 replaced by its complement-ish block" $tmp/swapblk
# 13. empty file
: > $tmp/empty; expect bad "empty file" $tmp/empty 1
# 14. wrong parameters: claim t+1
out=$($C $V $K $((T+1)) "$F" $B 2>&1); rc=$?; if [ $rc -ne 0 ]; then pass=$((pass+1)); echo "ok   [bad] claimed t+1 :: ${out:0:90}"; else failn=$((failn+1)); echo "FAIL [bad] claimed t+1 accepted"; fi
# 15. python -O must refuse
out=$(python3 -O $D/check_cover.py $V $K $T "$F" $B 2>&1); rc=$?; if [ $rc -ne 0 ]; then pass=$((pass+1)); echo "ok   [bad] python -O refused :: ${out:0:60}"; else failn=$((failn+1)); echo "FAIL python -O accepted"; fi
rm -rf $tmp
echo "checker tests: $pass passed, $failn failed"
[ $failn -eq 0 ]
