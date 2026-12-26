#!/bin/bash
# run_list.sh LISTFILE THREADS OUTDIR [LOGDIR]: make and check certificates, one after the other; finished ones are skipped, stopped ones resume.
# Lines of the list: table faces K H A4 rules(full|plain) passes.   Needs laves_saw and check_cw (see RESULTS.md) in the current folder.
# After each check the log goes to LOGDIR at once, and the command in $AFTER (if set) is run.
export TRY=2; ulimit -v 4400000; mkdir -p "$3"
while read -r n f k h a mode it; do [ -z "$n" ] && continue
  t=$n-K$k-H$h-A$a; opt="12 1"; arg=; [ "$mode" = plain ] && { t=$t-plain; opt="2 0"; arg=plain; }
  c=$3/$t.cert; l=$3/$t.log
  [ -s "$l" ] && grep -q ACCEPTED "$l" && continue
  H=$h A4=$a nice -n 10 ./laves_saw lattices/$n.txt $k $k $opt 4 $2 $it 3000 $c >> $l 2>&1 < /dev/null
  nice -n 10 ./check_cw lattices/$n.txt $f $c $2 $arg >> $l 2>&1 < /dev/null
  sync; [ -n "$4" ] && cp $l "$4"/
  echo "$(date +%H:%M) $t states $(grep -oE 'nodes [0-9]+ landing' $l | tail -1 | cut -d' ' -f2) $(grep RESULT $l | tail -1 | sed 's/.* //') $(grep -E 'ACCEPTED|REJECTED|MISS|NOT|memory|many' $l | tail -1 | cut -c1-170)"
  [ -n "$AFTER" ] && eval "$AFTER" < /dev/null > /dev/null 2>&1
done < "$1"
echo all done
