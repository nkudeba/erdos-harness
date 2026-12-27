#!/bin/bash
# runq.sh jobsfile : run job.sh for each line not yet in campaign.log (by tag, seed, rsec), sequentially
# line: q r start target secs seed tag rsec [bin [extra args...]]
touch campaign.log
while read q r st tgt secs seed tag rsec bin extra; do
  grep -q "tag=$tag seed=$seed rsec=$rsec " campaign.log && continue
  ./job.sh $q $r $st $tgt $secs $seed $tag $rsec ${bin:-repair2} "$extra"
done < $1
echo "QDONE $1 $(date +%H:%M:%S)" >> campaign.log
