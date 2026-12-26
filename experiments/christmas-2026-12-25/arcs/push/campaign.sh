#!/bin/bash
# campaign.sh jobs.txt par : runs job.sh on every job line not yet in campaign.log (restartable)
jobs=$1; par=${2:-3}
touch campaign.log
while read q r st tgt secs seed tag rsec; do
  grep -q "tag=$tag seed=$seed rsec=$rsec " campaign.log || echo "$q $r $st $tgt $secs $seed $tag $rsec"
done < $jobs | xargs -P $par -L 1 ./job.sh
echo "CAMPAIGN DONE $jobs $(date +%H:%M:%S)" >> campaign.log
