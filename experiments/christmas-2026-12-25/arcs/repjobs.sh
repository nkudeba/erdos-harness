#!/bin/bash
# repjobs.sh incfile jobsfile outdir log : jobs lines 'r file target tag secs'
inc=$1; jobs=$2; od=$3; log=$4
mkdir -p "$od"
cat "$jobs" | xargs -P ${PAR:-3} -L 1 bash -c './repair '"$inc"' $0 $1 $2 $4 7 '"$od"' $3 | sed "s|^|$3 |"' >> "$log"
echo DONE >> "$log"
