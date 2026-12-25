#!/bin/bash
# deep.sh jobs.txt soldir log : each line of jobs.txt = "probfile rlist secs seed exmax nodelimit"
jobs=$1; sd=$2; log=$3
mkdir -p "$sd"
cat "$jobs" | xargs -P ${PAR:-3} -L 1 bash -c './orbsolve $0 $1 $2 $3 '"$sd"' $4 $5' >> "$log"
echo DONE >> "$log"
