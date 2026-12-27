#!/bin/bash
# sweep.sh CELLS SECONDS SEED OUTDIR : run wls on every cell (v k t target ...) with 2 parallel jobs.
CELLS=$1; SECS=$2; SEED=$3; OUT=$4
mkdir -p "$OUT"; cd "$OUT"
WLS=~/rec-covering-designs/run/wls
export WLS SECS SEED
awk '{print $1, $2, $3, $4}' "$CELLS" | xargs -P 2 -L 1 bash -c 'r=$(timeout $((SECS*4+60)) nice -n 19 $WLS $0 $1 $2 $3 $SECS $SEED 2>/dev/null); echo "$r" >> results.txt'
