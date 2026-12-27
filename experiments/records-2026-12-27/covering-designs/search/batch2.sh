#!/bin/bash
# batch2: small fresh cells and one shrink calibration, 2 jobs at a time
cd ~/rec-covering-designs/run && mkdir -p batch2 && cd batch2
W=~/rec-covering-designs/run/wls
run() { timeout 600 nice -n 19 $W "$@" 2>err_$1_$2_$3_$4.txt | tee -a results.txt; grep -E "COVER" err_$1_$2_$3_$4.txt | tail -2 >> results.txt; }
( run 24 16 6 46 120 11; run 17 12 7 61 120 11; run 20 8 5 396 120 11 ) &
( run 23 15 6 54 120 11; run 26 12 5 230 150 11 - 1 ) &
wait
echo BATCH2 DONE
