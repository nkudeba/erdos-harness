#!/bin/bash
# q29lane.sh : push the (454,17)-arcs, finish the q=29 repair queue, then seed diversity on the q=29 groups that came close.
cd ~/rec-arcs
: > push29.txt
for f in raw/q29_r17_n454_*.idx; do t=$(basename $f .idx); t=${t#q29_r17_n454_}
  echo "29 17 $f 455 60 41 P454$t 0.5 repair2" >> push29.txt; echo "29 17 $f 455 60 51 P454$t 0.5 repair3 4 30 0.5" >> push29.txt; done
./runq.sh push29.txt
./runq.sh j29.txt
./divq.sh 29 "17:453,13:326,14:366,22:598,9:208,19:507,20:534,12:300" "a/g00021 a/g00015 a/g00026 a/g00027 a/g00023 a/g00022 a/g00016 a/g00018 a/g00029 a/g00030 a/g00024 a/g00020" 2 40 20
