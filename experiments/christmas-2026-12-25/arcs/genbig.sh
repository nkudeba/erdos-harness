#!/bin/bash
# genbig.sh q : second group enumeration (orders up to 120, 4x sampling, seed 2), keep only groups not seen in the first run
q=$1
cd ~/arcsC
python3 groups.py $q prob${q}b 120 2 4 > gen${q}b.log 2>&1
python3 invhash.py prob${q}/g*.txt | cut -d" " -f1 | sort -u > h${q}a.txt
python3 invhash.py prob${q}b/g*.txt | sort > h${q}b.txt
mkdir -p prob${q}new; rm -f prob${q}new/*
join -v 2 h${q}a.txt <(sort h${q}b.txt) | awk '{print $2}' | while read f; do ln -s ../$f prob${q}new/; done
echo "new groups: $(ls prob${q}new | wc -l)" >> gen${q}b.log
echo GENDONE >> gen${q}b.log
