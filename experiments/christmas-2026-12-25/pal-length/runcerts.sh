#!/bin/bash
# restartable: one log per length; skips finished ones. usage: runcerts.sh "n T" ...
cd "$(dirname "$0")"
for a in "$@"; do set -- $a; L=certs/n$1_T$2.log
 if [ -s $L ] && grep -q "SAT word\|VERIFIED\|TIMEOUT" $L; then continue; fi
 timeout 2700 python3 cert.py $1 $2 > $L.tmp 2>&1 || echo "n=$1 T=$2 TIMEOUT or error" >> $L.tmp
 if [ -f certs/n$1_T$2.cnf ] && grep -q UNSAT $L.tmp; then timeout 2700 ~/rup certs/n$1_T$2.cnf certs/n$1_T$2.drup >> $L.tmp 2>&1; fi
 mv $L.tmp $L; done
