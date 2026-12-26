# go.sh NAME ...make_cert args : one checkpointed certificate job
cd "/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation"; nice -n 10 python make_cert.py "$@" > /tmp/mc_$1.txt 2>&1
