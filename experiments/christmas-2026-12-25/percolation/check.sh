# check.sh NAME a-b [a-b ...] : exact checks of segment ranges in parallel; a combined line is written only if the ranges cover all segments of one cert.json
H="/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation"; cd "$H"; N=$1; shift; PY=/c/Users/nkude/AppData/Local/Programs/Python/Python311/python
S=C:/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/percA_cert
for r in "$@"; do (nice -n 10 $PY -I check_cert.py $S/$N ${r%-*} ${r#*-} > check_logs/$N.$r.txt 2>&1) & done; wait
$PY -I check_combine.py $N check_logs >> check_logs/CERTIFIED.txt 2>> check_logs/FAILED.txt
