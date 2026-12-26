# chain.sh RESERVE KEEP NAME ...make_cert args : first pass if needed, rebalance, repair rounds, exact check, log.  Restartable at any point.
H="/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation"; cd "$H"; R=$1; K=$2; shift 2; N=$1; PY=/c/Users/nkude/AppData/Local/Programs/Python/Python311/python
L=/tmp/mc_$N.txt; S=C:/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/percA_cert; W="C:/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/percA_tools/w.sh"
mc(){ nice -n 10 python make_cert.py "$@" >> $L 2>&1; }
mkdir -p cert/$N; while bash $W ps.sh 2>/dev/null | grep -q "subst2_${N}_" || { sleep 4; bash $W ps.sh 2>/dev/null | grep -q "subst2_${N}_"; }; do sleep 10; done; sleep 5
if [ ! -f cert/$N/stage ]; then
  if mc "$@"; then echo ok > cert/$N/stage; else echo reb > cert/$N/stage; REB=$R KEEP=$K mc "$@" && echo ok > cert/$N/stage; fi
fi
for i in 1 2 3 4; do
  # REB=0 with FIX leaves rows alone where the slack is positive and only repairs failures; missing segments are recomputed first
  [ "$(cat cert/$N/stage)" = ok ] && break
  if RESUME=1 mc "$@"; then echo ok > cert/$N/stage; break; fi
  REB=$R FIX=1 mc "$@" && echo ok > cert/$N/stage
done
[ "$(cat cert/$N/stage)" = ok ] || { echo "$N not feasible $(date)" >> check_logs/FAILED.txt; exit 1; }
bash $W fetch.sh $N >> $L 2>&1; (date; nice -n 10 $PY -I check_cert.py $S/$N; date) > check_logs/$N.txt 2>&1; grep -a CERTIFIED check_logs/$N.txt >> check_logs/CERTIFIED.txt
