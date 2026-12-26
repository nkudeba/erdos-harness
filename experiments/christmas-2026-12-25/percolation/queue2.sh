# one slot, in this order; every step is restartable and is skipped when its verdict exists
cd "/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation"
until grep -aq "SS lower\|SS_7_lower" check_logs/CERTIFIED.txt check_logs/FAILED.txt 2>/dev/null || grep -aq Error check_logs/SS_7_lower.txt 2>/dev/null; do sleep 4; done
grep -aq "EU lower" check_logs/CERTIFIED.txt || bash jobs.sh EU_10_lower
grep -aq "EU upper" check_logs/CERTIFIED.txt || bash jobs2.sh EU_6a_upper
bash jobs.sh EU_10_upper
