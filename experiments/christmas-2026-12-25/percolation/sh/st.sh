cd ~/percA/log; for f in *.txt; do echo "== $f"; grep -v states $f | tail -n ${1:-6}; done; uptime
