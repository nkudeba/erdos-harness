cd ~/percA/log; for f in "$@"; do echo "== $f"; tail -n 3 $f | cut -c1-110; done; ls -la --time-sort=yes 2>/dev/null | head -8
