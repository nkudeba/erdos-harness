cd ~/refsaw; cp /mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/ref-saw/* . ; sed -i 's/\r$//' *.py *.cpp
g++ -O2 -march=native -std=c++17 -o chk chk.cpp -lpthread 2>&1 | grep -E "error|Error" | head -20
R=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/saw-laves
for c in square-K14-H6-A4 D488-K11-H3-A4-plain D4612-K9-H3-A4-plain D33434-K18-H8-A4 honeycomb-K24-H8-A4; do
 l=${c%%-*}; m=full; case $c in *plain) m=plain;; esac
 /usr/bin/time -f "  %es %MkB" ./chk L/$l.lat $R/certs/$c.cert $m 3 2>&1
done
