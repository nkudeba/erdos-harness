cd ~/refsaw; O=/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/ref-saw/out_big.txt
for f in "$@"; do c=$(basename $f .cert); l=${c%%-*}; m=full; case $c in *plain) m=plain;; esac
 for k in $(seq 120); do a=$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo); [ $a -ge 6 ] && break; sleep 5; done
 [ $a -ge 6 ] || { echo "SKIPPED $c: only $a GB free" >> $O; continue; }
 nice /usr/bin/time -f "  %es %MkB" ./chk L/$l.lat $f $m 3 >> $O 2>&1; done; echo "DONE $(date +%H:%M)" >> $O
