# report flow files that are empty or end in a block of zero bytes (damage from a power cut)
cd ~/percA/cert/$1 || exit 1
for f in f*; do s=$(stat -c %s "$f"); t=$(tail -c 65536 "$f" | tr -d '\0' | wc -c); [ "$t" -eq 0 ] && echo "ZERO $f $s"; done
ls | wc -l; du -sh .; ls -l --time-style=+%H:%M:%S | awk '{print $6}' | sort | tail -1
