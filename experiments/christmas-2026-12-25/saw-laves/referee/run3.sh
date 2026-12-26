cd ~/refsaw; R=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/saw-laves
: > small.txt
for f in $(ls $R/certs/*plain.cert) $(ls $R/certs/*.cert | grep -v plain); do c=$(basename $f .cert); l=${c%%-*}; m=full; case $c in *plain) m=plain;; esac; ./chk L/$l.lat $f $m 3 >> small.txt 2>&1; done
cp small.txt /mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/ref-saw/out_small.txt
grep -c ACCEPTED small.txt; grep -B4 REJECTED small.txt; grep -E "states,|ACC" small.txt | sed 's/.*certs.//' 
ls -la ~/sawB/big/*.cert | awk '{print $5,$9}'
