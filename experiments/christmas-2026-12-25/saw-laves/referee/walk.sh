cd ~/refsaw; S=/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/ref-saw; : > walk.txt
R=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/saw-laves/certs
for c in D33434-K18-H8-A4 D33344-K20-H8-A4 D33336-K16-H8-A4 D3464-K14-H6-A4 Dkagome-K16-H5-A4 D488-K11-H3-A4 D4612-K9-H3-A4 D31212-K10-H3-A4 honeycomb-K24-H8-A4; do l=${c%%-*}; echo $c >> walk.txt; ./chk L/$l.lat $R/$c.cert full 3 walk 40000 40 7 2>&1 | tail -1 >> walk.txt; done
for c in D33434-K20-H8-A4-plain D31212-K10-H3-A4-plain; do l=${c%%-*}; echo $c >> walk.txt; ./chk L/$l.lat $R/$c.cert plain 3 walk 40000 40 8 2>&1 | tail -1 >> walk.txt; done; cp walk.txt $S/out_walk.txt
