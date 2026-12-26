# fetch.sh NAME : flows and cert.json to the scratch folder
O=/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/percA_cert; mkdir -p $O; rm -rf $O/$1; mkdir $O/$1; cp ~/percA/cert/$1/f.*.bin $O/$1/; cp /mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation/cert/$1/cert.json $O/$1/; ls $O/$1 | wc -l
