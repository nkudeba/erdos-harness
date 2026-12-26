cd ~/refsaw; cp /mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/ref-saw/* . ; sed -i 's/\r$//' *.py *.cpp 2>/dev/null
R=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/saw-laves
time timeout 500 python3 lat.py $R/lattices L 2>&1
