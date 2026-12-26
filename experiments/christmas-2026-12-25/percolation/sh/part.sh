# part.sh NAME segs... : copy the flows of finished segments to the scratch folder
O=/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/percA_cert/$1; mkdir -p $O; cd ~/percA/cert/$1; n=$1; shift; for i in "$@"; do cp -u f.$i.*.bin $O/; done; ls $O | wc -l
