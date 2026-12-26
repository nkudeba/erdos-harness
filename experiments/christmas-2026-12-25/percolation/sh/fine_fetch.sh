O=/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/percA_cert/$1; for f in ~/percA/cert/${1}_f/*/f.*.*.*.bin; do cp $f $O/; cp $f ~/percA/cert/$1/; done; mkdir -p $O/fine; cp ~/percA/cert/${1}_f/*/f.*.txt $O/fine/; ls $O/fine
cp $O/fine/*.txt ~/percA/cert/$1/
