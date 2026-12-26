# k = 10 certificates: explore, certify, check
cd "/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation"; T="C:/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/percA_tools"
sp(){ python -I -c "print(','.join('%.4f:$1:0'%((i+1)/$2) for i in range($2)))"; }
case $1 in
 SS_7_lower) bash chain.sh 2e-4 none SS_7_lower SS lower SS_7_lower.txt 0.002 "$(sp SS_7 8)" 1;;
 EU_6a_*) m=${1#EU_6a_}; bash $T/w.sh ex1.sh EU_6a_$m EU_6a $m 5 .47 .53 .2839471; bash chain.sh 2e-4 none EU_6a_$m EU $m EU_6a_$m.txt 0.002 "$(sp EU_6a 7)" 1;;
esac
