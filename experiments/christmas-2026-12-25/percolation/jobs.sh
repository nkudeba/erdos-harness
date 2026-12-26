# all certificate jobs; jobs.sh NAME starts or resumes one of them
cd "/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation"; T="C:/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/percA_tools"
case $1 in
 SU_18_lower) bash chain.sh 1.5e-4 auto SU_18_lower SU lower U_lower.s.txt+UL.txt 0.0012 "$(cat $T/UL_8_0.001.spec)" 1;;
 SU_18_upper) bash chain.sh 1.5e-4 auto SU_18_upper SU upper U_upper.s.txt+UU.txt 0.0012 "$(cat $T/UU_8_0.001.spec)" 1;;
 EU_10_lower) bash chain.sh 1.5e-4 none EU_10_lower EU lower EU_10_lower.txt 0.0008 "0.17:EU_10:8,0.34:EU_10:8,0.5:EU_10:8,0.66:EU_10:8,0.83:EU_10:8,1:EU_10:8" 1;;
 EU_10_upper) bash chain.sh 1.5e-4 none EU_10_upper EU upper EU_10_upper.txt 0.0025 "0.17:EU_10:8,0.34:EU_10:8,0.5:EU_10:8,0.66:EU_10:8,0.83:EU_10:8,1:EU_10:8" 1;;
 SS_12_upper) bash chain.sh 1.5e-4 none SS_12_upper SS upper S12U.s.txt+S12U.txt 0.002 "0.0310:SS_7:0,0.0573:SS_12:8,0.1020:SS_12:8,0.1733:SS_12:8,0.2794:SS_12:8,0.4248:SS_12:8,0.6102:SS_12:8,0.8314:SS_12:8,1.0000:SS_12:8" 1;;
 SS_12_lower) bash chain.sh 1.5e-4 none SS_12_lower SS lower S12L.s.txt+S12L.txt 0.002 "0.0305:SS_7:0,0.0561:SS_12:8,0.0992:SS_12:8,0.1676:SS_12:8,0.2685:SS_12:8,0.4054:SS_12:8,0.5783:SS_12:8,0.7823:SS_12:8,1.0000:SS_12:8" 1;;
 SS_7_lower)  bash chain.sh 1.5e-4 none SS_7_lower SS lower SS_7_lower.txt 0.002 "0.125:SS_7:0,0.25:SS_7:0,0.375:SS_7:0,0.5:SS_7:0,0.625:SS_7:0,0.75:SS_7:0,0.875:SS_7:0,1:SS_7:0" 1;;
esac
