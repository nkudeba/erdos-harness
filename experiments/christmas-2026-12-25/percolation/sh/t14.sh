cd ~/percA
for m in lower upper; do timeout 100 env VB=1 TR=1 ./subst2 SU_8 $m 12 .6527036 .3472964 0 2>&1 | grep -a -E "tau|p=" | head -2; done
