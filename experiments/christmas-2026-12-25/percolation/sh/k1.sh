ps -eo pid,etimes,args | grep "\./subst2_" | grep -v grep | awk "\$2<400{print \$1}" | xargs -r kill; sleep 1; ps -eo pid,etimes,args | grep "\./subst2_" | grep -v grep | cut -c1-70
