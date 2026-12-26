cd ~/percA/cert; for d in SU_18_lower SU_18_upper SS_12_upper; do echo $d; cat $d/f.*.txt | cut -c1-60 | grep -a seg; done
