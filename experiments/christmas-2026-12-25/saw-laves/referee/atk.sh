cd ~/refsaw; S=/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/ref-saw; tr -d '\r' < $S/dmg.py > dmg.py; tr -d '\r' < $S/cnt.cpp > cnt.cpp; g++ -O2 -march=native -o cnt cnt.cpp
R=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/saw-laves; cp $R/check_cw.cpp a_cw.cpp; cp $R/check_small.py a_small.py; g++ -O2 -march=native -std=c++17 -o a_cw a_cw.cpp -lpthread
v(){ grep -q ACCEPTED && echo "ACCEPT" || echo reject; }
one(){ # cert-name kind seed extra
 c=$1; l=${c%%-*}; case $l in D33434) F=33434;; D488) F=488;; D31212) F=3cc;; Dkagome) F=3636;; esac; m=full;p=; case $c in *plain) m=plain;p=plain;; esac
 python3 dmg.py $R/certs/$c.cert d.cert $2 $3 $4
 a=$(./chk L/$l.lat d.cert $m 2 2>&1 | v); b=$(./a_cw $R/lattices/$l.txt $F d.cert 2 $p 2>&1 | v); s=-; [ -n "$5" ] && s=$(timeout 300 python3 a_small.py d.cert $R/lattices/$l.txt $l $p 2>&1 | v)
 echo "$c $2 seed=$3 $4: mine $a, check_cw $b, check_small $s"; }
for c in D488-K11-H3-A4-plain D31212-K10-H3-A4; do
 for k in low high swap drop dropstart dup zero nan inf neg code q tail; do for s in 1 2 3; do one $c $k $s; done; done
 for x in 1e-3 1e-5 1e-6 3e-7; do one $c frac 1 $x; done; for s in 1 2 3 4 5 6; do one $c low6 $s; done; done 2>&1 | sort | uniq -c | sort -k2,3 > atk.txt
one D488-K11-H3-A4-plain low 1 "" py >> atk.txt; one D488-K11-H3-A4-plain dropstart 2 "" py >> atk.txt; one D31212-K10-H3-A4 frac 1 1e-5 py >> atk.txt; one D31212-K10-H3-A4 drop 3 "" py >> atk.txt
echo "--- wrong lattice / wrong rules" >> atk.txt
for l in D33344 D33336 D3464 Dkagome square; do echo "D33434 cert on $l: mine $(./chk L/$l.lat $R/certs/D33434-K18-H8-A4.cert full 2 2>&1 | v), check_cw $(./a_cw $R/lattices/$l.txt 33434 $R/certs/D33434-K18-H8-A4.cert 2 2>&1 | v), table renamed honestly $(./a_cw $R/lattices/$l.txt $(case $l in D33344) echo 33344;; D33336) echo 33336;; D3464) echo 3464;; Dkagome) echo 3636;; square) echo 4444;; esac) $R/certs/D33434-K18-H8-A4.cert 2 2>&1 | v)" >> atk.txt; done
for c in D33434-K18-H8-A4 D488-K11-H3-A4 D31212-K10-H3-A4 Dkagome-K16-H5-A4; do l=${c%%-*}; echo "full certificate $c under plain rules: mine $(./chk L/$l.lat $R/certs/$c.cert plain 2 2>&1 | v)" >> atk.txt; done
cat atk.txt; cp atk.txt $S/out_atk.txt
