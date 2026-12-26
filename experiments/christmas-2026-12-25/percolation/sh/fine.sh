# fine.sh NAME PATCH m a-b ... : recompute segments with the delta unit 1e-8 into f8_*.  At most as many processes as arguments.
H=/mnt/c/Users/nkude/workspace/erdos/erdos-harness/experiments/christmas-2026-12-25/percolation; cd ~/percA; N=$1; Q=$2; m=$3; shift 3
gcc -O2 -march=native -o subst2f $H/subst2.c -lm || exit 1; mkdir -p cert/${N}_f
for r in "$@"; do ( mkdir -p cert/${N}_f/$r; cp cert/$N/f_$Q.pool cert/${N}_f/$r/f_$Q.pool; for s in ${r//,/ }; do UNIT=1e8 nice -n 10 ./subst2f $Q cert $H/cert/$N/path.txt $s-$s $m cert/${N}_f/$r/f_$Q 1e-3 2>&1 | grep -v states; done ) & done; wait
ls -l cert/${N}_f/*/ | awk '{print $5,$9}' | head -50
