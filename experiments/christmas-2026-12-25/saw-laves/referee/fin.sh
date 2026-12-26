cd ~/refsaw; S=/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/ref-saw; free -g | sed -n 2p; ls
for f in cnt.cpp irb.cpp; do tr -d '\r' < $S/$f > $f; done; g++ -O2 -march=native -o cnt cnt.cpp; g++ -O2 -march=native -std=c++17 -o irb irb.cpp -lpthread 2>&1 | grep error
r(){ echo "$1"; timeout 100 ./cnt L/$1.lat 1e8 $2; }
( r D33434 2.1535751; r D33344 2.1752522; r D33336 2.2180058 ) > c1.txt & ( r D3464 2.7980406; r Dkagome 2.7993425; r square 2.6920335; r honeycomb 1.8712215 ) > c2.txt & ( r D488 4.5184299; r D4612 4.7146779; r D31212 5.7017833 ) > c3.txt & wait
cat c1.txt c2.txt c3.txt > $S/out_cnt.txt; date; grep -E "^[A-Zsh]|n=" $S/out_cnt.txt
