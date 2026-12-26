cd ~/refsaw; S=/mnt/c/Users/nkude/AppData/Local/Temp/claude/s/760684620075/scratchpad/ref-saw; tr -d '\r' < $S/cnt.cpp > cnt.cpp; g++ -O2 -march=native -o cnt cnt.cpp
r(){ echo "$1"; ./cnt L/$1.lat $2 $3; }
( r D33434 1.5e9 2.1535751; r D33344 1.5e9 2.1752522; r D33336 1.5e9 2.2180058 ) > c1.txt & ( r D3464 1.5e9 2.7980406; r Dkagome 1.5e9 2.7993425; r square 1.5e9 2.6920335; r honeycomb 1.5e9 1.8712215 ) > c2.txt & ( r D488 1.5e9 4.5184299; r D4612 1.5e9 4.7146779; r D31212 1.5e9 5.7017833 ) > c3.txt & wait
cat c1.txt c2.txt c3.txt > $S/out_cnt.txt
