p=r'C:\Users\nkude\workspace\erdos\erdos-harness\experiments\christmas-2026-12-25\saw-laves\REFEREE.md'
s=open(p,encoding='utf-8').read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:60]); s=s.replace(a,b)
r('19:14 to 19:39 and 20:15 to 20:30','19:14 to 19:39 and 20:15 to 20:25')
r('What is weak is the write-up (the certificate format is missing) and the source of the published values (a thesis table, not Alm\'s paper).',
  'The weakest point is the source of the published values (a thesis table, not Alm\'s paper). The two lower bounds that beat the published ones hold as well.')
r('Interest: **2 of 3** (eight apparently new rigorous bounds with checkable certificates; the method is known, the gain is 0.7 to 1.6%).',
  'Interest: **1 of 3** (eight apparently new rigorous bounds with checkable certificates, but the method is known and the gain is 0.5 to 1.6%).')
a=s.index('1. **The certificate format'); b=s.index('2. **The published values'); c=s.index('3. **"The least X"')
fmt='''2. **The certificate format was missing** from the version I started with (19:13), so nobody could have written a checker from the text. I took it from the parsing lines of
   `check_small.py` and from nothing else. The author has since added a paragraph, and it agrees with my decoder. Two things are still unsaid: the numbering starts at 0 with the
   walks of no steps, and the format of the lattice tables (number of classes; then for each class its degree and, in cyclic order, class and cell shift of each neighbour).
'''
pub=s[b:c].replace('2. **The published','1. **The published').replace("So I am fairly sure of the comparison (about 95%), but someone should look at Alm's paper before it is published.",
  "So I am fairly sure of the comparison (about 95%, a judgement), but someone should look at Alm's paper before this is published.")
s=s[:a]+pub+fmt+s[c:]
r('(two certificates, about 90 damaged copies, both C++ checkers; the Python checker on four of them)','(98 damaged copies of two certificates, both C++ checkers; the Python checker on four of them)')
r('a missing start state, a doubled denominator,','a missing start state, a doubled denominator,')
r('Couronné (arXiv:2211.16146, 2.66235)','Couronné (arXiv:2211.16146, 2.66234)')
r('to the square, cubic, triangular and hexagonal lattices, not to Laves lattices. A failed search proves nothing.',
  'to the square, cubic, triangular and hexagonal lattices, not to Laves lattices.\nThe author also lists two Zenodo records of late 2026 on Archimedean lattices, which I did not open. A failed search proves nothing.')
k=s.index('## Lower bounds from bridges')
s=s[:k]+'''## Lower bounds from bridges (not asked for)

The proof (joining, uniqueness, growth) is right. My own program (`irb.cpp`) counted the irreducible bridges again, and I checked the inequality in exact fractions with my own vector:

| Lattice | Lower bound | N | My counts equal the stored ones | F_N(x) y >= y |
|---|---|---|---|---|
| D(3,4,6,4) deltoidal trihexagonal | 2.6947504 | 25 | yes, all 310 | holds |
| D(3^3,4^2) prismatic pentagonal | 2.1137769 | 34 | yes, all 252 | holds |

I did not check the bound for D(4,6,12), which does not beat the published one.

## Not done

- Table 4.1 of the thesis and Alm's paper were not seen.
- The proof of the theorem of Grimmett, Holroyd and Peres was not read. The plain bounds do not need it.
- The large certificates that are not in the tables (K28 Cairo, K15-H3 triakis and others) were not checked.
- The Python checker was not run again on `certs/`.
- My checker is tested, not formally verified. It shares the rules of the proof with the author's checkers, but no code.

## Files

In `C:\\Users\\nkude\\AppData\\Local\\Temp\\claude\\s\\760684620075\\scratchpad\\ref-saw`: `lat.py` (lattices), `chk.cpp` (checker), `cnt.cpp` (walk counts), `irb.cpp` (bridges), `dmg.py` and `atk.sh` (attacks),
and the outputs `out_small.txt`, `out_big.txt`, `out_atk.txt`, `out_cnt.txt`, `out_walk.txt`, `out_low.txt`. `out_sha.txt` holds the sha256 of the 16 large certificates. That folder is temporary: copy what should be kept.
'''
open(p,'w',encoding='utf-8',newline='\n').write(s)
