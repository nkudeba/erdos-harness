VERDICT: false
RESULT: s_3 = spar(IP_6) <= 26 < 27 = 3^3. Hence Srinivasan's question has a negative answer: s_{3t} <= 26^t, so
beta = lim s_n^{1/n} <= 26^{1/3} = 2.9625 < 3. (Work in progress: exact value of s_3 and better bounds.)
KEY IDEA: (pending)
PROOF: The following 26-monomial polynomial in (a1,b1,a2,b2,a3,b3) sign-represents IP_6; monomial masks: bit 0=a1,
bit1=b1, bit2=a2, bit3=b2, bit4=a3, bit5=b3. Coefficients {mask: coeff}:
{0: 11, 6: 5, 10: 13, 11: -9, 12: -5, 13: -5, 14: -5, 18: 4, 20: 5, 22: 13, 23: -10, 25: 5, 27: -6, 29: -7, 30: -7,
 37: 10, 44: -4, 46: -8, 47: 10, 48: -8, 50: -12, 51: 10, 55: 6, 56: -7, 60: 6, 63: -4}
Checked in exact integer arithmetic at all 64 points (verify_ptf.py ptf26_small.json): p(z)*IP(z) >= 1 everywhere.
COMPUTATION: greedy.py (random greedy removal with LP), exactify.py, nice_int.py, verify_ptf.py.
STILL MISSING: exact s_3 (lower bound), s_4.
