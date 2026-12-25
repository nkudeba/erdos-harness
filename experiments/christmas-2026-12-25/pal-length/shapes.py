"""Shapes of extremal words of length 6b: compress maximal runs of period 6 (length >= 14)."""
import sys,re
from extremal import extremal,pl
def comp(w):
    out="";i=0
    while i<len(w):
        j=i+6
        while j<len(w) and w[j]==w[j-6]: j+=1
        if j-i>=14:
            k=(j-i)//6; out+=f"({w[i:i+6]})^{k}"; i+=6*k
        else: out+=w[i]; i+=1
    return out
if __name__=="__main__":
  for b in map(int,sys.argv[1:]):
      E=extremal(6*b,2*b+1); print(b,len(E))
      for w in sorted(E): print("  ",comp(w), "" )
