import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pickle, glob
from fractions import Fraction as F
from collections import Counter
CYC={1:'C1',2:'C1',-1:'C-1',-5:'C-5',-7:'C-5',-10:'C-5'}
x=-17
for _ in range(11):
    CYC[x]='C-17'; x=(3*x+1)//2 if x&1 else x//2
def T(x): return (3*x+1)/2 if x.numerator&1 else x/2
def fate(x,steps):
    # returns first step at which x hits a known integer cycle (or None)
    for k in range(steps):
        if x.denominator==1 and int(x) in CYC: return k,CYC[int(x)]
        if x==0: return k,'0'
        x=T(x)
    return None,None
if __name__ == "__main__":
  for f in sorted(glob.glob('div_*.pkl'), key=lambda s:int(s.split('_')[1])):
      p,r,P,B,res,xs=pickle.load(open(f,'rb'))
      if B==1: continue
      pos=sum(1 for x in xs if x>0); neg=sum(1 for x in xs if x<0); zer=sum(1 for x in xs if x==0)
      integ=sum(1 for x in xs if x.denominator==1)
      fates=Counter()
      for x in xs:
          k,c=fate(x,2*p)
          fates[c if c is None else (c, 'in<=p' if k<=p else 'in>p')]+=1
      ab=sorted(abs(x) for x in xs)
      print(f"(p,r)=({p},{r}) P={P} N={len(xs)} exp={4**p/B:.1f} pos={pos} neg={neg} zero={zer} int={integ} med|x|={float(ab[len(ab)//2]):.3g} max|x|={float(ab[-1]):.3g}")
      print("   fate within 2p steps:", dict(fates))
      if len(xs)<=30: print("   x*:", sorted(xs))
