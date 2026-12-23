# Integer cycles of 3x+q (q odd, coprime to 3, |q|<=Q): in x-units (x=n/q) test hypotheses and Z/S.
import sys; sys.path.insert(0,"C:/Users/gengy/AppData/Local/Temp/claude/s/282334157074/scratchpad/caseA")
import sys
from fractions import Fraction as F
from math import gcd
from search import partners, test
Q=int(sys.argv[1]); LIM=int(sys.argv[2])
def T(n,q): return (3*n+q)//2 if n%2 else n//2
rows=[]
for q in range(-Q,Q+1):
    if q%2==0 or q%3==0: continue
    seen=set()
    for n0 in range(1,LIM,2):
        n=n0; path=[n0]; ok=False
        for _ in range(3000):
            n=T(n,q)
            if n<=0 or n>10**15: break
            if n==n0: ok=True;break
            if n<n0: break
            path.append(n)
        if not ok or gcd(n0,abs(q))!=1: continue
        w=[x%2 for x in path]
        if q<0: pass
        S=len(w);K=sum(w)
        if S>200: continue
        xs=[F(x,q) for x in path]   # rational 3x+1 cycle (x-units); for q<0 x<0
        g=gcd(S,K);a,b=S//g,K//g
        # skip trivial-type: |q|-multiples of trivial cycle (word 01/10 of 3x+1 scaled) excluded only if b_w=1 & q=1
        for p,qp in partners(a,b):
            Z,Sm,tl,alt,zs,Is=test(w,p,qp,xs)
            Iq=[I*q for I in Is]
            rows.append((q,n0,S,K,(p,qp),tl,alt,Z,Sm,sum(1 for z in zs if z==0)))
from collections import Counter
c=Counter((r[0]>0,r[5],r[6],r[7],r[8]) for r in rows)
print("cycles x partners:",len(rows))
for k,v in sorted(c.items()): print(" q>0=%d twolayer=%d a<1=%d Z=%d S=%d: %d"%(*map(int,k),v))
print("integer cycles with a zero:")
for r in rows:
    if r[7]: print("  q=%d n0=%d S=%d K=%d win=%s twolayer=%d a<1=%d #zeros=%d S=%d"%(r[0],r[1],r[2],r[3],r[4],r[5],r[6],r[9],r[8]))
print("counterexamples (q>0, twolayer, a<1, no Z, no S):")
for r in rows:
    if r[0]>0 and r[5] and r[6] and not r[7] and not r[8]: print("  ",r)
