# E5: 3x+q integer cycles, ALL windows (p,r), 1<=p<=S, 0<=r<=p : zeros occur only if every prime of q divides Dp=2^p-3^r?
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from core import zvec
from fractions import Fraction as F
from math import gcd
Q=int(sys.argv[1]);LIM=int(sys.argv[2])
def T(n,q): return (3*n+q)//2 if n%2 else n//2
def rad_divides(q,Dp):
    q=abs(q)
    g=gcd(q,abs(Dp))
    while g>1:
        q//=g; g=gcd(q,abs(Dp))
    return q==1
tot=0;zw=0;viol=0;ex=[]
for q in range(-Q,Q+1):
    if q%2==0 or q%3==0: continue
    seen=set()
    for n0 in range(1,LIM,2):
        n=n0;path=[n0];ok=False
        for _ in range(3000):
            n=T(n,q)
            if n<=0 or n>10**15 or n<n0: break
            if n==n0: ok=True;break
            path.append(n)
        if not ok or gcd(n0,abs(q))!=1: continue
        w=[x%2 for x in path];S=len(w);K=sum(w)
        if S>60: continue
        xs=[F(x,q) for x in path]
        for p in range(1,S+1):
            for r in range(0,p+1):
                Dp=2**p-3**r
                if Dp==0: continue
                rr=zvec(xs,w,3,p,r); nz=sum(1 for d in rr if d['z']==0); tot+=1
                if nz:
                    zw+=1
                    N=abs(S*r-p*K)
                    if not rad_divides(q,Dp): viol+=1
                    if len(ex)<40 and abs(q)>1: ex.append((q,n0,S,K,p,r,Dp,N,nz,S*r==p*K))
print("cycle-window pairs:",tot," with zeros:",zw," zeros where rad(q) does not divide Dp:",viol)
print("examples |q|>1 (q,n0,S,K,p,r,Dp,N=|Sr-pK|,#zeros,proportional):")
for e in ex: print("  ",e)
