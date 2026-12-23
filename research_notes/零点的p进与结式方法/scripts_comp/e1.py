# E1: integer cycles of m n + c (c=+-1), m odd; zeros of weighted 2nd difference on partner windows
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys
from core import *
from math import gcd
LIM=int(sys.argv[1]); MMAX=int(sys.argv[2])
for m in range(3,MMAX+1,2):
    for c in (1,-1):
        cyc=find_cycles(m,c,LIM)
        for path in cyc:
            w=[x&1 for x in path];S=len(w);K=sum(w)
            if S==1: 
                print("m=%d c=%+d fixed point n=%d (S=1) skip"%(m,c,path[0]));continue
            xs=[c*x for x in path]   # x-units: x=n/c
            g=gcd(S,K);a,b=S//g,K//g
            D=2**S-m**K
            for p,qp in partners(a,b):
                if p>=S and g==1 and p==a: pass
                r=zvec(xs,w,m,p,qp)
                zs=[d['z'] for d in r]; I=[d['I'] for d in r]
                Z=[t for t in range(S) if zs[t]==0]
                sg=[(z>0)-(z<0) for z in zs]
                neg=runs_neg(sg) if any(s<0 for s in sg) else []
                tl=all(d['tl'] for d in r); al=all(d['a']<1 for d in r)
                Dp=2**p-m**qp
                print("m=%d c=%+d n0=%d S=%d K=%d D=%d g=%d win=(%d,%d) Dp=%d |E|=%d pos=%s neg_runs=%s twolayer=%d a<1=%d signs=%s minI=%s"%(
                    m,c,path[0],S,K,D,g,p,qp,Dp,len(Z),Z,neg,tl,al,''.join('+' if s>0 else '-' if s<0 else '0' for s in sg),
                    min((abs(x) for x in I if x!=0),default=None)))
