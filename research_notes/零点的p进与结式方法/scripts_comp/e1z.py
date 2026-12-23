# details of zeros on the integer cycles with zeros: x_t, E, (e1,e2), recompute x*_W from the word alone
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from core import partners,zvec,find_cycles
from fractions import Fraction as F
from math import gcd
def xstar(W,m,p,qp):
    B=0;N=0;B1=N1=None
    for k,b in enumerate(W):
        if k==p: B1,N1=B,N
        B=(m*B if b else B)+(2**k if b else 0); N+=b
    Dp=2**p-m**qp
    return (2**(p+1)*F(m)**(qp-N1)*B1-F(m)**(2*qp-N)*B)/Dp**2, N1-qp, N-2*qp
for m,c,n0 in [(3,1,1),(3,-1,17),(5,1,1)]:
    cyc=[cy for cy in find_cycles(m,c,40) if cy[0]==n0][0]
    w=[x&1 for x in cyc];S=len(w);K=sum(w);xs=[c*x for x in cyc]
    g=gcd(S,K)
    for p,qp in partners(S//g,K//g):
        r=zvec(xs,w,m,p,qp)
        print("m=%d c=%+d cycle(n)=%s word=%s window(%d,%d) I=%s"%(m,c,cyc,''.join(map(str,w)),p,qp,[int(d['I']) for d in r]))
        for t in range(S):
            if r[t]['z']==0:
                W=[w[(t+i)%S] for i in range(2*p)]
                xs_,e1,e2=xstar(W,m,p,qp)
                print("   zero t=%d x_t=%d  x*_W=%s  E=%d e1=%d e2=%d  W=%s"%(t,xs[t],xs_,r[t]['E'],e1,e2,''.join(map(str,W))))
