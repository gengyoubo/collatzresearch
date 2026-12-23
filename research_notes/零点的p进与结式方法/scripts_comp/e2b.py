# E2b: distribution of I_t = 3^E z_t for integer x in ranges relative to 1/mu (3x+1 shortcut map, x-units = n)
import sys,random
from collections import Counter
from math import log2
m=3
def orbit(x,k):
    o=[x]
    for _ in range(k):
        x=(m*x+1)>>1 if x&1 else x>>1; o.append(x)
    return o
def I_at(x,p,qp):
    o=orbit(x,2*p); w=[v&1 for v in o[:2*p]]
    N1=sum(w[:p]);N2=sum(w)
    e1=N1-qp;e2=N2-2*qp;E=max(0,e1,e2)
    I=m**E*x-2*m**(E-e1)*o[p]+m**(E-e2)*o[2*p]
    return I,E,(max(0,e1,e2)-min(0,e1,e2)<=1)
random.seed(1)
wins=[(int(a),int(b)) for a,b in (s.split(',') for s in sys.argv[2:])]
NS=int(sys.argv[1])
for p,qp in wins:
    Dp=2**p-m**qp; invmu=4**p/Dp**2
    print("window (%d,%d) Dp=%d log2(1/mu)=%.2f"%(p,qp,Dp,log2(invmu)))
    for c in (0.25,1,4):
        X=int(c*invmu); cnt=Counter(); tlc=Counter(); n=0; absI=[]
        lo=max(1,X//2); hi=max(lo+1,X)
        xs=range(lo,hi) if hi-lo<=NS else (random.randrange(lo,hi) for _ in range(NS))
        for x in xs:
            I,E,tl=I_at(x,p,qp); n+=1
            if abs(I)<=3: cnt[I]+=1
            if tl:
                tlc['n']+=1
                if abs(I)<=3: tlc[I]+=1
            absI.append(abs(I))
        absI.sort()
        print("  x in [%d,%d) n=%d  med|I|=%d  P(I=k) k=-3..3: %s | twolayer n=%d counts %s"%(lo,hi,n,absI[n//2],
            ' '.join('%d:%d'%(k,cnt[k]) for k in range(-3,4)),tlc['n'],' '.join('%d:%d'%(k,tlc[k]) for k in range(-3,4))))
