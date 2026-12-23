# E3: 3-adic matching depth v3(x - x*_W) = v3(I)-E for integer x; zero <=> I=0.
# (a) distribution of v3(I) for I!=0 ; (b) "levels needed" log3|I| vs observed ; (c) past-residue vs future-residue independence
import sys,random
from collections import Counter
from math import log
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
m=3
def orbit(x,k):
    o=[x]
    for _ in range(k):
        x=(m*x+1)>>1 if x&1 else x>>1; o.append(x)
    return o
def I_at(x,p,qp):
    o=orbit(x,2*p); w=[v&1 for v in o[:2*p]]
    N1=sum(w[:p]);N2=sum(w);e1=N1-qp;e2=N2-2*qp;E=max(0,e1,e2)
    return m**E*x-2*m**(E-e1)*o[p]+m**(E-e2)*o[2*p],E
def v3(n):
    v=0
    while n%3==0: n//=3;v+=1
    return v
random.seed(2)
for p,qp in [(5,3),(8,5),(11,7),(19,12)]:
    Dp=2**p-3**qp;invmu=4**p/Dp**2
    vc=Counter();Ec=Counter();zeros=0;n=0;lv=[]
    for x in range(1,int(16*invmu)):
        I,E=I_at(x,p,qp);n+=1;Ec[E]+=1
        if I==0: zeros+=1;continue
        vc[v3(I)]+=1; lv.append(log(abs(I),3))
    tot=sum(vc.values())
    lv.sort()
    print("win(%d,%d) x<16/mu=%d n=%d zeros=%d  P(v3(I)>=k), k=0..5: %s   median log3|I|=%.2f  E-dist %s"%(p,qp,int(16*invmu),n,zeros,
        ' '.join('%.4f'%(sum(c for v,c in vc.items() if v>=k)/tot) for k in range(6)), lv[len(lv)//2], dict(sorted(Ec.items()))))
# (c) along a long 3x+1 trajectory: past residue (x_t mod 3^j) vs future residue (x*_W mod 3^j) : they are equal iff v3(x-x*)>=j
