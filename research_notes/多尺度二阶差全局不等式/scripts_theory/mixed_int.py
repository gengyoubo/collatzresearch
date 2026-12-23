# integer-layer multi-scale relation: z^{W+W'}_t = z^W_t + 2*3^{q-N_t(p)} m_{t+p} + 3^{2q-N_t(2p)} z^{W'}_{t+2p}
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ms import *
import random
random.seed(7); bad=0; n=0
for trial in range(40):
    S=random.randint(12,40)
    w=[random.randint(0,1) for _ in range(S)]
    if not (0<sum(w)<S): continue
    c=Cyc(w); X=c.X
    def r(t,p,q): return Fr(3**q,3**c.Nc(t,p))
    def z(p,q,t): return X(t)-2*r(t,p,q)*X(t+p)+r(t,2*p,2*q)*X(t+2*p)
    def m(p,q,pp,qq,s): return X(s)-r(s,p,q)*X(s+p)-r(s,pp,qq)*X(s+pp)+r(s,p+pp,q+qq)*X(s+p+pp)
    for _ in range(5):
        p,pp=random.randint(1,S-1),random.randint(1,S-1); q,qq=random.randint(0,p),random.randint(0,pp)
        for t in range(S):
            n+=1
            lhs=z(p+pp,q+qq,t); rhs=z(p,q,t)+2*r(t,p,q)*m(p,q,pp,qq,t+p)+r(t,2*p,2*q)*z(pp,qq,t+2*p)
            if lhs!=rhs: bad+=1
            # D * each term in Z[1/3]
            for v in (lhs, m(p,q,pp,qq,t)):
                V=v*c.D
                d=V.denominator
                while d%3==0: d//=3
                if d!=1: bad+=1
print('checked',n,'bad',bad)
