# Exact BFS of the band-constrained negative (A,I) automaton.
# Layer t state: (A, I, k0) with track-0 height h0 = k0 + h_init - beta*t ; track heights h0 + H_i, H_i = log3 A0 - log3 A_i.
# Constraint: all track heights inside window [-W/2, W/2).  I in [-M,-1].
import sys
from itertools import product
L=(1,-2,1)
a_,b_=114208327604,72057431991
beta=b_/a_
def trans(a,v):
    raw=[x*3**(1-b) for x,b in zip(a,v)]
    d=min(raw); b=tuple(x//d for x in raw)
    if max(b)>3: return None
    return b,d,sum(c*x*u for c,x,u in zip(L,a,v))
TR={}
states=[a for a in product((1,3),repeat=3) if min(a)==1]
for a in states:
    TR[a]=[(v,)+trans(a,v) for v in product((0,1),repeat=3) if trans(a,v)]
lg3={1:0,3:1}
def Hs(a): return [lg3[a[0]]-lg3[x] for x in a]
def survive(W,M,hinit,steps,start=None):
    lo,hi=-W/2,W/2
    layer=set()
    for a in states:
        hs=[hinit+H for H in Hs(a)]
        if min(hs)>=lo and max(hs)<hi:
            for I in range(-M,0): layer.add((a,I,0))
    for t in range(steps):
        new=set()
        for (a,I,k) in layer:
            for (v,b,d,J) in TR[a]:
                if (I-v[0]-v[2])%2 or (3*I+J)%(2*d): continue
                I2=(3*I+J)//(2*d)
                if not (-M<=I2<=-1): continue
                k2=k+v[0]
                h0=hinit+k2-beta*(t+1)
                hs=[h0+H for H in Hs(b)]
                if min(hs)<lo or max(hs)>=hi: continue
                new.add((b,I2,k2))
        layer=new
        if not layer: return t+1
    return steps
W=float(sys.argv[1]); M=int(sys.argv[2]); steps=int(sys.argv[3])
best=0
res=[]
for j in range(60):
    hinit=-W/2+W*(j+0.5)/60
    s=survive(W,M,hinit,steps)
    res.append(s); best=max(best,s)
print('W',W,'M',M,'max survival',best,'distribution',sorted(res)[-10:])
