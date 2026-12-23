# Band-constrained automaton: does a path  I>0 -> (negative segment of length >= Lmin) -> I>0  exist?
import sys
from itertools import product
exec(open('bandbfs.py').read().split("W=float")[0])
def test(W,Lmin,Mneg,Mpos,ngrid=40,extra=400):
    lo,hi=-W/2,W/2
    for j in range(ngrid):
        hinit=lo+W*(j+0.5)/ngrid
        layer=set()
        for a in states:
            hs=[hinit+H for H in Hs(a)]
            if min(hs)>=lo and max(hs)<hi:
                for I in range(1,Mpos+1): layer.add((a,I,0,0,0))
        for t in range(Lmin+extra):
            new=set()
            for (a,I,k,f,c) in layer:
                for (v,b,d,J) in TR[a]:
                    if (I-v[0]-v[2])%2 or (3*I+J)%(2*d): continue
                    I2=(3*I+J)//(2*d)
                    if I2<-Mneg or I2>Mpos: continue
                    k2=k+v[0]; h0=hinit+k2-beta*(t+1)
                    hs=[h0+H for H in Hs(b)]
                    if min(hs)<lo or max(hs)>=hi: continue
                    f2,c2=f,c
                    if f==0 and I2<0: f2,c2=1,1
                    elif f==1 and I2<0: c2=min(c+1,Lmin)
                    elif f==1 and I2==0: c2=c   # zero inside segment (exit point)
                    elif f==1 and I2>0:
                        if c>=Lmin: return (W,Lmin,'found',t+1,round(hinit,3))
                        continue
                    if f==1 and I2==0 and c<Lmin: continue
                    new.add((b,I2,k2,f2,c2 if f2 else 0))
            layer=new
            if not layer: break
    return (W,Lmin,'none')
W=float(sys.argv[1])
for L in [int(x) for x in sys.argv[2:]]:
    print(test(W,L,12,12),flush=True)
