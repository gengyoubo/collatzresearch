# Band-constrained (A,I) automaton, I in [-M,M]: can a path starting at I>0 reach I<0 ?  Also: positive->negative->positive.
import sys
from itertools import product
exec(open('bandbfs.py').read().split("W=float")[0])
def test(W,M,steps,ngrid=80):
    lo,hi=-W/2,W/2
    found={'neg':None,'negpos':None}
    for j in range(ngrid):
        hinit=lo+W*(j+0.5)/ngrid
        layer=set()
        for a in states:
            hs=[hinit+H for H in Hs(a)]
            if min(hs)>=lo and max(hs)<hi:
                for I in range(1,M+1): layer.add((a,I,0,0))   # flag 0: only seen >=0 ; 1: seen negative ; 2: positive again after negative
        for t in range(steps):
            new=set()
            for (a,I,k,f) in layer:
                for (v,b,d,J) in TR[a]:
                    if (I-v[0]-v[2])%2 or (3*I+J)%(2*d): continue
                    I2=(3*I+J)//(2*d)
                    if abs(I2)>M: continue
                    k2=k+v[0]; h0=hinit+k2-beta*(t+1)
                    hs=[h0+H for H in Hs(b)]
                    if min(hs)<lo or max(hs)>=hi: continue
                    f2=f
                    if I2<0 and f==0: f2=1
                    if I2>0 and f==1: f2=2
                    new.add((b,I2,k2,f2))
            layer=new
            if not layer: break
            fl={s[3] for s in layer}
            if 1 in fl and found['neg'] is None: found['neg']=(t+1,round(hinit,3))
            if 2 in fl and found['negpos'] is None: found['negpos']=(t+1,round(hinit,3))
        if found['negpos']: break
    return found
for W in [float(x) for x in sys.argv[1:]]:
    print('W',W,test(W,40,800))
