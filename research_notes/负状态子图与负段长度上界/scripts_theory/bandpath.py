import sys
from itertools import product
exec(open('bandbfs.py').read().split("W=float")[0])
def path(W,M,hinit,steps):
    lo,hi=-W/2,W/2
    layer={}
    for a in states:
        hs=[hinit+H for H in Hs(a)]
        if min(hs)>=lo and max(hs)<hi:
            for I in range(-M,0): layer[(a,I,0)]=None
    layers=[layer]
    for t in range(steps):
        new={}
        for (a,I,k) in layer:
            for (v,b,d,J) in TR[a]:
                if (I-v[0]-v[2])%2 or (3*I+J)%(2*d): continue
                I2=(3*I+J)//(2*d)
                if not (-M<=I2<=-1): continue
                k2=k+v[0]; h0=hinit+k2-beta*(t+1)
                hs=[h0+H for H in Hs(b)]
                if min(hs)<lo or max(hs)>=hi: continue
                new.setdefault((b,I2,k2),((a,I,k),v))
        layer=new; layers.append(layer)
        if not layer: return None
    s=next(iter(layer)); out=[]
    for t in range(steps,0,-1):
        prev,v=layers[t][s]; out.append((prev[0],prev[1],v)); s=prev
    return out[::-1]
W=float(sys.argv[1]); M=int(sys.argv[2])
p=path(W,M,0.0,400)
print(' '.join(f"{''.join(map(str,a)).replace('3','3')}:{I}:{''.join(map(str,v))}" for a,I,v in p[:120]))
tr=[''.join(str(v[i]) for a,I,v in p) for i in range(3)]
for i in range(3): print('track',i,tr[i][:150])
from collections import Counter
print(Counter((a,I) for a,I,v in p).most_common(12))
