# (1) verify C1, C2 cycles and their rational 3-track lifts; (2) infinite concatenation keeping heights bounded.
from fractions import Fraction as F
from itertools import product
L=(1,-2,1)
a_,b_=114208327604,72057431991
beta=F(b_,a_)
def trans(a,v):
    raw=[x*3**(1-b) for x,b in zip(a,v)]
    d=min(raw); b=tuple(x//d for x in raw)
    assert max(b)<=3
    return b,d,sum(c*x*u for c,x,u in zip(L,a,v))
def run(a,I,cols):
    out=[]
    for v in cols:
        assert (I-v[0]-v[2])%2==0
        b,d,J=trans(a,v); assert (3*I+J)%(2*d)==0
        out.append((a,I,v)); a,I=b,(3*I+J)//(2*d)
    return out,(a,I)
C1=[(1,1,1),(0,1,0),(1,0,1)]
C2=[(0,0,0),(1,1,1),(0,0,1),(1,1,1),(1,1,0)]
for name,C in (('C1',C1),('C2',C2)):
    path,end=run((1,1,1),-4,C)
    assert end==((1,1,1),-4)
    print(name,[(a,I) for a,I,v in path])
    # rational periodic points of T with given parity vector
    n=len(C)
    X=[]
    for i in range(3):
        bits=[v[i] for v in C]; k=sum(bits)
        # x = sum_{j: bit} 3^{k - N(j+1)} 2^j / (2^n - 3^k)
        num=0;N=0
        for j,bt in enumerate(bits):
            N+=bt
            if bt: num+=3**(k-N)*2**j
        X.append(F(num,2**n-3**k))
    print('  tracks x_i(0)=',X,' sum l_i A_i x_i =',X[0]-2*X[1]+X[2])
# infinite concatenation: choose C1 if track-0 height < 0 else C2; record all track heights
def heights_along(nblocks):
    a,I=(1,1,1),-4; h=F(0); mn=mx=F(0)
    lg={1:0,3:1}
    for _ in range(nblocks):
        C=C1 if h<0 else C2
        for v in C:
            b,d,J=trans(a,v); I=(3*I+J)//(2*d); a=b; h+=v[0]-beta
            Hs=[h+lg[a[0]]-lg[x] for x in a]
            mn=min(mn,min(Hs)); mx=max(mx,max(Hs))
            assert I<0
    return float(mn),float(mx),float(mx-mn)
print('band of all track heights over 20000 blocks (min,max,width):',heights_along(20000))
# rigorous bound: boundary h in [3-5beta, 0) when C1 chosen, in [0, 2-3beta) when C2 chosen
lg={1:0,3:1}
def offsets(C):
    a=(1,1,1); h=F(0); offs=[]
    for v in C:
        b,d,J=trans(a,v); a=b; h+=v[0]-beta
        offs+= [h+lg[a[0]]-lg[x] for x in a]
    return min(offs),max(offs)
lo1,hi1=offsets(C1); lo2,hi2=offsets(C2)
mn=min(3-5*beta+lo1, 0+lo2); mx=max(0+hi1, 2-3*beta+hi2)
print('rigorous width bound', float(mx-mn), ' 1+beta=',float(1+beta))
