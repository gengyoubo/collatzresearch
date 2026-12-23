# Check: every legal finite (A,I) path (integrality + parity) of length lam is realized by integer
# triples X_i (arbitrarily large) following the Terras map T with bits v_i, and I_t = sum l_i A_i X_i(t).
import random
from itertools import product
L=(1,-2,1)
def trans(a,v):
    raw=[x*3**(1-b) for x,b in zip(a,v)]
    d=min(raw); b=tuple(x//d for x in raw)
    if max(b)>3: return None
    return b,d,sum(c*x*u for c,x,u in zip(L,a,v))
def T(x): return (3*x+1)//2 if x%2 else x//2
def bits_class(vs):
    # class mod 2^n of x with parity vector vs under T (Terras): build backwards
    n=len(vs); 
    for c in range(2**n): pass
random.seed(1)
states=[a for a in product((1,3),repeat=3) if min(a)==1]
ok=bad=0
for trial in range(3000):
    a=random.choice(states); I=random.randint(-200,-1); lam=random.randint(1,14)
    path=[]; a0,I0=a,I; good=True
    for t in range(lam):
        opts=[]
        for v in product((0,1),repeat=3):
            r=trans(a,v)
            if not r: continue
            b,d,J=r
            if (I-v[0]-v[2])%2 or (3*I+J)%(2*d): continue
            opts.append((v,b,(3*I+J)//(2*d)))
        if not opts: good=False;break
        v,b,I2=random.choice(opts); path.append(v); a,I=b,I2
    if not good: continue
    # find classes mod 2^lam for each track
    n=lam; cls=[]
    for i in range(3):
        want=[v[i] for v in path]
        for c in range(2**n):
            x=c; s=[]
            for _ in range(n): s.append(x%2); x=T(x)
            if s==want: cls.append(c);break
    A=a0
    r=(I0-(A[0]*cls[0]-2*A[1]*cls[1]+A[2]*cls[2]))
    if r%(2**n)!=0: bad+=1; continue
    # explicit large realization
    k=r//2**n
    big=10**25//2**n
    X=[cls[0]+2**n*big, cls[1]+2**n*big, cls[2]+2**n*big]
    # adjust: need A0 dX0 -2A1 dX1 + A2 dX2 = k (in units 2^n); since gcd=1 solve by brute small
    base=A[0]*X[0]-2*A[1]*X[1]+A[2]*X[2]
    need=(I0-base)//2**n
    sol=None
    for k0 in range(-60,61):
        for k1 in range(-60,61):
            rem=need-A[0]*k0+2*A[1]*k1
            if rem%A[2]==0: sol=(k0,k1,rem//A[2]);break
        if sol:break
    X=[X[i]+2**n*sol[i] for i in range(3)]
    a,I=A,I0
    for v in path:
        assert sum(c*x*y for c,x,y in zip(L,a,X))==I
        assert tuple(x%2 for x in X)==v
        b,d,J=trans(a,v); I=(3*I+J)//(2*d); a=b; X=[T(x) for x in X]
    assert sum(c*x*y for c,x,y in zip(L,a,X))==I
    ok+=1
print('realized',ok,'not realizable',bad)
