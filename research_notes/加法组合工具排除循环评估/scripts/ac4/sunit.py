from fractions import Fraction as F
from math import gcd, log
import random
from sympy import factorint
def orbit(a,c,x0):
    xs=[];us=[];x=x0
    while True:
        xs.append(x); y=a*x+c; u=0
        while y%2==0: y//=2;u+=1
        us.append(u); x=y
        if x==x0: break
        if len(xs)>500: return None
    return xs,us
def rad(n):
    r=1
    for p in factorint(abs(n)): r*=p
    return r
cyc=[(3,1,1),(3,-1,5),(3,-1,17),(5,1,1),(5,1,3),(5,1,13),(5,1,17),(181,1,27),(181,1,35),(3,13,131),(3,5,187),(3,5,347),(3,-1,1)]
print("== real cycles: product identity, residue balance, S size, pair-abc quality")
for a,c,x0 in cyc:
    r=orbit(a,c,x0)
    if r is None: print(a,c,x0,"no cycle");continue
    xs,us=r;K=len(xs);S=sum(us)
    lhs=1;rhs=2**S
    for x in xs: lhs*=a*x+c; rhs*=x
    primes=set()
    for x in xs: primes|=set(factorint(abs(x)))
    primes|=set(factorint(abs(c)))|{2,a and 3}
    # balance: for each odd p not dividing a*c: sum v_p(x)=sum v_p(ax+c)
    ok=True
    for p in primes:
        if p in (2,): continue
        def v(n):
            n=abs(n);k=0
            while n%p==0: n//=p;k+=1
            return k
        if sum(v(x) for x in xs)!=sum(v(a*x+c) for x in xs): ok=False
    qs=[]
    for j in range(K):
        A=a*xs[j];B=c;Cc=A+B;g=gcd(gcd(A,B),Cc)
        A//=g;B//=g;Cc//=g
        m=max(abs(A),abs(B),abs(Cc))
        qs.append(log(m)/log(rad(A*B*Cc)) if rad(A*B*Cc)>1 else float('nan'))
    print(f"{a}x{c:+d} min{min(xs,key=abs)} K={K} S={S} prod_ok={lhs==rhs} balance_ok={ok} |S_X|={len(primes)} maxq={max(qs):.3f}")
print("== rational cycles of 3x+1 for random words: identity is formal")
random.seed(1)
bad=0;tot=0
for t in range(2000):
    K=random.randint(2,12)
    us=[random.randint(1,3) for _ in range(K)]
    S=sum(us);D=2**S-3**K
    if D==0: continue
    # rational cycle x_j
    s=[0]
    for u in us[:-1]: s.append(s[-1]+u)
    C=sum(3**(K-1-i)*2**s[i] for i in range(K))
    x=F(C,D); xs=[x]
    for j in range(K):
        y=(3*xs[-1]+1)/2**us[j]; xs.append(y)
    tot+=1
    if xs[-1]!=xs[0]: bad+=1;continue
    xs=xs[:-1]
    P=1;Q=2**S
    for z in xs: P*=3*z+1; Q*=z
    if P!=Q: bad+=1
print("words",tot,"failures of closure/product identity",bad)
