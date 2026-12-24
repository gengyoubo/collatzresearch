import random, math
from math import gcd
PR=[p for p in range(2,98) if all(p%q for q in range(2,int(p**.5)+1))]
def smooth(n,P=97):
    n=abs(n)
    if n==0: return False
    for p in PR:
        while n%p==0: n//=p
    return n==1
random.seed(1)
def cyc_from_word(us):
    K=len(us); m=sum(us); D=2**m-3**K
    Cs=[]
    for r in range(K):
        w=us[r:]+us[:r]
        C=0; U=0
        for i in range(K):
            C+=3**(K-1-i)*2**U; U+=w[i]
        Cs.append(C)
    return D,Cs
stats=[]
for K in [5,8,12,20,30,40]:
    tot=0;sm=0;bp=0;n=0
    for t in range(200):
        m=math.ceil(K*math.log2(3))+random.randint(0,3)
        # random composition of m into K positive parts
        cuts=sorted(random.sample(range(1,m),K-1)); parts=[b-a for a,b in zip([0]+cuts,cuts+[m])]
        D,Cs=cyc_from_word(parts)
        g=D
        for C in Cs: g=gcd(g,C)
        d=D//g; xs=[C//g for C in Cs]  # integer cycle of 3x+d (sign of d may be negative)
        s=[smooth(x) for x in xs]
        tot+=K; sm+=sum(s); bp+=sum(1 for i in range(K) if s[i] and s[(i+1)%K]); n+=1
    print(K, 'elements',tot,'smooth',sm,'smoothpairs',bp)
# Dickman rho
def rho(u,h=1e-4):
    N=int(u/h)+1; r=[1.0]*(N+1)
    k=int(1/h)
    for i in range(k+1,N+1):
        # rho'(t)=-rho(t-1)/t ; trapezoid
        t=i*h
        r[i]=r[i-1]-h*0.5*(r[i-1-k]/(t-h)+r[i-k]/t)
    return r[N]
for X in [2**63,2**71,2**80,2**100]:
    u=math.log(X)/math.log(97); print('log2X',round(math.log2(X)),'u',round(u,2),'rho',rho(u))
# Psi via Ennola-type crude formula
ps=[p for p in range(2,98) if all(p%q for q in range(2,int(p**.5)+1))]
for X in [2**71]:
    L=math.log(X); est=L**25/math.factorial(25)/math.prod(math.log(p) for p in ps)
    print('Ennola est Psi(2^71,97)=',est, 'fraction',est/X)
n=19316158377073923834000
print('n-1 mod 3',(n-1)%3,'n mod3',n%3, 'n vs 3*2^71', n/(3*2**71))
a=9591468737351909376; print('97 pair / 3', a/3, 'log2', math.log2(a/3))
