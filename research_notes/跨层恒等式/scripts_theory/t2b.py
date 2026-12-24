import random, itertools
from fractions import Fraction as Fr
from math import gcd, floor

def cnum(w):
    K=sum(w);N=0;c=0
    for t,b in enumerate(w):
        if b: c+=2**t*3**(K-1-N); N+=1
    return c
def Ns(w):
    N=[0]
    for b in w: N.append(N[-1]+b)
    return N

def orbit(w):
    S=len(w);K=sum(w);D=2**S-3**K;c=[cnum(w[t:]+w[:t]) for t in range(S)]
    return S,K,D,c
def lifts(w):
    S,K,D,c=orbit(w);x=[Fr(ci,D) for ci in c]
    n=[]
    for t in range(S):
        r3=(c[t]*pow(D,-1,3))%3; r=[q for q in range(6) if q%2==w[t] and q%3==r3][0]
        k=round((x[t]-r)/6); n.append(r+6*k)
    return S,K,D,c,x,n
bad={'G':0,'par':0,'Urec':0,'R23':0,'star':0};cnt=0;intc=0
random.seed(2)
for S in range(2,15):
  for K in range(1,S):
    D=2**S-3**K
    if D<=0: continue
    for bits in itertools.combinations(range(S),K):
        w=[0]*S
        for p in bits:w[p]=1
        S_,K_,D,c,x,n=lifts(w);N=Ns(w)
        G=gcd(D,c[0]);Q=D//G
        e=[(3**w[t]*n[t]+w[t]-2*n[(t+1)%S]) for t in range(S)]
        assert all(v%6==0 for v in e); e=[v//6 for v in e]
        U=[Q*(n[t]-x[t])/6 for t in range(S)]
        assert all(u.denominator==1 for u in U); U=[int(u) for u in U]
        E=sum(e[t]*2**t*3**(K-N[t+1]) for t in range(S))
        if gcd(D,E)!=G: bad['G']+=1
        if any((U[t]-e[t])%2 for t in range(S)): bad['par']+=1
        # R2,R3
        R2=(-c[0]*pow(3**K,-1,2**S))%2**S; R3=(c[0]*pow(2**S,-1,3**K))%3**K
        if c[0]<D*3**K and c[0]<D*2**S:
            if (R2==R3)!=(c[0]%D==0): bad['R23']+=1
        m2=(D*R2-c[0]); m3=(D*R3-c[0])
        if m2%(G*2**S) or m3%(G*3**K): bad['star']+=1
        else:
            m2//=G*2**S; m3//=G*3**K
            if not(0<=m2<Q and 0<=m3<Q):
                bad['star']+=1
                if bad['star']<12: print(w,D,G,Q,m2,m3,float(x[0]),2**S,3**K)
        cnt+=1; intc+= c[0]%D==0
print(cnt,'words',intc,'integer',bad)
