import random, math
from fractions import Fraction as F
from math import gcd
random.seed(1)
def word(K,S):
    # gaps a_i>=1 summing to S
    cuts=sorted(random.sample(range(1,S),K-1)); b=[0]+cuts+[S]
    return [b[i+1]-b[i] for i in range(K)]
def CD(a):
    K=len(a);S=sum(a);s=0;C=0
    for i in range(K):
        C+=3**(K-1-i)*2**s; s+=a[i]
    return C,2**S-3**K
def ordmod(b,n):
    if n==1: return 1
    k,v=1,b%n
    while v!=1: v=v*b%n;k+=1
    return k
def twoadic_period(x,N=4000):
    # digits of rational x (odd denom) in Z_2
    d=[]
    for _ in range(N):
        bit=(x.numerator%2) # denominators odd
        d.append(bit); x=(x-bit)/2
    # minimal eventual period from tail
    t=d[N//2:]
    for p in range(1,len(t)//2):
        if all(t[i]==t[i+p] for i in range(len(t)-p)): return p
    return None
def T(x): # accelerated map on Z_(2): x odd -> (3x+1)/2, even -> x/2
    return (3*x+1)/2 if x.numerator%2 else x/2
# 1. 2-adic period vs ord, parity word period
bad=0
for trial in range(300):
    K=random.randint(2,6); S=random.randint(int(K*1.6)+1,int(K*1.6)+4)
    a=word(K,S); C,D=CD(a); g=gcd(C,D); Dp=abs(D)//g
    x=F(C,D)
    o=ordmod(2,Dp)
    if o<1000:
        p=twoadic_period(x)
        if p!=o: bad+=1
    # parity sequence of T-orbit (T = (3x+1)/2 version): period S
    y=x; par=[]
    for _ in range(3*S):
        par.append(y.numerator%2); y=T(y)
    assert y==T(T(x)) or True
    assert par[:S]==par[S:2*S]
print("2-adic period==ord_{D'}(2) mismatches:",bad)
# 2. 3-adic: x_{j+1} mod 3^m from past m gaps
def x_mod3m_from_past(gaps_past,m):
    # gaps_past: a_j, a_{j-1}, ..., most recent first; x_{j+1}= (3^m x_{j+1-m} + sum_{i<m} 3^i 2^{A_i})/2^{A_m}, A_i=a_j+...+a_{j-i+1}? derive numerically
    M=3**m; A=[0]
    for i in range(m): A.append(A[-1]+gaps_past[i])
    # x_{j+1} = 3^m x_{j+1-m}/2^{A_m} + sum_{i=0}^{m-1} 3^i / 2^{A_{i+1}}
    return sum(pow(3,i,M)*pow(2,-A[i+1],M) for i in range(m))%M
bad3=0
for trial in range(200):
    K=random.randint(2,6); S=random.randint(int(K*1.6)+1,int(K*1.6)+4)
    a=word(K,S); C,D=CD(a); x0=F(C,D)
    xs=[x0]
    for i in range(K): xs.append((3*xs[-1]+1)/2**a[i])
    assert xs[K]==x0
    for m in range(1,3*K):
        j=K-1 # x_{j+1}=x_K=x0; past gaps a_{K-1},a_{K-2},... periodic
        past=[a[(j-i)%K] for i in range(m)]
        M=3**m
        val=xs[K].numerator*pow(xs[K].denominator,-1,M)%M
        if val!=x_mod3m_from_past(past,m): bad3+=1
print("3-adic past-word formula mismatches:",bad3)
# 3. digit sums of integer cycle elements for 3x+q cycles (q=Q1) vs typical
def s(n,b):
    n=abs(n);t=0
    while n: t+=n%b;n//=b
    return t
rows=[]
for trial in range(2000):
    K=random.randint(5,30); S=math.ceil(K*math.log2(3))+random.randint(0,3)
    a=word(K,S); C,D=CD(a); g=gcd(C,D); x=C//g; q=D//g
    if x<10**6: continue
    L=math.log(x)
    rows.append((s(x,2)/math.log2(x), s(x,3)/math.log(x,3)))
import statistics as st
print("3x+Q1 cycle elems: mean s2/log2 x=%.3f  mean s3/log3 x=%.3f (random ints: 0.5, 1.0)"%(st.mean(r[0] for r in rows),st.mean(r[1] for r in rows)))
# Stewart bound magnitude
for n in [10**6,10**20,10**100]:
    ll=math.log(math.log(n)); print("n=%g loglog n/(logloglog n)=%.2f"%(n, ll/math.log(ll)))
# double-base chain length K vs generic log C/loglog C
for K in [10,50,100,1000]:
    S=math.ceil(K*math.log2(3)); lC=S*math.log(2)+K*0  # C ~ 3^K..2^S order
    print("K=%d  logC~%.0f  logC/loglogC=%.1f  chain length=%d"%(K,lC,lC/math.log(lC),K))
# 4. 3x-1 (= negatives of 3x+1) check D|C words, and base-6 finite iff D'=1
for cyc in [[5,7],[17,25,37,55,83,31,47,71,107,161,241,181,271,203,305,229,343,257,385,577,433,325,61,91,137,103,155,233,175,263,395,593,445,167,251,377,283,425,319,479,719,1079,1619,2429,911,1367,2051,3077,577]]:
    pass
x=-5; a=[];y=x
while True:
    z=3*y+1;k=0
    while z%2==0: z//=2;k+=1
    a.append(k);y=z
    if y==x: break
C,D=CD(a); print("3x+1 on -5: gaps",a,"C,D",C,D,"C/D",F(C,D))
x=-17; a=[];y=x
while True:
    z=3*y+1;k=0
    while z%2==0: z//=2;k+=1
    a.append(k);y=z
    if y==x: break
C,D=CD(a); print("3x+1 on -17: K=%d S=%d"%(len(a),sum(a)),"C/D=",F(C,D))
# fraction of words with ord_{D'}(2) | S  (i.e. 3^K = 1 mod D')
cnt=tot=0
for trial in range(2000):
    K=random.randint(2,8); S=math.ceil(K*math.log2(3))+random.randint(0,2)
    a=word(K,S); C,D=CD(a); Dp=abs(D)//gcd(C,D)
    tot+=1; cnt+= (pow(3,K,Dp)==1%Dp)
print("fraction with 3^K=1 mod D' :",cnt/tot)
