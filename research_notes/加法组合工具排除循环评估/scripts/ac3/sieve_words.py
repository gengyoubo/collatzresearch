import math
from fractions import Fraction
import numpy as np

L3 = math.log2(3)
def lgbinom(n,k): return (math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1))/math.log(2)

# (A) regime N_w vs D across (S,K) with S = ceil(K log2 3), and hypothetical K
print("(A) log2 N_w vs log2 D for S=ceil(K*log2 3)")
print(" K        S       log2Nw     log2D      log2(Nw/D)   K^2/(3ln2)  (=x_min scale if delta~1/K)")
# continued fraction denominators of log2 3
from decimal import Decimal, getcontext
getcontext().prec=80
x=Decimal(3).ln()/Decimal(2).ln()
cf=[];y=x
for i in range(20):
    a=int(y); cf.append(a); y=1/(y-a)
h0,h1,k0,k1=1,cf[0],0,1
dens=[]
for a in cf[1:]:
    h0,h1=h1,a*h1+h0; k0,k1=k1,a*k1+k0; dens.append((h1,k1))
print(" cf partial quotients:",cf[:16])
Ks=[k for h,k in dens if k>1][:12]+[10**6,10**9,137500000000]
for K in Ks:
    S=math.ceil(K*L3)
    delta=S-K*L3
    lD = K*L3 + math.log2(2**delta-1)
    lN = lgbinom(S-1,K-1)
    # product formula: sum 1/(3x_j) ~ delta*ln2 => harmonic-mean x ~ K/(3 delta ln2)
    xh = K/(3*delta*math.log(2))
    print(f" {K:<12} {S:<13} {lN:10.2f} {lD:10.2f} {lN-lD:10.2f}  x_harm<= {xh:.3g}  K^2={K*K:.3g}  K^2/x_harm={K*K/xh:.3g}")

# (B) level of distribution: counts of words with q | C for divisors q of D vs N/q
def dp_counts(S,K,q):
    # number of words (u_1..u_K), u_i>=1, sum=S, with C=sum 3^{K-1-i} 2^{s_i} mod q; s_0=0, s_i partial sums (i<K)
    # build C by Horner from the end: process i=0..K-1 with term 3^{K-1-i}2^{s_i}
    # state (i, s_i) -> distribution over residues of partial sum
    p3=[pow(3,K-1-i,q) for i in range(K)]
    dist={0:np.zeros(q,dtype=np.int64)}
    dist[0][p3[0]%q]=1  # i=0, s0=0 term
    for i in range(1,K):
        nd={}
        for s,arr in dist.items():
            for u in range(1,S-s-(K-i)+1):  # remaining positions need >=1 each
                t=s+u
                term=(p3[i]*pow(2,t,q))%q
                sh=np.roll(arr,term)
                if t in nd: nd[t]+=sh
                else: nd[t]=sh.copy()
        dist=nd
    tot=np.zeros(q,dtype=np.int64)
    for s,arr in dist.items():
        if s<S: tot+=arr   # last gap u_K=S-s>=1
    return tot

def factor(n):
    f={};d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f

print("\n(B) #{w: q|C(w)} vs N/q for divisors q of D (all words incl. rotations)")
for S,K in [(27,17),(24,15),(30,18),(32,20)]:
    D=2**S-3**K; N=math.comb(S-1,K-1)
    fa=factor(D)
    divs=[1]
    for p,e in fa.items(): divs=[d*p**j for d in divs for j in range(e+1)]
    divs=sorted(divs)
    print(f" (S,K)=({S},{K}) D={D}={fa} N_w={N} N/D={N/D:.3f}")
    for q in divs[1:]:
        if q>3*10**6:
            print(f"   q={q}: skipped (too big for dp)"); continue
        c=dp_counts(S,K,q)
        cnt=int(c[0]);
        # dispersion of all residues
        dev=np.sqrt(((c-N/q)**2).mean())
        print(f"   q={q:<9} #(q|C)={cnt:<8} N/q={N/q:<12.2f} rms dev over residues={dev:.2f} (Poisson sqrt(N/q)={math.sqrt(N/q):.2f})")
