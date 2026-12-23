"""Task 3: exact structure of P | C and P^2 | C.
Identity: 3C = 3^{2r} A - 2 P 3^r A1,  A = sum_j eps_j 2^{s_j} 3^{-j} (eps=-1 for j<n1, +1 for j>=n1), A1 = sum_{j<n1} 2^{s_j}3^{-j}.
theta (gcd(p,r)=1): theta = 2^x 3^y mod P with x r + y p = 1  =>  2 = theta^r, 3 = theta^p (mod P).
With sigma_j = ceil(j p / r) (Christoffel positions) and h_j = s_j - sigma_j:  A = sum eps_j 2^{h_j} theta^{k_j}, k_j = r sigma_j - p j in [0,r)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random, pickle, math
from fractions import Fraction as F
from collections import Counter
from hlib import BC, ones
from mitm import halves
random.seed(7)
def egcd(a,b):
    if b==0: return a,1,0
    g,x,y=egcd(b,a%b); return g,y,x-(a//b)*y
def AA(w,p):
    s=ones(w); n1=sum(w[:p])
    A=sum((1 if j>=n1 else -1)*F(2**s[j],3**j) for j in range(len(s)))
    A1=sum(F(2**s[j],3**j) for j in range(min(n1,len(s))))
    return A,A1
# 1. identity on random words
bad=0
for _ in range(3000):
    p=random.randint(2,20); r=random.randint(1,p+1)
    w=[random.randint(0,1) for _ in range(2*p)]
    B,C=BC(w,p,r); P=2**p-3**r; A,A1=AA(w,p)
    if 3*C != 3**(2*r)*A - 2*P*3**r*A1: bad+=1
print("identity 3C=3^{2r}A-2P3^rA1: failures in 3000 random:",bad)
# 2. theta form mod P, and E2 <=> (P|A and 3^r (A/P) == 2 A1 mod P)
def modP(fr,M): return fr.numerator*pow(fr.denominator,-1,M)%M
for p,r in [(5,3),(8,5),(11,7),(13,8),(16,10),(19,12)]:
    P=2**p-3**r; M=abs(P)
    g,x,y=egcd(r,p)
    if g!=1:
        print(f"({p},{r}) gcd(p,r)={g}: theta form not applicable"); continue
    th=pow(2,x,M)*pow(3,y,M)%M
    assert pow(th,r,M)==2%M and pow(th,p,M)==3%M
    bad1=bad2=0; n=0
    for _ in range(2000):
        w=[random.randint(0,1) for _ in range(2*p)]
        s=ones(w); n1=sum(w[:p]); A,A1=AA(w,p)
        sig=[-((-j*p)//r) for j in range(len(s))]
        lhs=sum((1 if j>=n1 else -1)*pow(2,s[j]-sig[j],M)*pow(th,r*sig[j]-p*j,M) for j in range(len(s)))%M
        if lhs!=modP(A,M): bad1+=1
        B,C=BC(w,p,r)
        e2=(C.numerator % (P*P)==0)
        a_num=A*3**(len(s)) # integer
        crit = (modP(A,M)==0) and ((3**r*modP(A/P if True else A, M*1) if False else None) is None)
        # second-order criterion done exactly with rationals:
        if A.numerator % M==0:
            crit = modP(F(3**r)*A/P - 2*A1, M)==0
        else: crit=False
        if crit!=e2: bad2+=1
        n+=1
    print(f"({p},{r}) theta={th}: theta-form mismatches {bad1}/{n}; E2-criterion mismatches {bad2}/{n}")
# 2b. exhaustive criterion check for small windows, and on all known divisible words
import itertools
def crit(w,p,r):
    P=2**p-3**r; M=abs(P); A,A1=AA(w,p)
    if A.numerator % M: return False
    return modP(F(3**r)*A/P-2*A1,M)==0
for p,r in [(5,3),(8,5)]:
    bad=0
    for w in itertools.product([0,1],repeat=2*p):
        w=list(w); B,C=BC(w,p,r)
        if crit(w,p,r)!=(C.numerator%((2**p-3**r)**2)==0): bad+=1
    print(f"exhaustive ({p},{r}): criterion mismatches {bad}/{4**p}")
for p,r in [(11,7),(16,10),(19,12)]:
    _,_,_,B,res,_=pickle.load(open(f'div_{p}_{r}.pkl','rb'))
    print(f"({p},{r}) all {len(res)} divisible words satisfy criterion:",all(crit(w,p,r) for w in res))
# 3. counts of P|C vs P^2|C (exact, via half-word convolution), per window
for p,r in [(5,3),(8,5),(11,7),(13,8),(16,10),(19,12)]:
    P=2**p-3**r; M=abs(P)
    cs,ns=halves(p)
    K1=(3**r*(3**r-2**(p+1)))%M; K2=(-(2**p)*pow(3,2*r,M))%M; i3=pow(3,-1,M)
    f=Counter((K1*c)%M for c in cs)
    pw=[pow(i3,k,M) for k in range(p+1)]
    g=Counter((K2*pw[n]*c)%M for c,n in zip(cs,ns))
    n1=sum(f[v]*g[v] for v in f)
    _,_,_,B,res,_=pickle.load(open(f'div_{p}_{r}.pkl','rb'))
    print(f"({p},{r}) |P|={M}: #(P|C)={n1}  4^p/|P|={4**p/M:.1f}  #(P^2|C)={len(res)}  ratio={len(res)/n1:.3e} vs 1/|P|={1/M:.3e}; doubled-periodic words with N(u)=r: {math.comb(p,r)}")
