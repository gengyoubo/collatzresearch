from fractions import Fraction as F
from math import gcd
from itertools import product
def T(a,c,x): return x//2 if x%2==0 else a*x+c
# (1) parity-vector map mod 2^n is a bijection for each odd (a,c)
def parvec(a,c,x,n):
    v=0
    for i in range(n):
        b=x&1; v|=b<<i; x=(a*x+c)//2 if b else x//2   # exact on Z, low bits fine
    return v
for (a,c) in [(3,1),(3,-1),(3,5),(3,13),(5,1),(181,1),(3,9)]:
    n=12; ok=len({parvec(a,c,x,n) for x in range(2**n)})==2**n
    print("bijection mod 2^12",(a,c),ok)
# (2) Artin-Mazur on Z_2 / Q: every length-n parity word -> unique rational periodic point; count integral ones
def fixed(a,c,word):  # word of parities, map T with shortcut x->(ax+c)/2 for odd; returns rational x with T^n x = x
    # x -> alpha x + beta composition
    al,be=F(1),F(0)
    for b in word:
        al,be=(al*F(a,2),(be*a+c)/2) if b else (al/2,be/2)
    return be/(1-al)
for (a,c) in [(3,1),(3,-1),(3,5),(3,13),(5,1)]:
    out=[]
    for n in range(1,15):
        pts=[fixed(a,c,w) for w in product([0,1],repeat=n)]
        # verify parity consistency in Z_2 (denominators odd)
        assert all(p.denominator%2==1 for p in pts)
        out.append(sum(1 for p in pts if p.denominator==1 and p!=0))
    print("integral periodic pts (n=1..14)",(a,c),out)
# scaling conjugacy: fixed points for c equal c * fixed points for 1
w=(1,1,0,1,0,0,1,0)
print("scaling check",fixed(3,5,w)==5*fixed(3,1,w), fixed(3,-1,w)==-fixed(3,1,w))
# (3) mod-D translation: affine return map mod D is x -> x + c*C*2^{-S}; eigenvalue-1 multiplicity of permutation = gcd(D, cC)
def CDw(a,u):
    K=len(u); S=sum(u); s=0; C=0
    for i in range(K):
        C+=a**(K-1-i)*2**s; s+=u[i]
    return C,2**S-a**K
for name,a,c,u in [("3x-1 {5,7}",3,-1,(1,2)),("5x+1 {13,33,83}",5,1,(1,1,5)),("181x+1 {27,611}",181,1,(3,12)),("3x+1 test w=(1,1,1,1,4)",3,1,(1,1,1,1,4)),("3x+13 w=(1,1,1,1,4)",3,13,(1,1,1,1,4))]:
    C,D=CDw(a,u); m=gcd(abs(D),abs(c*C))
    print(name,"D=",D,"mult(eig 1)=",m,"of",abs(D),"cycle" if m==abs(D) else "no")
# (4) Koopman invariant functions: number of basins (attractors) seen from [1,N]
def attractor(a,c,x,lim=10**7):
    seen={}
    while x not in seen:
        seen[x]=1; x=T(a,c,x)
        if abs(x)>lim: return None
    cyc=[x]; y=T(a,c,x)
    while y!=x: cyc.append(y); y=T(a,c,y)
    return min(cyc)
for (a,c) in [(3,1),(3,5),(3,13),(5,1),(3,-1)]:
    bas={}
    for x in range(1,20001):
        x0=x if c>0 else -x
        r=attractor(a,c,x0)
        bas[r]=bas.get(r,0)+1
    print("basins",(a,c),sorted(bas.items(),key=lambda t:(t[0] is None, t[0] if t[0] is not None else 0)))
