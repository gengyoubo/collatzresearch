"""Archimedean form of a zero: exact  x* = (2*3^r*P*A1 - 3^{2r}*A)/(3 P^2),  A = A2 - A1,
A1 = sum_{j<n1} 2^{s_j}3^{-j}, A2 = sum_{j>=n1} 2^{s_j}3^{-j}.  For real positive zeros, A2/A1 = 1 + 2P/3^r - 3P^2 x/(3^{2r}A1).
Compare log2(A2/A1) for real zeros vs (n1,n2)-matched baseline windows of similar n."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import random, math
from fractions import Fraction as F
from hlib import orbit_word, ones, BC
random.seed(11)
def AA(w,p):
    s=ones(w); n1=sum(w[:p])
    A1=sum(F(2**s[j],3**j) for j in range(n1)); A2=sum(F(2**s[j],3**j) for j in range(n1,len(s)))
    return A1,A2
def win(m,p):
    w=[];x=m
    for _ in range(2*p):
        if x==1: return None
        b=x&1; w.append(b); x=(3*x+1)//2 if b else x//2
    return w
Z=[tuple(map(int,l.split()[1:])) for l in open('traj1e8_all.txt') if l.startswith('SZ')]
bad=0; zr=[]; br=[]
for n,p,r in Z:
    w=orbit_word(n,2*p); P=2**p-3**r; A1,A2=AA(w,p)
    if A1==0 or A2==0: continue
    x=F(2*3**r*P*A1-3**(2*r)*(A2-A1),3*P*P)
    if x!=n: bad+=1
    zr.append(abs(math.log2(A2/A1)))
    n1,n2=sum(w[:p]),sum(w[p:])
    got=0
    for _ in range(3000):
        m=random.randint(max(2,n//2),2*n); v=win(m,p)
        if v and sum(v[:p])==n1 and sum(v[p:])==n2:
            B1,B2=AA(v,p)
            if B1 and B2: br.append(abs(math.log2(B2/B1))); got+=1
            if got==10: break
zr.sort(); br.sort()
q=lambda a,f: a[int(f*(len(a)-1))]
print("formula x*=... failures:",bad,"of",len(zr))
print("|log2(A2/A1)| zeros  quantiles 10/50/90%:",[round(q(zr,f),3) for f in (.1,.5,.9)])
print("|log2(A2/A1)| matched baseline         :",[round(q(br,f),3) for f in (.1,.5,.9)])
