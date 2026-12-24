import numpy as np, math
from scipy.optimize import linprog
T=lambda x: x//2 if x%2==0 else (3*x+1)//2
def nod(x,L=16):
    y=x
    for _ in range(L):
        y=T(y)
        if y<x: return False
    return True
def lp(k,N,S,use_log=True,lo=1):
    xs=[x for x in range(lo,N+1)]; m=2**k; nf=m+(1 if use_log else 0)
    G=[]
    for x in xs:
        g=np.zeros(nf); g[T(x)%m]+=1; g[x%m]-=1
        if use_log: g[m]=math.log(T(x)/x)
        G.append(g)
    G=np.array(G); n=nf
    A=[];b=[]
    for x,g in zip(xs,G):
        row=np.zeros(n+1); row[:n]=-g
        if x in S: row[n]=1
        A.append(row); b.append(0)
    c=np.zeros(n+1); c[n]=-1
    r=linprog(c,A_ub=np.array(A),b_ub=np.array(b),bounds=[(-50,50)]*n+[(None,1)],method='highs')
    return r.x[n]
for k in (4,6):
  for N in (2**(k+1)-1, 2**(k+1), 2**(k+2)):
    for name,Sf in [('all',lambda x:x>2),('odd',lambda x:x%2==1 and x>1),('even',lambda x:x%2==0 and x>2)]:
        S={x for x in range(1,N+1) if Sf(x)}
        print(f'k={k} N={N} S={name}: eps*={lp(k,N,S):.4g}')
# nod16: S restricted; certificate needs a nod16 point = -1 mod 2^{k+1}
for k in (4,6):
    N=2**16
    S={x for x in range(3,N+1) if nod(x)}
    print(f'k={k} N=2^16 S=nod16 (|S|={len(S)}, 2^16-1 in S: {(2**16-1) in S}): eps*={lp(k,N,S):.4g}')
    N=2**15
    S={x for x in range(3,N+1) if nod(x)}
    hasm1=any(x%2**(k+1)==2**(k+1)-1 for x in S)
    print(f'k={k} N=2^15 S=nod16 (|S|={len(S)}, any x=-1 mod 2^(k+1) in S: {hasm1}): eps*={lp(k,N,S):.4g}')
