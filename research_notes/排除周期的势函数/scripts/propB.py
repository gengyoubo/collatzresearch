# Direction 1/2: points in P0 (x=0 mod 2^{k+1}) and P_{-1} (x=-1 mod 2^{k+1}) have zero local increment
# for ANY F(x mod 2^k). Find y>=0 with sum y*Delta h = 0 for global features h, using only these points.
import math, numpy as np
from scipy.optimize import linprog
from fractions import Fraction
T=lambda x: x//2 if x%2==0 else (3*x+1)//2
feats={'log':lambda x: math.log(x),'loglog':lambda x: math.log(math.log(x+2)),
       'sqrtlog':lambda x: math.sqrt(math.log(x)),'1/x':lambda x:1/x, 'sin(loglog)':lambda x: math.sin(math.log(math.log(x+2)))}
# zero local increment classes: check for k
for k in (3,6,10):
    m=2**k; bad=[r for r in range(2**(k+1)) if (T(r+2**(k+1)*5)-(r+2**(k+1)*5))%m==0]
    print(f'k={k}: residues r mod 2^(k+1) with T(x)=x mod 2^k :', bad, '(expect 0 and 2^(k+1)-1)')
def cert(k,N,names,S='odd'):
    pts=[x for x in range(1,N+1) if x%2**(k+1) in (0,2**(k+1)-1) and x>2]
    V=np.array([[feats[n](T(x))-feats[n](x) for n in names] for x in pts])
    inS=np.array([ (x%2==1) if S=='odd' else True for x in pts],float)
    # find y>=0, V^T y = 0, sum_{S} y = 1  (feasibility)
    A_eq=np.vstack([V.T,inS]); b_eq=np.r_[np.zeros(len(names)),1]
    r=linprog(np.zeros(len(pts)),A_eq=A_eq,b_eq=b_eq,bounds=[(0,None)]*len(pts),method='highs')
    if r.status!=0: return None
    sup=[(pts[i],round(r.x[i],5)) for i in range(len(pts)) if r.x[i]>1e-9]
    return sup
for names in (['log'],['log','loglog'],['log','loglog','sqrtlog'],['log','loglog','sqrtlog','1/x'],['log','sin(loglog)']):
    for k in (3,8):
        for N in (2**(k+3),2**(k+6),2**(k+10)):
            s=cert(k,N,names)
            print(f'{"+".join(names):28s} k={k} N=2^{int(math.log2(N))}: ', 'no certificate from P0∪P-1' if s is None else f'support {len(s)}: {s[:4]}')
