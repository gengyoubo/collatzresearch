import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
ps=[p for p in range(3,98) if all(p%q for q in range(2,int(p**.5)+1))]
@lru_cache(maxsize=None)
def psi(x,k):
    if x<1: return 0
    if k<0: return x.bit_length()
    p=ps[k]; s=0
    while x>=1:
        s+=psi(x,k-1); x//=p
    return s
X=2**71
v=psi(X,len(ps)-1); print('Psi(2^71,97)=',v, v/X)
# odd smooth in [2^71,2^72)
