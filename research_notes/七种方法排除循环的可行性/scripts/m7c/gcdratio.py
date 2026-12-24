# For a=3, D=2^S-3^K>0, nontrivial words: c(w)=D/gcd(D,C). Report min log c / log D per S (the "delta" a uniform height ineq would need).
import math, itertools
from math import gcd
def words(S,K):
    # compositions of S into K positive parts u_1..u_K; C=sum 3^{K-1-i} 2^{s_i}, s_0=0
    for cut in itertools.combinations(range(1,S),K-1):
        yield cut
best=[]
for S in range(2,21):
    rec=None
    for K in range(1,S):
        D=2**S-3**K
        if D<=0: break
        for cut in words(S,K):
            s=(0,)+cut
            C=sum(3**(K-1-i)*2**s[i] for i in range(K))
            g=gcd(D,C); c=D//g
            if K==1 and c==1: continue  # trivial-type
            if D<2: continue
            r=math.log(c)/math.log(D) if c>1 else 0.0
            if rec is None or r<rec[0]: rec=(r,K,c,D,s)
    print(S,rec)
