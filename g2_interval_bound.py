"""Exact checks of the interval-product and weighted bounds."""
from math import prod,gcd,lcm
from itertools import combinations
from g2_prefix_lcm import audit,rem
from g2_prefix_multiplicity import odd

def check(w):
    B,D,G,K,_,terms=audit(w)
    rows=[(i,odd(k)) for i,_,_,_,k in terms if w[i]=='1']
    H=odd(K)
    P=prod(k for i,k in rows)
    omega=P//H
    span=rows[-1][0]-rows[0][0]
    dist=[1]*(span+1)
    edges=[]
    for j,(b,v) in enumerate(rows):
        for i,(a,u) in enumerate(rows[:j]):
            c=rem(w[a:b])
            f=c//gcd(c,D)
            assert gcd(u,v)==gcd(v,f)
            dist[b-a]*=f
            edges.append((i,j,f))
    assert prod(dist)%omega==0
    W=step=1
    for L in range(1,span+2):
        assert H**span*W%(omega**L)==0
        assert P**span*W%(omega**(L+span))==0
        if L<=span:
            step*=dist[L]
            W*=step
    if B<=0: return
    # Minimum over contiguous partitions of product of local bounds times (B/D)^blocks.
    n=len(rows)
    cost=[[1]*n for _ in rows]
    for j in range(n):
        prev=1
        for i in range(j-1,-1,-1):
            c=rem(w[rows[i][0]:rows[j][0]])
            prev=lcm(prev,c//gcd(c,D))
            cost[i][j]=cost[i][j-1]*prev
    from fractions import Fraction
    q=Fraction(B,D)
    dp=[(Fraction(1),[])]
    for j in range(n):
        dp.append(min((dp[i][0]*q*cost[i][j],dp[i][1]+[j+1]) for i in range(j+1)))
    assert dp[-1][0]>=P or G!=D
    return P,q,dp[-1],rows,H,omega

if __name__=='__main__':
    if not __debug__: raise RuntimeError('enable assertions')
    count=0
    for S in range(4,19):
        for R in range(3,S):
            if S>=2*R or 3**R>=2**S: continue
            for pos in combinations(range(3,S),R-2):
                w='110'+''.join('1' if j in pos else '0' for j in range(3,S))
                if w in (w+w)[1:-1]:continue
                check(w)
                count+=1
    print(count)
    for w in ['110101100110','110000111101100011011111']:
        print(w,check(w))
