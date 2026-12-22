"""Repeated prime powers in fixed-110 prefix factors. Indices start at zero."""
from math import gcd,lcm,prod
from itertools import combinations
from g2_prefix_lcm import audit,rem

def odd(x):
    return x//(x & -x)

def check(w):
    B,D,G,K,_,terms=audit(w)
    V=abs(B//G)
    # Keep the last prefix before each next 1. Zeros leave T and J unchanged.
    rows=[(i,T,odd(k)) for i,J,T,X,k in terms if w[i]=='1']
    assert rows
    ks=[k for i,T,k in rows]
    b=prod(ks)
    partials=[b//k for k in ks]
    loss=gcd(*partials)
    assert loss*odd(K)==b and gcd(b,sum(partials))%loss==0
    assert K//odd(K)==gcd(V,1<<(rows[-1][0]-3))
    old=dup=1
    out=[]
    for j,(i,T,k) in enumerate(rows):
        L=1
        for h,U,u in rows[:j]:
            c=rem(w[h:i])
            assert U-T==(1<<(h-3))*3**w[i:].count('1')*c
            f=c//gcd(c,D)
            assert gcd(k,u)==gcd(k,f)==gcd(u,f)
            L=lcm(L,f)
        r=gcd(k,L)
        assert r==gcd(k,old)
        dup*=r
        old*=k//r
        out.append((i,k,r,k//r))
    assert dup==loss and old==odd(K)
    return out,loss,gcd(b,sum(partials))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    n=over=repeats=0
    ex=None
    for S in range(4,19):
        for R in range(3,S):
            if S>=2*R or 3**R>=2**S: continue
            for pos in combinations(range(3,S),R-2):
                w='110'+''.join('1' if j in pos else '0' for j in range(3,S))
                if w in (w+w)[1:-1]: continue
                out,loss,d=check(w)
                n+=1
                repeats+=loss>1
                if d>loss:
                    over+=1
                    if ex is None: ex=(w,out,loss,d)
    print('total, repeated odd factors, derivative overcounts:',n,repeats,over)
    print('first overcount:',ex)
    for w in ['110101100110','110000111101100011011111']:
        print(w,check(w))
