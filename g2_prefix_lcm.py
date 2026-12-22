"""Fixed 110 cut. All prefix tests use the same V."""
from math import gcd,lcm
from itertools import combinations
from g2_triple_dot import rem

def audit(w):
    S,R=len(w),w.count('1')
    D=2**S-3**R
    assert w.startswith('110') and D>0
    N=rem(w)
    B=(3*N-D)//8
    G=gcd(N,D)
    assert G==gcd(B,D)
    V=B//G
    ks=[]
    terms=[]
    L=1
    for i in range(3,S):
        C=rem(w[i:])
        if not C: break
        r=w[:i].count('1')
        a=rem(w[:i])
        assert (3*a+3**r)%8==0
        J=2**(S-3)-3**(R-r)*((3*a+3**r)//8)
        T=2**(i-3)*C
        assert B==3*T-J and gcd(J,3)==1
        assert gcd(J,D)==gcd(a,D)
        g=gcd(T,J)
        k=g//gcd(g,D)
        X=abs(J)//gcd(J,D)
        assert k==gcd(V,X)==gcd(V,T//gcd(T,D))
        ks.append(k)
        terms.append((i,J,T,X,k))
        L=lcm(L,T)
    K=lcm(*ks)
    assert K==gcd(V,L//gcd(L,D)) and B%(G*K)==0
    return B,D,G,K,max(ks,default=1),terms

def threshold(B,D,K):
    # If G=D then B/K = D*t.  D is a unit mod 24.
    return K*((B//K*pow(D,-1,24)-1)%24+1)

def run():
    counts=[0]*7
    for S in range(4,19):
        for R in range(2,S):
            if S>=2*R or 3**R>=2**S: continue
            for pos in combinations(range(3,S),R-2):
                w='110'+''.join('1' if j in pos else '0' for j in range(3,S))
                if w in (w+w)[1:-1]: continue
                B,D,G,K,m,terms=audit(w)
                k=terms[0][-1] if terms else 1
                assert B!=0 and K%3
                flags=[True,B<D,B<k*D,B<m*D,B<K*D,B<threshold(B,D,1)*D,B<threshold(B,D,K)*D]
                counts=[x+y for x,y in zip(counts,flags)]
    print('total, basic, first, best, lcm, mod24, lcm+mod24:',counts)
    for w in ['110000111101100011011111','110010010011111','110111001011100001111']:
        B,D,G,K,m,t=audit(w)
        S,R=len(w),w.count('1')
        assert 2**(S*R)>=8*3**(R*R) and w not in (w+w)[1:-1]
        print(w,B,D,K,m,threshold(B,D,K),[k for *_,k in t])
if __name__=='__main__':
    if not __debug__: raise RuntimeError('enable assertions')
    run()
