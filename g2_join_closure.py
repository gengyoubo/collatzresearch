"""Exact checks for primitive words and three odd-start blocks."""
from itertools import combinations
from g2_join import audit
from g2_triple_dot import rem

def energy(x,y,z):
    return x*x+y*y+z*z-x*y-y*z-z*x

def check(word):
    t,(a,b,c),(M,_),(L,_),_,G,q=audit(word)
    z=word[t:]+word[:t]
    s=len(z)//3
    P,Q=3**(z.count('1')//3),2**s
    H=P*P+P*Q+Q*Q
    T=[1,2**(a-s),2**(s-c)]
    N=[h*rem(z[i:]+z[:i]) for h,i in zip(T,(0,a,a+b))]
    assert all(n%G==0 for n in N)
    N=[n//G for n in N]
    assert len(set(N))==3 and all(n%3 for n in N)
    assert sum(N)*(Q-P)==q*M and (N[2]-N[0])*H==q*L
    assert (sum(N)%q==0 and (N[2]-N[0])%q==0)==(q==1)
    blocks=[z[:a],z[a:a+b],z[a+b:]]
    U=[h*rem(block) for h,block in zip(T,blocks)]
    assert q*q*energy(*U)==H*energy(*N)>=(28 if a==b==c else 7)*H
    F=Q*P*P
    end=[[F*n for n in A[1:]+A[:1]] for A in (T,N)]
    for i,block in enumerate(blocks):
        for bit in map(int,block):
            N=[3**bit*n+(q*T[i]*bit if j==i else 0) for j,n in enumerate(N)]
            T=[h*(2 if i==j else 3**bit) for j,h in enumerate(T)]
    assert [T,N]==end

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    count=0
    for S in range(6,16,3):
        for R in range(3,S,3):
            if 3**R>=2**S: continue
            for pos in combinations(range(S),R):
                word=''.join('1' if i in pos else '0' for i in range(S))
                if word in (word+word)[1:-1]: continue
                check(word)
                count+=1
    print('primitive words:',count)
