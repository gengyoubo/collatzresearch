from math import gcd
from g2_plus_one import check
from g2_triple_dot import rem
def test():
    count=hits=exception=0
    ex=triple=None; strengthened=0
    for S in range(3,16):
        for z in range(1,1<<S):
            R=z.bit_count()
            if not (R<S<2*R and 3**R<2**S): continue
            word=format(z,'0%db'%S)
            D=2**S-3**R
            X=2**(S-3)-3**(R-1)
            for p,b,A,B,G,q in check(word):
                w=word[p:]+word[:p]
                assert w.startswith('110')
                C=rem(w[3:])
                V=B//G
                assert B==3*C-X and D==8*X+5*3**(R-1)
                g=gcd(C,X)
                h=gcd(G,X)
                assert h==gcd(G,5) and gcd(D,X)==gcd(D,5)
                assert gcd(V,X//h)==g//h
                assert gcd(V,C)==gcd(V,X)
                assert g//h<=gcd(V,X)<=g
                if g!=gcd(V,X): exception+=1
                k=g//gcd(g,5)
                T=abs(X)//gcd(g,5)
                assert gcd(T,G//gcd(g,5))==1 and gcd(V,T)==gcd(C//gcd(g,5),T)==k
                if B>=k*D and B<(k%3)*k*D: strengthened+=1
                assert V%k==0 and G<=B//k
                count+=1
                if B>=D and B<k*D:
                    hits+=1
                    if S%3==R%3==0 and not triple and w not in (w+w)[1:-1]: triple=(w,X,C,g,k,B,D,V,G)
                    if not ex: ex=(w,X,C,g,k,B,D,V,G)
    print(count,hits,exception,ex,triple,strengthened)
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    test()




    # J is divisible by 25 here. Divide by the common factor only once.
    from itertools import combinations
    J,D=2**17-3**11,2**20-3**12
    assert J%25==0 and D%25!=0
    extra=0
    for p in combinations(range(17),10):
        w=''.join(str(int(i in p)) for i in range(17))
        C=rem(w)
        B=3*C-J
        G=gcd(rem('110'+w),D)
        g=gcd(C,J)
        f=gcd(g,5)
        assert gcd(B//G,J//f)==g//f and gcd(G,J)==f
        extra+=1
    print('S=20, R=12:',extra)
