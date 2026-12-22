"""Check the plus-one gcd formulas at every applicable odd cut."""
from math import gcd
from g2_triple_dot import rem
from g2_ellipse_lift import W


def check(w):
    S,R=len(w),w.count('1')
    D=2**S-3**R
    c=rem(w)
    G=gcd(c,D)
    points=[]
    for i,b in enumerate(w):
        if b=='1':
            points.append((i,c))
        c=(3*c+D)//2 if b=='1' else c//2
    assert c==rem(w)
    peaks=[]
    for i,(p,X) in enumerate(points):
        j,Y=points[(i+1)%R]
        k,Z=points[(i+2)%R]
        a,b=(j-p)%S or S,(k-j)%S or S
        assert X%2 and gcd(X,Y)==G
        assert (Y<<a)==3*X+D
        if a==1 and b>=2:
            A,B=(Y-X)//2,Y-(Z<<(b-2))
            assert (X+D,Y-D,D)==(4*A,4*B,3*A-2*B)
            assert gcd(A,B)==G and gcd(X+D,Y-D)==4*G
            if b==2:
                assert gcd(Y-X,Y-Z)==2*G
            peaks.append((p,b,A,B,G,D//G))
    assert peaks
    return peaks


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    n=p=0
    for S in range(3,16):
        for z in range(1,1<<S):
            R=z.bit_count()
            if not (R<S<2*R and 3**R<2**S): continue
            n+=1
            p+=len(check(format(z,'0%db'%S)))
    print(n,'words,',p,'peaks')
    print('position, gap, A,B,G,D/G:',check(W)[0])
    print('11100:',check('11100'))
