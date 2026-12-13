"""Exact checks for G7.1. Run python -B g7_1_counterexample.py."""
from math import gcd, lcm
from itertools import pairwise
from g7_normalized import at_peak, numerator, window, paths
from g7_resultant import triangle


def bits(text):
    return tuple(map(int, text))


def direct27():
    """Four explicit lower completions. No extremal window formula required."""
    w = bits('111101011011111101001001100')
    data = [(0, 4, '111111111110001101001001100'),
            (5, 6, '111101111111111000001001100'),
            (7, 9, '111101011111111110000001100'),
            (10, 13, '111101011011111111100000100')]
    D = 2**27-3**17
    z = 47*D
    c = numerator(w)
    assert c == 268505395 and c-z == 5*2**13*3**6
    for word in [w] + [bits(text) for _,_,text in data]:
        assert len(word)==27 and sum(word)==17
        assert all(17*i <= 27*sum(word[:i]) for i in range(28))
    for k in range(14):
        v = next(bits(t) for lo,hi,t in data if lo<=k<=hi)
        assert v[:k]==w[:k] and v[k+14:]==w[k+14:]
        assert numerator(v)<=z<c
        assert (c-z)%(2**k*3**sum(w[k+14:]))==0
    odd = [i for i,x in enumerate(w) if x]
    gaps = tuple(y-x for x,y in pairwise(odd+[27]))
    assert gcd(c,D)==triangle(gaps)==5
    print('27: four witnesses verified, G=H=5, D=',D)
    return w


def candidates(w,k,l):
    s,r = len(w),sum(w)
    D = 2**s-3**r
    C,M,L,J,T,a = window(s,r,w[:k],w[s-l:])
    assert C+M*T==a*D
    return set(range(a,a+M*((J-T)//D+1),M))


def check_common(w,a):
    s,r = len(w),sum(w)
    N = s//2
    D = 2**s-3**r
    assert gcd(s,r)==1 and D>0 and at_peak(w)==w
    assert all(candidates(w,k,N-k)=={a} for k in range(N+1))
    mods = [2**k*3**sum(w[s-N+k:]) for k in range(N+1)]
    g = min(gcd(x,y) for x,y in pairwise(mods))
    assert 3*D*g > r*2**s
    assert lcm(*mods)==2**N*3**sum(w[s-N:])
    # Integer paths from both ends. The middle is one bit for odd s.
    p = b = a
    for x in w[:N]:
        assert x==p%2
        p = (3**x*p+x)//2
    for x in reversed(w[s-N:]):
        b,rem = divmod(2*b-x,3**x)
        assert b>0 and rem==0
    mid = w[N:s-N]
    defect = 3**sum(mid)*p+numerator(mid)-2**len(mid)*b
    assert numerator(w)-a*D==lcm(*mods)*defect
    assert 0<abs(defect)<D
    print('S,R,a,min adjacent gcd,P,B,defect:',s,r,a,g,p,b,defect)


def size_and_small():
    # For s>=1761 the analytic bound is in G7.1-counterexample.md.
    exceptions = []
    top = 0
    for s in range(5,1761):
        while 3**(top+1)<2**s:
            top+=1
        r=top
        while 2*r>s and gcd(r,s)!=1:
            r-=1
        if 2*r<=s:
            continue
        if 2**s-3**r <= 3**((s+1)//2):
            exceptions.append((s,r))
            assert 2*(r-1)<=s or 2**s-3**(r-1)>3**((s+1)//2)
    assert exceptions==[(5,3),(7,4),(8,5),(13,8)]
    print('numerical bound exceptions:',exceptions)
    for s,r in exceptions:
        N = s//2
        for odd in paths(s,r):
            w = at_peak(tuple(int(i in odd) for i in range(s)))
            sets = [candidates(w,k,N-k) for k in range(N+1)]
            assert all(len(x)<=1 for x in sets)
            assert all(x==y for x,y in pairwise(sets) if x and y)
            assert not all(sets)
    w = bits('11101100')
    assert [candidates(w,k,4-k) for k in range(5)]==[{20},set(),{19},set(),set()]


def prefix_candidates(s,r):
    """A common candidate fixes the first N parity bits."""
    N,D = s//2,2**s-3**r
    top = sum(2**(i*s//r)*3**(r-1-i) for i in range(r))//D
    for a in range(1,top+1):
        x = a
        u = []
        for i in range(1,N+1):
            bit = x%2
            u.append(bit)
            x = (3**bit*x+bit)//2
            if s*sum(u)<r*i:
                break
        else:
            C,M,L,J,_,_ = window(s,r,tuple(u),())
            if C+M*L<=a*D<=C+M*J:
                yield a,tuple(u)


def minimality():
    alive = [(s,r,a) for s in range(5,27) for r in range(s//2+1,s)
             if gcd(s,r)==1 and 2**s>3**r for a,_ in prefix_candidates(s,r)]
    assert alive==[(13,8,7)]
    print('prefix survivors for S<27:',alive,'(handled by small checks)')


def search(s,r):
    """Search via the forward prefix and all allowed backward branches."""
    N = s//2
    for a,u in prefix_candidates(s,r):
        def extend(y,v):
            if sum(v)*s>r*len(v) or sum(u)+sum(v)>r:
                return
            if sum(u)+sum(v)+s-N-len(v)<r:
                return
            if len(v)==N:
                word = u+(r-sum(u)-sum(v),)*(s-2*N)+v
                if at_peak(word)==word and all(a in candidates(word,k,N-k) for k in range(N+1)):
                    yield word,a
                return
            yield from extend(2*y,(0,)+v)
            if y%3==2:
                yield from extend((2*y-1)//3,(1,)+v)
        yield from extend(a,())


if __name__=='__main__':
    size_and_small()
    minimality()
    w = direct27()
    assert list(search(27,17))==[(w,47)]
    check_common(w,47)
    for word,a in search(35,22):
        check_common(word,a)
    # An example where the central bit has the right parity but the endpoints disagree.
    w73 = bits('111110101101110111101001110110111111'+'0'+'111110100100011101110011100110100000')
    check_common(w73,31)
