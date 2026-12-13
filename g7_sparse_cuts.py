"""All cuts of [t]F via rotation numerators. No F or G needed for the search."""
from math import gcd


def heights_and_values(w):
    s,r = len(w),sum(w)
    D = 2**s-3**r
    assert D > 0 and gcd(s,r) == 1
    c = 0
    for j,x in enumerate(w):
        if x:
            c = 3*c + 2**j
    y,h = [],[0]
    for x in w:
        y.append(D+4*c)
        h.append(h[-1]+r-s*x)
        c,rem = divmod(3**x*c+x*D,2)
        assert not rem
    assert h.pop()==0 and y[0]==D+4*c
    return h,y,D


def stripped(n):
    if n == 0:
        return 0
    n = abs(n)
    n //= n & -n
    while n%3 == 0:
        n //= 3
    return n


def cuts(w, stop=False):
    s,r = len(w),sum(w)
    h,y,D = heights_and_values(w)
    inv = pow(r,-1,s)
    for t in range(1,s-r+1):
        a = t*inv%s
        for j in range(s):
            i = (j-a)%s
            delta,rem = divmod(t+h[i]-h[j],s)
            assert not rem
            n = y[i]*3**max(0,delta)-y[j]*3**max(0,-delta)
            z = stripped(n)
            if z:
                yield z,t,j
                if stop and z < D:
                    return


def verify(w,f):
    """Compare all cuts with direct quotient lifts for a minimum-start word."""
    from g7_sparse import fold
    from g7_coprime import geom
    s,r = len(w),sum(w)
    ref = {(t,j):z for z,t,j in cuts(w)}
    for t in range(1,s-r+1):
        terms = {e:c for e,c in enumerate(geom(f,t)) if c}
        for j in range(s):
            z = sum(c*2**u*3**v for c,u,v in fold(s,r,terms,(j*r)%s))
            assert stripped(z)==ref.get((t,j),0)


def test_small():
    from g7_coprime import paths, check
    n = 0
    for s in range(5,19):
        for r in range(s//2+1,s):
            D = 2**s-3**r
            if D<=0 or gcd(s,r)!=1:
                continue
            for odd in paths(s,r):
                w,f,_,_,G,_,_ = check(s,odd)
                w = list(map(int,w))
                if s<=13:
                    verify(w,f)
                z,t,j = min(cuts(w,stop=True))
                assert 0<z<D and z%G==0
                n += 1
    print('all cuts with stripping:',n)


def word485():
    # MSB first, no leading zero. This word is not rotated to the minimum.
    bits = int('131935a77fcdfecff83aed9f77ae6dbfddffff50fbe43f7fa33779fdffcebbd'
               '013afbe96576f88c2f1bf6b7f6037ecf025ebb29cf64d5bc70ce4671967',16)
    w = list(map(int,bin(bits)[2:]))
    assert (len(w),sum(w)) == (485,306)
    return w


def two_cuts_example():
    w = word485()
    h,y,D = heights_and_values(w)
    values = sorted(cuts(w))
    assert len(values)==485*179
    (a,t,j),(b,u,l) = values[:2]
    assert (t,j,u,l)==(17,68,86,54)
    assert a*4*3**10 == 3**4*y[41]-y[68]
    assert b*128*3**7 == 3**2*y[3]-y[54]
    assert D<a<b and 0<b-a<D
    print('all single cuts fail:',len(values))
    print('floor(1000 * Z/D) for both cuts and difference:',
          [1000*z//D for z in (a,b,b-a)])


if __name__=='__main__':
    test_small()
    two_cuts_example()
