"""Exact checks for G2-height-time.md. Run python -B g2_height_time.py."""

from math import gcd
from g2_coprime_prefix import parameters, intervals, itinerary


def advance(z, q):
    return (3*z+q)//2 if z%2 else z//2


def height_stop(y, q, S, R, cap):
    z = y
    h = 0
    for t in range(1, cap+1):
        h += S*(z%2)-R
        z = advance(z,q)
        if h <= 0:
            return t
    return None


def interval_stop(S,R,y,q):
    """First infeasible prefix, with time zero included. None for a full cycle."""
    D, _, _, _ = parameters(S,R)
    assert D%q == 0 and gcd(y,3*q) == 1
    bounds = intervals(S,R)
    z = y
    j = 0
    for t in range(S):
        if (t and S*j <= R*t) or j>R or t-j>S-R:
            return t
        lo,hi = bounds(t,j)
        E,rem = divmod((y << (S-t))-3**(R-j)*z,q)
        assert rem == 0 and (E == 0 or E%3 or j==R)
        if not lo <= (E << t) <= hi:
            return t
        j += z%2
        z = advance(z,q)
    assert z == y and j == R
    return None


def examples():
    for S,R,y,q,T,U in [(65,41,703,1,81,15), (27,17,71,1,51,23),
                        (113,71,3841,95,113,34), (113,71,187,5,None,57)]:
        D,N,b,e = parameters(S,R)
        assert y*e < b*q and D%q==0 and gcd(y,3*q)==1
        assert q <= (D-1)//N or (S,R)==(27,17)
        if q==1:
            assert 1 << (S*R) < 2*3**(R*R)
        assert height_stop(y,q,S,R,2*S)==T
        assert interval_stop(S,R,y,q)==U
        z,h,j = y,0,0
        low,min_h = 10**9,10**9
        for t in range(1,S+1):
            j += z%2
            z = advance(z,q)
            h = S*j-R*t
            if t<S:
                low,min_h = min(low,z),min(min_h,h)
        assert min_h>0 and (low>y or y==187)
        print((S,R,y,q),"min H, min point, j_S, y_S, T, U",min_h,low,j,z,T,U)
    w,z = itinerary(187,5,27)
    assert z==187 and w.count("1")==17
    assert min(27*w[:t].count("1")-17*t for t in range(1,27))==10
    assert 4**54<5**34*3**20 and 32*4**221<5**139*3**82
    assert 2**27>3**17
    print("periodic witness",w)
    for t in (22,23):
        w,z = itinerary(71,1,t)
        j = w.count("1")
        val = (71 << (27-t))-3**(17-j)*z
        lo,hi = intervals(27,17)(t,j)
        print("71 at t",t,"n,E,[lo,hi]",17-j,val,lo>>t,hi>>t)


def terminal_check():
    """All small cases, including actual positive rational cycles."""
    checked = closed = 0
    for S in range(5,24):
        for R in range(S//2+1,S):
            if gcd(S,R)>1 or 3**R>=1 << S:
                continue
            D,N,b,e = parameters(S,R)
            for q in range(1,min(D,251)+1,2):
                if D%q:
                    continue
                for y in range(1,min((b*q-1)//e,2001)+1,2):
                    if gcd(y,3*q)!=1:
                        continue
                    U = interval_stop(S,R,y,q)
                    w,z = itinerary(y,q,S)
                    real = (z==y and w.count("1")==R and
                            all(S*w[:i].count("1")>R*i for i in range(1,S)))
                    assert (U is None) == real
                    assert U is None or U<=S-4
                    checked += 1
                    closed += real
    print("terminal checks, closed",checked,closed)


def integer_envelope(k=26, cut=17):
    """All 1<=y<2^k, y odd, 3 does not divide y. Compare j_t/t to 5/8."""
    assert k>=cut>=1
    M = 1 << cut
    steps = checked = 0
    best, witness = cut, None
    for a in range(1,M,2):
        z,j = a,0
        for t in range(1,cut+1):
            j += z%2
            z = advance(z,1)
            if 8*j<=5*t:
                break
        else:
            scale = 3**j
            for y in range(a,1 << k,M):
                if y%3 == 0:
                    continue
                checked += 1
                n = z + scale*((y-a) >> cut)
                h = 8*j-5*cut
                t = cut
                while h>0:
                    t += 1
                    h += 3 if n%2 else -5
                    n = (3*n+1)//2 if n%2 else n//2
                    if t>2000:
                        raise ArithmeticError(("unresolved",y))
                steps += t-cut
                if t>best:
                    best,witness = t,y
    assert witness and height_stop(witness,1,8,5,best)==best
    assert 2**65>3**41
    print("integer envelope k, checked, steps, maximum, witness", k,checked,steps,best,witness)
    return best,witness


def small_lengths():
    """Coprime S,R, R>=2, S<=322. Test actual closure even if T>=S."""
    pairs = checked = survivors = closed = 0
    for S in range(3,323):
        for R in range(S//2+1,S):
            if 3**R>=1 << S or gcd(S,R)>1:
                continue
            D,_,b,e = parameters(S,R)
            pairs += 1
            for y in range(3,(b-1)//e+1,2):
                if y%3==0:
                    continue
                checked += 1
                if height_stop(y,1,S,R,S-1) is not None:
                    continue
                survivors += 1
                w,z = itinerary(y,1,S)
                closed += int(w.count("1")==R and z==y)
    assert closed==0
    print("small lengths: pairs, checked, T>=S, closed",pairs,checked,survivors,closed)


def small_minima():
    assert 100**5 < 256*33**5
    for y in range(3,33,2):
        if y%3:
            assert any(itinerary(y,1,t)[1]<y for t in range(1,57))


if __name__=="__main__":
    small_minima()
    examples()
    terminal_check()
    assert integer_envelope()==(322,64040575)
    small_lengths()
