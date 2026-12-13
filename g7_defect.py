"""Exact search for common half-window candidates and the first jet at -2.
Run with python -B g7_defect.py, without -O.
"""
from collections import Counter
from functools import lru_cache
from math import gcd
from g7_normalized import at_peak, numerator, window
from g7_1_counterexample import prefix_candidates


def jet(w,a):
    """Horner at -2+epsilon, epsilon^2=0. Return F(-2) mod 25, F'(-2) mod 5."""
    v,d,power = a%25,0,1
    for bit in w:
        if bit:
            d,v = (v-2*d)%5,(power-2*v)%25
        power = 2*power%25
    return (v-a*power)%25,d


def certify(w,a):
    s,r = len(w),sum(w)
    N,D = s//2,2**s-3**r
    M = 2**N*3**sum(w[s-N:])
    v,h = jet(w,a)
    residue = (v+5*h)%25
    assert residue != 0
    # Independently verify against the exact sum and the common window interval.
    c = numerator(w)
    d,rem = divmod(c-a*D,M)
    assert not rem and (M*d)%25==residue
    lower,upper = 0,c+a*D
    for k in range(N+1):
        c0,m,L,J,T,x = window(s,r,w[:k],w[s-N+k:])
        assert L<=T<=J and x==a
        lower,upper = max(lower,c0+m*L), min(upper,c0+m*J)
    assert lower<=c<=upper and lower<=a*D<=upper
    assert abs(d)<D and gcd(c,D)==gcd(d,D)
    return d,v,h,residue


def search_back(s,r,a,u):
    """All suffixes, pruning by the relaxed window with no fixed prefix."""
    N = s//2
    nmiddle = s-2*N
    count = r-sum(u)
    target = a*(2**s-3**r)

    @lru_cache(None)
    def bounds(length,b):
        m,n = s-length,r-b
        lo = 3**n-2**n
        hi = sum(2**min(m-n+i,i*s//r)*3**(n-1-i) for i in range(n))
        return a*3**n+lo,a*3**n+hi

    def visit(y,tail,b):
        length = len(tail)
        if not b<=count<=b+N-length+nmiddle or s*b>r*length:
            return
        lo,hi = bounds(length,b)
        if not lo<=y<<(s-length)<=hi:
            return
        if length<N:
            yield from visit(2*y,(0,)+tail,b)
            if y%3==2:
                yield from visit((2*y-1)//3,(1,)+tail,b+1)
            return
        w = u+(count-b,)*nmiddle+tail
        if at_peak(w)!=w:
            return
        for k in range(N+1):
            c0,m,L,J,_,_ = window(s,r,w[:k],w[s-N+k:])
            z,t = divmod(target-c0,m)
            if t or not L<=z<=J:
                return
        yield w
    yield from visit(a,(),0)


def long_prefix_check():
    """No admissible common candidate with 688 <= S <= 10000."""
    best = (0,0,0)
    r,power = 0,1
    for s in range(688,10001):
        while 3*power<2**s:
            r,power = r+1,3*power
        assert power==3**r and power<2**s<3*power
        best = max(best,((r<<s)//(2**s-power)//3,s,r))
    assert best==(3333046,9971,6291)
    worst = (0,0)
    for a in range(7,best[0]+1,4):
        x,h = a,0
        for i in range(1,345):
            bit = x%2
            x = (3*x+1)//2 if bit else x//2
            h += 5*bit-3
            if h<0:
                worst = max(worst,(i,a))
                break
        else:
            raise AssertionError(a)
    assert worst[0]==344
    print('max floor(B), S, R:',best,'last first crossing (i,a):',worst)


def classify():
    result = Counter()
    rows = []
    forward = 0
    for s in range(5,688):
        for r in range(s//2+1,s):
            if 3**r>2**s:
                break
            if gcd(r,s)>1 or (s>=8 and 5*r<=3*s):
                continue
            for a,u in prefix_candidates(s,r):
                if r>(s+1)//2 and a%3==0:
                    continue
                forward += 1
                for w in search_back(s,r,a,u):
                    d,v,h,residue = certify(w,a)
                    rows.append((s,r,a,d,v,h,residue))
                    result[s,r] += 1
    print('prefix candidates:',forward,'common candidates:',result)
    for row in rows:
        print(*row)
    assert result=={(27,17):1,(35,22):1,(73,46):12,(89,56):1}
    assert sum(row[4]%5==0 for row in rows)==3


def examples():
    # R=20n+1, S=40n-13. Last three ones at t,t+2,t+22.
    for n in range(3,41):
        s,r = 40*n-13,20*n+1
        if gcd(s,r)>1:
            continue
        t = r-3
        w = tuple(int(i<t or i in (t,t+2,t+22)) for i in range(s))
        D = 2**s-3**r
        assert D>0 and D%25==0 and at_peak(w)==w
        v,h = jet(w,0)
        assert v==0 and h!=0 and numerator(w)%25==5*h


if __name__=='__main__':
    examples()
    classify()
    long_prefix_check()
