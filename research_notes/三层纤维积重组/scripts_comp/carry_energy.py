"""Carry, defect spacing and determinant checks. Run with python -I -B."""
import os
import sys
from fractions import Fraction as F
from itertools import product
from math import gcd
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phase_gluing import log_bounds, certified_constants


def project():
    certified_constants()
    a,b = 114208327604,72057431991
    S,K = 3*a,3*b
    l2,u2 = log_bounds(2)
    l3,u3 = log_bounds(3)
    L = F(16533,10**15)
    C = F(3484,1000)
    drift = L/S*(F(K,3)+C)+(2*L**2+2*L/S)/3
    assert drift < F(4,10**12)
    assert S*F(4,10**12)**2 < F(235,10**8)**2
    bound = F(1162,1000)
    assert (C/3)/(1-C*L/3) < bound
    assert (bound+F(1,2))*a*L/l3 < 3
    found = []
    for r in range(-2,3):
        for k in range((-r*pow(b,-1,a))%a,S//2+1,a):
            if not k:
                continue
            m,rem = divmod(b*k+r,a)
            assert not rem
            ratios = [(k*x-m*y)/(S*x-K*y) for x in (l2,u2) for y in (l3,u3)]
            low,high = min(ratios),max(ratios)
            if high < 1-bound or low > bound:
                continue
            assert 1-bound < low <= high < bound
            found.append((k,m,r))
    print('shorter arcs (k,m,am-bk)', found)
    assert found == [(10439860591,6586818670,-1),
                     (124648188195,78644250661,-1),
                     (a,b,0)]


def check(w):
    S,K = len(w),sum(w)
    D = 2**S-3**K
    C = 0
    for i,v in enumerate(w):
        C = 3*C+2**i if v else C
    G = gcd(D,C)
    Q = D//G
    j = next(i for i in range(1,S+1) if w[-i])
    rows = []
    for v in w:
        r = next(r for r in range(6) if r%2==v and (r*2**j-1)%3==0)
        # For these arithmetic checks use the nearest lift to x, not to L.
        n = r+6*((C-r*D+3*D-1)//(6*D))
        q,rem = divmod(C,D)
        U,rest = divmod(n*D-C,6*G)
        assert not rest and 2*abs(U) <= Q
        rows.append((n,rem,n-q,U))
        C,rest = divmod(3**v*C+v*D,2)
        assert not rest
        j = 1 if v else j+1
    defects = {}
    for t,v in enumerate(w):
        n,r,l,u = rows[t]
        N,R,L,U = rows[(t+1)%S]
        kappa,rest = divmod(3**v*r-2*R,D)
        assert not rest
        e,rest = divmod(3**v*n+v-2*N,6)
        assert not rest and 6*e==3**v*l-2*L-kappa
        assert 2*U==3**v*u-Q*e
        if e:
            defects[t] = e
    H = sum(e*e for e in defects.values())
    assert (H==0)==(Q==1)
    if H:
        pos = list(defects)
        for i,j in zip(pos,pos[1:]+[pos[0]+S]):
            k = j-i
            m = sum((w+w)[i+1:j])
            assert 2**(k-1) <= Q//2 and 3**m <= Q//2
    if H==2 and sum(defects.values())==0:
        i,j = defects
        assert G==gcd(D,2**(j-i)-3**sum(w[i+1:j+1]))
        return 'opposite pair'
    return 'other' if H else 'zero'


if __name__=='__main__':
    project()
    counts = Counter()
    for s in range(2,15):
        for w in product((0,1), repeat=s):
            if any(w) and 2**s > 3**sum(w):
                counts[check(w)] += 1
    print('all positive words, rotations and repetitions included', counts)
