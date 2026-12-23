"""Exact positive first-return checks. Run with python -I tails.py."""
import os
import sys
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from returns import zeros, step, first


def state(x, p, q):
    values, heights = [], []
    h = 0
    for t in range(2*p+1):
        if t % p == 0:
            values.append(x)
            heights.append(h-(t//p)*q)
        h += x & 1
        x = step(x)
    A = tuple(3**(max(heights)-a) for a in heights)
    I = sum(c*a*v for c,a,v in zip((1,-2,1), A, values))
    return A, I, Fraction(1, A[0]*values[0])


def edges(p, q):
    Z = {x for x in zeros(p,q) if x > 0}
    for x in sorted(Z):
        edge = first(x, Z)
        if edge is None:
            continue
        k, y = edge
        if x == y:
            assert x in (1,2)
            continue
        u, L, band = x, 0, True
        trace, local = [], []
        weight = Fraction(1)
        for i in range(k+1):
            A, I, w = state(u,p,q)
            band &= max(A) <= 3
            trace.append(I)
            assert (I == 0) == (i in (0,k))
            f = (A[0]-2*A[1]+A[2])*w/4
            if i:
                assert factor*(I*w+f) == old
                weight *= factor
            local.append((I, weight*w, weight*f))
            if i < k:
                L = L+1 if I < 0 else 0
                old = I*w+2*f
                factor = Fraction(3*u+(u&1),3*u)
                u = step(u)
        assert u == y
        if band and L:
            verify_tail(local[-L-2:])
        if x == 23309 and (p,q) == (19,12):
            print('witness',x,y,k,L,band,trace)
        yield x,y,k,L,band


def verify_tail(segment):
    n = len(segment)-2
    C = max(w for I,w,f in segment if f)
    r = C/min(w for I,w,f in segment)
    B = sum(f > 0 for I,w,f in segment[1:-1])
    D = B+int(2*r*(B+1))
    bits = int(r*(B+1)).bit_length()
    assert n <= D+(D+1)*bits
    mass = sum(-I*w for I,w,f in segment[1:-1])
    assert mass <= C*((n+1)**2//4+2*n)
    for i in range(1,n+1):
        I,w,f = segment[i]
        total = sum(a[2] for a in segment[i:-1])
        assert total+f-segment[-1][2] == -I*w >= w



def potential(E, x, H):
    path = []
    for i in range(H):
        path.append((x,i))
        x = E.get(x,0)
    return max(path)


def check(rows):
    E = {x:y for x,y,k,L,b in rows}
    H = 1
    while not all(potential(E,x,H) > potential(E,y,H) for x,y in E.items()):
        H += 1
        assert H <= len(E)+1
    assert all(potential(E,x,7) > potential(E,y,7) for x,y in E.items())
    long = [L for x,y,k,L,b in rows if k >= 3]
    print(len(E),sum(y>x for x,y in E.items()),len(long),max(long,default=None),H)


if __name__ == '__main__':
    for p,q in [(3,2),(5,3),(8,5),(11,7),(19,12)]:
        rows = list(edges(p,q))
        print(p,q,'edges/up/long/max_tail/H')
        check(rows)
        check([row for row in rows if row[-1]])



