"""Exact integer zeros and first returns for the shortcut 3x+1 map."""
from collections import Counter
from itertools import product
import sys


def step(x):
    return (3*x+1)//2 if x & 1 else x//2


def is_zero(x, p, q):
    y, h, terms = x, 0, []
    for i in range(2*p+1):
        if i % p == 0:
            terms.append((y, h-(i//p)*q))
        h += y & 1
        y = step(y)
    e = max(a for _, a in terms)
    return sum(c*v*3**(e-a) for c, (v, a) in zip((1,-2,1), terms)) == 0


def blocks(p, i=0, h=0, b=0):
    if i == p:
        yield h, b
    else:
        yield from blocks(p, i+1, h, b)
        yield from blocks(p, i+1, h+1, 3*b+(1 << i))


def zeros(p, q):
    assert p > 0 and q >= 0
    P, Q = 2**p, 3**q
    M = (P-Q)**2
    left = {}
    for a, u in blocks(p):
        left.setdefault((2*P-Q)*u % M, []).append((a, u))
    out = set()
    factors = [P*pow(3, q-b, M) % M for b in range(p+1)]
    for b, v in blocks(p):
        for a, u in left.get(factors[b]*v % M, ()):
            e = max(0, a-q, a+b-2*q)
            num = (2*P-Q)*u*3**(e+q-a) - P*v*3**(e+2*q-a-b)
            x, r = divmod(num, M*3**e)
            if not r:
                assert x not in out and is_zero(x, p, q)
                out.add(x)
    return out


def first(x, Z, limit=100000):
    seen = set()
    for k in range(1, limit+1):
        x = step(x)
        if x in Z:
            return k, x
        if x in seen:
            return None
        seen.add(x)
    raise RuntimeError("unresolved orbit")


def hits(x, Z, n):
    for k in range(1, n+1):
        x = step(x)
        if x in Z:
            yield k


def cycles(edges):
    done = set()
    for x in sorted(edges):
        path = {}
        while x not in done and edges[x]:
            path[x] = len(path)
            done.add(x)
            x = edges[x][1]
        if x in path:
            yield [(v, edges[v][0]) for v in list(path)[path[x]:]]


def moves(A, I):
    for v in product(range(2), repeat=3):
        b = [a*3**(1-i) for a,i in zip(A,v)]
        d = min(b)
        J = sum(a*i*l for a,i,l in zip(A,v,(1,-2,1)))
        if max(b) <= 3*d and (3*I+J) % (2*d) == 0:
            yield v, tuple(x//d for x in b), (3*I+J)//(2*d)


def short_paths():
    for A in product((1,3), repeat=3):
        if A.count(1) < 2:
            continue
        for v,B,I in moves(A,0):
            if I == 0:
                yield A,v,B
            else:
                for w,C,H in moves(B,I):
                    if H == 0 and C.count(1) >= 2:
                        yield A,v,B,I,w,C



def report(p, q):
    Z = zeros(p, q)
    if p <= 8:
        brute = set()
        for h, b in blocks(2*p):
            x = -b*pow(3, -h, 4**p) % 4**p
            # Check every residue via membership of its rational root below.
            y = x
            for _ in range(2*p):
                y = step(y)
            assert 4**p*y == 3**h*x+b
            a, u = 0, 0
            for i in range(p):
                if x & 1:
                    a, u = a+1, 3*u+2**i
                x = step(x)
            e = max(0, a-q, h-2*q)
            r, rem = divmod(2**(p+1)*3**(e+q-a)*u-3**(e+2*q-h)*b,
                            (2**p-3**q)**2*3**e)
            if not rem:
                brute.add(r)
        assert brute == Z
    edges = {x:first(x, Z) for x in Z}
    print((p,q), len(Z), 'cycles (x,gap)', list(cycles(edges)))
    for sign in (1,-1):
        X = sorted(x for x in Z if sign*x > 0)
        H = {x:set(hits(x,Z,16)) for x in X}
        F = Counter(edges[x][0] for x in X if edges[x])
        for x in X:
            y, k, check = x, 0, set()
            while edges[y]:
                d, y = edges[y]
                k += d
                if k > 16:
                    break
                check.add(k)
            assert H[x] == check
        print(sign,len(X),'Ftotal',sum(F.values()),'F1..5',[F[k] for k in range(1,6)],
              'max',max(F,default=0),'pairs',[sum(k in s for s in H.values()) for k in range(1,6)],
              'triples',[sum({k,l} <= s for s in H.values()) for k,l in [(1,2),(1,3),(2,3),(2,4)]],
              'initial run capped at 17',max((next((k for k in range(1,17) if k not in s),17) for s in H.values()),default=0))


if __name__ == '__main__':
    for path in short_paths():
        print(*path)
    for arg in sys.argv[1:] or ['3,2','5,3','8,5','11,7','19,12']:
        report(*map(int,arg.split(',')))

