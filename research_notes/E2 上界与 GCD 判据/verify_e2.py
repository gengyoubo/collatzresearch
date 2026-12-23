"""Exact necklace checks. Run python -B verify_e2.py [maximum length]."""
from math import gcd
from fractions import Fraction as F
from sys import argv


def free(n):
    n = abs(n)
    for d in (2, 3):
        while n and n % d == 0:
            n //= d
    return n


def necklaces(n):
    a = [0] * (n + 1)

    def gen(i, p):
        if i > n:
            if p == n:
                yield tuple(a[1:])
            return
        a[i] = a[i-p]
        yield from gen(i+1, p)
        if a[i-p] == 0:
            a[i] = 1
            yield from gen(i+1, i)

    yield from gen(1, 1)


def check(w, D):
    n = len(w)
    c = 0
    for i, b in enumerate(w):
        c = 3**b*c + (b << i)
    G = gcd(c, D)
    C = []
    for b in w:
        C.append(c)
        c, rem = divmod(3**b*c + b*D, 2)
        assert rem == 0
    assert c == C[0]
    C *= 3
    v = w*3
    Z = [C[i]-2*3**(1-v[i])*C[i+1]+3**(2-v[i]-v[i+1])*C[i+2]
         for i in range(n)]
    E = min(free(z) for z in Z if z)
    assert E % G == 0
    bound = F(1)
    for t in range(n, 2*n):
        if v[t:t+2] == (1, 0):
            assert gcd(free(Z[t%n]), free(Z[(t+1)%n])) == G
        if v[t-1:t+1] != (0, 1):
            continue
        k = h = j = 1
        while v[t+k]:
            k += 1
        while not v[t+k+h]:
            h += 1
        while not v[t-j-1]:
            j += 1
        if k == 1:
            B = 1 + 2**(3 if h == 1 else 2)*3**(j%2)
        else:
            B = 2**k*3**(1-j%2)-1
        assert E < D or C[t] >= B*D
        bound *= 1 + F(3**k-2**k, 3**k*B)
    hit = F(2**n, 3**sum(w)) > bound
    assert not hit or E < D
    if n <= 12:
        for p in range(1,n):
            for t in range(n):
                u = v[t:t+p]
                if u != v[t+p:t+2*p]:
                    continue
                m = sum(u)
                a = 0
                for i,b in enumerate(u):
                    a = 3**b*a + (b << i)
                z = C[t]-2*C[t+p]+C[t+2*p]
                P = 2**p-3**m
                assert z and 2**p*z == P*(C[t]-C[t+p])
                L = J = 0
                while v[t+L] == v[t+p+L]:
                    L += 1
                while w[(t-J-1)%n] == w[(t+p-J-1)%n]:
                    J += 1
                M = sum(w[(t-i)%n] for i in range(1,J+1))
                assert (C[t]-C[t+p]) % (2**L*3**M) == 0
                X = F(sum(2**i*3**(sum(w)-1) for i in range(n) if v[t+i]), D)
                if abs(P)*(abs(P)*X+a) < 2**(p+L)*3**M:
                    assert free(z) < D
    return hit, E < D, E == G


if __name__ == '__main__':
    counts = [0]*4
    for n in range(3, int(argv[1]) + 1 if len(argv)>1 else 17):
        for w in necklaces(n):
            D = 2**n - 3**sum(w)
            if D > 0:
                counts = [x+y for x,y in zip(counts, (1,*check(w,D)))]
    print('primitive, run test, E11<D, E11=G:', *counts)

