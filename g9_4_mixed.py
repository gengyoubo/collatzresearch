"""Check the odd-even gap identity over Q(9^(1/m)), using exact arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd

from g9_3_angle import data
from g9_4_vector import check


def mixed(w):
    S, R = len(w), sum(w)
    g = gcd(S, R)
    m, r = S//g, R//g
    b = m-r
    d = m//gcd(2,m)
    base = 9 if m % 2 else 3
    H = data(w)[2]
    odd = Counter(-h//g for h,t in zip(H,w) if t)
    even = Counter(-h//g for h,t in zip(H,w) if not t)
    counts = Counter()
    for i, ci in odd.items():
        for j, cj in even.items():
            if i >= j:
                counts[i-j] += ci*cj
    coeff = [Q(0)]*d
    for gap, n in counts.items():
        for a in range(0, gap+1, r):
            for c in range(0, gap-a+1, b):
                v = gap-a-c
                for power in ((v,-v) if v else (0,)):
                    shift, i = divmod(power, d)
                    coeff[i] += n*Q(base)**shift
    assert tuple(Q(64,9*S*S)*x for x in coeff) == check(w)
    return counts


def lifted(w):
    """3x+q test, with q in all additive terms. Check arc bounds before truncation."""
    S, R = len(w), sum(w)
    Qs, T, H = data(w)
    D, c = 2**S-3**R, T[-1]//3
    q = D//gcd(D,c)
    xs = [q*c//D]
    for bit in w:
        x = xs[-1]
        assert x % 2 == bit
        xs.append((3**bit*x+q*bit)//2)
    assert xs[0] == xs.pop()
    if len(set(xs)) < S:
        return 0
    assert all(x % 3 for x in xs)
    assert all(3*Qs[i]*x + q*(T[-1]-T[i]) == 3*2**S*xs[0]
               for i,x in enumerate(xs))
    B = min(xs)
    bounds = [Q(1)]
    for i in range(R):
        bounds.append(bounds[-1]*(1+Q(q,3*(B+6*(i//2)+2*(i%2)))))
    used = 0
    for o,x in enumerate(xs):
        if not w[o]:
            continue
        arc = Q(1)
        for j in range(1,S):
            i = (o+j-1)%S
            if w[i]:
                arc *= 1+Q(q,3*xs[i])
            e = (i+1)%S
            if w[e] or H[o] > H[e]:
                continue
            h = j*R//S
            assert h >= 1
            bound = min(x*Q(2**S,3**R), (x+Q(q,3))*bounds[h-1])/xs[e]
            assert (x*arc/xs[e])**S * Q(3**R,2**S)**j == 3**(H[e]-H[o])
            assert 1 <= 3**(H[e]-H[o]) < bound**S
            used += 1
    return used


if __name__ == "__main__":
    total = arcs = 0
    for S in range(2,11):
        for w in product((0,1), repeat=S):
            if not 0 < sum(w) < S:
                continue
            mixed(w)
            total += 1
            if 3**sum(w) < 2**S:
                arcs += lifted(w)
    w = (1,0,0,1,1)
    assert mixed(w) == Counter({1:1})
    assert lifted(w) == 1
    print(f"{total} exact gap identities, {arcs} contributing arcs on primitive 3x+q orbits")
    print("3x+5: 49,76,38,19,31; only one mixed pair contributes, with gap 1")
