"""Exact finite checks for the moving interval argument. No asymptotic tests."""
from fractions import Fraction as F
from math import ceil
from verify_three_blocks import constants as earlier_constants


def constants():
    earlier_constants()
    assert F('.42')**2 > F('.7')/4
    assert 1/(2*F('.77')) < F('.65')
    assert (F('1.6')-F('.77'))/(2*F('.77')) < F('.55')
    assert F('1.6')/F('.77') < F('2.1')
    assert F('.8')*F('.7') == F('.56')
    # After replacing each concave term by its tangent the bound is affine in g.
    for g in [F(0), F('.001')]:
        d = F('.0011')+F('3.1')*g
        a = F('.42')*(F('.00105')-g+F('.03')**2)/F('.06')
        f = F('.6')*(d+F('.038')**2)/F('.076')
        B = F('.0501')+F('2.4')*f+d+F('1.6')*(a+F('.65')*g+F('.00005'))
        z = (F('.11')*B+d/F('.11'))/2
        upper = F('.07')*B+F('.56')*z+d+F('2.4')*a+F('.55')*g+F('.00005')
        assert upper < F('.049')
        print('g, outward tangent bound:', g, ceil(upper*10**8), '/ 10^8')


def step(x):
    return (3*x+1)//2 if x & 1 else x//2


def audit(offset, b, shift):
    # Finite stress test with a larger descent threshold than the asymptotic one.
    M = 4**b
    reps = {}
    for z in range(offset, offset+M):
        y = z
        for _ in range(5*b):
            y = step(y)
        reps[y] = z
    active = list(reps.values())
    images = [set() for _ in range(4*b+1)]
    bins = {}
    good = {}
    for z in active:
        a, c, y, first = 0, 0, z, None
        for t in range(1, 4*b+1):
            bit = y & 1
            a += bit
            c = c*(1+2*bit) + (bit << (t-1))
            y = step(y)
            assert y << t == 3**a*z+c
            images[t].add(y)
            if first is None:
                if (3**a << shift) <= (1 << t):
                    first = t
                    assert 3*c <= a << t
                    assert (3**a)*offset <= y << t
                    assert 3*(y << t) < 3*3**a*(offset+M)+(a << t)
                    bins.setdefault(t, []).append((a, y))
                else:
                    assert 3*c <= a*(3**a << shift)
            if t == 2*b:
                x, k = y, a
        if first is None:
            good.setdefault(k, []).append(x)
    assert all(len(im) == len(active) for im in images[1:])
    for t, items in bins.items():
        assert len(set(a for a, _ in items)) == 1
        ys = [y for _, y in items]
        assert 3*(max(ys)-min(ys)) < 3*M//(1 << shift)+t
    for k, xs in good.items():
        # Conditional on total weight, quotient lists have bounded diameter.
        assert (max(xs)-min(xs))*M < 3**k*(M+(2*b << shift))
        for res in set(x % M for x in xs):
            count = sum(x % M == res for x in xs)
            assert (count-1)*M*M < 3**k*(M+(2*b << shift))
    bad = sum(map(len, bins.values()))
    return len(active), bad, len(active)-bad, len(bins)


if __name__ == '__main__':
    constants()
    total = [0]*4
    for b in range(3, 8):
        for offset in [1, 193, 3**206+71, (1 << 407)+111, 11**375+1027]:
            for shift in [1, 2, 3]:
                total = [a+c for a,c in zip(total, audit(offset, b, shift))]
    assert total[1] and total[2]
    print('tested representatives, first crossings, good, occupied bins:', total)
