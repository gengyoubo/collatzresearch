"""Part XXX. Exact modular pair ranks, interval hits and entropy identities."""
from fractions import Fraction as Q
from itertools import product
from math import ceil
from collections import defaultdict
from verify_phase_bands import EXAMPLES, bands, affine, bits, residue
from verify_entropy_transfer import construct


def choices(r, q):
    return tuple((3*r+c)*pow(4, -1, q) % q for c in (1, 2))


def delta(q):
    k = pow(4, -1, q)
    return min(k, q-k)


def arrival(a, base, t, r, q, width=0):
    # Earliest t' >= t with base+a*t'+[0,width] hitting r+qZ.
    m = ceil((base+a*t-r)/q)
    return max(t, (r+q*m-base-width)/a)


def pairs(w, n, q, skip):
    r, a = n % q, Q(1)
    for b in map(int, w[:skip]):
        r = ((3**b*r+b)*pow(2, -1, q)) % q
        a *= Q(3**b, 2)
    for j in range(skip, len(w)-1, 2):
        p, c = affine(w[j:j+2])
        a *= Q(p, 4)
        if p == 3:
            yield j+2, a, choices(r, q), c-1
        r = ((p*r+c)*pow(4, -1, q)) % q


def run(w, n, q, skip, bins=None):
    t = price = Q(0)
    path = []
    width = Q(0) if bins is None else Q(q, bins)
    assert width < delta(q)
    for i, a, rr, pos in pairs(w, n, q, skip):
        base = n*a
        if width:
            base = (base//width)*width
        opts = [arrival(a, base, t, r, q, width) for r in rr]
        difference = abs(opts[0]-opts[1])
        unit = (delta(q)-width)/a
        assert difference >= unit
        charged = int(opts[pos] > opts[1-pos])
        price += unit*charged
        t = opts[pos]
        path.append((i, charged, t))
        assert t >= price
    return path, price


def finite():
    for name, (w, n), q, skip in zip('ABCD', EXAMPLES, [23, 9, 9, 7], [0, 1, 0, 1]):
        V = n*Q(2**len(w)-3**w.count('1'), 3**w.count('1'))
        tight = list(bands(w, n, True))
        for i, a, rr, pos in pairs(w, n, q, skip):
            lo, hi, den, num, _ = tight[i]
            assert a == Q(num, den)
            assert lo+(rr[pos]-lo) % q <= hi
        path, price = run(w, n, q, skip)
        charges = [i for i, hit, _ in path if hit]
        assert price > V and path[-1][2] >= price
        print(name, "q", q, "mixed", len(path), "paid", charges,
              "lower", float(price), "budget", float(V))
        if name == 'D':
            assert charges == [7, 21, 39, 41, 47, 49, 53]
            print("D exact difference", price-V)
            for i, a, rr, pos in pairs(w, n, 81, 1):
                lo, hi = tight[i][:2]
                assert lo+(rr[pos]-lo) % 81 <= hi
            coarse, fee = run(w, n, 81, 1, 8)
            assert [i for i, paid, _ in coarse if paid] == [35, 45, 47, 49, 51]
            assert fee > 4*V
            print("D, eight bins mod 81", fee, float(fee))


def all_orders():
    # Given skeleton, initial residue and common predictors, ranks are a
    # bijective re-encoding of the free pair choices, even for coarse bins.
    for q in (3, 5, 7, 9, 23, 81):
        for n in (1, 16):
            for bins in (None, 8):
                counts = defaultdict(set)
                for raw in product('01', repeat=8):
                    w = ''.join(raw)
                    key = tuple(w[i:i+2].count('1') for i in range(0, 8, 2))
                    path, _ = run(w, n, q, 0, bins)
                    ranks = tuple(k for _, k, _ in path)
                    assert ranks not in counts[key]
                    counts[key].add(ranks)
                assert all(len(v) == 2**k.count(1) for k, v in counts.items())
    print("pair encodings", 6*2*2*256)


def genuine():
    cnt = 0
    for n in range(1, 201):
        w = bits(n, 30)
        for q in (3, 7, 27, 81):
            for bins in (None, 8):
                path, cost = run(w, n, q, 0, bins)
                x, a, j = n, Q(1), 0
                for i, b in enumerate(map(int, w), 1):
                    x = (3**b*x+b)//2
                    a *= Q(3**b, 2)
                    if j < len(path) and path[j][0] == i:
                        assert path[j][2] <= x/a-n
                        j += 1
                assert j == len(path) and cost <= x/a-n
                cnt += 1
    print("open integer paths", cnt)


def nested():
    w = construct()
    assert w[2000:2008] == '01000010'
    lo, hi = list(bands(w, 703, True))[2000][:2]
    assert (lo, hi) == (16146513, 16178851)
    r = residue(w, 2000, 0, 6)
    assert r == 272
    domain = list(range(lo+(r-lo) % 729, hi+1, 729))
    assert len(domain) == 44 and domain[0] == 16146893
    surv = {}
    for h in (5, 6):
        q = 3**h
        d, p, bound = 1, 1, 0
        ok = domain.copy()
        bins = []
        for j in range(2000, 2008, 2):
            P, c = affine(w[j:j+2])
            bound = P*bound + d*(2 if P == 3 else c)
            d, p = 4*d, p*P
            if P != 3:
                continue
            a = residue(w, j+2, 0, h)
            bins.append([z for z in range(8)
                         if (8*a-z*q) % (8*q)*d <= q*d+8*bound])
            ok = [x for x in ok if (8*x*p//(d*q)) % 8 in bins[-1]]
        assert (p, d, bound) == (9, 256, 134)
        assert bins == ([[2], [5]] if h == 5 else [[6], [1]])
        surv[q] = ok
    assert surv == {243: [16165118], 729: [16156370, 16176782]}
    assert not set(surv[243]).intersection(surv[729])
    print("nested moduli", surv)


if __name__ == "__main__":
    finite()
    all_orders()
    genuine()
    nested()
