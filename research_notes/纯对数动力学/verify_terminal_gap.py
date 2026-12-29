"""Part XXXI. Exact projected heights, levels and disjoint-window checks."""
from fractions import Fraction as F
from itertools import product
from verify_phase_bands import EXAMPLES, affine, bands, bits, height_ok, residue

TWO = "111110101101111110100011111000100111110011111010010010"


def identity():
    tested = 0
    for L in range(1, 8):
        for raw in product('01', repeat=L):
            w = ''.join(raw)
            p, c = affine(w)
            a, d = w.count('1'), 2**L
            r = (-c*pow(p, -1, d)) % d
            for h in range(a+4):
                q = 3**max(0, h-a)
                v = 3**max(0, a-h)
                m = 3**h
                for pre in range(q):
                    root = r + d*((pre-r)*pow(d, -1, q) % q)
                    y0 = ((p*pre+c)*pow(d, -1, m)) % m
                    mu = F(d*q, v)
                    assert (p*root+c) % d == 0
                    assert ((p*root+c)//d) % m == y0
                    assert (F(d*y0, p)-root-F(c,p)) % mu == 0
                    z = ((r-pre)*v*pow(q, -1, d)) % d
                    assert F(z,d) == (F(root-pre)/mu) % 1
                    for x in (1, 13, 103):
                        b = (p*x+d-1)//d
                        y = b+(y0-b) % m
                        assert F(d*y,p)-x == (root+F(c,p)-x) % mu
                    tested += 1
    print("terminal data sets", tested)


def prefix_test():
    tests = 0
    for L in range(1, 9):
        d = 2**L
        for k in range(1, L+1):
            for q, v, pre in ((1, 9, 0), (27, 1, 17), (1, 1, 0)):
                seen = {}
                for r in range(d):
                    u = bits(r, L-k)
                    z = (r-pre)*v*pow(q, -1, d) % d
                    seen.setdefault(u, set()).add(z)
                for s in seen.values():
                    assert len(s) == 2**k
                    assert len({x % (d >> k) for x in s}) == 1
                    tests += 1
    print("odd multiplier / fixed prefix grids", tests)


def sparse():
    # Interior mixed pairs plus a mandatory terminal check.
    total = 0
    for L in range(2, 9, 2):
        for raw in product('01', repeat=L):
            w = ''.join(raw)
            ends = [i for i in range(2, L, 2) if w[i-1] != w[i-2]]+[L]
            r = (-affine(w)[1]*pow(affine(w)[0], -1, 2**L)) % 2**L
            pre = 7
            # Pick base and largest scales from a bound using only pair weights.
            p, upper, prev = 1, 0, 0
            data = []
            for t in range(2, L+1, 2):
                a, c = affine(w[t-2:t])
                p *= a
                upper = a*upper + 2**(t-2)*(2 if a == 3 else c)
                if t not in ends:
                    continue
                q = 3
                while 2*upper >= q*2**t:
                    q *= 3
                big = q
                while 2**(t-prev)*(8*upper+q*2**t) >= 8*big*2**t:
                    big *= 3
                data.append((t,p,upper,q,big))
                prev = t
            # Use a known prior class modulo the largest scale.
            m = max(row[-1] for row in data)
            ok = []
            for offset in range(2**L):
                x = pre + offset*m
                fits = True
                for t, p, upper, q, big in data:
                    d = 2**t
                    c = affine(w[:t])[1]
                    while q <= big:
                        y = ((p*pre+c)*pow(d, -1, q)) % q
                        label = (8*p*x//(d*q)) % 8
                        if (8*y-q*label) % (8*q)*d > d*q+8*upper:
                            fits = False
                            break
                        q *= 3
                    if not fits:
                        break
                if fits:
                    ok.append(x % (2**L))
                total += 1
            assert ok == [r]
    print("sparse entrance trials", total)


def crossing():
    count = 0
    for w, _ in EXAMPLES:
        s = len(w)
        for i in range(s-9, s):
            for L in range(s-i+1, 13):
                v = (w+w)[i:i+L]
                p, c = affine(v)
                a, d = v.count('1'), 2**L
                for h in range(a+4):
                    x = residue(w, i, L, max(0,h-a))
                    y = residue(w, (i+L) % s, 0, h)
                    assert (p*x+c-d*y) % (d*3**h) == 0
                    count += 1
    print("seam-crossing windows", count)


def certificate(w, n, arcs):
    s, r = len(w), w.count('1')
    f = (r*r-1).bit_length()
    assert height_ok(w, n) and 2*n < r*r and residue(w, 0, f, 2) == n
    assert all(w[:j].count('1')*s >= r*j for j in range(s))
    assert (s, r) == (54, 34) and 2**(s*r) >= 8*3**(r*r)
    assert w not in (w+w)[1:-1]
    B = list(bands(w, n, True))
    budget = n*(2**s-3**r)
    total = fixed = last = 0
    extra = []
    for i, j, h in arcs:
        assert last <= i < j
        last = j
        lo, hi = B[i][:2]
        bot, top = B[j][:2]
        p, c = affine(w[i:j])
        d = 2**(j-i)
        m = 3**h
        res = residue(w,j,0,h)
        value, x, y = min((d*y-p*x, x, y)
                          for x in range(lo,hi+1)
                          for y in range(bot+(res-bot) % m, top+1, m)
                          if d*y >= p*x)
        scale = 2**i*3**(r-w[:j].count('1'))
        assert c <= value <= (p << w[i:j].count('0'))-d
        total += scale*value
        fixed += scale*c
        extra.append(scale*(value-c))
        print((i,j), (x,y), "residue", res, "cost", value, "ordinary", c)
        if w == TWO:
            assert (scale*value < budget and value > c)
    assert fixed <= budget < total
    if w == TWO:
        assert all(total-x <= budget for x in extra)
    print("excess / 3**34", total-budget, float(F(total-budget,3**r)))
    return total-budget


if __name__ == '__main__':
    identity()
    prefix_test()
    crossing()
    sparse()
    assert certificate(*EXAMPLES[1], [(0,19,3),(20,24,3),(25,29,3),(31,34,3),(35,38,3)]) == 1588242927321088
    assert certificate(TWO, 31, [(2,16,4),(33,39,3)]) == 295416123082619
