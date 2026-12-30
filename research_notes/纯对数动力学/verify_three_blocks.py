"""Integer checks for the three-block obstruction. No random sampling."""
from fractions import Fraction as F
from collections import defaultdict


def block(x, b):
    n, c = 0, 0
    for j in range(b):
        bit = x % 2
        c = (3 if bit else 1)*c + (bit << j)
        n += bit
        x = ((3 if bit else 1)*x+bit)//2
    return n, c, x


def identity():
    checked = 0
    for b in range(1, 7):
        n = 1 << b
        for z in range(1 << (3*b)):
            u, cu, x = block(z, b)
            v, cv, y = block(x, b)
            w, cw, _ = block(y, b)
            q = 3**u
            a = q*3**v
            m = pow(a, -1, n*n)
            h = cu*pow(n**3, -1, q) % q
            r = -cw*pow(3**w, -1, n) % n
            assert y % n == r and (x-n*n*h) % q == 0
            beta, s = divmod(-m*cv, n)
            digit = (beta + m*r) % n
            assert digit == ((x-n*n*h)//(n*q)) % n
            assert digit == ((-m*cv + n*m*r) % (n*n))//n
            checked += 1
    print("three-block words:", checked)


def fibers():
    # Verify the exact finite packing test for a selection of b,u and every v.
    for b in (6, 10, 14, 16):
        n = 1 << b
        groups = defaultdict(list)
        for x in range(n):
            v, c, _ = block(x, b)
            groups[v].append(c)
        maximum = 0
        for u in (0, b*63//100, b):
            for v, cs in groups.items():
                assert len(set(cs)) == len(cs)
                a = 3**(u+v)
                m = pow(a, -1, n*n)
                delta = min(min((a*i) % (n*n), (-a*i) % (n*n))
                            for i in range(1, n))
                assert 1 <= delta <= n*n
                occupied = set()
                hist = defaultdict(int)
                for c in cs:
                    digit = (-m*c//n) % n
                    key = digit, c//delta
                    assert key not in occupied
                    occupied.add(key)
                    hist[digit] += 1
                maximum = max(maximum, max(hist.values()))
        print("b, max observed fiber (u=0, floor(.63b), b):", b, maximum)


def log_bounds(x):
    # atanh with geometric remainder, used only for elementary constants
    assert 1 <= x <= 4
    t = (x-1)/(x+1)
    lo = sum(2*t**(2*i+1)/(2*i+1) for i in range(50))
    return lo, lo + 2*t**101/(101*(1-t*t))


def constants():
    a, b = log_bounds(F(2))
    def base2(x):
        lo, hi = log_bounds(x)
        return lo/b, hi/a
    t0, t1 = base2(F(3))
    assert F('1.58496') < t0 < t1 < F('1.585')
    p0, p1 = F('.6309297'), F('.6309298')
    assert p0*t1 < 1 < p1*t0
    l0, l1 = base2(p0/(1-p0))[0], base2(p1/(1-p1))[1]
    assert F('.77') < l0 < l1 < F('.8')
    def h(p, index):
        return p*base2(1/p)[index] + (1-p)*base2(1/(1-p))[index]
    assert F('.94995') < h(p1, 0) < h(p0, 1) < F('.94996')
    assert (2*p1-1)**2 < F('.07')
    assert 4*p1*(1-p1)*F('.05004') > F('.0466')
    assert b/2 < F('.35')
    assert F('1.6')/F('.77') < F('2.1') and 1/F('.94995') < F('1.1')
    assert 1/(2*F('.77')) + 1/(F('.94995')*F('1.58')) < F('1.4')
    assert F('.6')**2 > F('.35') and F('.42')**2 > F('.35')/2
    assert F('2.4')+F('.07')*F('1.6') == F('2.512')
    assert F('1.07')*F('.8')+F('.07')*F('1.6') == F('.968')
    root2 = F('5.2')*((F('2.512')*F('.42'))**2/F('3.1')+(F('.968')*F('.6'))**2)
    assert root2 < F('1.91')**2
    assert F('2.512')*F('1.4')+F('3.2')+F('1.07')*F('5.2') < F('12.3')
    assert F('.046')-F('1.91')*F('.02')-F('12.3')*F('.0004') == F('.00288')
    print("strict gap > 0.00288 bit per b")


if __name__ == "__main__":
    constants()
    identity()
    fibers()
