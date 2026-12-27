"""Exact checks for the Boolean formulation. Run python verify_bool_poly.py."""
import sys
sys.dont_write_bytecode = True

from itertools import combinations, permutations, product
from math import comb, gcd
from verify_phase_bands import affine, bits, EXAMPLES
from verify_g22 import WORDS, strip, rotate
from verify_rounding_lattice import WORD_E


def slice_mod(w, k):
    """Evaluate only the surviving graded terms, grouped by largest index."""
    r = w.count('1')
    mask = (1 << k)-1
    out = 0
    for t, i in enumerate(i for i, ch in enumerate(w[:k]) if ch == '1'):
        for m in range(1, min(t+1, k-i, (k+1)//2)+1):
            out += comb(t,m-1)*(-1)**(m-1)*3**(r-m)*(1 << (i+m-1))
    return out & mask


def small():
    tested = 0
    for s in range(1, 11):
        for chars in product('01', repeat=s):
            w = ''.join(chars)
            at = [i for i, b in enumerate(w) if b == '1']
            r = len(at)
            P, c = affine(w)
            forward = backward = zeros = 0
            for m in range(1, r+1):
                for A in combinations(at, m):
                    forward += (1 << (min(A)+m-1))
                    backward += (-1)**(m-1)*3**(r-m)*(1 << (max(A)+m-1))
            zero_at = [i for i,b in enumerate(w) if b == '0']
            for m in range(1, len(zero_at)+1):
                for A in combinations(zero_at, m):
                    zeros += (1 << min(A))*(-2)**(m-1)*3**(s-min(A)-m)
            assert c == forward == backward and zeros == c+(1 << s)-P
            for k in range(1,s+2):
                assert slice_mod(w,k) == c % (1 << k)
            tested += 1
    print("Boolean expansions and modular truncations:", tested, "words")


def degree():
    count = 0
    for m in range(1,10):
        for prefix, suffix in (('', ''), ('101','001'), ('', '111'), ('1010','')):
            x = 0
            for t in product((0,1), repeat=m):
                w = prefix + ''.join(map(str,t)) + ''.join(str(1-b) for b in reversed(t)) + suffix
                x += (-1)**sum(t)*affine(w)[1]
            assert x == 2**len(prefix)*3**suffix.count('1')*4**(m-1)
            count += 1
    print("Mixed difference certificates:", count)


def general_cuts():
    # Enumerate every matching once, including separated and crossing switches.
    count = empty = 0
    for t in range(1, 5):
        for endpoints in combinations(range(8), 2*t):
            for right in permutations(endpoints):
                left = right[::2]
                if tuple(sorted(left)) != left:
                    continue
                pairs = list(zip(left, right[1::2]))
                if any(l >= r for l,r in pairs):
                    continue
                lo, hi = max(left), min(right[1::2])
                free = sorted(set(range(8))-set(endpoints))
                for fixed in product('01', repeat=len(free)):
                    w = ['0']*8
                    for i,b in zip(free,fixed):
                        w[i] = b
                    expected = sum(2**(t+i-2)*3**w[i:].count('1')
                                   for i in range(lo+1,hi+1))
                    actual = 0
                    for bits0 in product((0,1),repeat=t):
                        for (l,r),b in zip(pairs,bits0):
                            w[l],w[r] = str(b),str(1-b)
                        actual += (-1)**sum(bits0)*affine(w)[1]
                    assert actual == expected
                    count += 1
                    empty += lo >= hi
    print("General switch differences, no common cut", count, empty)


def two_ends():
    # Compute y,z as fractions even on invalid paths to check the identity itself.
    from fractions import Fraction
    tested = empty = 0
    for w in map(''.join, product('01', repeat=8)):
        P, C = affine(w)
        for i in range(9):
            for j in range(i,9):
                a, u = affine(w[:i])
                b, v = affine(w[i:j])
                c, s = affine(w[j:])
                for n in (1, 31):
                    y = Fraction(a*n+u, 2**i)
                    z = Fraction(2**(8-j)*n-s, c)
                    assert C-n*(256-P) == 2**i*c*(v+b*y-2**(j-i)*z)
                    tested += 1
                    empty += i == j
    print("Two-end cuts, empty middle", tested, empty)


def candidate(w, n):
    s, r = len(w), w.count('1')
    f = (r*r-1).bit_length()
    assert w[:f] == bits(n, f)
    y = n
    for bit in w[:f]:
        y = (3**int(bit)*y+int(bit))//2
    tail = w[f:]
    for k in range(1, len(tail)+1):
        mod = 1 << k
        val = (pow(3,tail.count('1'),mod)*y+slice_mod(tail,k)) % mod
        if val:
            assert val == mod//2 and w[f+k-1] != bits(n, f+k)[-1]
            print("S,n,f,k,degree,residue", s, n, f, k,
                  min(tail.count('1'),tail.count('0'),(k+1)//2), val)
            return
    raise AssertionError("matched the entire future")


def blocks():
    # Equal-length and equal-weight templates, including the sharp m = 2 example.
    w = rotate(WORDS[0], 13)
    L, r = 27, 17
    u, v = w[:L], w[L:]
    X, Y = 2**L, 3**r
    A, B = affine(u)[1], affine(v)[1]
    assert u.count('1') == v.count('1') == r
    diff = abs(A-B)
    assert 0 < diff < X*X
    D = X*X - Y*Y
    c = [affine(rotate(w,i))[1] for i in range(54)]
    E = min(strip(abs(a-b))[0] for a,b in combinations(c,2))
    assert w not in (w+w)[1:-1] and 8*3**(34*34) < 2**(54*34) and E > D
    print("m=2: D,E", D,E)
    count = 0
    for m in range(3,11):
        for p in product('01',repeat=m):
            t = ''.join(p)
            if t in (t+t)[1:-1]:
                continue
            W = ''.join(u if b == '0' else v for b in t)
            if W in (W+W)[1:-1]:
                continue
            nums = [affine(rotate(W,j*L))[1] for j in range(m)]
            assert nums[0] == sum((A if b=='0' else B)*X**i*Y**(m-1-i)
                                  for i,b in enumerate(t))
            E0 = min(strip(abs(a-b))[0] for a,b in combinations(nums,2))
            assert E0*X**2 < diff*(X**m - Y**m)
            count += 1
    print("m >= 3: primitive oriented two-template words", count)


def varying_weights():
    templates = ('10101', '11010', '10100')
    L, X = 5, 32
    tested = coprime = 0
    for m in range(3, 9):
        for p in product(templates, repeat=m):
            if len(set(p)) == m or len({v.count('1') for v in p}) < 2:
                continue
            w = ''.join(p)
            if w in (w+w)[1:-1]:
                continue
            R = w.count('1')
            D = X**m - 3**R
            common = max(set(p), key=lambda v: (p.count(v), v))
            assert all(affine(v)[0] < X and 8*affine(v)[1] <= X*X for v in p)
            nums = sorted(affine(rotate(w,i*L))[1] for i,v in enumerate(p) if v == common)
            gaps = [y-x for x,y in zip(nums, nums[1:])]
            assert all(g > 0 and g % X == 0 for g in gaps)
            assert 16*(len(nums)-1)*min(gaps) <= 3*(m-1)*X*D < 16*(len(nums)-1)*X*D
            tested += 1
            coprime += gcd(R, len(w)) == 1
    print("Different weights: primitive words, coprime parameters", tested, coprime)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O.')
    small()
    degree()
    general_cuts()
    two_ends()
    for word, n in [*EXAMPLES, (WORD_E, 91)]:
        candidate(word, n)
    blocks()
    varying_weights()
