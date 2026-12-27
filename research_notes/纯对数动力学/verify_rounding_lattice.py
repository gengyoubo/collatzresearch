"""Exact arithmetic checks for G2.2' rounding costs. Run without -O."""
import sys
sys.dont_write_bytecode = True

from itertools import product
from math import gcd
from fractions import Fraction
from verify_phase_bands import EXAMPLES, affine, bits, residue, height_ok, bands


def weights(w):
    left = w.count("1")
    out = []
    for i, bit in enumerate(w):
        left -= int(bit)
        out.append((1 << i)*3**left)
    return out


def split(w, t, j):
    """Minimum nonnegative cost congruent to t mod 2^j * 3^(R-a_j)."""
    b = weights(w)
    rem = t
    e = [0]*len(w)
    for i in range(j):
        assert rem % (1 << i) == 0
        e[i] = (rem >> i) % 2
        rem -= b[i]*e[i]
    power = 1
    for i in range(len(w)-1, j-1, -1):
        if w[i] == '1':
            assert rem % power == 0
            e[i] = (rem//power)*(-1)**(i % 2) % 3
            rem -= b[i]*e[i]
            power *= 3
    g = (1 << j)*power
    assert rem % g == 0
    return t-rem, g, rem//g, e


def check_small():
    words = tests = 0
    for s in range(1, 8):
        for chars in product('01', repeat=s):
            w = ''.join(chars)
            b = weights(w)
            P, c = affine(w)
            Q = 1 << s
            assert sum(b) == Q - P + 2*c
            # Unbounded knapsack is independent of the carry computation.
            reachable = [True]+[False]*(sum(b)+2)
            for v in b:
                for t in range(v, len(reachable)):
                    reachable[t] |= reachable[t-v]
            assert max((i for i in range(len(reachable)) if not reachable[i]),
                       default=-1) == 2*c-P
            for j in range(s+1):
                top = sum(b[:j])+sum(2*b[i]*int(w[i]) for i in range(j,s))
                g = (1 << j)*3**w[j:].count('1')
                assert top-g == 2*c-P
                for t in (-2, -1, 0, 1, 2*c-P, 2*c-P+1, sum(b)//2, sum(b)):
                    u, gj, z, _ = split(w, t, j)
                    assert gj == g and (z >= 0) == (t >= 0 and reachable[t])
                    assert u <= top and u + gj*z == t
                    tests += 1
            words += 1
    print("independent knapsack checks:", words, "words,", tests, "splits")


def greedy(w, n, f, h):
    """Compute the ordered minimum by local windows, without the full c."""
    M = (1 << f)*3**h
    assert n % M == residue(w, 0, f, h)
    x = n
    e = []
    for i, bit in enumerate(map(int, w)):
        assert x % 2 == bit
        base = (3**bit*x+bit)//2
        lift = (residue(w, (i+1) % len(w), f, h)-base) % M
        assert lift in (0, M//2)
        x = base+lift
        e.append(int(lift != 0))
    return x, e


def check_examples():
    for label, (w, n) in zip("ABCD", EXAMPLES):
        P, c = affine(w)
        Q = 1 << len(w)
        d = (Q-P)*n-c
        assert height_ok(w, n)
        for f,h in ((1,1), (1,2), (2,2), (11,2)):
            M = (1 << f)*3**h
            end, e = greedy(w, n, f, h)
            assert d % M == 0 and (end-n) % M == 0
            L, _, z, digits = split(w, d//M, len(w))
            assert e == digits and z*M == n-end
            paid = Fraction(c+M*L, P)
            budget = Fraction((Q-P)*n, P)
            assert paid-budget == Fraction(Q*(end-n), P)
            for j in range(len(w)+1):
                assert (split(w, d//M, j)[2] < 0) == (paid > budget)
            if label == 'D' and M == 6:
                assert paid == budget and [i for i,v in enumerate(e) if v] == [33]
            else:
                assert paid > budget
            if M in (6,18):
                print(label, M, "end", end, "digits", sum(e), "paid/budget",
                      f"{float(paid):.8f}/{float(budget):.8f}")


WORD_E = "1101110111101001110110111111001101111010010100110011011110100111010011010110111011110100111011011111100110111101001010011001101111010011101001101011011101111010011101101111110011011110100101001100110111101001110110111111001101111010010100110011011110100111011011111100110110111010001111011011011101101101000110111000010"


def underspend():
    w = WORD_E
    n, s, r = 91, 319, 201
    Q, P = 1 << s, 3**r
    assert len(w) == s and w.count('1') == r and 8*P**r < 1 << (s*r)
    assert w not in (w+w)[1:-1] and height_ok(w,n) and 2*n < r*r
    assert all(s*w[:i].count('1') >= r*i for i in range(s+1))
    assert residue(w, 0, (r*r-1).bit_length(), 1) == n
    end, e = greedy(w, n, 1, 1)
    assert end == 85 and sum(e) == 15 and greedy(w,n,2,1)[0] == 235
    x = n
    for i, (lo,hi,*_) in enumerate(bands(w,n,True)):
        if i == s:
            assert lo <= n <= hi
        else:
            assert lo <= x <= hi and x%6 == residue(w,i,1,1)
            b = int(w[i])
            x = (3**b*x+b+6*e[i])//2
    assert x == end
    print("E: minimum and budget", float(Fraction(Q*end-P*n,P)),float(Fraction((Q-P)*n,P)))


def witness(p, q, prev_p, prev_q):
    """Check a member of the infinite construction in runs, no long word loops."""
    assert p*prev_q-q*prev_p == 1 and 2**p > 3**q and 2**prev_p < 3**prev_q
    s, r = 6*p-prev_p, 6*q-prev_q
    Q, P = 1 << s, 3**r
    D = Q-P
    assert gcd(s,r) == 1 and D > 0
    # For these examples R*delta > 3 follows also from D/Q <= ln(Q/P).
    assert r*D > 3*Q
    k = (q*q//8).bit_length()-1
    k -= 1-k%2
    n = (1 << k)-1
    f0 = (r*r-1).bit_length()
    prefix = bits(n, f0)
    assert prefix[:k] == '1'*k and n%3 and 2*n < r*r and 3*n*D <= r*Q
    assert all(s*prefix[:i].count('1') >= r*i for i in range(1,f0+1))
    suffix = ''
    y = n
    pow3 = 1
    while pow3*3 <= q:
        gap = next(g for g in range(2,6) if ((1 << g)*y-1) % 9 in (3,6))
        y = ((1 << gap)*y-1)//3
        suffix = '1'+'0'*(gap-1)+suffix
        pow3 *= 3
    a = r-(prefix+suffix).count('1')
    b = s-f0-len(suffix)-a
    assert a>0 and b>0 and s<2*r
    suffixP, suffixC = affine(suffix)
    assert pow3 == suffixP and (1 << len(suffix))*n == suffixP*y+suffixC
    # Concatenate prefix, a ones, b zeros and suffix.
    c = 3**a*affine(prefix)[1]+(1 << f0)*(3**a-2**a)
    c = c*suffixP + (suffixC << (s-len(suffix)))
    d = n*D - c
    all_one = D+2*c
    assert c <= 3*P and d > 0
    # Every smooth modulus in this entire interval is compatible and underspends.
    cap = min(pow3, 1 << f0, (d-1)//all_one)
    assert cap >= q//500 and cap >= 6
    assert n*D > 2*c*Q//P  # sufficient to fail IX's dyadic upper bound
    print("family S R n", s, r, n, "H", float(Fraction(c,D)),
          "all admissible M <=", cap, "strictly below budget")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Please run without -O")
    check_small()
    check_examples()
    underspend()
    witness(485,306,84,53)
    witness(24727,15601,1054,665)
    witness(125743,79335,50508,31867)
