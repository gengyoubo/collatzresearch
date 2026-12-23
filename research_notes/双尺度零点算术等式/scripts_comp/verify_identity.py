"""Step 1: verify 2^{2p} z = B_p x + C_p on random words/rationals; and that B_p x + C_p = 0 at actual zeros;
and the key lemma: for every parity word of length 2p and every r, x* = -C_p/B_p has that parity word (genuine)."""
import random, sys
from fractions import Fraction as F
from itertools import product
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
random.seed(1)
# (a) identity on random rationals with odd denominators
for trial in range(3000):
    b = random.choice([1,1,1,3,5,7,23,139,-1,-139]); a = random.randint(-10**6, 10**6)
    p = random.randint(1, 12); r = random.randint(0, p+2)
    num = orbit_num(a, b, 2*p+1)
    xs = [F(t, b) for t in num]; par = [t & 1 for t in num]
    B, C = BC(par, p, r)
    assert 2**(2*p)*zval(xs, 0, p, r, par) == B*xs[0] + C
print('identity 2^{2p} z = B x + C: 3000 random checks OK')
# (b) genuineness: every word w of length 2p gives x*=-C/B whose parity word is w
cnt = 0
for p in range(1, 7):
    for r in range(0, p+2):
        B = (2**p-3**r)**2
        for w in product((0,1), repeat=2*p):
            _, C = BC(w, p, r)
            x = -C/B
            assert x.denominator % 2 == 1
            num = orbit_num(x.numerator, x.denominator, 2*p)
            assert tuple(t & 1 for t in num) == w, (p, r, w)
            assert zval([F(t, x.denominator) for t in orbit_num(x.numerator, x.denominator, 2*p+1)], 0, p, r, list(w)) == 0
            cnt += 1
print('genuineness lemma: all', cnt, 'words (p<=6, 0<=r<=p+1) give a genuine zero x* with that word')
