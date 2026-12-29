"""Part XXII. Exact finite checks only. Run with python -B."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd
import verify_budget_entropy as ve
from verify_phase_bands import height_ok


def ceil(x):
    return -(-x.numerator // x.denominator)


def check_low(w, n, H=32):
    S, R = len(w), w.count('1')
    rho = ve.powers(w)
    U = n/rho[-1]
    V = U-n
    C = sum(1/(3*rho[i]) for i, bit in enumerate(w) if bit == '1')
    assert height_ok(w, n) and C <= V
    rows = [i for i in range(S) if w[i] == '1' and rho[i] <= H]
    assert (3*V*rho[-1]/2-Q(R,H))/(1/rho[-1]-Q(1,H)) <= len(rows) <= 3*H*V
    M, slots = ve.el.phase_slots(w, n, 1, 1)
    hist = Counter((w+w)[S+i-2:S+i] for i in rows)
    print(S, 'steps: low odds', len(rows), 'past two bits', sorted(hist.items()))
    if S == 62:
        assert slots[8][0] % M == slots[35][0] % M
        assert (rho[8]-rho[35])*U < M
        assert (rho[8]*(n+1-Q(2, 3)**5)+M)/rho[35] > U
    else:
        y = ve.ordered_path(w, n, M, slots, False)
        assert y[-1] == n and len(set(y[:-1])) == S
        assert all(y[i]/rho[i] <= y[i+1]/rho[i+1] for i in range(S))


def local_rise(f, h):
    """A single exact low contact and ascent. No assertion about a full word."""
    M = 2**f*3**h
    A = 1
    while 3*M*Q(2, 3)**A >= Q(1, 10000):
        A += 1
    G = A+20
    gamma = Q(3, 20000)
    for j in range(1, 1000):
        s = (3**j).bit_length()-1-4
        if s < 0:
            continue
        r = Q(3**j, 1 << s)
        if not 23 < r < 24:
            continue
        y = 2**(A+f)*3**h - 1
        n = (y-gamma)//r - 10
        P = (y-gamma)/r-n
        if Q(1, 4) < (P*r) % 1 < Q(1, 2):
            break
    else:
        raise AssertionError('no local test point')
    assert n > 0 and (y+1) % (M << A) == 0
    B = ceil(P*r)
    x, scale = y, r
    assert B/scale-(Q(x,1)/scale-n) > Q(16, 1000)
    for i in range(G):
        assert x % M == M-1 and 0 < x-n*scale <= B
        B = (3*B+2)//2
        z = (3*x+1)//2
        x = z+(-1-z) % M
        if i < A:
            assert x == z
        scale *= Q(3, 2)
    P1 = x/scale-n
    assert 1 < r*(P1-P) < Q(1001, 1000)
    assert B/scale-P1 > Q(1, 100)
    print('rise: M, A, j, r, scaled cost', M, A, j, float(r), float(r*(P1-P)))


def gap_check():
    # Exhaust pairs of parity counts, including those without matching residues.
    # Use an exact rational weakening of R delta and beta in (5).
    for S, R in [(54, 34), (62, 39), (886, 559), (2024, 1277)]:
        if gcd(S, R) != 1:
            continue
        M, n = 6, 12*R
        ratio = Q(1 << S, 3**R)
        assert 1 < ratio
        # ln 2 > 2/3 and ln x <= x-1.
        delta_cap = Q(3, 2)*(ratio-1)
        beta_cap = Q(3*R*M, 2*n)*ratio
        assert beta_cap < 1
        close = []
        for e in range(R+1):
            a = 3**e
            for l in (a.bit_length()-1, a.bit_length()):
                if not 0 < l < S:
                    continue
                # An effective pair must have |rho_i-rho_j| < M/n.
                # Since min(rho) >= 1/ratio, test the ratio of the two.
                if Q(max(a, 1 << l), min(a, 1 << l)) < 1+ratio*Q(M, n):
                    close.append((e, l))
                    assert e*delta_cap >= 1-beta_cap
        print('gap check: S, R, near pairs', S, R, close)


if __name__ == '__main__':
    check_low(ve.W, 31)
    check_low(*ve.el.EXAMPLES[3])
    for f, h in [(1, 1), (2, 2), (4, 3), (6, 6)]:
        local_rise(f, h)
    gap_check()
