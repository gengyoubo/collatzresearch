"""Checks for the ternary history transfer and the low-return decoder (part XXV)."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import log2, prod, ceil
from verify_phase_bands import EXAMPLES, affine, residue
from verify_budget_entropy import powers
from verify_entropy_loss import phase_slots


def entropy(rows):
    c = Counter(rows)
    n = sum(c.values())
    return log2(n) - sum(x * log2(x) for x in c.values()) / n


def power(rows):
    # n * entropy = n log n - log power, so chain rules are integer identities.
    return prod(x**x for x in Counter(rows).values())


def ternary_check(w):
    sites = [i for i, b in enumerate(w) if b == '1']
    R, S = len(sites), len(w)
    gaps = [j-i for i, j in zip(sites, sites[1:]+[S+sites[0]])]
    prev = [0]*R
    total = 0
    for h in range(1, min(10, R) + 1):
        y = [residue(w, i, 0, h) for i in sites]
        nxt = y[1:] + y[:1]
        assert all((2**d * b-3*a-1) % 3**h == 0 for a, b, d in zip(prev, nxt, gaps))
        assert power(zip(gaps, prev)) == power(zip(gaps, nxt))
        loss = entropy(zip(gaps, nxt)) - entropy(nxt)
        total += loss
        assert total <= h * entropy(gaps) - entropy(y) + 1e-8
        # Check decoding of all h-gap histories from length, residue, floor.
        histories = {}
        for j, r in enumerate(y):
            ds = tuple((gaps+gaps)[j+R-h:j+R])
            block = ''.join('1'+'0'*(d-1) for d in ds)
            a, c = affine(block)
            length = sum(ds)
            assert a == 3**h
            assert c == (c//a)*a + ((1 << length)*r) % a
            assert histories.setdefault((length, r, c//a), ds) == ds
        prev = y


def decode(ell, a, x, t, F):
    # First pay the odd step at the start, then round to t mod F.
    P, D = 3**a, 1 << ell
    y = t + F * ceil(Q(P*x+P//3-D*t, D*F))
    c = D*y - P*x
    bits = []
    for _ in range(ell):
        b = c % 2
        if b:
            if not a:
                return None
            a -= 1
            c -= 3**a
        if c < 0:
            return None
        c //= 2
        bits.append(str(b))
    if a or c:
        return None
    return ''.join(bits), y


def check_arcs():
    cases = 0
    for ell in range(1, 13):
        for tail in product('01', repeat=ell-1):
            v = '1'+''.join(tail)
            a = v.count('1')
            P, c = affine(v)
            D = 1 << ell
            # Both endpoints low at threshold H, all interior odd inputs above H.
            rho = powers(v)
            H = max(1, rho[-1])
            if any(b == '1' and rho[j] <= H for j, b in enumerate(v) if j):
                continue
            F = 2
            while 3*F < a-1:
                F *= 2
            for shift in (0, D, 2*D):
                x = (-c * pow(P, -1, D)) % D + shift
                y = (P*x+c)//D
                if y % 2 == 0:
                    continue
                assert (c-P//3) < F*D
                assert decode(ell, a, x, y % F, F) == (v, y)
                cases += 1
    print("Exact low-return reconstructions:", cases)


def check_candidates():
    for index, (w, n) in enumerate(EXAMPLES):
        rho = powers(w)
        M, slots = phase_slots(w, n, 1, 1)
        counts = []
        for H in (2, 3, 4, 8):
            visits = [i for i, b in enumerate(w) if b == '1' and rho[i] <= H] + [len(w)]
            rejects = []
            for i, j in zip(visits, visits[1:]):
                arc = w[i:j]
                a = arc.count('1')
                F = 2
                while 3*F < a-1:
                    F *= 2
                t = residue(w, j % len(w), F.bit_length()-1, 0)
                lo, hi = slots[i]
                if not any((pair := decode(j-i, a, x, t, F)) and pair[0] == arc
                           for x in range(lo, hi+1, M)):
                    rejects.append((i, j))
            counts.append((len(rejects), len(visits)-1))
        print("candidate", index+1, "empty arcs / arcs at H=2,3,4,8:", counts)
        assert all(rejected > 0 for rejected, _ in counts)
    w, n = EXAMPLES[3]
    M, slots = phase_slots(w, n, 1, 1)
    assert (slots[8], slots[52]) == ((91, 91), (41, 41))
    P, c = affine(w[8:52])
    assert P == 3**27 and residue(w, 52, 4, 0) == 9
    target = (41 << 44) - 91*P
    assert target - c == 2**26 * 3**9
    assert decode(44, 27, 91, 9, 16) is None
    x = 91
    odds = 0
    for _ in range(44):
        odds += x % 2
        x = (3*x+1)//2 if x % 2 else x//2
    assert (odds, x) == (28, 122)


def families(S, first=0):
    # Every linear disjoint family, allowing adjacent arcs and uncovered sites.
    # Every cyclic family has a cut of this form, and we test every word.
    yield ()
    for i in range(first, S):
        for j in range(i+1, S+1):
            for rest in families(S, j):
                yield ((i, j),) + rest


def check_transfer():
    cases = 0
    for S in range(2, 8):
        families_s = [arcs for arcs in families(S) if 0 < len(arcs) < S]
        for bits in product('01', repeat=S):
            w = ''.join(bits)
            R = w.count('1')
            if R in (0, S):
                continue
            # 2**(S * Delta_L), stored as numerator and denominator.
            delta = {}
            for L in range(1, S+1):
                p = power((w+w)[i:i+L] for i in range(S))
                delta[L] = (p*S**((L-1)*S), (R**R*(S-R)**(S-R))**L)
            for arcs in families_s:
                words = [w[i:j] for i, j in arcs]
                T = len(words)
                d = max(map(len, words))
                a = sum(v.count('1') for v in words)
                b = sum(map(len, words))-a
                # Exponentiate (14) after multiplying by S, cancel T**T.
                lhs = power(words) * S**(a+b) * (S-T)**(S-T)
                rhs = S**S * R**a * (S-R)**b
                for L in range(d, S+1):
                    N = L-d+1
                    num, den = delta[L]
                    assert lhs**N * den <= rhs**N * num
                    cases += 1
    print("Exact entropy transfer comparisons:", cases)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    tested = 0
    for S in range(2, 11):
        for rest in product("01", repeat=S-1):
            w = '1'+''.join(rest)
            if S <= 2*w.count('1') and 3**w.count('1') < 2**S:
                ternary_check(w)
                tested += 1
    print("Cyclic words tested:", tested)
    for w, n in EXAMPLES:
        ternary_check(w)
    check_arcs()
    check_candidates()
    check_transfer()
