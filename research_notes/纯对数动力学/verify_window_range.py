"""Part XXVIII. All exclusion decisions are exact. Run with python -B."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, log2
import verify_phase_bands as vb
from verify_entropy_transfer import construct


def pair_tests():
    total = 0
    for k in range(2, 10):
        paths = {}
        for n in range(1, 2**k+1):
            path = [n]
            w = vb.bits(n, k)
            for bit in map(int, w):
                n = (3**bit*n+bit)//2
                path.append(n)
            paths[w] = path
        assert len(paths) == 2**k
        for j in range(1, k):
            for i in range(j):
                rows = {(w[:j], (x[j]-x[i]) % 2**(k-j)) for w, x in paths.items()}
                assert len(rows) == 2**k
                total += len(rows)
    print("pair bijection rows", total)


def cut(z, m, W):
    # Breakpoints s and s+m/2 change the count at the NEXT integer.
    N = len(z)
    assert N and m % 2 == 0
    ends = sorted({0, m} | {x for x in z} | {(x+m//2) % m for x in z})
    histogram = Counter()
    for l, r in zip(ends, ends[1:]):
        t = sum((x-l-1) % m < m//2 for x in z)
        histogram[t] += r-l
    assert sum(histogram.values()) == m
    if m <= 128:
        assert histogram == Counter(sum((x-a) % m < m//2 for x in z) for a in range(m))
    den = 1
    display = 0
    for t, k in histogram.items():
        for u in (t, N-t):
            den *= u**(u*k)
            if u:
                display += k*u*log2(N/u)/(2*N)
    return N**(N*m) > (den << (2*W*N)), display


def examples():
    for name, (w, n) in zip('ABCDX', (*vb.EXAMPLES, (construct(), 703))):
        r, s = w.count('1'), len(w)
        q = 3**r
        f = (r-1).bit_length()+1
        m, W = 1 << f, (2*r+2)//3
        z = []
        for i, (lo, hi, p, a, _) in enumerate(vb.bands(w, n, True)):
            if i == s or w[i] == '0' or w[i-1] == '1':
                continue
            if 3*n*(2**s-q)*a <= 2*r*q*p:
                z.append((vb.residue(w, i, f, 0)-a*n//p) % m)
        excluded, score = cut(z, m, W)
        assert excluded == (name != 'D')
        print(name, len(z), m, W, round(score, 6), excluded)


def ternary_gap():
    # Varying the position of the last one, keeping length and weight.
    for h in range(1, 7):
        q = 3**h
        period = 2*q//3
        length = 100+period
        offset = 3*vb.affine('1'*h)[1]*pow(2, -length, q)
        residues = set()
        for g in range(40, 40+period):
            w = '1'*h + '0'*(length-g-h) + '1' + '0'*(g-1)
            x = vb.residue(w, 0, 1, h)
            assert (x-offset-pow(2, -g, q)) % q == 0
            residues.add(x)
        assert residues == {x for x in range(2*q) if x % 2 and x % 3}
    print("ternary last-gap periods through h=6")


def span(sets):
    """Minimum length of an interval hitting every finite list."""
    return min(max(min(y for y in A if y >= x) for A in sets)-x
               for x in set().union(*sets) if all(max(A) >= x for A in sets))


def ordered_example():
    # Synthetic valley data. Every adjacent pair admits nondecreasing lifts,
    # yet the sum of forced ranges exceeds the entire common budget.
    V, m, n = 60, 54, 1001
    lists = []
    for j in range(12):
        rho = Q(2000+j, 1000)
        r = (1, 29)[j % 2]
        A = {Q(x, 1)/rho-n for x in range(r, 2300, m) if n*rho <= x <= (n+V)*rho}
        assert len(A) >= 2
        lists.append(A)
    assert all(min(a) <= max(b) for a, b in zip(lists, lists[1:]))
    cost = 0
    for j in range(0, len(lists), 2):
        a, b = lists[j:j+2]
        assert span([a, b]) == min(abs(x-y) for x, y in product(a, b))
        cost += span([a, b])
    assert cost > V
    print("synthetic pair spans", float(cost), ">", V)


def positive(rows, n, E, M, small, large):
    """Eq. (10) with f=1. Rows are (rho, prepaid, residue).
    Ceil is left continuous. Test zero, all jump locations and the right end.
    """
    cuts = {Q(0), E}
    for a, b, _ in rows:
        for k in range(ceil(a*(n+b)), floor(a*(n+b+E))+1):
            cuts.add(Q(k)/a-n-b)
    for t in cuts:
        seen = {}
        for a, b, r in rows:
            g = (ceil(a*(n+b+t)) % M)//small
            z = ((r-small*g) % M)//large
            if seen.setdefault((g, r % 2), z) != z:
                break
        else:
            return False
    return True


def check_aligned():
    # Finite synthetic example. Same future, all histories are ternary units.
    assert positive([(Q(2), 0, 1), (Q(2), 0, 29)], 101, Q(80), 54, 6, 15)
    assert not positive([(Q(2), 0, 1), (Q(2), 0, 5)], 101, Q(80), 54, 6, 15)
    checked = hits = 0
    for M, small, large in ((18, 2, 5), (54, 6, 15)):
        for a, b in product((Q(3, 2), Q(2), Q(7, 4)), repeat=2):
            for r, s in product(range(1, M, 2), repeat=2):
                if not r % 3 or not s % 3:
                    continue
                n, E = 17, Q(40)
                rows = [(a, 0, r), (b, Q(int(a != b), 3), s)]
                lists = [{Q(x)/u-n-v for x in range(y, 130, M)
                          if 0 <= Q(x)/u-n-v <= E} for u, v, y in rows]
                assert all(lists)
                checked += 1
                if positive(rows, n, E, M, small, large):
                    assert max(a, b)*span(lists) >= large-small+1
                    hits += 1
    assert hits
    print("aligned entropy checks", checked, "strictly positive", hits)


def local_windows():
    # True open integer orbit segments suffice for (13) and the actual
    # common left endpoint in (10). Use exact dyadic boundaries.
    checked = 0
    for n in range(101, 400):
        x, rho = n, Q(1)
        rows = []
        for _ in range(80):
            bit = x % 2
            if bit:
                k = rho.numerator.bit_length()-rho.denominator.bit_length()+1
                k -= int(rho < Q(2)**(k-1))
                assert Q(2)**(k-1) <= rho < Q(2)**k
                rows.append((k, rho, x))
            x = (3**bit*x+bit)//2
            rho *= Q(3**bit, 2)
        k, N = Counter(i for i, _, _ in rows).most_common(1)[0]
        A, pre, cost = Q(2)**k, Q(0), Q(0)
        points = []
        for i, u, x in rows:
            if i == k:
                points.append((u, pre, x, x/u-n-pre))
            if i < k:
                pre += 1/(3*u)
            else:
                cost += 1/(3*u)
        assert 3*A*cost <= 4*N
        for j in range(0, N-2, 3):
            group = points[j:j+3]
            t = group[0][3]
            for u, prepaid, x, v in group:
                g = (ceil(u*(n+prepaid+t)) % 54)//6
                z = ((x-6*g) % 54)//15
                assert 0 <= 15*z <= 5+A*(v-t)
            checked += 1
    print("true open orbit groups", checked)


if __name__ == '__main__':
    pair_tests()
    examples()
    ternary_gap()
    ordered_example()
    check_aligned()
    local_windows()
