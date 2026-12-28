"""Part XVIII. Exact integer checks. Floating point is used for display only."""
from collections import Counter
from itertools import product
from math import gcd, log2
from random import Random


def data(word):
    c = a = 0
    for j, b in enumerate(word):
        if b == '1':
            c = 3*c + (1 << j)
            a += 1
    D = (1 << len(word)) - 3**a
    g = gcd(c, D)
    return a, c, D, g


def small_rotation(w, a):
    t = min(range(len(w)), key=lambda i: len(w)*w[:i].count('1')-i*a)
    return w[t:]+w[:t]


def key(w):
    l = len(w)
    a, c, D, g = data(w)
    z = small_rotation(w, a)
    _, cz, _, gz = data(z)
    assert gz == g and cz < l*max(1 << l, 3**a)
    d = 0
    while l * 3**(d+1) <= g:
        d += 1
    assert d < l
    if not d:
        return a, g, z, z, d
    if D > 0:
        keep = z[:l-d]
        assert g*(1 << (l-d)) > cz
    else:
        keep = z[d:]
        assert g*3**keep.count('1') > cz
    return a, g, keep, z, d


def subword_checks(limit):
    total = deleted = 0
    for l in range(1, limit+1):
        seen = {}
        for bits in product('01', repeat=l):
            w = ''.join(bits)
            a, g, keep, z, d = key(w)
            assert seen.setdefault((a, g, keep), z) == z
            _, c, D, _ = data(w)
            n = (-c*pow(3**a, -1, 1 << l)) % (1 << l) + (1 << l)
            y, rem = divmod(3**a*n+c, 1 << l)
            assert not rem and gcd(D, y-n) == g
            total += 1
            deleted += int(d > 0)
    return total, deleted


def euler_word(k):
    # Edge u has multiplicity 5^(weight u) * 3^(k - weight u).
    edges = {}
    rng = Random(29)
    for bits in product('01', repeat=k-1):
        u = ''.join(bits)
        common = 5**u.count('1') * 3**u.count('0')
        edges[u] = ['0']*(3*common)+['1']*(5*common)
        rng.shuffle(edges[u])
    stack = [('0'*(k-1), '')]
    out = []
    while stack:
        u, b = stack[-1]
        if edges[u]:
            bit = edges[u].pop()
            stack.append((u[1:]+bit, bit))
        else:
            out.append(stack.pop()[1])
    w = ''.join(reversed(out))
    assert len(w) == 8**k
    for u, count in counts(w, k).items():
        assert count == 5**u.count('1') * 3**u.count('0')
    assert len(counts(w, k)) == 2**k
    return w


def counts(w, l):
    z = w+w[:l-1]
    return Counter(z[i:i+l] for i in range(len(w)))


def report(label, w, l):
    assert w not in (w+w)[1:-1]
    n = len(w)
    a, _, D, g = data(w)
    m = (w+w[0]).count('10')
    assert (n, a, m) == (32768, 20480, 7680) and D > g
    freq = counts(w, l)
    H = sum(v*log2(n/v) for v in freq.values())/n
    q1 = powers = 0
    loss = 0.0
    for u, v in freq.items():
        _, _, Du, gu = data(u)
        q1 += v*(abs(Du) == gu)
        powers += v*(u in (u+u)[1:-1])
        loss += v*log2(gu)
    print(f'{label} L={l} H={H:.6f} distinct={len(freq)} q1={q1} '
          f'proper_power={powers} ElogG/L={loss/(n*l):.6f}')


if __name__ == '__main__':
    print('words and nonempty deletions:', subword_checks(14))
    high = euler_word(5)
    low = ('1'*26+'0'*10+'10'*14)*511 + '1'*25+'0'*10+'110'+'10'*13
    for l in (5, 10, 64, 128):
        report('Euler', high, l)
        report('runs ', low, l)
