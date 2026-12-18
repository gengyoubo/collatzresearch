"""Exact finite checks for G9.4-atg.md. Python standard library."""
from collections import Counter, defaultdict
from itertools import product
from math import gcd

from g9_3_angle import data
from g9_4_mixed import mixed


def partition(w):
    s, r = len(w), sum(w)
    g = gcd(s, r)
    H = data(w)[2]
    blocks = defaultdict(list)
    groups = Counter()
    for i, bit in enumerate(w):
        if not bit:
            continue
        p, c = 0, 0
        for j in range(1, s):
            t = (i+j-1) % s
            if w[t]:
                p += 1
                c = 3*c + 2**(j-1)
            e = (i+j) % s
            d = (j*r-s*p)//g
            assert d*g == H[e]-H[i]
            if not w[e] and d >= 0:
                blocks[j,p].append((i,e,c))
                groups[d] += 1
    assert groups == mixed(w)
    # Every fixed (j,p) is a matching. Each unordered pair of its
    # edges supplies a different cross entry of at least the same gap.
    for (j,p), entries in blocks.items():
        d, n = (j*r-s*p)//g, len(entries)
        assert sum(v for z,v in groups.items() if z >= d) >= n*(n+1)//2
    endpoints = {}
    for i,bit in enumerate(w):
        if not bit:
            continue
        length = 0
        while not w[(i+length+1)%s]:
            length += 1
        if length >= 2 and 2*r > s:
            endpoints[i] = (i+length)%s
    assert len(set(endpoints.values())) == len(endpoints)
    for i,e in endpoints.items():
        for k,f in endpoints.items():
            assert max(H[f]-H[i],H[e]-H[k])*2 >= H[e]-H[i]+H[f]-H[k] > 0
    return blocks


def check(w, blocks):
    s, r = len(w), sum(w)
    D = 2**s - 3**r
    c = data(w)[1][-1]//3
    a = D//gcd(D,c)
    xs = [a*c//D]
    for t in w:
        xs.append((3**t*xs[-1] + a*t)//2)
    assert xs[0] == xs.pop()
    if len(set(xs)) < s:
        return 0, 0
    for i, x in enumerate(xs):
        assert ((3*x+a)%8 == 0) == (w[i] == 1 and not w[(i+1)%s] and not w[(i+2)%s])
    total = repeated = 0
    for (j,p), entries in blocks.items():
        n = len(entries)
        assert len({i for i,_,_ in entries}) == len({e for _,e,_ in entries}) == n
        residues = []
        for i,e,c in entries:
            assert 3**p*xs[i]+a*c == 2**j*xs[e]
            assert xs[i]%2 and xs[e]%2 == 0
            residues.append(xs[i] % 2**(j+1))
        # Lucas at k=2^(j+1)-1. The column output is exactly equality
        # of prefixes, which can differ from equality of the cut labels.
        mask = 2**(j+1)-1
        for i,_,c in entries:
            for k,_,h in entries:
                v = 3**p*xs[i] + a*h
                test = (v-1) & mask == mask
                assert test == (xs[i] % (mask+1) == xs[k] % (mask+1)) == (c == h)
        total += 1
        repeated += int(len(set(residues)) < n)
    return total, repeated


def truncation_check():
    # Newton expansion of (2x)^k in falling factorials.
    from math import comb, factorial
    coeff = [1]
    for k in range(17):
        for b in range(9):
            for q in range(2,10):
                n = next(i for i in range(b+q+1) if 2*i-i.bit_count() >= b+q)
                for x in (0, 1, 2, 3, 5, 9, 24):
                    partial = sum(2**k*a*factorial(i)*comb(x,i)
                                  for i,a in enumerate(coeff[:n]))
                    assert ((2*x)**k-partial) % 2**(b+q) == 0
        coeff = [(i*coeff[i] if i < len(coeff) else 0)
                 + (coeff[i-1] if i else 0) for i in range(k+2)]


if __name__ == "__main__":
    truncation_check()
    words = blocks_seen = repeated = 0
    for s in range(2, 11):
        for w in product((0,1), repeat=s):
            r = sum(w)
            if not 0 < r < s:
                continue
            block = partition(w)
            words += 1
            if 3**r < 2**s:
                n, k = check(w,block)
                blocks_seen += n
                repeated += k
    print(f"{words} partitions, {blocks_seen} nonempty blocks on primitive lifts, "
          f"{repeated} with repeated prefixes")
    sample = tuple(map(int, "111100100100"))
    example = partition(sample)[2,1]
    assert example == [(3,5,1),(6,8,1),(9,11,1)]
    print("2-adic truncations and sample block verified", example)
