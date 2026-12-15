"""G9-inner.md 的有限复核。只用标准库，默认枚举长度不超过 12 的本原串。"""
from fractions import Fraction as F
from itertools import product
from math import gcd


def mechanical(s, r, phase):
    return tuple(((i+1)*r+phase)//s - (i*r+phase)//s for i in range(s))


def check_cycle(w, r, d):
    # 整数提升 q*c_t/D，不把有理点直接用于 2 进整除。
    s = len(w)
    c = sum(2**i * 3**sum(w[i+1:]) for i in range(s) if w[i])
    q = d // gcd(c, d)
    n = [q*c//d]
    heights = [0]
    for bit in w:
        z = 3**bit*n[-1]+bit*q
        assert z % 2 == 0
        n.append(z//2)
        heights.append(heights[-1]+s*bit-r)
    assert n[-1] == n[0] and heights[-1] == 0
    n.pop()
    heights.pop()
    assert len(set(n)) == s
    m, low = min(n), min(heights)
    # 乘积的线性界要求排序后相邻奇数至少相差 q/3。
    if q <= 6:
        assert 3*m*2**s <= (3*m+q*r)*3**r
    for t, value in enumerate(n):
        assert (value*3**r)**r <= (m*2**s)**r << (heights[t]-low)
        for u in range(t):
            k = j = ones = 0
            while w[(t+k) % s] == w[(u+k) % s]:
                k += 1
            while w[t-j-1] == w[u-j-1]:
                j += 1
                ones += w[t-j]
            assert (value-n[u]) % (2**k * 3**ones) == 0
            assert (value-n[u]) % 2**(k+1) != 0
    return n, heights


def check_arcs(w, n, heights, starts, levels, languages):
    s, r, p = len(w), sum(w), len(starts)
    assert 2*max(levels) <= p and 4*sum(levels) <= p*p
    low = min(heights)
    # 取两种有理网格。用整数幂计算最小的 k，使 2^k 超过组内高度界。
    for b, offset in [(1, F(1, 2)), (2, F(1))]:
        groups = {}
        for i, start in enumerate(starts):
            end = starts[i+1] if i+1 < p else s+starts[0]
            x = offset - b*((offset-levels[i])//b)
            assert levels[i] <= x < levels[i]+b
            a = (x+2)*s/r
            power = (min(n)*2**s)**a.denominator << a.numerator
            base = 3**(r*a.denominator)
            k = ((power//base).bit_length()-1)//a.denominator+1
            assert base << ((k-1)*a.denominator) <= power < base << (k*a.denominator)
            seen, clean = groups.setdefault(x, (set(), set()))
            for t in range(start, end):
                assert heights[t % s]-low <= (levels[i]+2)*s
                assert n[t % s] < 2**k
                prefix = tuple(w[l % s] for l in range(t, t+k))
                assert prefix not in seen
                seen.add(prefix)
                if t+k < end:
                    assert prefix in languages[k]
                    clean.add(prefix)
            assert len(clean) <= k+1


def run(limit=12):
    count = partitions = 0
    for s in range(2, limit+1):
        for r in range(1, s):
            d = 2**s-3**r
            if d <= 0:
                continue
            phases = set(mechanical(s, r, a) for a in range(s))
            languages = {k: {v[:k] for v in phases} for k in range(s+1)}
            assert all(len(words) <= k+1 for k, words in languages.items())
            for w in product((0, 1), repeat=s):
                if sum(w) != r or bytes(w) in bytes((w+w)[1:-1]):
                    continue
                n, heights = check_cycle(w, r, d)
                count += 1
                # 每个相位的错位分段。
                for v in phases:
                    e = [0]
                    for bit, ref in zip(w, v):
                        e.append(e[-1]+bit-ref)
                    starts = sorted((t+1) % s for t in range(s) if w[t] != v[t]) or [0]
                    levels = [F(e[t]-min(e)) for t in starts]
                    check_arcs(w, n, heights, starts, levels, languages)
                    partitions += 1
                # 每段可重选相位，贪心取最长机械因子。
                starts = [0]
                while True:
                    t = starts[-1]
                    length = max(k for k in range(1, s-t+1) if w[t:t+k] in languages[k])
                    if t+length == s:
                        break
                    starts.append(t+length)
                lo = min(heights[t] for t in starts)
                levels = [F(heights[t]-lo, s) for t in starts]
                check_arcs(w, n, heights, starts, levels, languages)
                partitions += 1
    print(f"S <= {limit}: {count} primitive words, {partitions} partitions, two grids each")


def thresholds():
    assert 3**50 > 2**79
    for s, log_bound, hundredths in [(1000, 20, 161), (10000, 27, 193), (10**6, 40, 199)]:
        assert s*s < 2**log_bound
        u = (2+(F(143, 10)*log_bound+10)/F(79, 50))/s
        q = F(hundredths, 100)
        a = q*q/4+(q+F(1, s))*u+q/(2*s)
        rad = (q+F(1, s))/s*((q/2)**2+q*u)
        assert a < 1 and rad < (1-a)**2
        print(f"R >= {s*s}, p/sqrt(R) > {q}: verified by fractions")


if __name__ == "__main__":
    thresholds()
    run()
