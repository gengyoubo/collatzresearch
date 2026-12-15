"""G9.3-visits.md. Exact finite checks, standard library only."""
from collections import Counter, deque
from itertools import product
from math import gcd


def mech(s, r):
    return [((t+1)*r)//s - (t*r)//s for t in range(s)]


def pieces(w):
    """Minimum cyclic number of mechanical factors via height extrema and jumps."""
    s, r = len(w), sum(w)
    heights = [0]
    for bit in w*2:
        heights.append(heights[-1]+r-s*bit)
    lo, hi = deque(), deque()
    end = 0
    jump = []
    for start in range(2*s):
        if lo and lo[0] < start:
            lo.popleft()
        if hi and hi[0] < start:
            hi.popleft()
        while end <= 2*s:
            z = heights[end]
            if lo and (z-heights[lo[0]] >= s or heights[hi[0]]-z >= s):
                break
            while lo and heights[lo[-1]] >= z:
                lo.pop()
            while hi and heights[hi[-1]] <= z:
                hi.pop()
            lo.append(end)
            hi.append(end)
            end += 1
        jump.append(end-1)
        assert jump[-1] > start
    jump.append(2*s)
    powers = [jump]
    while (1 << len(powers)) < s:
        last = powers[-1]
        powers.append([last[t] for t in last])
    best = s
    for start in range(s):
        t, n = start, 0
        for j in range(len(powers)-1, -1, -1):
            v = powers[j][t]
            if v < start+s:
                t, n = v, n+(1 << j)
        best = min(best, n+1)
    return best


def slow_pieces(w):
    """Independent dynamic programming using the literal mechanical language."""
    s = len(w)
    ref = bytes(mech(s, sum(w))*2)
    word = bytes(w*2)
    ans = s
    for i in range(s):
        dp = [0]
        for t in range(1, s+1):
            dp.append(1+min(dp[j] for j in range(t) if word[i+j:i+t] in ref))
        ans = min(ans, dp[-1])
    return ans


def numerator(w, m):
    c, q = 0, 1
    for bit in w:
        if bit:
            c = (3*c+q) % m
        q = 2*q % m
    return c


def visits(w, m):
    step = (2, 2*pow(3, -1, m) % m)
    edges, x = Counter(), 1
    for v in w:
        edges[x, v] += 1
        x = x*step[v] % m
    assert x == 1
    return edges


def subgroup(m):
    H = {1}
    todo = [1]
    while todo:
        x = todo.pop()
        for y in (2*x % m, 3*x % m):
            if y not in H:
                todo.append(y)
                H.add(y)
    return H


def low_word(s, r, m, target):
    w = mech(s, r)
    step = (2, 2*pow(3, -1, m) % m)
    where, x = {}, 1
    for i, bit in enumerate(w):
        if not bit:
            assert w[i+1] == 1
            where.setdefault(x, i)
        x = x*step[bit] % m
    # 01 -> 10 subtracts 3^(r-1) times the current state.
    correction = (numerator(w, m)-target)*pow(3, 1-r, m) % m
    for j in range(correction.bit_length()):
        if correction >> j & 1:
            t = where[pow(2, j, m)]
            w[t:t+2] = [1, 0]
    assert numerator(w, m) == target
    return w, correction.bit_count()


def high_word(edges, m, H):
    step = (2, 2*pow(3, -1, m) % m)
    left = edges.copy()
    inserts = {}
    for bit in (0, 1):
        unseen = set(H)
        for base in sorted(H):
            if base not in unseen:
                continue
            cycle, x = [], base
            while x in unseen:
                cycle.append(x)
                unseen.remove(x)
                x = x*step[bit] % m
            assert x == base
            take = min(left[y, bit] for y in cycle)-1
            assert take >= 1
            inserts.setdefault(base, []).append((bit, take*len(cycle)))
            for y in cycle:
                left[y, bit] -= take
    assert all(1 <= left[x, bit] <= 4 for x in H for bit in (0, 1))
    # Directed Euler circuit. Stack stores the incoming label.
    stack, rev = [(1, None)], []
    while stack:
        x = stack[-1][0]
        if left[x, 0] or left[x, 1]:
            bit = int(left[x, 0] == 0)
            left[x, bit] -= 1
            stack.append((x*step[bit] % m, bit))
        else:
            rev.append(stack.pop())
    assert not any(left.values())
    walk = rev[::-1]
    assert walk[0] == (1, None) and walk[-1][0] == 1
    out = []
    for (x, _), (_, bit) in zip(walk, walk[1:]):
        for v, k in inserts.pop(x, []):
            out.extend([v]*k)
        out.append(bit)
    assert not inserts and visits(out, m) == edges
    return out


def pair(s, r, m, target=0):
    assert gcd(s, r) == 1 and 3*r < 2*s < 4*r
    assert pow(2, s, m) == pow(3, r, m) and gcd(m, 6) == 1 and m > 1
    H = subgroup(m)
    h = len(H)
    assert s-r >= 3*h
    low, k = low_word(s, r, m, target)
    E = visits(low, m)
    assert all(E[x, bit] >= 2 for x in H for bit in (0, 1))
    high = high_word(E, m, H)
    assert len(high) == s and sum(high) == r
    assert numerator(high, m) == target
    # Also check every factor projection for modest moduli.
    for v in range(2, m+1):
        if m % v == 0:
            assert visits(high, v) == visits(low, v)
    p0, p1 = pieces(low), pieces(high)
    assert p0 <= max(1, 2*k)
    assert 2*s-r-20*h <= 2*p1 <= 2*s-r
    return h, k, p0, p1


def check_small():
    count = 0
    for s in range(2, 11):
        for w in product((0, 1), repeat=s):
            r = sum(w)
            if 0 < r < s:
                p = pieces(w)
                assert p == slow_pieces(w)
                if 3*r < 2*s < 4*r:
                    assert p <= s-r+r//2
                heights = [0]
                for bit in w[:-1]:
                    heights.append(heights[-1]+r-s*bit)
                for a in set(heights):
                    e = sum(not (a <= x < a+s) for x in heights)
                    assert p <= max(1, 2*e)
                count += 1
    print(f"height algorithm vs literal DP: {count} words")


def find_params(m, start, limit):
    h = len(subgroup(m))
    a = 3**(start-1)
    for r in range(start, limit+1):
        a *= 3
        s = a.bit_length()
        if s-r >= 3*h and gcd(s, r) == 1 and pow(2, s, m) == a % m:
            return s, r
    return None


if __name__ == "__main__":
    check_small()
    s, r, m = 2357, 1487, 95
    assert pair(s, r, m) == (36, 2, 4, 1584)
    low, _ = low_word(s, r, m, 0)
    high = high_word(visits(low, m), m, subgroup(m))
    D = (1 << s)-3**r
    assert D > m and s == (3**r).bit_length()
    assert [gcd(D, numerator(w, D)) for w in (low, high)] == [m, m]
    print("S=2357 R=1487: identical mod-95 edge counts, both G=95, p=4 and 1584")
    for m in (5, 7, 11, 13, 25, 29, 35, 61, 125):
        params = find_params(m, 900, 5000)
        if params:
            s, r = params
            print(f"M={m} S={s} R={r} h, swaps, p_low, p_high = {pair(s, r, m)}")
    for m in (5, 7, 11, 13, 25):
        s, r = find_params(m, 60, 2000)
        for target in range(m):
            pair(s, r, m, target)
    print("all 61 targets passed")
