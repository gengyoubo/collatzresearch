"""G8.1 进位区间界与两处非零进位的整数筛查。运行 python -B g8_small_gap.py。"""
from itertools import combinations, product
from math import comb


def pairs(S, R):
    """返回两种正进位各自可能的 (h,v)，只使用必要条件。"""
    A = 3**R
    D = (1 << S) - A
    assert 0 < D < A
    a = 1
    found = {1: [], 2: []}
    for v in range(1, R+1):
        a *= 3
        u = a.bit_length()-1
        Z = a - (1 << u)
        # j Z 2^S < D 2^(h+1) 要求左边的位数不超过右边。
        if Z.bit_length()+S > D.bit_length()+u+1:
            continue
        for j in (1, 2):
            h = u-(j-1)
            if not (v <= h < S and R-v <= S-h):
                continue
            if (j*Z) << S < D << (h+1) and A*Z < a*D:
                found[j].append((h, v))
    return found


def orbit(bits):
    S = len(bits)
    D = (1 << S) - 3**sum(bits)
    c = 0
    for t, b in enumerate(bits):
        c = 3**b*c + (b << t)
    start = c
    pos = []
    rem = []
    for t, b in enumerate(bits):
        q, r = divmod(c, D)
        rem.append(r)
        c, parity = divmod(3**b*c+b*D, 2)
        assert parity == 0
        k = 2*(c//D) - 3**b*q - b
        if k:
            pos.append((t, k))
    assert c == start
    return rem, pos


def numerators(n, k):
    """按第一个 1 的位置递归枚举所有长 n、含 k 个 1 的分子。"""
    if k == 0:
        yield 0
        return
    powers = [3**i for i in range(k)]

    def visit(start, left, x):
        m = powers[left-1]
        if left == 1:
            for i in range(start, n):
                yield x+(m << i)
        else:
            for i in range(start, n-left+1):
                yield from visit(i+1, left-1, x+(m << i))

    yield from visit(0, k, 0)


def blocks(n, k):
    for p in combinations(range(n), k):
        c = sum(3**(k-1-i) << t for i, t in enumerate(p))
        yield c, tuple(int(t in p) for t in range(n))


def lower_bounds(S, R):
    """区间长度 L 和单失配时零进位奇数步数 N 的下界。"""
    A = 3**R
    D = (1 << S)-A
    assert 0 < D < A
    L = ((1 << S)//D).bit_length()
    N = 0
    while 3*D*(3**N-1) <= 2*A:
        N += 1
    return L, N


def check_single(w):
    """旋转到唯一失配为首位，检验乘积界与整数加权和。"""
    S, R = len(w), sum(w)
    A = 3**R
    D = (1 << S)-A
    rem, pos = orbit(w)
    assert pos[0] == (0, -1) and all(j == 2 for _, j in pos[1:])
    k = len(pos)-1
    if k:
        h = pos[-1][0]
        v = sum(w[1:h+1])
        Z = 3**v - sum((1 << (t+1))*3**(v-sum(w[1:t+1])) for t, _ in pos[1:])
        assert Z > 0 and rem[0] == Z*3**(R-v-w[0])
        assert (3**k*(1 << S)-A)*Z < 3**v*D
        if D < A:
            assert v-k >= lower_bounds(S, R)[1]


def matches(S, R, j, h, v, b):
    """w=b U' 1 W。先按余数匹配，再用真实轨道排除额外进位。"""
    D = (1 << S) - 3**R
    d = R-b-v
    n = S-h-1
    if not 0 <= d <= n:
        return
    Z = 3**v-(j << h)
    scale = pow(2, -h-1, D)*3**d % D
    wanted = {}
    for x, prefix in blocks(h-1, v-1):
        cU = 3*x + (1 << (h-1))
        residue = scale*(Z-3**v*b-2*cU) % D
        wanted.setdefault(residue, []).append(prefix)
    # 大块先无字符串遍历一遍。小块直接还原每个命中串。
    if comb(n, d) > 100000:
        if not any(y % D in wanted for y in numerators(n, d)):
            return
    for y, tail in blocks(n, d):
        for prefix in wanted.get(y % D, ()):
            word = (b,) + prefix + (1,) + tail
            rem, pos = orbit(word)
            assert rem[0] == 3**d * Z
            print('  hit', ''.join(map(str, word)), rem[0], pos)
            if pos == [(0, -1), (h, j)]:
                yield word


def check_small():
    checked = narrow = 0
    for S in range(1, 15):
        if S <= 10:
            for k in range(S+1):
                assert list(numerators(S, k)) == [c for c, _ in blocks(S, k)]
        for w in product((0, 1), repeat=S):
            R = sum(w)
            D = (1 << S) - 3**R
            if D <= 0:
                continue
            checked += 1
            rem, pos = orbit(w)
            if pos:
                L = pos[-1][0]+1
                u = sum(w[:L])
                Z = 0
                carries = dict(pos)
                for t in range(L):
                    Z = 3**w[t]*Z - (carries.get(t, 0) << t)
                assert 0 < Z and rem[0] == 3**(R-u)*Z
                assert rem[L % S] == Z << (S-L)
            if D < 3**R:
                narrow += 1
                if pos:
                    assert L >= lower_bounds(S, R)[0]
                    if pos[0] == (0, -1) and all(j == 2 for _, j in pos[1:]):
                        check_single(w)
                    assert min(k for _, k in pos) == -1 and max(k for _, k in pos) > 0
                    if pos[0] == (0, -1) and len(pos) == 2:
                        h, j = pos[1]
                        assert (h, sum(w[1:h+1])) in pairs(S, R)[j]
    print('checked', checked, 'narrow', narrow)


if __name__ == '__main__':
    check_small()
    for k in range(101):
        check_single(tuple(map(int, '111101110100100'+'01'*k)))
    for S, R in [(15,9), (8,5), (27,17), (46,29), (65,41), (149,94),
                 (233,147), (401,253), (485,306), (1539,971), (24727,15601),
                 (75235,47468), (125743,79335), (301994,190537)]:
        cand = pairs(S, R)
        print(S, R, 'bounds', lower_bounds(S, R), cand)
        if (S, R) in [(15,9), (27,17), (46,29)]:
            exact = [w for j, options in cand.items() for h, v in options
                     for b in (0, 1) for w in matches(S, R, j, h, v, b)]
            print('  exact', len(exact))
            assert len(exact) == int(S == 15)
