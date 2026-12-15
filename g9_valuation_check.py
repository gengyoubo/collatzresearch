"""切口差矩阵的赋值结构与 D 整除的分块（G9-commutator.md 第 8、9 节），精确整数。

对任意本原串 w（不要求是循环），x_t = c_t / D 是它的有理循环，c_{t+1} = (3^b c_t + b D)/2。
1. v_2(c_t - c_u) = l_tu（两旋转的最长公共前缀），恰好相等。
2. v_3(c_t - c_u) >= v_tu（向后共享段的 1 的个数），记录超出量。
3. p^e || D：min(v_p(c_t - c_u), e) = min(v_p(c_0) + v_p(Q_t - Q_u), e)，Q_t = 2^{-t} 3^{r_t} mod p^e。
4. 整数恒等式 sum_t 2^t 3^{R - r_t} = D + 4c。
5. gcd(D_{XY}, D_X) = gcd(D_X, D_Y)（块的 Euclid）。
6. 接近 log_2 3 的 (S,R) 上，D 的素因子 p 的 |<2,3> mod p| 分布。
运行：python -B g9_valuation_check.py
"""
import math
import random
from collections import Counter

from sympy import factorint, n_order


def vp(n, p, cap=10 ** 9):
    if n == 0:
        return cap
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def rot_cs(w):
    S, R = len(w), sum(w)
    D = 2 ** S - 3 ** R
    c, j = 0, 0
    for t, b in enumerate(w):
        if b:
            c += 2 ** t * 3 ** (R - 1 - j)
            j += 1
    cs = [c]
    for t in range(S - 1):
        b = w[t]
        nxt = 3 ** b * cs[-1] + b * D
        assert nxt % 2 == 0
        cs.append(nxt // 2)
    b = w[S - 1]
    assert (3 ** b * cs[-1] + b * D) // 2 == c
    return D, cs


def primitive(w):
    S = len(w)
    return all(w[k:] + w[:k] != w for k in range(1, S))


def lcp(w, t, u):
    S = len(w)
    l = 0
    while l < S and w[(t + l) % S] == w[(u + l) % S]:
        l += 1
    return l


def back_ones(w, t, u):
    S = len(w)
    k, v = 1, 0
    while k <= S and w[(t - k) % S] == w[(u - k) % S]:
        v += w[(t - k) % S]
        k += 1
    return v


def main():
    rng = random.Random(17)
    words = 0
    bad = Counter()
    excess3 = Counter()
    dprime_pairs = dprime_div = 0
    while words < 400:
        S = rng.randint(4, 34)
        R = rng.randint(1, S - 1)
        pos = set(rng.sample(range(S), R))
        w = [1 if t in pos else 0 for t in range(S)]
        if not primitive(w):
            continue
        words += 1
        D, cs = rot_cs(w)
        # 4
        r, tot = 0, 0
        for t in range(S):
            tot += 2 ** t * 3 ** (R - r)
            r += w[t]
        if tot != D + 4 * cs[0]:
            bad["identity"] += 1
        fac = factorint(abs(D)) if abs(D) < 10 ** 18 else {}
        rs = [0]
        for t in range(S):
            rs.append(rs[-1] + w[t])
        for t in range(S):
            for u in range(t + 1, S):
                d = cs[t] - cs[u]
                if vp(d, 2) != lcp(w, t, u):
                    bad["v2"] += 1
                v3, vb = vp(d, 3), back_ones(w, t, u)
                if v3 < vb:
                    bad["v3"] += 1
                excess3[min(v3 - vb, 4)] += 1
                for p, e in fac.items():
                    pe = p ** e
                    Qt = pow(2, -t, pe) * pow(3, rs[t], pe) % pe
                    Qu = pow(2, -u, pe) * pow(3, rs[u], pe) % pe
                    lhs = min(vp(d, p), e)
                    rhs = min(vp(cs[0], p) + vp((Qt - Qu) % pe, p), e)
                    dprime_pairs += 1
                    dprime_div += lhs > 0
                    if lhs != rhs:
                        bad["Dprime"] += 1
    # 5
    for _ in range(3000):
        X = [rng.randint(0, 1) for _ in range(rng.randint(1, 20))]
        Y = [rng.randint(0, 1) for _ in range(rng.randint(1, 20))]
        DX = 2 ** len(X) - 3 ** sum(X)
        DY = 2 ** len(Y) - 3 ** sum(Y)
        DXY = 2 ** (len(X) + len(Y)) - 3 ** (sum(X) + sum(Y))
        if math.gcd(DXY, DX) != math.gcd(DX, DY):
            bad["euclid"] += 1
    print(f"随机本原串 {words} 个（S <= 34），切口对上：")
    print(f"  1. v_2(c_t - c_u) = 最长公共前缀：{'全部恰好相等' if not bad['v2'] else bad['v2']}")
    tot3 = sum(excess3.values())
    print(f"  2. v_3 >= 向后共享 1 的个数：{'全部成立' if not bad['v3'] else bad['v3']}；超出量分布 "
          + "，".join(f"{k}{'+' if k == 4 else ''}: {excess3[k] / tot3:.3f}" for k in range(5)))
    print(f"  3. D 的素因子处 min(v_p, e) = v_p(c_0) + v_p(Q_t - Q_u)：{dprime_pairs} 个 (对, p) "
          f"{'全部成立' if not bad['Dprime'] else bad['Dprime']}（其中 p | 差 的 {dprime_div} 个）")
    print(f"  4. sum_t 2^t 3^(R-r_t) = D + 4c：{'全部成立' if not bad['identity'] else bad['identity']}")
    print(f"5. 随机块 3000 对 gcd(D_XY, D_X) = gcd(D_X, D_Y)：{'全部成立' if not bad['euclid'] else bad['euclid']}")
    # 6
    L = math.log2(3)
    hist = Counter()
    nprime = 0
    small = []
    for S in range(5, 81):
        for R in (math.floor(S / L), math.floor(S / L) - 1):
            D = 2 ** S - 3 ** R
            if D <= 1 or math.gcd(S, R) != 1:
                continue
            for p in factorint(D):
                h = math.lcm(n_order(2, p), n_order(3, p))
                ratio = (p - 1) // h
                hist[min(ratio, 10)] += 1
                nprime += 1
                if h <= 40:
                    small.append((S, R, p, h))
    print(f"6. S <= 80、R = floor(S/log2 3) 或少 1 的 D 的 {nprime} 个素因子，(p-1)/|<2,3>| 分布："
          + "，".join(f"{k}{'+' if k == 10 else ''}: {hist[k]}" for k in sorted(hist)))
    print(f"   |<2,3>| <= 40 的素因子：{small}")


if __name__ == "__main__":
    main()
