"""把循环写成 (2d+1) 项的 S-单位方程，测 n 项 abc 质量（G9-nterm.md）。

3x+q 循环（q=1 即 Collatz），从最小元 x 起（它是某个奇数段的起点），
d 个奇数段：起点 sigma_r、长度 k_r、此前 1 的个数 J_r，tau_r = sigma_r + k_r。
x D = q c(w) 改写为
  x 2^S - (x+q) 3^R - q sum_{r>=1} 2^{sigma_r} 3^{R-J_r} + q sum_{r} 2^{tau_r} 3^{R-J_{r+1}} = 0,
共 n = 2d+1 项。除去公因子后测：
  lam   = ln max|a_i| / ln rad(prod a_i)，与 Browkin-Brzezinski 指数 2n-5 比较；
  kappa = (ln max|a_i| - ln prod(a_i 的 S' 部分)) / n，S = {2,3} 与 q 的素因子；
          Evertse 定理（固定 n、S）说该量 <= eps ln max + O_{n,eps,S}(1)。
运行：python -B g9_nterm_check.py [QMAX] [NMAX]
"""
import math
import sys
from sympy import factorint, primefactors
from g3_negation_check import cycles_3xq, lift


def terms_of(q, cyc):
    S = len(cyc)
    w = [v & 1 for v in cyc]
    R = sum(w)
    x = cyc[0]
    assert w[0] == 1 and w[-1] == 0
    runs, t, J = [], 0, 0
    while t < S:
        if w[t]:
            k = 0
            while t + k < S and w[t + k]:
                k += 1
            runs.append((t, k, J))
            J += k
            t += k
        else:
            t += 1
    a = [x * 2 ** S, -(x + q) * 3 ** R]
    for r, (sg, k, Jr) in enumerate(runs):
        if r:
            a.append(-q * 2 ** sg * 3 ** (R - Jr))
        a.append(q * 2 ** (sg + k) * 3 ** (R - Jr - k))
    assert sum(a) == 0 and len(a) == 2 * len(runs) + 1
    g = 0
    for v in a:
        g = math.gcd(g, v)
    return S, R, len(runs), [v // g for v in a], x


def strip(v, P):
    v = abs(v)
    for p in P:
        while v % p == 0:
            v //= p
    return v


def measure(q, cyc):
    S, R, d, a, x = terms_of(q, cyc)
    n = len(a)
    P = sorted({2, 3} | set(primefactors(q)))
    big = [v for v in a if strip(v, P) > 1]          # 非 S-单位项
    rad = 1
    for p in set(P) | {p for v in big for p in primefactors(v)}:
        if any(v % p == 0 for v in a):
            rad *= p
    lmax = max(math.log(abs(v)) for v in a)
    lam = lmax / math.log(rad)
    sp = sum(math.log(strip(v, P)) for v in big)
    return dict(q=q, S=S, R=R, d=d, n=n, lam=lam, bb=2 * n - 5,
                kappa=(lmax - sp) / n, ratio=lam / max(1, 2 * n - 5), x=x)


def main(QMAX=400, NMAX=3000):
    # 1. 恒等式在随机有理循环上
    import random
    random.seed(1)
    ok = 0
    for _ in range(3000):
        S = random.randint(5, 60)
        R = random.randint(S // 2, S - 1)
        if 3 ** R >= 2 ** S:
            continue
        pos = sorted(random.sample(range(S), R))
        w = [0] * S
        for p in pos:
            w[p] = 1
        L = lift(w)
        if L is None:
            continue
        q, cyc = L
        i = cyc.index(min(cyc))
        cyc = cyc[i:] + cyc[i:i] + cyc[:i]
        terms_of(q, cyc)
        ok += 1
    print(f"恒等式：{ok} 个随机提升循环全部通过")
    # 2. 3x+q 搜索循环
    rows = []
    for q in range(1, QMAX + 1, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, NMAX):
            if len(cyc) < 2:
                continue
            rows.append(measure(q, cyc))
    print(f"3x+q 循环 {len(rows)} 个（q <= {QMAX}，最小元 <= {NMAX}）")
    print(f"  lam/(2n-5) 最大值：{max(r['ratio'] for r in rows if r['n'] > 3):.3f}"
          f"（n=3 即三项 abc，单列）")
    n3 = [r for r in rows if r['n'] == 3]
    if n3:
        print(f"  n=3 的 {len(n3)} 个，abc 质量最大 {max(r['lam'] for r in n3):.3f}")
    print("  kappa 最大的 8 个：")
    print("      q     S     R    d   d/R   kappa    lam  2n-5")
    for r in sorted(rows, key=lambda r: -r['kappa'])[:8]:
        print(f"  {r['q']:5d} {r['S']:5d} {r['R']:5d} {r['d']:4d} {r['d']/r['R']:.3f}"
              f" {r['kappa']:7.3f} {r['lam']:6.2f} {r['bb']:5d}")
    print("  d/R 最小的 8 个（R >= 10）：")
    for r in sorted((r for r in rows if r['R'] >= 10), key=lambda r: r['d'] / r['R'])[:8]:
        print(f"  {r['q']:5d} {r['S']:5d} {r['R']:5d} {r['d']:4d} {r['d']/r['R']:.3f}"
              f" {r['kappa']:7.3f} {r['lam']:6.2f} {r['bb']:5d}")
    big = [r for r in rows if r['R'] >= 30]
    if big:
        print(f"  R >= 30 的 {len(big)} 个：d/R 均值 {sum(r['d']/r['R'] for r in big)/len(big):.3f}，"
              f"kappa 均值 {sum(r['kappa'] for r in big)/len(big):.3f}")


if __name__ == "__main__":
    args = [int(v) for v in sys.argv[1:]]
    main(*args)
