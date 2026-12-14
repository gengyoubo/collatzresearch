"""G9.1 的阶梯乘积 abc 三元组（G9.1.md）。

3x+q 循环从最小元起，奇偶串 1^{a_1}0^{b_1}...1^{a_m}0^{b_m}，x_i 为第 i 个阶梯起点，
u_i = (x_i+q)/2^{a_i}，U = prod u_i，X = prod x_i，g = gcd(U,X)，
H = 3^R U - 2^B X = g H'，三元组 2^B X' + H' = 3^R U'（q=1 即 Collatz）。
核对：
  1. 逐段 2^{b_i} x_{i+1} = 3^{a_i} u_i - q 与 H > 0；
  2. q=1 时三元组两两互质、2,3 不整除 H'、rad(abc) = 6 rad_{>3}(U'X'H')；
  3. J = E_* - ln(U'X') - ln tau - ln 6 与 ln c - ln rad(abc) 相等（tau = H'/c）；
  4. J / ln c 的分布。
H' 只试除到 LIM，余因子按无平方处理（这只会低估 E_*，即低估 J）。
运行：python -B g9_1_check.py [QMAX] [NMAX]
"""
import math
import sys
from collections import Counter
from sympy import factorint
from g3_negation_check import cycles_3xq

LIM = 10 ** 6


def fac(n, partial=False):
    if not partial:
        return Counter(factorint(n))
    f = Counter(factorint(n, limit=LIM))
    return f


def staircase(q, cyc):
    S = len(cyc)
    w = [v & 1 for v in cyc]
    assert w[0] == 1 and w[-1] == 0
    blocks, t = [], 0
    while t < S:
        a = 0
        while w[t + a]:
            a += 1
        b = 0
        while t + a + b < S and not w[t + a + b]:
            b += 1
        blocks.append((t, a, b))
        t += a + b
    return S, sum(w), blocks


def analyse(q, cyc):
    S, R, blocks = staircase(q, cyc)
    B = S - R
    xs = [cyc[t] for t, _, _ in blocks]
    us = []
    for i, (t, a, b) in enumerate(blocks):
        assert (xs[i] + q) % 2 ** a == 0
        u = (xs[i] + q) // 2 ** a
        nxt = xs[(i + 1) % len(xs)]
        assert 2 ** b * nxt == 3 ** a * u - q
        us.append(u)
    U, X = math.prod(us), math.prod(xs)
    H = 3 ** R * U - 2 ** B * X
    assert H > 0
    g = math.gcd(U, X)
    Up, Xp, Hp = U // g, X // g, H // g
    assert Hp == 3 ** R * Up - 2 ** B * Xp
    a_, b_, c_ = 2 ** B * Xp, Hp, 3 ** R * Up
    G = math.gcd(math.gcd(a_, b_), c_)
    # 因子分解：U', X' 由各 u_i, x_i 合成后减去 g
    fU, fX, fg = Counter(), Counter(), fac(g) if g > 1 else Counter()
    for u in us:
        fU += fac(u)
    for x in xs:
        fX += fac(x)
    fU.subtract(fg)
    fX.subtract(fg)
    fH = fac(Hp, partial=True)
    tot = Counter()
    for f in (fU, fX, fH):
        for p, e in f.items():
            if e > 0:
                tot[p] += e
    lnUXH = math.log(Up) + math.log(Xp) + math.log(Hp)
    lnrad3 = sum(math.log(p) for p in tot if p > 3)
    Estar = lnUXH - lnrad3
    lnc = math.log(c_)
    tau = Hp / c_
    J = Estar - math.log(Up * Xp) - math.log(tau) - math.log(6)
    # 直接计算 ln c - ln rad(abc)
    radp = {p for p in tot} | ({2} if B else set()) | ({3} if R else set())
    J2 = lnc - sum(math.log(p) for p in radp)
    return dict(q=q, S=S, R=R, m=len(blocks), G=G, J=J, J2=J2, H=lnc,
                Estar=Estar, lnUX=math.log(Up * Xp), lntau=math.log(tau),
                h_odd=Hp % 2, h_3=Hp % 3, coprime=(math.gcd(a_, b_) == 1 and math.gcd(b_, c_) == 1
                                                 and math.gcd(a_, c_) == 1))


def main(QMAX=400, NMAX=3000):
    rows = []
    for q in range(1, QMAX + 1, 2):
        if q % 3:
            for cyc in cycles_3xq(q, NMAX):
                if len(cyc) >= 2:
                    rows.append(analyse(q, cyc))
    print(f"3x+q 循环 {len(rows)} 个（q <= {QMAX}，最小元 <= {NMAX}），逐段恒等式与 H>0 全部成立")
    c1 = [r for r in rows if r['q'] == 1]
    print("q=1：", [(r['S'], r['R'], r['m'], r['coprime'], r['h_odd'], r['h_3'], round(r['J'], 3)) for r in c1])
    bad = sum(abs(r['J'] - r['J2']) > 1e-6 for r in rows if r['G'] == 1)
    print(f"G=1 的 {sum(r['G'] == 1 for r in rows)} 个中，J 两种算法不一致的：{bad}")
    print(f"三元组有公因子（q>1 才可能）：{sum(r['G'] > 1 for r in rows)} 个")
    ratio = [r['J'] / r['H'] for r in rows]
    print(f"J/ln c：最大 {max(ratio):.3f}，均值 {sum(ratio)/len(ratio):.3f}，"
          f"J>0 的 {sum(v > 0 for v in ratio)} 个")
    big = [r for r in rows if r['R'] >= 20]
    print(f"R >= 20 的 {len(big)} 个，各项占 ln c 的比例（均值）：")
    for k in ('Estar', 'lnUX', 'lntau'):
        print(f"  {k:6s} {sum(r[k] / r['H'] for r in big) / len(big):7.3f}")
    print(f"  J      {sum(r['J'] / r['H'] for r in big) / len(big):7.3f}")
    print("J/ln c 最大的 6 个：")
    print("      q    S    R    m     ln c    E_*   ln U'X'  ln tau      J")
    for r in sorted(rows, key=lambda r: -r['J'] / r['H'])[:6]:
        print(f"  {r['q']:5d} {r['S']:4d} {r['R']:4d} {r['m']:4d} {r['H']:8.2f} {r['Estar']:6.2f}"
              f" {r['lnUX']:8.2f} {r['lntau']:7.2f} {r['J']:7.2f}")


if __name__ == "__main__":
    main(*[int(v) for v in sys.argv[1:]])
