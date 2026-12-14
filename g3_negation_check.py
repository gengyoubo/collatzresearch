"""G3.2 否命题下误差 E 的组成：在 3x+q 的真实整数循环上实测。

对映射 T(n) = (3n+q)/2（n 奇）、n/2（n 偶），q 为与 6 互质的正奇数，
标记取 z_t = n_t + q(1 - b_t)。q = 1 时就是 G3.2 的 z_t。
奇数步满足 n_{t+1} + q = (3/2)(n_t + q)，所以 G3.2-primes.md 第 1 节的
3 进计数原样成立：E_3 >= (2R - S) ln 3。

两类样本：
  A. 搜索得到的 3x+q 循环（q <= QMAX，起点 <= NMAX）；
  B. 任取本原奇偶串 w，把有理循环 c/D 提升为 3x+q 的整数循环，
     q = D / gcd(D, c)。R 可以任意大，用来观察 R -> infinity 的情形。

对每个循环输出：
  A = H/S（每步平均对数高度）、e = E/S（每步重复对数）、rho = E/H，
  以及 e 的分解：
  f   = (2R - S) ln3 / S      闭合强制的 3 的部分；
  x3  = E_3/S - f             3 的精确余项（式 (2) 的偶数位置和）；
  s5  = sum_{5 <= p <= A} E_p / S   小素数；
  b5  = sum_{p > A} E_p / S         大素数平方，G3.2-primes.md 式 (8) 的那一项。
对照：随机奇数 z 的 E[ln z/rad z] 中 p >= 5 的部分为 sum_{p>=5} ln p/(p(p-1)) = 0.2257。

运行：python -B g3_negation_check.py
"""
import math
import random
from sympy import factorint, isprime

LN3 = math.log(3)


def cycles_3xq(q, nmax, step_cap=100000, bound=10**30):
    """3x+q 的全部循环（最小元 <= nmax 可达者），每个循环按最小元起点返回。"""
    seen = set()
    found = {}
    for n0 in range(1, nmax + 1):
        if n0 in seen:
            continue
        path = {}
        n = n0
        k = 0
        while n not in path and n not in seen and k < step_cap and n < bound:
            path[n] = k
            n = (3 * n + q) // 2 if n & 1 else n // 2
            k += 1
        if n in path:  # 新循环
            cyc = [n]
            m = (3 * n + q) // 2 if n & 1 else n // 2
            while m != n:
                cyc.append(m)
                m = (3 * m + q) // 2 if m & 1 else m // 2
            mn = min(cyc)
            i = cyc.index(mn)
            cyc = cyc[i:] + cyc[:i]
            found[mn] = cyc
        seen.update(path)
    return list(found.values())


def lift(word):
    """奇偶串 -> (q, 循环)；q = D/gcd(D,c)。返回 None 若 D <= 0。"""
    S = len(word)
    R = sum(word)
    D = 2 ** S - 3 ** R
    if D <= 0:
        return None
    # c(w) = sum_{j} 2^{s_j} 3^{R-1-j}，s_j 为第 j 个 1 的位置
    c = 0
    j = 0
    for pos, b in enumerate(word):
        if b:
            c += 2 ** pos * 3 ** (R - 1 - j)
            j += 1
    G = math.gcd(D, c)
    q, x = D // G, c // G
    cyc = [x]
    for b in word[:-1]:
        x = (3 * x + q) // 2 if b else x // 2
        cyc.append(x)
    # 校验：奇偶与串一致且回到起点
    y = cyc[-1]
    y = (3 * y + q) // 2 if word[-1] else y // 2
    assert y == cyc[0] and all((v & 1) == b for v, b in zip(cyc, word))
    return q, cyc


def primitive_word(word):
    S = len(word)
    return all(word[j:] + word[:j] != word for j in range(1, S))


def analyse(q, cyc):
    S = len(cyc)
    bits = [v & 1 for v in cyc]
    R = sum(bits)
    zs = [v + q * (1 - b) for v, b in zip(cyc, bits)]
    H = sum(math.log(z) for z in zs)
    A = H / S
    E3 = Es5 = Eb5 = 0.0
    for z in zs:
        for p, k in factorint(z).items():
            if k < 2:
                continue
            w = (k - 1) * math.log(p)
            if p == 3:
                E3 += w
            elif p <= A:
                Es5 += w
            else:
                Eb5 += w
    E = E3 + Es5 + Eb5
    f = (2 * R - S) * LN3 / S
    return dict(q=q, S=S, R=R, A=A, e=E / S, rho=E / H if H > 0 else 0.0,
                f=f, x3=E3 / S - f, s5=Es5 / S, b5=Eb5 / S)


def show(rows, title):
    print(f"\n== {title}  ({len(rows)} 个循环) ==")
    print(f"{'q':>12} {'S':>4} {'R':>4} {'A':>7} {'e':>6} {'rho':>6} | {'f':>6} {'x3':>6} {'s5':>6} {'b5':>6}")
    for r in rows:
        print(f"{r['q']:>12} {r['S']:>4} {r['R']:>4} {r['A']:7.2f} {r['e']:6.3f} {r['rho']:6.3f} | "
              f"{r['f']:6.3f} {r['x3']:6.3f} {r['s5']:6.3f} {r['b5']:6.3f}")


def summary(rows, title):
    def mean(k):
        return sum(r[k] for r in rows) / len(rows)
    print(f"-- {title}: 平均 A={mean('A'):.2f}  e={mean('e'):.3f}  rho={mean('rho'):.4f}  "
          f"f={mean('f'):.3f}  x3={mean('x3'):.3f}  s5={mean('s5'):.3f}  b5={mean('b5'):.3f}  "
          f"max b5={max(r['b5'] for r in rows):.3f}")


def main():
    random.seed(20261214)
    # A. 搜索 3x+q 循环，取 R >= 8 的非平凡循环
    rowsA = []
    for q in range(1, 400, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, 4000):
            if math.gcd(math.gcd(*cyc), q) != 1:
                continue
            bits = [v & 1 for v in cyc]
            if sum(bits) >= 8:
                rowsA.append(analyse(q, cyc))
    rowsA.sort(key=lambda r: r['R'])
    show(rowsA[-15:], "A. 3x+q 搜索所得循环（R 最大的 15 个）")
    summary(rowsA, "A 全部")

    # B. 有理循环提升：R 逐步增大
    rowsB = []
    alpha = math.log2(3)
    for S in range(24, 73, 4):
        R = int(S / alpha)
        if 2 ** S - 3 ** R <= 0:
            R -= 1
        got = 0
        tries = 0
        while got < 4 and tries < 200:
            tries += 1
            pos = sorted(random.sample(range(S), R))
            word = [0] * S
            for p in pos:
                word[p] = 1
            if not primitive_word(word):
                continue
            res = lift(word)
            if res is None:
                continue
            q, cyc = res
            if math.gcd(math.gcd(*cyc), q) != 1:
                continue
            rowsB.append(analyse(q, cyc))
            got += 1
    show(rowsB, "B. 随机本原串的 3x+q 提升（q = D/G）")
    for lo, hi in [(24, 40), (44, 56), (60, 72)]:
        sub = [r for r in rowsB if lo <= r['S'] <= hi]
        if sub:
            summary(sub, f"B, S in [{lo},{hi}]")


if __name__ == "__main__":
    main()
