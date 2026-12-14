"""G9（整数整除条件）的数值核对，见 G9.md。

对 gcd(S,R)=1、3^R<2^S、S<2R 的每组参数，枚举全部旋转类（每类取字典序最小代表），计算
  c(w) = sum_j 2^{s_j} 3^{R-1-j}，G = gcd(D, c)。
核对：
  1. 余数计数判据：对每个 p | D（p <= PMAX），记 n = ord_p(theta)，N_r 为缺口集 E 中 = r (mod n) 的个数，
     p | G  <=>  sum_r N_r theta^r == 1/(1 - theta) (mod p)。
  2. 等分布：p | G 的类数与 N/p 比较；G = D 的类数（整数循环）。
运行：python -B g9_check.py
"""
import math
from itertools import combinations
from sympy import factorint

PMAX = 2000


def theta_mod(S, R, M):
    # uR + vS = 1，theta = 2^u 3^v (mod M)
    g, u, v = ext_gcd(R, S)
    assert g == 1
    return pow(2, u, M) * pow(3, v, M) % M


def ext_gcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x, y = ext_gcd(b, a % b)
    return g, y, x - (a // b) * y


def canon(word):
    S = len(word)
    return min(tuple(word[i:] + word[:i]) for i in range(S))


def gap_set(word, S, R):
    b = S - R
    h = [0]
    for x in word:
        h.append(h[-1] + (R if x == 0 else -b))
    hmin = min(h[:S])
    ends = [h[i + 1] - hmin for i in range(S) if word[i] == 1]
    gam = set()
    top = (R - 1) * (b - 1) + R + 1
    for e in ends:
        gam.update(range(e, top + R, R))
    assert 0 in gam
    return [n for n in range(top) if n not in gam]


def c_of(word, R):
    c, j = 0, 0
    for pos, x in enumerate(word):
        if x:
            c += 2 ** pos * 3 ** (R - 1 - j)
            j += 1
    return c


def main():
    tot = {"classes": 0, "full": 0, "pairs": 0, "hits": 0, "exp": 0.0, "crit_ok": True}
    rows = []
    for S in range(6, 23):
        for R in range(S // 2 + 1, S):
            if 3 ** R >= 2 ** S or math.gcd(S, R) != 1:
                continue
            D = 2 ** S - 3 ** R
            ps = [p for p in factorint(D, limit=PMAX) if p <= PMAX]
            th = {p: theta_mod(S, R, p) for p in ps}
            order = {}
            for p in ps:
                n, t = 1, th[p]
                while t != 1:
                    t = t * th[p] % p
                    n += 1
                order[p] = n
            seen = set()
            ncls = hits = full = 0
            for pos in combinations(range(S), R):
                w = [0] * S
                for q in pos:
                    w[q] = 1
                k = canon(w)
                if k in seen:
                    continue
                seen.add(k)
                w = list(k)
                ncls += 1
                c = c_of(w, R)
                G = math.gcd(D, c)
                if G == D:
                    full += 1
                E = gap_set(w, S, R)
                for p in ps:
                    n, t = order[p], th[p]
                    cnt = [0] * n
                    for e in E:
                        cnt[e % n] += 1
                    lhs = sum(cnt[r] * pow(t, r, p) for r in range(n)) % p
                    rhs = pow((1 - t) % p, -1, p)
                    if (lhs == rhs) != (G % p == 0):
                        tot["crit_ok"] = False
                    if G % p == 0:
                        hits += 1
            assert ncls == math.comb(S, R) // S
            exp = sum(ncls / p for p in ps)
            tot["classes"] += ncls
            tot["full"] += full
            tot["pairs"] += ncls * len(ps)
            tot["hits"] += hits
            tot["exp"] += exp
            rows.append((S, R, D, ncls, ps, hits, exp, full))
    print(f"{'S':>3} {'R':>3} {'D':>9} {'类数':>7} {'D 的小素因子':<22} {'p|G 实测':>8} {'期望 N/p':>9} {'G=D':>4}")
    for S, R, D, n, ps, h, e, f in rows:
        print(f"{S:>3} {R:>3} {D:>9} {n:>7} {str(ps):<22} {h:>8} {e:>9.1f} {f:>4}")
    print(f"\n合计 {tot['classes']} 个旋转类；余数计数判据 {'全部一致' if tot['crit_ok'] else '有不一致'}；"
          f"p|G 实测 {tot['hits']}，期望 {tot['exp']:.1f}；G = D 的类 {tot['full']} 个")


if __name__ == "__main__":
    main()
