"""G3.2 局部探针（G3.2-negation.md 第 6 节）的数值核对。

窗口 W_t = {t, ..., t+L-1}，探针整数 N_t = prod_{j<L} z_{t+j}
（与 prod_j (3^{r_j} z_t + w_j) 只差 2 的幂）。对每个窗口计算
  mu_t   = E(N_t) / ln z_t      定理 B 在次数 L+1 时允许 mu_t <= 1 + eta + O(1/ln z_t)；
  shared = E(N_t) - sum_j E(z_{t+j})   窗口内公共素因子的额外贡献；
并核对间隔界：gcd(z_{t+i}, z_{t+j}) <= 3^{j-i}。
样本：3x+q 搜索循环（q < QMAX）与有理循环提升，z_t = n_t + q(1 - b_t)。

运行：python -B g3_probe_check.py
"""
import math
import random
from sympy import factorint
from g3_negation_check import cycles_3xq, lift, primitive_word

_cache = {}


def fac(n):
    f = _cache.get(n)
    if f is None:
        f = factorint(n)
        _cache[n] = f
    return f


def E_of(counter):
    return sum((k - 1) * math.log(p) for p, k in counter.items() if k > 1)


def windows(q, cyc, L):
    S = len(cyc)
    zs = [v + q * (1 - (v & 1)) for v in cyc]
    fs = [fac(z) for z in zs]
    Ez = [E_of(f) for f in fs]
    out = []
    gap_ok = True
    for t in range(S):
        comb = {}
        for j in range(L):
            for p, k in fs[(t + j) % S].items():
                comb[p] = comb.get(p, 0) + k
        EN = E_of(comb)
        sumE = sum(Ez[(t + j) % S] for j in range(L))
        lnz = math.log(zs[t])
        if zs[t] < 3:  # z_t = 1：定理 B 只给 E(N) <= C，不计 mu
            continue
        out.append((EN / lnz, EN - sumE, EN, sum(math.log(zs[(t + j) % S]) for j in range(L))))
        for i in range(L):
            for j in range(i + 1, L):
                if math.gcd(zs[(t + i) % S], zs[(t + j) % S]) > 3 ** (j - i):
                    gap_ok = False
    return out, gap_ok


def report(label, cycles, Ls):
    print(f"\n== {label}: {len(cycles)} 个循环 ==")
    print(f"{'L':>3} {'窗口数':>7} {'平均mu':>7} {'mu>1占比':>8} {'最大mu':>7} {'shared/lnN':>10} {'sigma=E(N)/lnN':>14} {'间隔界':>5}")
    for L in Ls:
        allw = []
        ok = True
        for q, cyc in cycles:
            if len(cyc) < L:
                continue
            w, g = windows(q, cyc, L)
            allw += w
            ok &= g
        if not allw:
            continue
        mus = [w[0] for w in allw]
        sh = sum(w[1] for w in allw) / sum(w[3] for w in allw)
        sig = sum(w[2] for w in allw) / sum(w[3] for w in allw)
        print(f"{L:>3} {len(allw):>7} {sum(mus)/len(mus):7.3f} {sum(m > 1 for m in mus)/len(mus):8.4f} "
              f"{max(mus):7.2f} {sh:10.4f} {sig:14.4f} {'通过' if ok else '失败':>5}")


def main():
    random.seed(7)
    small = []
    for q in range(1, 600, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, 10000):
            if math.gcd(math.gcd(*cyc), q) == 1 and sum(v & 1 for v in cyc) >= 5:
                small.append((q, cyc))
    report("小 q 整数循环（q<600）", small, [1, 2, 3, 4, 6, 8])

    lifts = []
    alpha = math.log2(3)
    for S in range(40, 81, 8):
        R = int(S / alpha)
        got = 0
        while got < 3:
            pos = sorted(random.sample(range(S), R))
            word = [1 if i in pos else 0 for i in range(S)]
            if not primitive_word(word):
                continue
            res = lift(word)
            if res and math.gcd(math.gcd(*res[1]), res[0]) == 1:
                lifts.append(res)
                got += 1
    report("有理循环提升（S=40..80）", lifts, [1, 2, 3, 4, 6, 8])


if __name__ == "__main__":
    main()
