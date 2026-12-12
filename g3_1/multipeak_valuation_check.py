"""数值检查 MultiPeakValuation.lean 里命题 1–4（在随机串的有理循环上，3-进代数与整数循环相同）。

记号：vᵢ = v₃(uᵢ)，wᵢ = v₃(2^{bᵢ} − 1)，kᵢ = aᵢ + vᵢ，unit(x) = x/3^{v₃(x)} mod 3。
  P1 kᵢ = wᵢ 时：v_{i+1} > kᵢ ⇔ unit(uᵢ) + bᵢ/(2·3^{v₃(bᵢ)}) ≡ 0 (mod 3)。
  P2 3^k ∣ u_{i+1} ⇔ 2^{bᵢ} + 3^{aᵢ}uᵢ ≡ 1 (mod 3^k)；且两峰都满足、3^{a}u 同余时 b ≡ b′ (mod 2·3^{k−1})。
  P3 Σ_{深层 i}(aᵢ + 1) ≤ Σᵢ (vᵢ − v_{i+1})⁺，深层 = (kᵢ = wᵢ 且 v_{i+1} > kᵢ)。
  P4 Σᵢ vᵢ = Σᵢ min(kᵢ, wᵢ) + Σᵢ δᵢ，δᵢ = v_{i+1} − min(kᵢ, wᵢ) ≥ 0，δᵢ > 0 只在 kᵢ = wᵢ 时出现。
运行：python multipeak_valuation_check.py
"""
import random
from fractions import Fraction
from math import log


def vp(x: Fraction, p: int) -> int:
    if x == 0:
        return 10 ** 9
    v, a, b = 0, x.numerator, x.denominator
    while a % p == 0:
        a //= p; v += 1
    while b % p == 0:
        b //= p; v -= 1
    return v


def peaks(w, S, R):
    D = 2 ** S - 3 ** R
    c = 0
    for i in range(S):
        if w[i]:
            c = 3 * c + 2 ** i
    xs = []
    for i in range(S):
        xs.append(Fraction(c, D))
        c = (3 * c + D) // 2 if w[i] else c // 2
    # rotate so position 0 starts a peak (w[0]=1, w[-1]=0)
    st = next(i for i in range(S) if w[i] and not w[i - 1])
    w = w[st:] + w[:st]; xs = xs[st:] + xs[:st]
    res, i = [], 0
    while i < S:
        a = 0
        while i + a < S and w[i + a]:
            a += 1
        b = 0
        while i + a + b < S and not w[i + a + b]:
            b += 1
        res.append((xs[i], a, b))
        i += a + b
    return res




def unit3(x: Fraction) -> int:
    v = vp(x, 3)
    y = x / Fraction(3) ** v
    return (y.numerator * pow(y.denominator, -1, 3)) % 3


def mod3k(x: Fraction, k: int) -> int:
    M = 3 ** k
    return (x.numerator * pow(x.denominator, -1, M)) % M


rng = random.Random(11)
alpha = log(3) / log(2)
stats = dict(words=0, peaks=0, eq=0, deep=0, p1=0, p2=0, p2cls=0, p3=0, p4=0)
for S in (24, 41, 53, 65, 84):
    R = int(S / alpha)
    if 3 ** R >= 2 ** S:
        R -= 1
    for _ in range(600):
        pos = rng.sample(range(S), R)
        w = [0] * S
        for p in pos:
            w[p] = 1
        P = peaks(w, S, R)
        m = len(P)
        us = [(n + 1) / 2 ** a for n, a, b in P]
        A = [a for _, a, _ in P]; B = [b for _, _, b in P]
        v = [vp(u, 3) for u in us]
        W = [vp(Fraction(2 ** b - 1), 3) for b in B]
        stats["words"] += 1; stats["peaks"] += m
        deep_cost = 0; drops = 0; sum_min = 0; sum_delta = 0; p4ok = True
        classes = {}
        for i in range(m):
            j = (i + 1) % m
            k_i = A[i] + v[i]
            mn = min(k_i, W[i]); delta = v[j] - mn
            sum_min += mn; sum_delta += delta
            if delta < 0 or (delta > 0 and k_i != W[i]):
                p4ok = False
            drops += max(0, v[i] - v[j])
            if k_i == W[i]:
                stats["eq"] += 1
                t = (B[i] // (2 * 3 ** vp(Fraction(B[i]), 3))) % 3
                deep = v[j] > k_i
                stats["p1"] += (deep == ((unit3(us[i]) + t) % 3 == 0))
                if deep:
                    stats["deep"] += 1; deep_cost += A[i] + 1
            else:
                stats["p1"] += 1  # 命题 1 不适用，计为通过
            ok2 = True
            for k in range(1, 5):
                lhs = vp(us[j], 3) >= k
                rhs = (pow(2, B[i], 3 ** k) + mod3k(Fraction(3) ** A[i] * us[i], k)) % 3 ** k == 1
                ok2 &= lhs == rhs
                if lhs:
                    key = (k, mod3k(Fraction(3) ** A[i] * us[i], k))
                    classes.setdefault(key, set()).add(B[i] % (2 * 3 ** (k - 1)))
            stats["p2"] += ok2
        stats["p2cls"] += all(len(s) == 1 for s in classes.values())
        stats["p3"] += deep_cost <= drops
        stats["p4"] += p4ok and sum(v) == sum_min + sum_delta
print(f"随机串 {stats['words']} 个，峰 {stats['peaks']} 个；等值情形 {stats['eq']} 次，其中深层抵消 {stats['deep']} 次")
print(f"P1 通过 {stats['p1']}/{stats['peaks']} 峰；P2 等价 {stats['p2']}/{stats['peaks']} 峰，剩余类唯一 {stats['p2cls']}/{stats['words']} 串")
print(f"P3 通过 {stats['p3']}/{stats['words']} 串；P4 通过 {stats['p4']}/{stats['words']} 串")
