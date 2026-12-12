"""R 纪录候选需要的最小值上界常数 κ（README 第 23 节）。

循环满足 Λ = Σ_{奇数点} log(1 + 1/(3x)) < (R/(3m))·avg(m/x)，所以 m ≥ X0 时必须
avg(m/x) ≥ 3·X0·Λ/R。已有的最小值上界都是 m < κ·R/(3Λ) 的形式：
块不等式 κ = 1，Hercher Theorem 27 κ = 3/4，相位平均（第 21 节）κ = 1/(2 ln 2) − 1/64 ≈ 0.706。
κ < 3·X0·Λ/R 即可排除该 (S, R)。
运行：python record_kappa.py [log2 X0，默认 71]
"""
import sys
from math import gcd
from mpmath import mp, mpf, log, floor

mp.dps = 80
ALPHA = log(3) / log(2)
LN2 = log(2)
X0 = mpf(2) ** int(sys.argv[1] if len(sys.argv) > 1 else 71)

# log2 3 的渐近分数分母
x, k0, k1, dens = ALPHA, 1, 0, set()
for _ in range(40):
    q = int(floor(x)); k0, k1 = k1, q * k1 + k0; dens.add(k1); x = 1 / (x - q)

CANDIDATES = [(72057431991, 114208327604), (137528045312, 217976794617),
              (144114863982, 228416655208), (150701682652, 238856515799)]
print(f"X0 = 2^{int(sys.argv[1]) if len(sys.argv) > 1 else 71}")
for R, S in CANDIDATES:
    lam = (S - R * ALPHA) * LN2
    need = 3 * X0 * lam / R
    L = 0
    while mpf("0.7213") * mpf(2) ** (-L) >= need:
        L += 1
    print(f"R={R} S={S} gcd={gcd(S, R)} 渐近分数={R in dens}  需要 κ < {mp.nstr(need, 4)}  "
          f"相位平均 0.706 {'可排除' if need > mpf('0.7057') else '不够'}  "
          f"（要求奇数点几乎处处高出最低层 ≥ {L} 个二进层）")
