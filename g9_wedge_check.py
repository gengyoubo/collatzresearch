"""外积（楔积）判别 D | c 的核对（G9-wedge.md）。

1. 转移矩阵：A(w) = prod [[3^{w_t}, w_t],[0, 2]] = [[3^R, c],[0, 2^S]]；
   两个本原整特征向量 e1 与 (c, D)/g 的楔积 = D/g，g = gcd(c, D)。
2. R 维格：M x = 1，M 为循环双对角阵 diag(2^{a_i}) - 3*shift，
   Z^R / M Z^R 循环、阶 D；全 1 向量在商中的阶 = D/g。用 Smith 标准形核对。
3. 每个循环范围 (S,R)：一次模 D 位掩码 DP 得到全部 c(w) mod D 的像，
   求最小楔积 f_min = D / max gcd(r, D) 与最近距离 delta = min |c - kD|。
4. 内积版（旋转 90°）与外积版：<u, J v> = -(u ^ v)；R 维里旋转 90° 即余子式向量（adj M 的行），
   <cof_i, 1> = D x_i，<cof_i, m_j> = D delta_ij。相邻旋转判据：D | c 当且仅当所有 c_t 模 D 同余。
5. 3x+q 检验：w 是 3x+q 的循环串当且仅当 f(w) | q；有理循环 c/D 的约化分母就是 f(w)。
6. 固定切口：从前缀解码 a_L，核对 (c, a_L) = k (D, 1) 的整数比例和窗口长度条件。
运行：python -B g9_wedge_check.py [SMAX]
"""
import math
import random
import sys

import numpy as np
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form


def cval(w):
    S, R = len(w), sum(w)
    c, j = 0, 0
    for t, b in enumerate(w):
        if b:
            c += 2 ** t * 3 ** (R - 1 - j)
            j += 1
    return c


def check_fixed_scalar(max_s=12):
    """第 1.1 节。只用前缀解码，覆盖整除、非整除和短窗口。"""
    checked = 0
    for s in range(1, max_s + 1):
        for bits in range(1, 1 << s, 2):
            w = [(bits >> j) & 1 for j in range(s)]
            D = 2**s - 3**sum(w)
            if D <= 0:
                continue
            c = cval(w)
            for length in (0, s, 2*s):
                prefix = (w * 2)[:length]
                modulus = 1 << length
                a = -cval(prefix) * pow(3, -sum(prefix), modulus) % modulus
                wedge = c - D*a
                assert wedge % modulus == 0
                assert (wedge == 0) == (c % D == 0 and c < D*modulus)
                if wedge == 0:
                    k = c // D
                    assert (c, a) == (k*D, k)
                checked += 1
    return checked


def check_identities(trials=300):
    rng = random.Random(1)
    bad = 0
    for _ in range(trials):
        S = rng.randint(3, 14)
        R = rng.randint(1, S - 1)
        pos = sorted(rng.sample(range(S), R))
        w = [1 if t in pos else 0 for t in range(S)]
        D = 2 ** S - 3 ** R
        c = cval(w)
        # 1. 转移矩阵乘积（后作用的在左）
        A = Matrix([[1, 0], [0, 1]])
        for b in w:
            A = Matrix([[3 ** b, b], [0, 2]]) * A
        if A != Matrix([[3 ** R, c], [0, 2 ** S]]):
            bad += 1
        if D == 0:
            continue
        g = math.gcd(c, abs(D))
        wedge = abs(Matrix([[1, c // g], [0, D // g]]).det())
        if wedge != abs(D) // g:
            bad += 1
        # 2. R 维格（从奇数点切开：a_i 为相邻 1 之间的步数）
        a = [(pos[(i + 1) % R] - pos[i]) % S or S for i in range(R)]
        M = Matrix.zeros(R, R)
        for i in range(R):
            M[(i + 1) % R, (i + 1) % R] += 2 ** a[i]
            M[(i + 1) % R, i] -= 3
        if abs(M.det()) != abs(D):
            bad += 1
            continue
        snf = smith_normal_form(M, domain=ZZ)
        inv = [abs(snf[i, i]) for i in range(R)]
        if sorted(inv)[:-1] != [1] * (R - 1):
            bad += 1
        x = M.LUsolve(Matrix([1] * R))
        den = math.lcm(*[int(v.q) for v in x])
        if den != abs(D) // g:
            bad += 1
    return bad


def check_dual(trials=200):
    rng = random.Random(2)
    bad = 0
    J = Matrix([[0, -1], [1, 0]])
    for _ in range(trials):
        S = rng.randint(3, 12)
        R = rng.randint(1, S - 1)
        D = 2 ** S - 3 ** R
        if D <= 0:
            continue
        pos = sorted(rng.sample(range(S), R))
        w = [1 if t in pos else 0 for t in range(S)]
        u = Matrix([cval(w), D])
        k = rng.randint(-50, 50)
        v = Matrix([k, 1])
        if (u.T * (J * v))[0] != -(u[0] * v[1] - u[1] * v[0]):
            bad += 1
        a = [(pos[(i + 1) % R] - pos[i]) % S or S for i in range(R)]
        M = Matrix.zeros(R, R)
        for i in range(R):
            M[(i + 1) % R, (i + 1) % R] += 2 ** a[i]
            M[(i + 1) % R, i] -= 3
        adj = M.adjugate()
        if adj * M != M.det() * Matrix.eye(R):
            bad += 1
        x = adj * Matrix([1] * R)
        cs = [cval(w[t:] + w[:t]) for t in range(S) if w[t]]
        if M.det() != D or list(x) != cs:
            bad += 1
        allc = [cval(w[t:] + w[:t]) % D for t in range(S)]
        if (len(set(allc)) == 1) != (cval(w) % D == 0):
            bad += 1
    return bad


def q_test(QMAX=201, NMAX=3000):
    from g3_negation_check import cycles_3xq
    tot = bad = prim = scaled = trivial = 0
    for q in range(1, QMAX + 1, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, NMAX):
            w = [v & 1 for v in cyc]
            S, R = len(w), sum(w)
            D = 2 ** S - 3 ** R
            c = cval(w)
            f = D // math.gcd(c, D)
            tot += 1
            if D * cyc[0] != q * c or q % f or f != q // math.gcd(q, cyc[0]):
                bad += 1
            prim += f == q
            scaled += 1 < f < q
            trivial += f == 1
    return tot, bad, prim, scaled, trivial


def image_mask(S, R, m):
    full = (1 << m) - 1
    masks = [0] * (R + 1)
    masks[0] = 1
    p3 = [pow(3, R - 1 - j, m) for j in range(R)]
    p2 = 1
    for t in range(S):
        lo = max(0, R - (S - t))
        for j in range(min(t, R - 1), lo - 1, -1):
            mk = masks[j]
            if mk:
                a = p2 * p3[j] % m
                masks[j + 1] |= ((mk << a) | (mk >> (m - a))) & full if a else mk
        if lo > 0:
            masks[lo - 1] = 0
        p2 = p2 * 2 % m
    return masks[R]


def residues(mask, m):
    b = np.frombuffer(mask.to_bytes((m + 7) // 8, "little"), dtype=np.uint8)
    return np.nonzero(np.unpackbits(b, bitorder="little")[:m])[0].astype(np.int64)


def main(SMAX=26):
    print(f"固定整数比例与窗口楔积：{check_fixed_scalar()} 组通过")
    bad = check_identities()
    print(f"恒等式核对（300 个随机串：转移矩阵、楔积 = D/g、Z^R/MZ^R 循环、全 1 的阶 = D/g）：{'全部成立' if bad == 0 else f'{bad} 处失败'}")
    print(f"内积/外积对偶、余子式向量、相邻旋转判据（200 个随机串）：{'全部成立' if check_dual() == 0 else '有失败'}")
    tot, bq, prim, scaled, trivial = q_test()
    print(f"3x+q 检验（q <= 201）：{tot} 个循环，f(w) | q 且 f = 约化分母{'全部成立' if bq == 0 else f' 失败 {bq}'}；"
          f"f = q（本原）{prim}，1 < f < q（由 3x+f 放大）{scaled}，f = 1（3x+1 循环放大）{trivial}")
    print("\n循环范围 S/2 < R < S log_3 2，gcd(S,R)=1：")
    print("   S  R          D   类数N/S    像大小     max g     f_min   D/(N/S)   delta  D/像")
    out = []
    for S in range(5, SMAX + 1):
        for R in range(S // 2 + 1, S):
            D = 2 ** S - 3 ** R
            if D <= 1 or math.gcd(S, R) != 1:
                continue
            r = residues(image_mask(S, R, D), D)
            assert r.size == 0 or r[0] != 0
            g = int(np.gcd(r, D).max())
            delta = int(np.minimum(r, D - r).min())
            cls = math.comb(S, R) / S
            out.append((S, R, D, cls, r.size, g, D // g, delta))
            print(f"  {S:2d} {R:2d} {D:10d} {cls:9.0f} {r.size:9d} {g:9d} {D // g:9d} {D / cls:9.1f} {delta:7d} {D / r.size:5.1f}",
                  flush=True)
    rat = sorted(o[6] / (o[2] / o[3]) for o in out)
    print(f"\nf_min / (D/(N/S))：最小 {rat[0]:.3f}，中位数 {rat[len(rat)//2]:.3f}，最大 {rat[-1]:.3f}（{len(out)} 组）")
    print(f"f_min = 1 的组数（即存在循环）：{sum(1 for o in out if o[6] == 1)}")


if __name__ == "__main__":
    main(*[int(v) for v in sys.argv[1:]])
