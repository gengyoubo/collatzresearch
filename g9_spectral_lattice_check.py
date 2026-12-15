"""谱 + 整数格（G9-commutator.md 第 13 节）。M = 2P - Lambda，Lambda = diag(3^{b_t})。

1. 余核生成元：固定串的 M，任意整数向量 v，有 M^{-1} v ≡ <ỹ, v> · ξ (mod Z^S)，
   其中 ỹ_j = 2^j 3^{R - b_0 - r'_j}，ξ = (ỹ_0^{-1} mod D) · M^{-1} e_0；
   并且 D ξ_t ≡ Q_t · D ξ_0 (mod D)，Q_t = 2^{-t} 3^{r_t}（D 进零向量）。
2. 奇异值：σ_min(M) <= (μ-1)|Λ g|/|g|，μ = e^{Δ/S}；第二奇异值的量级。
3. 余核上的特征和：N_a = #{串 : c ≡ a mod D}，T_k = sum_a N_a e(k a / D)。
   N_0 = (1/D) sum_k T_k，Parseval，|T_k| 的典型大小。
运行：python -B g9_spectral_lattice_check.py
"""
import math
import random
from fractions import Fraction

import numpy as np

from g9_matrix_check import build_M


def solve(b, v):
    """解 2 x_{i+1} - 3^{b_i} x_i = v_i（循环），返回 Fraction 列表。"""
    S = len(b)
    # x_S = a x_0 + k
    a, k = Fraction(1), Fraction(0)
    for i in range(S):
        a, k = a * 3 ** b[i] / 2, (k * 3 ** b[i] + v[i]) / 2
    x0 = k / (1 - a)
    xs = [x0]
    for i in range(S - 1):
        xs.append((3 ** b[i] * xs[-1] + v[i]) / 2)
    return xs


def part1(trials=200):
    rng = random.Random(29)
    bad = 0
    for _ in range(trials):
        S = rng.randint(3, 24)
        R = rng.randint(1, S - 1)
        pos = set(rng.sample(range(S), R))
        b = [1 if t in pos else 0 for t in range(S)]
        D = 2 ** S - 3 ** R
        Dabs = abs(D)
        if Dabs == 1:
            continue
        y, rp = [], 0
        for j in range(S):
            if j >= 1:
                rp += b[j]
            y.append(2 ** j * 3 ** (R - b[0] - rp))
        e0 = [1] + [0] * (S - 1)
        x_e0 = solve(b, e0)
        inv = pow(y[0], -1, Dabs)
        xi = [inv * x for x in x_e0]
        for _ in range(5):
            v = [rng.randint(-50, 50) for _ in range(S)]
            xv = solve(b, v)
            phi = sum(yi * vi for yi, vi in zip(y, v))
            if any((xv[t] - phi * xi[t]).denominator != 1 for t in range(S)):
                bad += 1
        Dxi = [int(x * D) % Dabs for x in xi]
        r = 0
        for t in range(S):
            Qt = pow(2, -t, Dabs) * pow(3, r, Dabs) % Dabs
            if (Dxi[t] - Qt * Dxi[0]) % Dabs:
                bad += 1
            r += b[t]
    return bad


def mech(S, R, rho=0.3):
    s = S / R
    return [math.floor((t + 1) / s + rho) - math.floor(t / s + rho) for t in range(S)]


def part2():
    rng = random.Random(31)
    rows = []
    for S in (50, 100, 200, 400):
        R = math.floor(S / math.log2(3))
        Delta = S * math.log(2) - R * math.log(3)
        mu = math.exp(Delta / S)
        pos = set(rng.sample(range(S), R))
        for name, b in (("随机", [1 if t in pos else 0 for t in range(S)]), ("机械", mech(S, R))):
            M = np.array(build_M(b), dtype=float)
            sv = np.linalg.svd(M, compute_uv=False)
            r, g = 0, []
            for t in range(S):
                g.append(3.0 ** (r - R * t / S))
                r += b[t]
            g = np.array(g)
            lam = np.array([3.0 ** x for x in b])
            pred = (mu - 1) * np.linalg.norm(lam * g) / np.linalg.norm(g)
            rows.append((S, name, Delta, sv[-1], pred, sv[-2]))
    return rows


def counts(S, R):
    D = 2 ** S - 3 ** R
    arr = [np.zeros(D, dtype=np.int64) for _ in range(R + 1)]
    arr[0][0] = 1
    for t in range(S):
        for j in range(min(t, R - 1), max(0, R - (S - t)) - 1, -1):
            if not arr[j].any():
                continue
            sh = pow(2, t, D) * pow(3, R - 1 - j, D) % D
            arr[j + 1] += np.roll(arr[j], sh)
    return D, arr[R]


def part3():
    out = []
    for S in range(5, 21):
        for R in range(1, S):
            D = 2 ** S - 3 ** R
            if D <= 1 or D > 2 ** 20 or math.gcd(S, R) != 1:
                continue
            if abs(S / R - math.log2(3)) > 0.25:
                continue
            D, N = counts(S, R)
            C = math.comb(S, R)
            assert N.sum() == C
            T = np.fft.fft(N.astype(float))
            ok_par = abs(np.sum(np.abs(T) ** 2) - D * np.sum(N.astype(float) ** 2)) < 1e-6 * D * C * C
            N0 = int(N[0])
            ok_inv = abs(T.sum().real / D - N0) < 1e-6
            Tk = np.abs(T[1:])
            out.append((S, R, D, C, N0, ok_par and ok_inv, Tk.max() / C, math.sqrt(np.mean(Tk ** 2)) / math.sqrt(C)))
    return out


def main():
    b1 = part1()
    print(f"1. 余核生成元 M^-1 v ≡ <ỹ,v> ξ (mod Z^S) 与 Dξ ∝ Q (mod D)：{'全部成立' if b1 == 0 else f'失败 {b1}'}")
    print("2. 奇异值：S  串  Δ  σ_min  (μ-1)|Λg|/|g|  σ_2  σ_2·S")
    for S, name, Delta, smin, pred, s2 in part2():
        print(f"   {S:3d} {name} Δ={Delta:.4f}  σ_min={smin:.3e}  预测上界={pred:.3e}  比={smin / pred:.3f}  σ_2={s2:.3e}  σ_2·S={s2 * S:.2f}")
    print("3. 余核特征和（S <= 20，|S/R - log2 3| <= 0.25）：")
    print("   S  R        D        C(S,R)   N_0  核对  max|T_k|/C  rms|T_k|/sqrt(C)")
    for S, R, D, C, N0, ok, mx, rms in part3():
        print(f"   {S:2d} {R:2d} {D:8d} {C:10d} {N0:4d}  {'ok' if ok else 'X'}   {mx:.3f}      {rms:.3f}")


if __name__ == "__main__":
    main()
