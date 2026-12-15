"""奇偶块的交换子与外积、内积（G9-commutator.md），全部用精确整数 / 分数。

块 X（长 l，含 r 个 1）：A(X) = [[3^r, c_X],[0, 2^l]]，v_X = (c_X, D_X)，D_X = 2^l - 3^r，s_X = 2^l + 3^r。
1. [A_X, A_Y] = (v_X ^ v_Y) E12，v_X ^ v_Y = c_X D_Y - c_Y D_X；
   [[A_X, A_Y], A_Z] = D_Z (v_X ^ v_Y) E12（交换子是平移，ad 的特征值是 D）。
2. 循环（3x+q，q·c/D = n）上，任取两切口 t, u，X = w[t:u]，Y = 其余：
   n_t - n_u = q (v_Y ^ v_X) / D_w，n_t + n_u = q (c_X s_Y + c_Y s_X) / D_w；
   D_X, D_Y ≠ 0 时 n_t - n_u = q (1-λ_X)(1-λ_Y)(ξ_Y - ξ_X)/(1-λ_Xλ_Y)，λ = 3^r/2^l，ξ = c/D（块自身的不动点）；
   两切口共享长 ℓ 前缀 ⇒ 2^ℓ | n_t - n_u；楔积从不为 0（点互异）。
运行：python -B g9_commutator_check.py
"""
import random
from fractions import Fraction

from g3_negation_check import cycles_3xq


def block(bits):
    """返回 (c, l, r)，A = prod [[3^b, b],[0,2]]（后作用在左）。"""
    c, l, r = 0, 0, 0
    for b in bits:
        # [[3^b, b],[0,2]] * [[3^r, c],[0, 2^l]] = [[3^(r+b), 3^b c + b 2^l],[0, 2^(l+1)]]
        c = 3 ** b * c + b * 2 ** l
        r += b
        l += 1
    return c, l, r


def mat(bits):
    c, l, r = block(bits)
    return ((3 ** r, c), (0, 2 ** l))


def mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def sub(A, B):
    return tuple(tuple(A[i][j] - B[i][j] for j in range(2)) for i in range(2))


def wedge(X, Y):
    cx, lx, rx = block(X)
    cy, ly, ry = block(Y)
    return cx * (2 ** ly - 3 ** ry) - cy * (2 ** lx - 3 ** rx)


def part1(trials=2000):
    rng = random.Random(3)
    bad = 0
    for _ in range(trials):
        X, Y, Z = ([rng.randint(0, 1) for _ in range(rng.randint(1, 18))] for _ in range(3))
        AX, AY, AZ = mat(X), mat(Y), mat(Z)
        C = sub(mul(AX, AY), mul(AY, AX))
        w = wedge(X, Y)
        if C != ((0, w), (0, 0)):
            bad += 1
        cz, lz, rz = block(Z)
        N = sub(mul(C, AZ), mul(AZ, C))
        if N != ((0, w * (2 ** lz - 3 ** rz)), (0, 0)):
            bad += 1
    return bad


def part2():
    tot_pairs = bad = conv_checked = prefix_checked = 0
    opp_sign = with_both = 0
    max_l = 0
    for q in range(1, 202, 2):
        if q % 3 == 0:
            continue
        for cyc in cycles_3xq(q, 3000):
            S = len(cyc)
            if S < 2 or S > 70:
                continue
            w = [v & 1 for v in cyc]
            R = sum(w)
            Dw = 2 ** S - 3 ** R
            for t in range(S):
                for u in range(t + 1, S):
                    X = w[t:u]
                    Y = w[u:] + w[:t]
                    cx, lx, rx = block(X)
                    cy, ly, ry = block(Y)
                    DX, DY = 2 ** lx - 3 ** rx, 2 ** ly - 3 ** ry
                    vyx = cy * DX - cx * DY
                    diff = cyc[t] - cyc[u]
                    tot_pairs += 1
                    if q * vyx != Dw * diff or vyx == 0:
                        bad += 1
                    sx, sy = 2 ** lx + 3 ** rx, 2 ** ly + 3 ** ry
                    if q * (cx * sy + cy * sx) != Dw * (cyc[t] + cyc[u]):
                        bad += 1
                    if DX != 0 and DY != 0:
                        with_both += 1
                        opp_sign += (DX > 0) != (DY > 0)
                        lX, lY = Fraction(3 ** rx, 2 ** lx), Fraction(3 ** ry, 2 ** ly)
                        xi = Fraction(cy, DY) - Fraction(cx, DX)
                        if q * (1 - lX) * (1 - lY) * xi / (1 - lX * lY) != diff:
                            bad += 1
                        conv_checked += 1
                    # 共享前缀
                    ell = 0
                    while ell < S and w[(t + ell) % S] == w[(u + ell) % S]:
                        ell += 1
                    if ell > 0:
                        prefix_checked += 1
                        max_l = max(max_l, ell)
                        if diff % (2 ** ell):
                            bad += 1
    return tot_pairs, bad, conv_checked, prefix_checked, max_l, opp_sign, with_both


def main():
    b1 = part1()
    print(f"1. 随机块 2000 组：[A_X,A_Y] = (v_X^v_Y)E12 与 [[A_X,A_Y],A_Z] = D_Z(v_X^v_Y)E12 "
          f"{'全部成立' if b1 == 0 else f'失败 {b1}'}")
    tot, bad, conv, pre, ml, opp, both = part2()
    print(f"2. 3x+q 循环（q <= 201，S <= 70）的全部切口对 {tot} 个：")
    print(f"   差 = q·楔积/D_w、楔积 ≠ 0、和 = q·双曲配对/D_w、凸组合公式（{conv} 对）、"
          f"共享前缀 2^l 整除（{pre} 对，最长 l = {ml}）：{'全部成立' if bad == 0 else f'失败 {bad}'}")
    print(f"   两段 D 都非零的 {both} 对中，D_X、D_Y 异号的占 {opp / both:.3f}")


if __name__ == "__main__":
    main()
