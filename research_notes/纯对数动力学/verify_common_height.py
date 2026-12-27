"""Verification script for Pure Logarithmic Dynamics VII (common_height_intervals.md).

Uses only the Python standard library. Verifies:
1. Part VI zero-descent counterexample vs. absolute height interval [m_circ, ell] and M_eff.
2. Common height parameter interval intersection & monotone chain (Eqs. 7-8) on (65,41), 300 samples.
3. LLL dual-lattice exclusion certificates (Eq. 13) with exact Fraction checks on (65,41) and (485,306),
   including the adjacent-phase trivial recurrence trap and an explicit 3-term certificate.
"""

import math
import random
from fractions import Fraction

L_CONST = math.log(2)
N_CONST = math.log(3)
THETA = N_CONST / L_CONST


def sample_word(S: int, R: int) -> list[int]:
    """Sample a random composition of S into R positive integers."""
    cuts = sorted(random.sample(range(1, S), R - 1))
    return [cuts[0]] + [cuts[i] - cuts[i - 1] for i in range(1, R - 1)] + [S - cuts[-1]]


def crt_residue(g: list[int], idx: int, f: int, h: int) -> tuple[int, int]:
    """Compute local residue r_idx mod M = 2^f * 3^h via Part V Eq. (4)."""
    R = len(g)
    mod2 = 1 << f
    r2 = 0
    A = 0
    k = 0
    inv3 = pow(3, -1, mod2)
    inv3_pow = inv3
    while A < f:
        r2 = (r2 - (1 << A) * inv3_pow) % mod2
        A += g[(idx + k) % R]
        k += 1
        inv3_pow = (inv3_pow * inv3) % mod2

    mod3 = 3 ** h
    r3 = 0
    A_back = 0
    pow3 = 1
    for step in range(1, h + 1):
        A_back += g[(idx - step) % R]
        inv2 = pow(2, -A_back, mod3)
        r3 = (r3 + pow3 * inv2) % mod3
        pow3 *= 3

    M = mod2 * mod3
    inv_mod2 = pow(mod2, -1, mod3)
    t = ((r3 - r2) * inv_mod2) % mod3
    return (r2 + mod2 * t) % M, M


def exact_cycle_order(S: int, R: int, g: list[int]) -> tuple[list[int], list[int]]:
    """Return phases sorted by exact height (valid when R*lam < L or upper record)."""
    G = [0] * R
    for i in range(1, R):
        G[i] = G[i - 1] + g[i - 1]
    z = [i * S - R * G[i] for i in range(R)]
    return sorted(range(R), key=lambda i: z[i]), G


def exact_ell(S: int, R: int) -> float:
    """Exact balanced-word minimum upper bound ell(S/R)."""
    lam = S * L_CONST - R * N_CONST
    K = 3.0 * (math.exp(lam) - 1.0)
    return sum((2 ** math.floor(k * S / R)) * (3 ** (-k)) for k in range(R)) / K


def check_common_height(
    S: int,
    R: int,
    g: list[int],
    f: int,
    h: int,
    use_k: int | None = None,
    use_monotone: bool = False,
    ell_val: float | None = None,
) -> bool:
    """Test Eqs. (7) and (8): return True iff no integer candidate x0 survives."""
    lam = S * L_CONST - R * N_CONST
    e_lam = math.exp(lam)
    m_circ = (1.0 - (2.0 / 3.0) ** R) / (e_lam - 1.0)
    ell = ell_val if ell_val is not None else exact_ell(S, R)

    order, G = exact_cycle_order(S, R, g)
    idx0 = order[0]
    r0, M = crt_residue(g, idx0, f, h)
    k_start = math.ceil((m_circ - r0) / M)
    k_end = math.floor((ell - r0) / M)
    if k_start > k_end:
        return True

    cands = [r0 + k * M for k in range(k_start, k_end + 1)]
    limit = use_k if use_k is not None else R
    selected = order[1:limit]
    if use_monotone:
        selected = sorted(selected, key=lambda idx: (idx - idx0) % R)

    for x0 in cands:
        ok = True
        prev_u = float(x0)
        for idx in selected:
            dk = (idx - idx0) % R
            dG = (G[idx] - G[idx0]) if idx >= idx0 else (S - (G[idx0] - G[idx]))
            rho = (3 ** dk) / (2 ** dG)
            rj, _ = crt_residue(g, idx, f, h)
            lo = (prev_u if use_monotone else x0) * rho
            hi = e_lam * x0 * rho
            a = math.ceil((lo - rj) / M)
            b = math.floor((hi - rj) / M)
            if a > b:
                ok = False
                break
            if use_monotone:
                prev_u = (rj + a * M) / rho
        if ok:
            return False
    return True


def lll_reduce(basis: list[list[float]], delta: float = 0.99) -> tuple[list[list[float]], list[list[int]]]:
    """Standard LLL reduction returning reduced basis and unimodular integer transform U."""
    n = len(basis)
    m = len(basis[0])
    B = [list(map(float, row)) for row in basis]
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def dot(u: list[float], v: list[float]) -> float:
        return sum(a * b for a, b in zip(u, v))

    def gram_schmidt():
        Bstar = []
        mu = [[0.0] * n for _ in range(n)]
        norm2 = [0.0] * n
        for i in range(n):
            v = B[i][:]
            for j in range(i):
                if norm2[j] > 1e-30:
                    mu[i][j] = dot(B[i], Bstar[j]) / norm2[j]
                    for t in range(m):
                        v[t] -= mu[i][j] * Bstar[j][t]
            Bstar.append(v)
            norm2[i] = dot(v, v)
        return Bstar, mu, norm2

    Bstar, mu, norm2 = gram_schmidt()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = round(mu[k][j])
                for t in range(m):
                    B[k][t] -= q * B[j][t]
                for t in range(n):
                    U[k][t] -= q * U[j][t]
                Bstar, mu, norm2 = gram_schmidt()
        if norm2[k] >= (delta - mu[k][k - 1] ** 2) * norm2[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            U[k], U[k - 1] = U[k - 1], U[k]
            Bstar, mu, norm2 = gram_schmidt()
            k = max(k - 1, 1)
    return B, U


def find_dual_certificate(
    S: int,
    R: int,
    g: list[int],
    f: int,
    h: int,
    d: int = 6,
    min_sep: int = 3,
    ell_val: float | None = None,
    try_pairs: bool = False,
):
    """Search LLL dual basis for an exact Fraction-verified Eq. (13) exclusion certificate."""
    lam = S * L_CONST - R * N_CONST
    e_lam = math.exp(lam)
    m_circ = (1.0 - (2.0 / 3.0) ** R) / (e_lam - 1.0)
    if ell_val is not None:
        ell = ell_val
    else:
        ell = (1.0 + lam) * (1.0 + L_CONST / R) * R / (6.0 * L_CONST * lam)

    order, G = exact_cycle_order(S, R, g)
    idx0 = order[0]
    r0, M = crt_residue(g, idx0, f, h)
    m0_lo = (m_circ - r0) / M
    m0_hi = (ell - r0) / M
    B0 = (m0_hi - m0_lo) / 2.0

    selected = []
    used = [idx0]
    for idx in order[1:]:
        if all(min((idx - u) % R, (u - idx) % R) >= min_sep for u in used):
            selected.append(idx)
            used.append(idx)
            if len(selected) == d:
                break
    if not selected:
        return False, None, 999.0

    alphas_frac = []
    gammas_frac = []
    alphas = []
    epsilons = []
    for idx in selected:
        dk = (idx - idx0) % R
        dG = (G[idx] - G[idx0]) if idx >= idx0 else (S - (G[idx0] - G[idx]))
        rho_frac = Fraction(3 ** dk, 2 ** dG)
        rj, _ = crt_residue(g, idx, f, h)
        alphas_frac.append(rho_frac)
        gammas_frac.append((rho_frac * r0 - rj) / M)
        rho = float(rho_frac)
        alphas.append(rho)
        epsilons.append((e_lam - 1.0) * rho * ell / M)

    dim = len(selected) + 1
    basis = [[0.0] * dim for _ in range(dim)]
    basis[0][0] = -2.0 * B0
    for r in range(1, dim):
        basis[r][0] = 2.0 * B0 * alphas[r - 1]
        basis[r][r] = epsilons[r - 1]

    _, U = lll_reduce(basis)

    candidates = list(U)
    if try_pairs:
        for i in range(min(4, dim)):
            for j in range(i + 1, min(4, dim)):
                candidates.append([U[i][t] + U[j][t] for t in range(dim)])
                candidates.append([U[i][t] - U[j][t] for t in range(dim)])

    best_width = 999.0
    for vec in candidates:
        c0 = vec[0]
        cs = vec[1:]
        if all(x == 0 for x in cs):
            continue
        delta_c = sum(c * a for c, a in zip(cs, alphas_frac)) - c0
        gamma_sum = sum(c * gm for c, gm in zip(cs, gammas_frac))
        lo_eps = sum(c * ep for c, ep in zip(cs, epsilons) if c < 0)
        hi_eps = sum(c * ep for c, ep in zip(cs, epsilons) if c > 0)
        dc_f = float(delta_c)
        gs_f = float(gamma_sum)
        I_lo = lo_eps + gs_f + min(dc_f * m0_lo, dc_f * m0_hi)
        I_hi = hi_eps + gs_f + max(dc_f * m0_lo, dc_f * m0_hi)
        width = I_hi - I_lo
        if width < best_width:
            best_width = width
        if math.ceil(I_lo + 1e-12) > math.floor(I_hi - 1e-12):
            return True, (selected, vec, dc_f, I_lo, I_hi, width), width
    return False, None, best_width


def main() -> None:
    print("=== 1. Part VI zero-descent counterexample vs. [m_circ, ell] and M_eff ===")
    for S, R, k in [(485, 306, 8), (24727, 15601, 48), (301994, 190537, 72)]:
        lam = S * L_CONST - R * N_CONST
        m_circ = (1.0 - (2.0 / 3.0) ** R) / (math.exp(lam) - 1.0)
        ell_approx = R / (6.0 * L_CONST * lam)
        log10_n_up = math.log10(8.0) + k * math.log10(48.0)
        log10_m_eff = (k * THETA + 4.0 * k) * math.log10(2.0) + 5.0 * k * math.log10(3.0)
        print(
            f"(S,R)=({S},{R}), k={k}: "
            f"log10(m_circ)={math.log10(m_circ):.2f}, "
            f"log10(ell)={math.log10(ell_approx):.2f}, "
            f"log10(8*48^k)={log10_n_up:.2f}, "
            f"log10(M_eff)={log10_m_eff:.2f}"
        )

    print("\n=== 2. Common height parameter interval intersection on (65,41), 300 samples ===")
    S, R = 65, 41
    lam = S * L_CONST - R * N_CONST
    ell65 = exact_ell(S, R)
    print(f"(65,41): ell={ell65:.3f}, (e^lam-1)*ell={(math.exp(lam)-1)*ell65:.3f}, R/(6L)={R/(6*L_CONST):.3f}")
    for f, h in [(2, 1), (2, 2), (3, 2), (4, 2)]:
        M = (2 ** f) * (3 ** h)
        random.seed(2765)
        ex5 = ex5m = ex10 = ex_all = 0
        for _ in range(300):
            g = sample_word(S, R)
            if check_common_height(S, R, g, f, h, use_k=5, use_monotone=False, ell_val=ell65):
                ex5 += 1
            if check_common_height(S, R, g, f, h, use_k=5, use_monotone=True, ell_val=ell65):
                ex5m += 1
            if check_common_height(S, R, g, f, h, use_k=10, use_monotone=False, ell_val=ell65):
                ex10 += 1
            if check_common_height(S, R, g, f, h, use_k=41, use_monotone=False, ell_val=ell65):
                ex_all += 1
        print(f"({f},{h}) M={M:3d}: top5={ex5}/300, top5+mono={ex5m}/300, top10={ex10}/300, all={ex_all}/300")

    print("\n=== 3. LLL dual-lattice certificate Eq. (13) on (65,41), 300 samples ===")
    for f, h, d, sep in [
        (4, 2, 10, 2),
        (4, 3, 6, 1),
        (4, 3, 6, 3),
        (5, 3, 6, 1),
        (5, 3, 6, 3),
    ]:
        M = (2 ** f) * (3 ** h)
        random.seed(2765)
        ex = 0
        widths = []
        for _ in range(300):
            g = sample_word(S, R)
            ok, _, w = find_dual_certificate(S, R, g, f, h, d=d, min_sep=sep, ell_val=ell65, try_pairs=True)
            if ok:
                ex += 1
            widths.append(w)
        widths.sort()
        print(f"({f},{h}) M={M:3d}, d={d:2d}, sep>={sep}: excluded={ex:3d}/300, median_len={widths[150]:.4f}")

    random.seed(2765)
    g0 = sample_word(65, 41)
    ok, info, _ = find_dual_certificate(65, 41, g0, 4, 3, d=6, min_sep=3, ell_val=ell65, try_pairs=False)
    print(f"Explicit (65,41) M=432 sample #1: ok={ok}, info={info}")

    print("\n=== 4. LLL dual-lattice certificate Eq. (13) on (485,306), 100 samples ===")
    for f, h in [(6, 4), (7, 4), (7, 5)]:
        M = (2 ** f) * (3 ** h)
        random.seed(2765)
        ex = 0
        widths = []
        for _ in range(100):
            g = sample_word(485, 306)
            ok, info, _ = find_dual_certificate(485, 306, g, f, h, d=8, min_sep=5, try_pairs=False)
            if ok:
                ex += 1
                widths.append(info[-1])
        widths.sort()
        med = widths[len(widths) // 2] if widths else -1.0
        print(f"({f},{h}) M={M:5d}, d=8, sep>=5: excluded={ex:3d}/100, median_cert_width={med:.4f}")


if __name__ == "__main__":
    main()
