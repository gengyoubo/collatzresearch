"""Information-budget test for the VII common-height sieve (eq. 7).

Exhaustive over every rotation class at (S,R) (one anchored representative each,
gcd(S,R)=1 so the z-minimum is unique). For each word and each configuration
(d phases, M=2^f 3^h) we record:
  * observed survival  : the VII sieve (eq. 7, no monotone chain) leaves an X0;
  * predicted survival : sum over the word's actual X0 candidates of the product,
                         over the other d phases, of the exact probability that a
                         residue drawn uniformly from the admissible classes
                         (odd, and prime to 3 when h>=1) is hit by an integer of
                         [rho*X0, e^lam*rho*X0].
Survivors are checked to have Q > 1 (no integer cycle).
Run:  python -B sieve_budget.py 27 17
"""
import math
import sys
from fractions import Fraction

L2 = math.log(2.0)
L3 = math.log(3.0)


def crt_residue(g, idx, f, h):
    """Copy of verify_common_height.crt_residue (Part V eq. 4)."""
    R = len(g)
    mod2 = 1 << f
    r2 = 0
    A = 0
    k = 0
    if f > 0:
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
        r3 = (r3 + pow3 * pow(2, -A_back, mod3)) % mod3
        pow3 *= 3
    M = mod2 * mod3
    if h == 0:
        return r2 % M, M
    if f == 0:
        return r3 % M, M
    t = ((r3 - r2) * pow(mod2, -1, mod3)) % mod3
    return (r2 + mod2 * t) % M, M


def exact_ell(S, R):
    lam = S * L2 - R * L3
    return sum((2 ** math.floor(k * S / R)) * (3 ** (-k)) for k in range(R)) / (3.0 * (math.exp(lam) - 1.0))


def anchored_words(S, R):
    """All gap sequences (g_0..g_{R-1}), g>=1, sum S, with z_i = iS - R G_i > 0 for 1<=i<R."""
    g = [0] * R

    def rec(i, G):
        if i == R - 1:
            last = S - G
            if last >= 1:
                g[i] = last
                yield tuple(g)
            return
        # choose g[i] so that G_{i+1} = G + g[i] satisfies (i+1)S - R G_{i+1} > 0
        lo = 1
        hi = S - G - (R - 1 - i)  # leave >=1 for each remaining gap
        for gi in range(lo, hi + 1):
            G2 = G + gi
            if (i + 1) * S - R * G2 <= 0:
                break
            g[i] = gi
            yield from rec(i + 1, G2)

    yield from rec(0, 0)


def word_c_Q(S, R, g):
    """Exact numerator x_0 = c/D of the rational cycle at phase 0 (odd-step inputs), and Q."""
    D = 2 ** S - 3 ** R
    # x_{j+1} = (3 x_j + 1)/2^{g_j}; closing: x_0 = (3^R x_0 + sum_k 3^{R-1-k} 2^{G_k}) / 2^S
    c = 0
    G = 0
    for k in range(R):
        c += 3 ** (R - 1 - k) * (2 ** G)
        G += g[k]
    gg = math.gcd(c, D)
    return c, D // gg


def admissible_classes(f, h):
    M = (2 ** f) * (3 ** h)
    num = M
    if f >= 1:
        num //= 2
    if h >= 1:
        num = num * 2 // 3
    return num


def hit_prob(lo, hi, f, h):
    """P(an integer in [lo,hi] lies in a uniformly random admissible class mod M)."""
    a = math.ceil(lo - 1e-12)
    b = math.floor(hi + 1e-12)
    if a > b:
        return 0.0
    M = (2 ** f) * (3 ** h)
    # count admissible integers in [a,b] (odd if f>=1, prime to 3 if h>=1), capped at one per class
    cnt = 0
    span = b - a + 1
    if span >= M:
        return 1.0
    for x in range(a, b + 1):
        if f >= 1 and x % 2 == 0:
            continue
        if h >= 1 and x % 3 == 0:
            continue
        cnt += 1
    return min(1.0, cnt / admissible_classes(f, h))


def run(S, R, configs):
    lam = S * L2 - R * L3
    e_lam = math.exp(lam)
    m_circ = (1.0 - (2.0 / 3.0) ** R) / (e_lam - 1.0)
    ell = exact_ell(S, R)
    print(f"(S,R)=({S},{R}) lam={lam:.6f} R*lam={R*lam:.4f} (needs < ln2={L2:.4f}) "
          f"m_circ={m_circ:.3f} ell={ell:.3f}")
    stats = {cfg: [0, 0.0, 0, []] for cfg in configs}  # obs, pred, words, survivor samples
    nwords = 0
    for g in anchored_words(S, R):
        nwords += 1
        G = [0] * R
        for i in range(1, R):
            G[i] = G[i - 1] + g[i - 1]
        z = [i * S - R * G[i] for i in range(R)]
        order = sorted(range(R), key=lambda i: z[i])
        assert order[0] == 0
        for cfg in configs:
            d, f, h = cfg
            M = (2 ** f) * (3 ** h)
            r0, _ = crt_residue(g, 0, f, h)
            ks = math.ceil((m_circ - r0) / M)
            ke = math.floor((ell - r0) / M)
            sel = order[1:d + 1]
            rhos = [Fraction(3 ** j, 2 ** G[j]) for j in sel]
            res = [crt_residue(g, j, f, h)[0] for j in sel]
            survived = False
            pred = 0.0
            for k in range(ks, ke + 1):
                x0 = r0 + k * M
                ok = True
                p = 1.0
                for rho, rj in zip(rhos, res):
                    rf = float(rho)
                    lo = x0 * rf
                    hi = e_lam * x0 * rf
                    if ok:
                        a = math.ceil((lo - rj) / M - 1e-12)
                        b = math.floor((hi - rj) / M + 1e-12)
                        if a > b:
                            ok = False
                    p *= hit_prob(lo, hi, f, h)
                pred += p
                if ok:
                    survived = True
            st = stats[cfg]
            st[2] += 1
            st[1] += min(1.0, pred)
            if survived:
                st[0] += 1
                if len(st[3]) < 3:
                    st[3].append(g)
    print(f"rotation classes enumerated: {nwords}")
    print(f"{'d':>3} {'f':>2} {'h':>2} {'M':>6} {'observed':>10} {'predicted':>11} {'obs/pred':>9} {'obs/words':>11}")
    for cfg in configs:
        d, f, h = cfg
        obs, pred, nw, samp = stats[cfg]
        ratio = obs / pred if pred > 0 else float('nan')
        print(f"{d:3d} {f:2d} {h:2d} {2**f*3**h:6d} {obs:10d} {pred:11.1f} {ratio:9.3f} {obs/nw:11.3e}")
    # Q check on survivors
    print("\nsample survivors (gap word, Q):")
    for cfg in configs:
        for g in stats[cfg][3][:1]:
            c, Q = word_c_Q(S, R, g)
            print(f"  cfg={cfg} g={''.join(map(str, g))} Q={Q}")
    return stats


if __name__ == "__main__":
    S = int(sys.argv[1]) if len(sys.argv) > 1 else 27
    R = int(sys.argv[2]) if len(sys.argv) > 2 else 17
    configs = [
        (2, 2, 1), (4, 2, 1), (6, 2, 1),
        (2, 2, 2), (4, 2, 2), (6, 2, 2),
        (2, 3, 2), (4, 3, 2), (6, 3, 2),
        (8, 2, 2), (8, 3, 2),
    ]
    run(S, R, configs)
