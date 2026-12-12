"""The full 3-adic expansion of J from phase_jump_bound.py: an exact quotient by D0.

Notation as in phase_jump_bound.py: S=g*s, R=g*r, b_i=floor(i*s/r), d_i=b_i-P_i,
Q_j = sum of 2**(-d_i) over the phase j = i*s mod r, sigma = s**(-1) mod r,
i_j = j*sigma mod r, beta_j = 2**b(i_j)/3**i_j, beta_r = 1/2, and
    J = sum_j Q_j*(beta_j - beta_(j+1)).
Put D0 = 2**s - 3**r (signed) and lambda = 3**r/2**s, so 1 - lambda = D0/2**s.

Identity.  For j <= r-2 the phase step is beta_(j+1) = beta_1*beta_j*lambda**w_j,
where w_j = [i_j + sigma >= r] (no carry: the fractional part of i_j*s/r is j/r,
and the carry needs (r-1)/r).  At the last phase beta_1*beta_(r-1) = 1/(2*lambda).
Every correction therefore carries a factor 1 - lambda, and
    J / D0 = (1-beta_1)*(c'/D0 - V) + beta_1*W/2**s + Q_(r-1)/(2*3**r)      (*)
with
    c' = c/3**(R-1),  c = sum(3**(R-1-i)*2**P_i),
    W  = sum of Q_j*beta_j over j <= r-2 with i_j + sigma >= r,
    V  = sum over i < R of 2**(-d_i)*beta_(phase i)*G_l/3**(r*l),
         l = i // r,  G_l = (2**(s*l) - 3**(r*l))/D0  (V = 0 when g = 1).
For an x_0-start of a 3x+q cycle, c'/D0 = x_0*(D/D0)/(q*3**(R-1)).

So J/D0 lies in Z[1/6] exactly when c'/D0 does (1 - beta_1 is a unit mod D0),
i.e. when x_0 is an integer: the complete 3-adic expansion of J carries the
same information as the cycle equation.  The phase-jump bound is the part
"K = J/D0 > 0 and 2**(Hp+1)*3**T*K is an integer", so K >= 2**(-Hp-1)*3**(-T).

The script checks (*) with exact rationals on every 3x+q cycle and on random
odd-position sets (rational cycles), and prints how K splits into its three
terms, together with the integer k = 2**(Hp+1)*3**T*K.
"""

import argparse
import math
import random
from fractions import Fraction
from math import gcd

from phase_jump_coupling import find_cycles


def quantities(S: int, P: list[int]) -> dict:
    """Return J, the three terms of (*) and auxiliary data for the odd positions P."""
    R = len(P)
    g = gcd(S, R)
    s, r = S // g, R // g
    D0 = 2 ** s - 3 ** r
    sigma = pow(s, -1, r)
    idx = [(j * sigma) % r for j in range(r)]
    beta = [Fraction(2 ** ((i * s) // r), 3 ** i) for i in idx] + [Fraction(1, 2)]
    d = [(i * s) // r - P[i] for i in range(R)]
    w = [Fraction(2) ** (-di) for di in d]
    Q = [Fraction(0)] * r
    for i in range(R):
        Q[(i * s) % r] += w[i]
    J = sum(Q[j] * (beta[j] - beta[j + 1]) for j in range(r))
    c = sum(3 ** (R - 1 - i) * 2 ** P[i] for i in range(R))
    c1 = Fraction(c, 3 ** (R - 1))
    V = Fraction(0)
    for i in range(R):
        l = i // r
        if l:
            G = (2 ** (s * l) - 3 ** (r * l)) // D0
            V += w[i] * Fraction(2 ** (((i % r) * s) // r), 3 ** (i % r)) * G / 3 ** (r * l)
    W = sum((Q[j] * beta[j] for j in range(r - 1) if idx[j] + sigma >= r), Fraction(0))
    t1 = (1 - beta[1]) * (c1 / D0 - V)
    t2 = beta[1] * W / 2 ** s
    t3 = Q[r - 1] / (2 * 3 ** r)
    changes = [idx[j] for j in range(1, r) if Q[j] != Q[j - 1]]
    T = max(changes, default=0)
    Hp = max(max(d), 0)
    return {"S": S, "R": R, "g": g, "s": s, "r": r, "D0": D0, "J": J, "c": c,
            "beta1": beta[1], "V": V,
            "t1": t1, "t2": t2, "t3": t3, "T": T, "Hp": Hp}


def random_positions(S: int, R: int, rng: random.Random) -> list[int]:
    return [0] + sorted(rng.sample(range(1, S), R - 1))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qmax", type=int, default=3000)
    parser.add_argument("--starts", type=int, default=30000)
    parser.add_argument("--random", type=int, default=2000)
    args = parser.parse_args()

    # 1. The identity (*) on random rational cycles, all (S, R) shapes, g = 1 and g > 1.
    rng = random.Random(3)
    checked = 0
    for _ in range(args.random):
        S = rng.randint(3, 90)
        R = rng.randint(2, S - 1)
        if R // gcd(S, R) < 2:
            continue
        x = quantities(S, random_positions(S, R, rng))
        assert x["J"] / x["D0"] == x["t1"] + x["t2"] + x["t3"], (S, R)
        checked += 1
    print(f"identity (*) exact on {checked} random words (rational cycles, any g, any sign of D0)")

    # 2. Real 3x+q cycles, every odd starting point.
    qs = [-1] + [q for q in range(1, args.qmax + 1, 2) if q % 3 != 0]
    rows = []
    for q in qs:
        for cyc in find_cycles(q, args.starts, 100000, 10 ** 15):
            if gcd(cyc[0], abs(q)) != 1:
                continue
            for k0, x0 in enumerate(cyc):
                if x0 % 2 == 0:
                    continue
                seq = cyc[k0:] + cyc[:k0]
                S = len(seq)
                P = [k for k, v in enumerate(seq) if v % 2 == 1]
                R = len(P)
                if R // gcd(S, R) < 2:
                    continue
                x = quantities(S, P)
                D = 2 ** S - 3 ** R
                assert x0 * D == q * x["c"]
                K = x["J"] / x["D0"]
                assert K == x["t1"] + x["t2"] + x["t3"]
                # the first term is (1 - beta_1)*(x0*(D/D0)/(q*3**(R-1)) - V): it is x0 up to known factors
                assert x["t1"] == (1 - x["beta1"]) * (Fraction(x0 * D, q * x["D0"] * 3 ** (R - 1)) - x["V"])
                lam = math.log(2 ** S) - math.log(3 ** R)
                rows.append((q, x0, k0 == 0 or x0 == min(cyc), x, K, lam))
    print(f"identity (*) exact on {len(rows)} starting points of 3x+q cycles")

    print("\nsmall-gap cycles, start = minimum: shares of K = J/D0 and the integer k")
    print("   q      x0    S    R  g    r   Lambda    t1%    t2%    t3%   log3 k  r-1-T")
    seen = set()
    for q, x0, is_min, x, K, lam in sorted(rows, key=lambda t: -t[3]["r"]):
        if not is_min or abs(lam) * x["r"] >= math.log(2) or (q, x0) in seen:
            continue
        seen.add((q, x0))
        Dq = abs(x["D0"]) // gcd(abs(x["D0"]), abs(q))
        k = K * x["D0"] / Dq * 2 ** (x["Hp"] + 1) * 3 ** x["T"]
        assert k.denominator == 1 and k != 0
        tot = x["t1"] + x["t2"] + x["t3"]
        print(f"{q:4d} {x0:7d} {x['S']:4d} {x['R']:4d} {x['g']:2d} {x['r']:4d} {lam:+.5f} "
              f"{float(100 * x['t1'] / tot):6.1f} {float(100 * x['t2'] / tot):6.1f} "
              f"{float(100 * x['t3'] / tot):6.1f} {math.log(abs(int(k)), 3):7.2f} {x['r'] - 1 - x['T']:5d}")
        if len(seen) >= 30:
            break


if __name__ == "__main__":
    main()
