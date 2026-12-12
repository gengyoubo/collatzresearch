"""Test the phase-jump / divisibility coupling of phase_jump_bound.py on real cycles.

Collatz has no nontrivial cycle to test on, so use the 3x+q maps
    T_q(x) = x/2 (x even),  (3x+q)/2 (x odd),
whose integer cycles satisfy the same identity with c replaced by q*c:
    x_0 * (2**S - 3**R) = q * sum(3**(R-1-i) * 2**P_i).
q = -1 is Collatz on the negative integers (cycles through -1, -5, -17).
So D0' = |D0| / gcd(D0, q) divides c, and the derivation in
phase_jump_bound.py applies with D0' in place of D0.

For every cycle and every odd starting point x_0 of it (not only the minimum)
the script computes d_i = floor(i*s/r) - P_i, the phase sums Q_j, the
telescoped J, the last phase-change index T and checks:
  (a) beta_j is strictly decreasing and J > 0;
  (b) J = 0 mod D0'  <=>  c = 0 mod D0' (the two must agree; 1-u is a unit);
  (c) D0' <= 2**(Hp+Hm) * g * 3**T, where Hp = max(d, 0) and Hm = max(-d, 0).
At the minimum Hm = 0, which is the bound of phase_jump_bound.py.
For another starting point d can be negative; the same telescoping gives
J <= g*2**Hm/2 and denominator 2**(Hp+1)*3**T, which is (c).

It also compares the observed r - T with random words that have the same
(S, R) and the same height range of d, to see how selective the condition is.
"""

import argparse
import math
import random
from fractions import Fraction
from math import gcd


def step(x: int, q: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + q) // 2


def find_cycles(q: int, start_limit: int, max_steps: int, value_limit: int) -> list[tuple[int, ...]]:
    """Return the cycles reached from odd starts <= start_limit, each rotated to its minimum."""
    done: set[int] = set()
    cycles: dict[int, tuple[int, ...]] = {}
    for x0 in range(1, start_limit + 1, 2):
        if x0 in done:
            continue
        pos: dict[int, int] = {}
        path: list[int] = []
        x = x0
        for _ in range(max_steps):
            if x in done or x > value_limit or x <= 0:
                break
            if x in pos:
                cyc = path[pos[x]:]
                m = min(cyc)
                k = cyc.index(m)
                cycles[m] = tuple(cyc[k:] + cyc[:k])
                break
            pos[x] = len(path)
            path.append(x)
            x = step(x, q)
        done.update(path)
    return [cycles[m] for m in sorted(cycles)]


def analyze(cycle: tuple[int, ...], q: int, start: int) -> dict | None:
    """Run the phase-jump computation from the odd point cycle[start]."""
    seq = cycle[start:] + cycle[:start]
    S = len(seq)
    P = [k for k, x in enumerate(seq) if x % 2 == 1]
    R = len(P)
    if R == 0 or P[0] != 0:
        return None
    g = gcd(S, R)
    s, r = S // g, R // g
    lam = math.log(2 ** S) - math.log(3 ** R)
    if not abs(lam) * r < math.log(2):
        return None
    D0 = abs(2 ** s - 3 ** r)
    Dq = D0 // gcd(D0, abs(q))
    c = sum(3 ** (R - 1 - i) * 2 ** P[i] for i in range(R))
    assert seq[0] * (2 ** S - 3 ** R) == q * c
    d = [(i * s) // r - P[i] for i in range(R)]
    Q = [Fraction(0)] * r
    for i in range(R):
        Q[(i * s) % r] += Fraction(1, 2 ** d[i]) if d[i] >= 0 else 2 ** (-d[i])
    sigma = pow(s, -1, r) if r > 1 else 0
    idx = [(j * sigma) % r for j in range(r)]
    beta = [Fraction(2 ** ((i * s) // r), 3 ** i) for i in idx] + [Fraction(1, 2)]
    decreasing = all(beta[j] > beta[j + 1] for j in range(r))
    J = sum(Q[j] * (beta[j] - beta[j + 1]) for j in range(r))
    changes = [idx[j] for j in range(1, r) if Q[j] != Q[j - 1]]
    T = max(changes, default=0)
    Hp, Hm = max(max(d), 0), max(-min(d), 0)
    N = J * 2 ** (Hp + 1) * 3 ** T
    return {
        "S": S, "R": R, "g": g, "r": r, "lam": lam, "Dq": Dq,
        "decreasing": decreasing, "J_pos": J > 0,
        "J_div": J.numerator % Dq == 0, "c_div": c % Dq == 0,
        "N_int": N.denominator == 1,
        "bound_ok": Dq <= 2 ** (Hp + Hm) * g * 3 ** T,
        "slack": math.log(2 ** (Hp + Hm) * g * 3 ** T / Dq, 3),
        "T": T, "Hp": Hp, "Hm": Hm, "d": d, "nchanges": len(changes),
    }


def random_gap(S: int, R: int, lo: int, hi: int, rng: random.Random, tries: int) -> list[int]:
    """r - T for random odd-position sets with d_i in [lo, hi] (rejection sampling)."""
    g = gcd(S, R)
    s, r = S // g, R // g
    sigma = pow(s, -1, r) if r > 1 else 0
    idx = [(j * sigma) % r for j in range(r)]
    out = []
    for _ in range(tries):
        P = [0]
        ok = True
        for i in range(1, R):
            b = (i * s) // r
            lo_p, hi_p = max(P[-1] + 1, b - hi), min(S - (R - i), b - lo)
            if lo_p > hi_p:
                ok = False
                break
            P.append(rng.randint(lo_p, hi_p))
        if not ok:
            continue
        d = [(i * s) // r - P[i] for i in range(R)]
        Q = [Fraction(0)] * r
        for i in range(R):
            Q[(i * s) % r] += Fraction(1, 2 ** d[i]) if d[i] >= 0 else 2 ** (-d[i])
        T = max((idx[j] for j in range(1, r) if Q[j] != Q[j - 1]), default=0)
        out.append(r - T)
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qmax", type=int, default=400)
    parser.add_argument("--starts", type=int, default=20000)
    parser.add_argument("--baseline", type=int, default=200)
    args = parser.parse_args()
    rng = random.Random(1)
    qs = [-1] + [q for q in range(1, args.qmax + 1, 2) if q % 3 != 0]
    rows = []
    for q in qs:
        for cyc in find_cycles(q, args.starts, 100000, 10 ** 15):
            if gcd(cyc[0], abs(q)) != 1:
                continue
            per_start = []
            for k, x in enumerate(cyc):
                if x % 2 == 1:
                    res = analyze(cyc, q, k)
                    if res is not None:
                        per_start.append(res)
            if per_start:
                rows.append((q, cyc, per_start))

    n_cyc = len(rows)
    n_pts = sum(len(p) for _, _, p in rows)
    bad = [(q, cyc[0], k, res) for q, cyc, p in rows for k, res in enumerate(p)
           if not (res["decreasing"] and res["J_pos"] and res["N_int"]
                   and res["J_div"] == res["c_div"] and res["c_div"] and res["bound_ok"])]
    print(f"cycles with |Lambda|*r < ln 2: {n_cyc}; starting points checked: {n_pts}")
    print(f"violations of (a)(b)(c): {len(bad)}")
    for item in bad[:10]:
        print("  BAD", item[0], item[1], item[2], {k: v for k, v in item[3].items() if k != 'd'})

    print("\nq, min, S, R, g, r, Lambda, log3 D0', T(min), r-T(min), Hp, #changes, slack(log3), "
          "max r-T over starts, random baseline: mean r-T / P(r-T >= observed)")
    for q, cyc, p in sorted(rows, key=lambda t: -t[2][0]["r"])[:40]:
        m = p[0]
        worst = max(x["r"] - x["T"] for x in p)
        base = random_gap(m["S"], m["R"], 0, m["Hp"], rng, args.baseline) if m["r"] > 2 else []
        obs = m["r"] - m["T"]
        bmean = sum(base) / len(base) if base else float("nan")
        bfrac = sum(1 for b in base if b >= obs) / len(base) if base else float("nan")
        print(f"{q:4d} {cyc[0]:8d} {m['S']:4d} {m['R']:4d} {m['g']:2d} {m['r']:4d} {m['lam']:+.5f} "
              f"{math.log(m['Dq'], 3):7.2f} {m['T']:4d} {obs:3d} {m['Hp']:2d} {m['nchanges']:4d} "
              f"{m['slack']:6.2f} {worst:3d}   {bmean:5.2f} / {bfrac:.2f}")


if __name__ == "__main__":
    main()
