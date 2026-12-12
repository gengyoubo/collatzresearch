"""Generate the Lean certificate for GapSumCertificate (2**71) (1/2).

Writes CollatzLean/BarinaCertData.lean and checks, in exact integer
arithmetic, every inequality that CollatzLean/CycleCert.lean and
CollatzLean/CycleTail.lean ask the Lean kernel to decide.

Notation (B = 2**71, all cyclic points of nontrivial cycles are >= B):
  A(u)      number of points below 2**u on cycles whose elements are all >= B.
  shell t   the points in [2**t, 2**(t+1)).
Shell lemma (CycleCount.lean): if 2*(3B+1)**J <= B**J * 2**s, then
  #shell t <= binTail(t, J) + A(s),   binTail(t, J) = sum_{J<j<=t} C(t, j).
For t = 71..299 the certificate stores J_t, s_t and cum_u >= A(u) with
  cum_t + binTail(t, J_t) + cum_{s_t} <= cum_{t+1},   71 <= s_t <= t.
The weight of shells below 2**300 is sum (cum_{t+1}-cum_t)/(3*2**t) <= 2/5.
For t >= 300 the envelope A(u) <= (49/25)**u is proved by induction with
J = 5*floor((t-3)/8), s = t-2, and the Chernoff bound
  3**(J+1) * 2**(t-J-1) * binTail(t, J) <= 5**t,
so the remaining weight is at most (98/3)*(49/50)**300 <= 1/10.
"""

from math import comb
from pathlib import Path

B = 2**71
T_START, T_END = 71, 300


def bin_tail(t: int, j_max: int) -> int:
    return sum(comb(t, j) for j in range(j_max + 1, t + 1))


def main() -> None:
    cum = {T_START: 0}
    js, ss = [], []
    for t in range(T_START, T_END):
        best = None
        for j in range(t + 1):
            num, den = 2 * (3 * B + 1) ** j, B**j
            s = T_START
            while num > den * 2**s:
                s += 1
            if s > t:
                break
            value = bin_tail(t, j) + cum[s]
            if best is None or value < best[0]:
                best = (value, j, s)
        value, j, s = best
        js.append(j)
        ss.append(s)
        cum[t + 1] = cum[t] + value

    # The inequalities checked by the Lean kernel.
    for i, t in enumerate(range(T_START, T_END)):
        j, s = js[i], ss[i]
        assert T_START <= s <= t
        assert 2 * (3 * B + 1) ** j <= B**j * 2**s
        assert cum[t] + bin_tail(t, j) + cum[s] <= cum[t + 1]
    for u in range(T_START, T_END + 1):
        assert cum[u] * 25**u <= 49**u
    weight = sum((cum[t + 1] - cum[t]) * 2 ** (T_END - t) * 5 for t in range(T_START, T_END))
    assert weight <= 6 * 2**T_END
    assert 98 * 10 * 49**T_END <= 3 * 50**T_END
    assert (3 * B + 1) ** 5 <= 2**8 * B**5
    assert 5**8 * 25**8 <= 49**8 * 3**5 * 2**3
    for r in range(8):
        t = T_END + r
        jj = 5 * ((t - 3) // 8)
        assert 5**t * 25 ** (t + 1) <= 41999 * 49 ** (t - 2) * (3 ** (jj + 1) * 2 ** (t - jj - 1))
    assert 49**3 == 25 * 49**2 + 25**3 + 41999

    def fmt(xs: list[int]) -> str:
        return "[" + ",\n  ".join(str(x) for x in xs) + "]"

    cums = [cum[u] for u in range(T_START, T_END + 1)]
    text = f"""import Mathlib.Init

/-!
# Bařina 证书的数据（自动生成，勿手改）

由 `g3_1/barina_cycle_cert.py` 生成。第 i 项对应壳层 t = {T_START} + i。
* `certJ`、`certS`：壳层引理里用的 J 与 s（t = {T_START} … {T_END - 1}）。
* `certCum`：2ᵘ 以下循环点个数的上界（u = {T_START} … {T_END}）。
检查见 `CycleCert.lean`。
-/

namespace Collatz.BarinaCert

/-- 壳层 t = {T_START} + i 用的 J。 -/
def certJ : List Nat := {fmt(js)}

/-- 壳层 t = {T_START} + i 用的 s。 -/
def certS : List Nat := {fmt(ss)}

/-- u = {T_START} + i 时 2ᵘ 以下循环点个数的上界。 -/
def certCum : List Nat := {fmt(cums)}

end Collatz.BarinaCert
"""
    out = Path(__file__).resolve().parent.parent / "CollatzLean" / "BarinaCertData.lean"
    out.write_text(text, encoding="utf-8")
    print(f"wrote {out}; weight = {weight / (6 * 2**T_END) * 0.4:.6f} (bound 0.4)")


if __name__ == "__main__":
    main()
