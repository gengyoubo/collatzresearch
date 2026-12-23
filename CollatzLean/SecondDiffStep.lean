import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# 带权二阶差的单步递推与奇偶下界（signed_lower §2–3）

`I_t = α₀x_t − 2α₁x_{t+p} + α₂x_{t+2p}`，其中 `αᵢ = Aᵢ*`。
三个位置各走一步 `2x' = (1+2v)x + v`（`v` 为奇偶位），
后继系数 `βᵢ = αᵢ·3^{1-vᵢ}/d`。用两条与 `v ∈ {0,1}` 等价的关系刻画 `βᵢ`：
`d·βᵢ·(1+2vᵢ) = 3αᵢ` 与 `d·βᵢ·vᵢ = αᵢ·vᵢ`。

* `step_rec`：`2d·I_{t+1} = 3I_t + J_t`，`J_t = α₀v₀ − 2α₁v₁ + α₂v₂`；
* `two_le_abs`：整数情形下 `α₀, α₂` 为奇数且 `x_t ≡ x_{t+2p} (mod 2)`（即 `v₀ = v₂`）时，
  非零的 `I_t` 满足 `|I_t| ≥ 2`。这给出 `K_t ≤ |I_t|`。
-/

namespace Collatz.SecondDiffStep

/-- 单步递推 `2d·I' = 3I + J`。 -/
theorem step_rec {x0 x1 x2 y0 y1 y2 v0 v1 v2 α0 α1 α2 β0 β1 β2 d : ℝ}
    (hs0 : 2*y0 = (1+2*v0)*x0 + v0) (hs1 : 2*y1 = (1+2*v1)*x1 + v1)
    (hs2 : 2*y2 = (1+2*v2)*x2 + v2)
    (hb0 : d*β0*(1+2*v0) = 3*α0) (hb1 : d*β1*(1+2*v1) = 3*α1)
    (hb2 : d*β2*(1+2*v2) = 3*α2)
    (hc0 : d*β0*v0 = α0*v0) (hc1 : d*β1*v1 = α1*v1) (hc2 : d*β2*v2 = α2*v2) :
    2*d*(β0*y0 - 2*β1*y1 + β2*y2) =
      3*(α0*x0 - 2*α1*x1 + α2*x2) + (α0*v0 - 2*α1*v1 + α2*v2) := by
  linear_combination (d*β0)*hs0 - 2*(d*β1)*hs1 + (d*β2)*hs2
    + x0*hb0 - 2*x1*hb1 + x2*hb2 + hc0 - 2*hc1 + hc2

/-- 奇偶下界：`v₀ = v₂` 时非零的 `I_t` 是偶数，故 `|I_t| ≥ 2`。 -/
theorem two_le_abs {α0 α1 α2 x0 x1 x2 : ℤ} (h0 : α0 % 2 = 1) (h2 : α2 % 2 = 1)
    (hx : x0 % 2 = x2 % 2) (hI : α0*x0 - 2*α1*x1 + α2*x2 ≠ 0) :
    2 ≤ |α0*x0 - 2*α1*x1 + α2*x2| := by
  have e0 : α0 = 2*(α0/2) + 1 := by omega
  have e2 : α2 = 2*(α2/2) + 1 := by omega
  have ex0 : x0 = 2*(x0/2) + x0 % 2 := by omega
  have ex2 : x2 = 2*(x2/2) + x0 % 2 := by omega
  obtain ⟨k, hk⟩ : ∃ k : ℤ, α0*x0 - 2*α1*x1 + α2*x2 = 2*k :=
    ⟨α0/2*x0 + α2/2*x2 - α1*x1 + x0/2 + x2/2 + x0 % 2,
      by linear_combination x0*e0 + x2*e2 + ex0 + ex2⟩
  have hk0 : k ≠ 0 := by
    intro h
    apply hI
    simp [hk, h]
  have h1 := Int.one_le_abs hk0
  rw [hk, abs_mul]
  have h2' : |(2:ℤ)| = 2 := by norm_num
  rw [h2']
  linarith

end Collatz.SecondDiffStep
