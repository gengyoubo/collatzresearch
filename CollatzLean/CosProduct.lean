import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Tactic

/-!
# 余弦的 Euler 乘积

由 Mathlib 的正弦乘积 `Real.tendsto_euler_sin_prod`
（πx·∏_{j<N}(1 − x²/(j+1)²) → sin(πx)）推出

  ∏_{j<N} (1 − 4u²/((2j+1)²π²)) → cos u，  |u| < π。

关键恒等式（`sinPartial_two_mul`）：把正弦乘积在 2x 处的前 2N 个因子按 j+1 的奇偶拆开，
偶数位给出 x 处的正弦乘积，奇数位给出余弦乘积：

  S_{2N}(2x) = S_N(x)·C_N(x)。

于是 C_N(x) = [π·2x·S_{2N}(2x)] / [2·πx·S_N(x)] → sin(2πx)/(2 sin(πx)) = cos(πx)。
这是 ln cos 的 ζ(2k) 级数（下一步）的准备工作。
-/

namespace Collatz

open Filter Real
open scoped Topology

/-- 正弦乘积的部分积：S_N(x) = ∏_{j<N} (1 − x²/(j+1)²)。 -/
noncomputable def sinPartial (x : ℝ) (N : ℕ) : ℝ :=
  ∏ j ∈ Finset.range N, (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2)

/-- 余弦乘积的部分积：C_N(x) = ∏_{j<N} (1 − 4x²/(2j+1)²)。 -/
noncomputable def cosPartial (x : ℝ) (N : ℕ) : ℝ :=
  ∏ j ∈ Finset.range N, (1 - 4 * x ^ 2 / (2 * (j : ℝ) + 1) ^ 2)

/-- 奇偶拆分：S_{2N}(2x) = S_N(x)·C_N(x)。 -/
theorem sinPartial_two_mul (x : ℝ) (N : ℕ) :
    sinPartial (2 * x) (2 * N) = sinPartial x N * cosPartial x N := by
  induction N with
  | zero => simp [sinPartial, cosPartial]
  | succ N ih =>
    unfold sinPartial cosPartial at *
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
    simp only [Finset.prod_range_succ]
    rw [ih]
    push_cast
    have h1 : (2 * (N : ℝ) + 1 + 1) ≠ 0 := by positivity
    have h2 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have h3 : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- 余弦乘积（x 形式）：sin(πx) ≠ 0 时 C_N(x) → cos(πx)。 -/
theorem tendsto_cosPartial {x : ℝ} (hx : Real.sin (π * x) ≠ 0) :
    Tendsto (cosPartial x) atTop (𝓝 (Real.cos (π * x))) := by
  have hs : Tendsto (fun N => π * x * sinPartial x N) atTop (𝓝 (Real.sin (π * x))) :=
    Real.tendsto_euler_sin_prod x
  have hs2 : Tendsto (fun N => π * (2 * x) * sinPartial (2 * x) (2 * N)) atTop
      (𝓝 (Real.sin (π * (2 * x)))) :=
    (Real.tendsto_euler_sin_prod (2 * x)).comp (tendsto_id.const_mul_atTop' two_pos)
  have hlim := hs2.div (hs.const_mul 2) (mul_ne_zero two_ne_zero hx)
  have hval : Real.sin (π * (2 * x)) / (2 * Real.sin (π * x)) = Real.cos (π * x) := by
    rw [show π * (2 * x) = 2 * (π * x) by ring, Real.sin_two_mul]
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hs.eventually_ne hx] with N hN
  show π * (2 * x) * sinPartial (2 * x) (2 * N) / (2 * (π * x * sinPartial x N)) = cosPartial x N
  rw [sinPartial_two_mul]
  have hS : π * x * sinPartial x N ≠ 0 := hN
  have hx0 : x ≠ 0 := fun h => hS (by rw [h]; ring)
  have hS0 : sinPartial x N ≠ 0 := fun h => hS (by rw [h]; ring)
  field_simp

/-- **余弦的 Euler 乘积**：|u| < π 时 ∏_{j<N} (1 − 4u²/((2j+1)²π²)) → cos u。 -/
theorem tendsto_euler_cos_prod {u : ℝ} (hu : |u| < π) :
    Tendsto (fun N : ℕ => ∏ j ∈ Finset.range N, (1 - 4 * u ^ 2 / ((2 * (j : ℝ) + 1) ^ 2 * π ^ 2)))
      atTop (𝓝 (Real.cos u)) := by
  by_cases h0 : u = 0
  · subst h0
    simp
  have hsin : Real.sin u ≠ 0 := by
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have : Real.sin (-u) > 0 :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [neg_abs_le u, abs_lt.mp hu])
      rw [Real.sin_neg] at this
      linarith
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (lt_of_le_of_lt (le_abs_self u) hu)).ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hx : Real.sin (π * (u / π)) ≠ 0 := by rwa [mul_div_cancel₀ u hπ]
  have h := tendsto_cosPartial hx
  rw [mul_div_cancel₀ u hπ] at h
  refine h.congr fun N => ?_
  unfold cosPartial
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  field_simp

end Collatz
