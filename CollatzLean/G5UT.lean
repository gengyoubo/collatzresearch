import Mathlib
import CollatzLean.G5Glue
import CollatzLean.NearMechanicalUncond

/-!
# G5.4：统一对数坐标 F(u, t) = u + ln(1 − e^{−t})

处理 D = 2^S − 3^R 之前先换坐标：
  u = S·ln2，v = R·ln3，F(u, v) = ln(e^u − e^v)；
  t = u − v = S·ln2 − R·ln3（即对数线性型 Λ），
  F(u, t) = u + h(t)，h(t) = ln(1 − e^{−t})。

这样所有非线性都集中在一元函数 h(t) 上，u 方向严格线性（斜率 1）。
与 G5.3 不同，这里不再把 S、R 的原始横坐标混在一条数轴上。

## 区域划分（ε > 0，T(ε) = −ln(1 − e^{−ε})，与 S、R 无关）

* [1][2]：t ≤ 0 ⇔ D ≤ 0，由 D 为正整数直接排除（`D_pos_iff`、`D_nonpos_iff`）。
* [3]：t > T(ε) ⇔ 0 < u − F < ε，可用线性函数 u 代替（`region3_iff`）。
* 分界线：t = T(ε) ⇔ u − F = ε（`boundary_iff`）。
* [4]：0 < t < T(ε) ⇔ u − F > ε，保留完整的非线性表达式（`region4_iff`）。

## 主要结果（全部无条件）

1. `Fuv_eq`：v < u ⇒ ln(e^u − e^v) = u + ln(1 − e^{−(u−v)})；
   `log_D_eq`：3^R < 2^S ⇒ ln(2^S − 3^R) = F(S ln2, Λ)，Λ = S ln2 − R ln3。
2. h(t) < 0 且严格递增（`hT_neg`、`hT_lt_hT`）；u − F(u, t) = gap(−t)（`u_sub_Fut`）。
3. T(ε) = Δ(ε)·ln3 = Δ₂(ε)·ln2（`Tcrit_eq_Delta`、`Tcrit_eq_Delta2`）；
   区域 [3] 就是 G5.1、G5.2 的线性近似区（`region3_iff_xc`、`region3_iff_yc`）。
4. **[4] 内的展开**（`log_D_expansion`）：S ln2 + ln Λ − Λ ≤ ln D ≤ S ln2 + ln Λ，
   即 D = 2^S·Λ·e^θ，−Λ ≤ θ ≤ 0。所以 [4] 中 D 的下界**恰好等价于** Λ 的下界（Baker 型）。
5. **接上 Rhin 型下界**（`log_D_ge_of_rhin`）：RhinBoundUpTo C μ K（0 < C ≤ 1，μ ≥ 0），
   1 ≤ S ≤ K，3^R < 2^S ⇒ ln D ≥ S ln2 + ln C − μ ln S − 1。
   无条件版本（`log_D_ge_uncond`，用 `rhin14_upTo_qBr`）：1 ≤ S ≤ qBr′ ≈ 6.34·10¹⁰⁰ 时
   ln(2^S − 3^R) ≥ S ln2 − 14 ln S − ln 4096 − 1。

**已写入 Lean（待 CI 编译确认）。**
-/

namespace Collatz
namespace G5

/-! ## 0. 定义 -/

/-- F(u, v) = ln(e^u − e^v)。 -/
noncomputable def Fuv (u v : ℝ) : ℝ := Real.log (Real.exp u - Real.exp v)

/-- h(t) = ln(1 − e^{−t})。 -/
noncomputable def hT (t : ℝ) : ℝ := Real.log (1 - Real.exp (-t))

/-- F(u, t) = u + h(t)。 -/
noncomputable def Fut (u t : ℝ) : ℝ := u + hT t

/-- 对数线性型 Λ = t = S·ln2 − R·ln3。 -/
noncomputable def lamSR (S R : ℕ) : ℝ := S * Real.log 2 - R * Real.log 3

/-- 分界值 T(ε) = −ln(1 − e^{−ε})。 -/
noncomputable def Tcrit (ε : ℝ) : ℝ := -Real.log (1 - Real.exp (-ε))

/-! ## 1. 坐标变换 F(u, v) → F(u, t) -/

/-- **v < u ⇒ F(u, v) = F(u, u − v)**。 -/
theorem Fuv_eq {u v : ℝ} (hvu : v < u) : Fuv u v = Fut u (u - v) := by
  have e : Real.exp (-(u - v)) = Real.exp v / Real.exp u := by
    rw [neg_sub, Real.exp_sub]
  have h1 : 0 < 1 - Real.exp (-(u - v)) := one_sub_exp_pos_of_neg (by linarith)
  have hab : Real.exp u - Real.exp v = Real.exp u * (1 - Real.exp (-(u - v))) := by
    rw [e, mul_sub, mul_one, mul_div_cancel₀ _ (Real.exp_pos u).ne']
  unfold Fuv Fut hT
  rw [hab, Real.log_mul (Real.exp_pos u).ne' h1.ne', Real.log_exp]

/-- **[1][2] 的排除**：D > 0 ⇔ Λ > 0。 -/
theorem D_pos_iff (S R : ℕ) : 0 < (2 : ℝ) ^ S - 3 ^ R ↔ 0 < lamSR S R := by
  have h3 : (0 : ℝ) < 3 ^ R := by positivity
  have h2 : (0 : ℝ) < 2 ^ S := by positivity
  rw [sub_pos, ← Real.log_lt_log_iff h3 h2, Real.log_pow, Real.log_pow, lamSR]
  constructor <;> intro h <;> linarith

/-- D ≤ 0 ⇔ Λ ≤ 0（区域 [1][2]）。 -/
theorem D_nonpos_iff (S R : ℕ) : (2 : ℝ) ^ S - 3 ^ R ≤ 0 ↔ lamSR S R ≤ 0 := by
  have h := D_pos_iff S R
  constructor
  · intro hD
    by_contra hl
    push Not at hl
    have := h.mpr hl
    linarith
  · intro hl
    by_contra hD
    push Not at hD
    have := h.mp hD
    linarith

/-- **ln(2^S − 3^R) = F(S ln2, Λ)**（Λ > 0）。 -/
theorem log_D_eq {S R : ℕ} (h : 0 < lamSR S R) :
    Real.log ((2 : ℝ) ^ S - 3 ^ R) = Fut (S * Real.log 2) (lamSR S R) := by
  have p2 : (0 : ℝ) < 2 ^ S := by positivity
  have p3 : (0 : ℝ) < 3 ^ R := by positivity
  have e2 : Real.exp (S * Real.log 2) = (2 : ℝ) ^ S := by
    rw [← Real.log_pow, Real.exp_log p2]
  have e3 : Real.exp (R * Real.log 3) = (3 : ℝ) ^ R := by
    rw [← Real.log_pow, Real.exp_log p3]
  have hvu : (R : ℝ) * Real.log 3 < S * Real.log 2 := by unfold lamSR at h; linarith
  have hF := Fuv_eq hvu
  unfold Fuv at hF
  rw [e2, e3] at hF
  rw [hF]
  rfl

/-! ## 2. h(t) 的性质 -/

theorem hT_neg {t : ℝ} (ht : 0 < t) : hT t < 0 := by
  unfold hT
  have h2 : 1 - Real.exp (-t) < 1 := by have := Real.exp_pos (-t); linarith
  exact Real.log_neg (one_sub_exp_pos_of_neg (by linarith)) h2

theorem hT_lt_hT {a b : ℝ} (ha : 0 < a) (hab : a < b) : hT a < hT b := by
  unfold hT
  have h1 := one_sub_exp_pos_of_neg (by linarith : -a < 0)
  have he : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
  exact Real.log_lt_log h1 (by linarith)

theorem hT_le_hT {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : hT a ≤ hT b := by
  rcases hab.lt_or_eq with h | h
  · exact (hT_lt_hT ha h).le
  · rw [h]

/-- u − F(u, t) = gap(−t) = −h(t)。 -/
theorem u_sub_Fut (u t : ℝ) : u - Fut u t = gap (-t) := by
  unfold Fut hT gap
  ring

theorem gap_lt_gap {u w : ℝ} (huw : u < w) (hw : w < 0) : gap u < gap w := by
  unfold gap
  have h1 := one_sub_exp_pos_of_neg hw
  have he : Real.exp u < Real.exp w := Real.exp_lt_exp.mpr huw
  have := Real.log_lt_log h1 (by linarith : 1 - Real.exp w < 1 - Real.exp u)
  linarith

/-! ## 3. 区域划分 -/

theorem Tcrit_pos {ε : ℝ} (hε : 0 < ε) : 0 < Tcrit ε := by
  unfold Tcrit
  have := log_one_sub_exp_neg_neg hε
  linarith

theorem Tcrit_eq_Delta (ε : ℝ) : Tcrit ε = Delta ε * Real.log 3 := by
  unfold Tcrit Delta
  rw [div_mul_cancel₀ _ log3_pos.ne']

theorem Tcrit_eq_Delta2 (ε : ℝ) : Tcrit ε = Delta2 ε * Real.log 2 := by
  unfold Tcrit Delta2
  rw [div_mul_cancel₀ _ log2_pos.ne']

/-- **[3]**：t > 0 时，t > T(ε) ⇔ 0 < u − F(u, t) < ε（F 可用直线 u 代替）。 -/
theorem region3_iff {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : ℝ) :
    Tcrit ε < t ↔ u - Fut u t < ε := by
  rw [u_sub_Fut, gap_lt_iff hε (by linarith : -t < 0), Tcrit]
  constructor <;> intro h <;> linarith

/-- u − F(u, t) > 0（t > 0）。 -/
theorem u_sub_Fut_pos {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 < u - Fut u t := by
  rw [u_sub_Fut]
  exact gap_pos (by linarith)

/-- **分界线**：u − F(u, T(ε)) = ε。 -/
theorem boundary_eq {ε : ℝ} (hε : 0 < ε) (u : ℝ) : u - Fut u (Tcrit ε) = ε := by
  rw [u_sub_Fut, Tcrit, neg_neg, gap_at hε]

/-- **[4]**：t > 0 时，t < T(ε) ⇔ u − F(u, t) > ε（必须保留完整的非线性表达式）。 -/
theorem region4_iff {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : ℝ) :
    t < Tcrit ε ↔ ε < u - Fut u t := by
  have hT0 := Tcrit_pos hε
  constructor
  · intro h
    have h1 := gap_lt_gap (by linarith : -Tcrit ε < -t) (by linarith : -t < 0)
    have h2 := boundary_eq hε u
    rw [u_sub_Fut] at h2 ⊢
    linarith
  · intro h
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hlt | heq
    · have := (region3_iff hε ht u).mp hlt
      linarith
    · rw [← heq] at h
      have := boundary_eq hε u
      linarith

/-- **分界线的刻画**：t > 0 时，t = T(ε) ⇔ u − F(u, t) = ε。 -/
theorem boundary_iff {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (u : ℝ) :
    t = Tcrit ε ↔ u - Fut u t = ε := by
  constructor
  · rintro rfl
    exact boundary_eq hε u
  · intro h
    rcases lt_trichotomy t (Tcrit ε) with hl | he | hg
    · have := (region4_iff hε ht u).mp hl
      linarith
    · exact he
    · have := (region3_iff hε ht u).mp hg
      linarith

/-- [3] 就是 G5.1 的线性近似区：Λ > T(ε) ⇔ R < x_c(S, ε)。 -/
theorem region3_iff_xc (S R : ℕ) (ε : ℝ) : Tcrit ε < lamSR S R ↔ (R : ℝ) < xc S ε := by
  rw [lt_iff_mul_lt log3_pos (xc_mul S ε), Tcrit, lamSR]
  constructor <;> intro h <;> linarith

/-- [3] 也就是 G5.2 的线性近似区：Λ > T(ε) ⇔ y_c(R, ε) < S。 -/
theorem region3_iff_yc (S R : ℕ) (ε : ℝ) : Tcrit ε < lamSR S R ↔ yc R ε < (S : ℝ) := by
  rw [region3_iff_xc, lt_xc_iff_yc_lt]

/-! ## 4. [4] 内的展开：ln D = S ln2 + ln Λ + θ，−Λ ≤ θ ≤ 0 -/

/-- h(t) ≤ ln t（t > 0）。 -/
theorem hT_le_log {t : ℝ} (ht : 0 < t) : hT t ≤ Real.log t := by
  unfold hT
  have h1 := one_sub_exp_pos_of_neg (by linarith : -t < 0)
  have h2 : 1 - Real.exp (-t) ≤ t := by have := Real.add_one_le_exp (-t); linarith
  exact Real.log_le_log h1 h2

/-- ln t − t ≤ h(t)（t > 0）。 -/
theorem log_sub_le_hT {t : ℝ} (ht : 0 < t) : Real.log t - t ≤ hT t := by
  unfold hT
  have hm : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, show -t + t = 0 by ring, Real.exp_zero]
  have hle : t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
    linarith
  have hpos : 0 < t * Real.exp (-t) := mul_pos ht (Real.exp_pos _)
  have hl := Real.log_le_log hpos hle
  rw [Real.log_mul ht.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  linarith

/-- **[4] 的核心展开**：Λ > 0 ⇒ S ln2 + ln Λ − Λ ≤ ln(2^S − 3^R) ≤ S ln2 + ln Λ。
即 D = 2^S·Λ·e^θ（−Λ ≤ θ ≤ 0）：[4] 中 D 的下界等价于 Λ 的下界。 -/
theorem log_D_expansion {S R : ℕ} (h : 0 < lamSR S R) :
    S * Real.log 2 + Real.log (lamSR S R) - lamSR S R ≤ Real.log ((2 : ℝ) ^ S - 3 ^ R) ∧
      Real.log ((2 : ℝ) ^ S - 3 ^ R) ≤ S * Real.log 2 + Real.log (lamSR S R) := by
  rw [log_D_eq h, Fut]
  have h1 := hT_le_log h
  have h2 := log_sub_le_hT h
  constructor <;> linarith

/-! ## 5. 接上 Rhin 型下界 -/

/-- **Rhin ⇒ ln D 的下界**：RhinBoundUpTo C μ K（0 < C ≤ 1，μ ≥ 0），1 ≤ S ≤ K，3^R < 2^S
⇒ ln(2^S − 3^R) ≥ S ln2 + ln C − μ ln S − 1。 -/
theorem log_D_ge_of_rhin {C μ : ℝ} {K S R : ℕ} (hRh : RhinBoundUpTo C μ K) (hC : 0 < C)
    (hC1 : C ≤ 1) (hμ : 0 ≤ μ) (hS : 1 ≤ S) (hSK : S ≤ K) (hlt : 3 ^ R < 2 ^ S) :
    S * Real.log 2 + Real.log C - μ * Real.log S - 1 ≤ Real.log ((2 : ℝ) ^ S - 3 ^ R) := by
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hrh : C * (S : ℝ) ^ (-μ) ≤ lamSR S R := hRh S R hS hSK hlt
  have hp0 : 0 < (S : ℝ) ^ (-μ) := Real.rpow_pos_of_pos hS0 _
  have hp1 : (S : ℝ) ^ (-μ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by linarith)
  have hm0 : 0 < C * (S : ℝ) ^ (-μ) := mul_pos hC hp0
  have hm1 : C * (S : ℝ) ^ (-μ) ≤ 1 := by
    calc C * (S : ℝ) ^ (-μ) ≤ 1 * 1 := mul_le_mul hC1 hp1 hp0.le zero_le_one
      _ = 1 := by ring
  have hlog_m : Real.log (C * (S : ℝ) ^ (-μ)) = Real.log C - μ * Real.log S := by
    rw [Real.log_mul hC.ne' hp0.ne', Real.log_rpow hS0]
    ring
  have hl0 : 0 < lamSR S R := lt_of_lt_of_le hm0 hrh
  have hkey : Real.log (C * (S : ℝ) ^ (-μ)) - 1 ≤ hT (lamSR S R) := by
    rcases le_or_lt (lamSR S R) 1 with h1 | h1
    · have a1 := log_sub_le_hT hl0
      have a2 := Real.log_le_log hm0 hrh
      linarith
    · have a1 := hT_le_hT one_pos h1.le
      have a2 := log_sub_le_hT one_pos
      rw [Real.log_one] at a2
      have a3 := Real.log_nonpos hm0.le hm1
      linarith
  rw [log_D_eq hl0, Fut]
  linarith

/-- **无条件版本**：1 ≤ S ≤ qBr′、3^R < 2^S ⇒ ln(2^S − 3^R) ≥ S ln2 − 14 ln S − ln 4096 − 1。 -/
theorem log_D_ge_uncond {S R : ℕ} (hS : 1 ≤ S) (hSQ : S ≤ Logs23.qBr') (hlt : 3 ^ R < 2 ^ S) :
    S * Real.log 2 - 14 * Real.log S - Real.log 4096 - 1 ≤ Real.log ((2 : ℝ) ^ S - 3 ^ R) := by
  have h := log_D_ge_of_rhin rhin14_upTo_qBr (by norm_num) (by norm_num) (by norm_num)
    hS hSQ hlt
  have e : Real.log (1 / 4096 : ℝ) = -Real.log 4096 := by
    rw [one_div, Real.log_inv]
  rw [e] at h
  linarith

end G5
end Collatz
