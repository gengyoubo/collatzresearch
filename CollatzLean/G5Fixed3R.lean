import Mathlib
import CollatzLean.G5Fixed2S

/-!
# G5.2：固定 3^R 时 ln(2^S − 3^R) 的 ε–Δ 一致线性近似

与 G5.1（`G5Fixed2S.lean`，固定 2^S）对称：固定 R，把 S 换成实变量 y，研究
  g_R(y) = ln(2^y − 3^R)，  y > y₀(R) = R·ln3 / ln2，
与参考直线 L_R(y) = y·ln2（主导项 2^y 的对数）的距离
  dist_R(y) = y·ln2 − g_R(y) = −ln(1 − e^{R ln3 − y ln2})。

和 G5.1 的区别：奇异边界 y₀ 在左边，dist 在 (y₀, ∞) 上严格**递减**；
y → +∞ 时 dist → 0，y → y₀⁺ 时 dist → +∞；参考直线有斜率 ln2，不是常数。

## 内容（全部无条件）

1. `two_rpow_sub_pow`：2^y − 3^R = 2^y·(1 − e^{R ln3 − y ln2})；`distR_eq`：y ln2 − g_R(y) = dist_R(y)。
2. `distR_pos`、`distR_lt_distR`（严格递减）；ε–δ 形式的两个极限
   `distR_lt_of_yc_lt`（y → +∞）、`le_distR_of_le_yc`（y → y₀⁺）。
3. Δ₂(ε) = −ln(1 − e^{−ε}) / ln2（`Delta2`），y_c(R, ε) = y₀(R) + Δ₂(ε)（`yc`）：
   `yc_lt_iff`：y > y₀ 时，y > y_c ⇔ dist_R(y) < ε；`distR_eq_iff`：dist_R(y) = ε ⇔ y = y_c。
4. **一致线性近似**（`uniform_linear_approx_3R`）：∀ ε > 0 ∃ Δ > 0（与 R 无关），
   ∀ R S ∈ ℕ，S > R ln3/ln2 + Δ ⇒ S ln2 − ε < ln(2^S − 3^R) < S ln2。
5. `Delta2_eq`：Δ₂ = Δ·log₂3；`Delta2_ge`、`Delta2_le`：log₂(1/ε) ≤ Δ₂(ε) ≤ log₂(1/ε) + ε/ln2。
6. **与 G5.1 是同一个条件**（`lt_xc_iff_yc_lt`）：R < x_c(S, ε) ⇔ y_c(R, ε) < S。
   两者都等价于 S ln2 − R ln3 > −ln(1 − e^{−ε})，只是条带宽度分别用 R 的单位（Δ）
   和 S 的单位（Δ₂ = Δ·log₂3）来量。
7. ε = R^{−k}（`linear_approx_poly_3R`）：R ≥ 1，S ln2 > R ln3 + k ln R + 1 ⇒ 0 < S ln2 − ln D < R^{−k}。
8. 计数：固定 R，临界区 {S : y₀ < S ≤ y_c} 的整数个数 ≤ Δ₂ + 1（`card_critSet3_le`）；
   指数约束区域内 S 的个数 ≥ c'·R − 1，c' = log₂(16/15) > 0（`card_regionSet3_ge`、`b16_sub_y0`）；
   比例 O(1/R)（`crit3_ratio_bound`）。
9. 完全幂（`perfect_power_log_form_3R`）。

**已写入 Lean（待 CI 编译确认）。**
-/

namespace Collatz
namespace G5

open Finset

/-! ## 0. 定义 -/

/-- 奇异边界 y₀(R) = R·ln3 / ln2（2^{y₀} = 3^R）。 -/
noncomputable def y0 (R : ℕ) : ℝ := R * Real.log 3 / Real.log 2

/-- g_R(y) = ln(2^y − 3^R)（y 为实数，2^y 为实幂）。 -/
noncomputable def gR (R : ℕ) (y : ℝ) : ℝ := Real.log ((2 : ℝ) ^ y - (3 : ℝ) ^ R)

/-- 与参考直线 y·ln2 的距离 dist_R(y) = −ln(1 − e^{R ln3 − y ln2})。 -/
noncomputable def distR (R : ℕ) (y : ℝ) : ℝ :=
  -Real.log (1 - Real.exp (R * Real.log 3 - y * Real.log 2))

/-- 临界条带宽度（S 的单位）Δ₂(ε) = −ln(1 − e^{−ε}) / ln2。 -/
noncomputable def Delta2 (ε : ℝ) : ℝ := -Real.log (1 - Real.exp (-ε)) / Real.log 2

/-- ε–临界点 y_c(R, ε) = y₀(R) + Δ₂(ε)。 -/
noncomputable def yc (R : ℕ) (ε : ℝ) : ℝ := y0 R + Delta2 ε

/-! ## 1. 分离 -/

theorem y0_lt_iff (R : ℕ) (y : ℝ) : y0 R < y ↔ R * Real.log 3 - y * Real.log 2 < 0 := by
  rw [y0, div_lt_iff₀ log2_pos]
  constructor <;> intro h <;> linarith

theorem one_sub_exp_pos_3R {R : ℕ} {y : ℝ} (hy : y0 R < y) :
    0 < 1 - Real.exp (R * Real.log 3 - y * Real.log 2) := by
  have h := Real.exp_lt_one_iff.mpr ((y0_lt_iff R y).mp hy)
  linarith

theorem one_sub_exp_lt_one_3R (R : ℕ) (y : ℝ) :
    1 - Real.exp (R * Real.log 3 - y * Real.log 2) < 1 := by
  have := Real.exp_pos (R * Real.log 3 - y * Real.log 2)
  linarith

/-- 2^y − 3^R = 2^y·(1 − e^{R ln3 − y ln2})。 -/
theorem two_rpow_sub_pow (R : ℕ) (y : ℝ) :
    (2 : ℝ) ^ y - (3 : ℝ) ^ R = (2 : ℝ) ^ y * (1 - Real.exp (R * Real.log 3 - y * Real.log 2)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ y := Real.rpow_pos_of_pos (by norm_num) y
  have h3pos : (0 : ℝ) < 3 ^ R := by positivity
  have h3 : Real.exp (R * Real.log 3) = (3 : ℝ) ^ R := by
    rw [← Real.log_pow, Real.exp_log h3pos]
  have h2 : Real.exp (y * Real.log 2) = (2 : ℝ) ^ y := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [Real.exp_sub, h3, h2, mul_sub, mul_one, mul_div_cancel₀ _ h2pos.ne']

theorem gR_eq {R : ℕ} {y : ℝ} (hy : y0 R < y) :
    gR R y = y * Real.log 2 + Real.log (1 - Real.exp (R * Real.log 3 - y * Real.log 2)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ y := Real.rpow_pos_of_pos (by norm_num) y
  unfold gR
  rw [two_rpow_sub_pow, Real.log_mul h2pos.ne' (one_sub_exp_pos_3R hy).ne',
    Real.log_rpow (by norm_num : (0 : ℝ) < 2)]

/-- y·ln2 − g_R(y) = dist_R(y)（y > y₀）。 -/
theorem distR_eq {R : ℕ} {y : ℝ} (hy : y0 R < y) : y * Real.log 2 - gR R y = distR R y := by
  rw [gR_eq hy, distR]
  ring

/-! ## 2. 距离函数的性质 -/

theorem distR_pos {R : ℕ} {y : ℝ} (hy : y0 R < y) : 0 < distR R y := by
  unfold distR
  have := Real.log_neg (one_sub_exp_pos_3R hy) (one_sub_exp_lt_one_3R R y)
  linarith

theorem gR_lt {R : ℕ} {y : ℝ} (hy : y0 R < y) : gR R y < y * Real.log 2 := by
  have h1 := distR_eq hy
  have h2 := distR_pos hy
  linarith

/-- dist_R 在 (y₀, ∞) 上严格递减。 -/
theorem distR_lt_distR {R : ℕ} {y z : ℝ} (hy : y0 R < y) (hyz : y < z) :
    distR R z < distR R y := by
  unfold distR
  have hy' := one_sub_exp_pos_3R hy
  have hmul : y * Real.log 2 < z * Real.log 2 := mul_lt_mul_of_pos_right hyz log2_pos
  have he : Real.exp (R * Real.log 3 - z * Real.log 2) <
      Real.exp (R * Real.log 3 - y * Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
  have hl := Real.log_lt_log hy'
    (by linarith : 1 - Real.exp (R * Real.log 3 - y * Real.log 2) <
      1 - Real.exp (R * Real.log 3 - z * Real.log 2))
  linarith

/-! ## 3. ε–Δ 临界点 -/

theorem Delta2_pos {ε : ℝ} (hε : 0 < ε) : 0 < Delta2 ε := by
  unfold Delta2
  have h1 := one_sub_exp_neg_pos hε
  have h2 : 1 - Real.exp (-ε) < 1 := by have := Real.exp_pos (-ε); linarith
  have := Real.log_neg h1 h2
  exact div_pos (by linarith) log2_pos

theorem yc_mul (R : ℕ) (ε : ℝ) :
    yc R ε * Real.log 2 = R * Real.log 3 - Real.log (1 - Real.exp (-ε)) := by
  unfold yc y0 Delta2
  rw [add_mul, div_mul_cancel₀ _ log2_pos.ne', div_mul_cancel₀ _ log2_pos.ne']
  ring

theorem y0_lt_yc {R : ℕ} {ε : ℝ} (hε : 0 < ε) : y0 R < yc R ε := by
  unfold yc
  have := Delta2_pos hε
  linarith

/-- **ε–Δ 等价**：y > y₀ 时，y > y_c(R, ε) ⇔ dist_R(y) < ε。 -/
theorem yc_lt_iff {R : ℕ} {ε y : ℝ} (hε : 0 < ε) (hy : y0 R < y) :
    yc R ε < y ↔ distR R y < ε := by
  have h1 := one_sub_exp_pos_3R hy
  have h2 := one_sub_exp_neg_pos hε
  have key1 : distR R y < ε ↔
      Real.exp (-ε) < 1 - Real.exp (R * Real.log 3 - y * Real.log 2) := by
    unfold distR
    rw [← Real.lt_log_iff_exp_lt h1]
    constructor <;> intro h <;> linarith
  have key2 : Real.exp (-ε) < 1 - Real.exp (R * Real.log 3 - y * Real.log 2) ↔
      R * Real.log 3 - y * Real.log 2 < Real.log (1 - Real.exp (-ε)) := by
    rw [Real.lt_log_iff_exp_lt h2]
    constructor <;> intro h <;> linarith
  have key3 : yc R ε < y ↔
      R * Real.log 3 - y * Real.log 2 < Real.log (1 - Real.exp (-ε)) := by
    have hm := yc_mul R ε
    constructor
    · intro h
      have := mul_lt_mul_of_pos_right h log2_pos
      linarith
    · intro h
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc log2_pos.le
      linarith
  rw [key3, key1, key2]

/-- dist_R(y_c) = ε。 -/
theorem distR_yc {R : ℕ} {ε : ℝ} (hε : 0 < ε) : distR R (yc R ε) = ε := by
  have h2 := one_sub_exp_neg_pos hε
  have ht : R * Real.log 3 - yc R ε * Real.log 2 = Real.log (1 - Real.exp (-ε)) := by
    rw [yc_mul]
    ring
  have h1 : (1 : ℝ) - (1 - Real.exp (-ε)) = Real.exp (-ε) := by ring
  unfold distR
  rw [ht, Real.exp_log h2, h1, Real.log_exp, neg_neg]

/-- **y → +∞ 时 dist → 0（ε–δ 形式）**：y > y_c(R, ε) ⇒ dist_R(y) < ε。 -/
theorem distR_lt_of_yc_lt {R : ℕ} {ε y : ℝ} (hε : 0 < ε) (hy : yc R ε < y) :
    distR R y < ε :=
  (yc_lt_iff hε ((y0_lt_yc hε).trans hy)).mp hy

/-- **y → y₀⁺ 时 dist → +∞（ε–δ 形式）**：y₀ < y ≤ y_c(R, M) ⇒ dist_R(y) ≥ M。 -/
theorem le_distR_of_le_yc {R : ℕ} {M y : ℝ} (hM : 0 < M) (h1 : y0 R < y) (h2 : y ≤ yc R M) :
    M ≤ distR R y := by
  by_contra h
  push Not at h
  exact absurd ((yc_lt_iff hM h1).mpr h) (not_lt.mpr h2)

/-- **唯一性**：dist_R(y) = ε（y > y₀）⇔ y = y_c(R, ε)。 -/
theorem distR_eq_iff {R : ℕ} {ε y : ℝ} (hε : 0 < ε) (hy : y0 R < y) :
    distR R y = ε ↔ y = yc R ε := by
  constructor
  · intro h
    rcases lt_trichotomy y (yc R ε) with hl | he | hg
    · have := distR_lt_distR hy hl
      rw [distR_yc hε] at this
      linarith
    · exact he
    · have := distR_lt_of_yc_lt hε hg
      linarith
  · rintro rfl
    exact distR_yc hε

/-! ## 4. 一致线性近似（整数点） -/

theorem int_approx_3R {ε : ℝ} (hε : 0 < ε) {R S : ℕ} (hS : yc R ε < (S : ℝ)) :
    0 < S * Real.log 2 - Real.log ((2 : ℝ) ^ S - 3 ^ R) ∧
      S * Real.log 2 - Real.log ((2 : ℝ) ^ S - 3 ^ R) < ε := by
  have hy0 : y0 R < (S : ℝ) := (y0_lt_yc hε).trans hS
  have he := distR_eq hy0
  have hg : gR R (S : ℝ) = Real.log ((2 : ℝ) ^ S - 3 ^ R) := by
    unfold gR
    rw [Real.rpow_natCast]
  rw [hg] at he
  rw [he]
  exact ⟨distR_pos hy0, distR_lt_of_yc_lt hε hS⟩

/-- **一致线性近似定理（固定 3^R）**：∀ ε > 0 ∃ Δ > 0（与 R 无关），∀ R S ∈ ℕ，
S > R ln3/ln2 + Δ ⇒ S ln2 − ε < ln(2^S − 3^R) < S ln2。（取 Δ = Δ₂(ε)。） -/
theorem uniform_linear_approx_3R :
    ∀ ε : ℝ, 0 < ε → ∃ Δ : ℝ, 0 < Δ ∧ ∀ R S : ℕ,
      R * Real.log 3 / Real.log 2 + Δ < (S : ℝ) →
      S * Real.log 2 - ε < Real.log ((2 : ℝ) ^ S - 3 ^ R) ∧
        Real.log ((2 : ℝ) ^ S - 3 ^ R) < S * Real.log 2 := by
  intro ε hε
  refine ⟨Delta2 ε, Delta2_pos hε, fun R S hS => ?_⟩
  have hy : yc R ε < (S : ℝ) := hS
  obtain ⟨h1, h2⟩ := int_approx_3R hε hy
  constructor <;> linarith

/-! ## 5. Δ₂ 与 Δ 的关系、渐近 -/

/-- Δ₂(ε) = Δ(ε)·log₂3。 -/
theorem Delta2_eq (ε : ℝ) : Delta2 ε = Delta ε * (Real.log 3 / Real.log 2) := by
  unfold Delta2 Delta
  rw [div_mul_div_comm, mul_comm (Real.log 3) (Real.log 2),
    mul_div_mul_right _ _ log3_pos.ne']

theorem Delta2_ge {ε : ℝ} (hε : 0 < ε) : -Real.log ε / Real.log 2 ≤ Delta2 ε := by
  unfold Delta2
  apply div_le_div_of_nonneg_right _ log2_pos.le
  have h1 := one_sub_exp_neg_pos hε
  have h2 : 1 - Real.exp (-ε) ≤ ε := by have := Real.add_one_le_exp (-ε); linarith
  have := Real.log_le_log h1 h2
  linarith

theorem Delta2_le {ε : ℝ} (hε : 0 < ε) : Delta2 ε ≤ (-Real.log ε + ε) / Real.log 2 := by
  have h := Delta_le hε
  rw [Delta2_eq]
  have e : (-Real.log ε + ε) / Real.log 3 * (Real.log 3 / Real.log 2) =
      (-Real.log ε + ε) / Real.log 2 := by
    rw [div_mul_div_comm, mul_comm (Real.log 3) (Real.log 2),
      mul_div_mul_right _ _ log3_pos.ne']
  rw [← e]
  exact mul_le_mul_of_nonneg_right h (div_nonneg log3_pos.le log2_pos.le)

/-! ## 6. 与 G5.1 是同一个条件 -/

/-- **G5.1 ⇔ G5.2**：R < x_c(S, ε) ⇔ y_c(R, ε) < S。
两者都等价于 R ln3 < S ln2 + ln(1 − e^{−ε})。 -/
theorem lt_xc_iff_yc_lt (R S : ℕ) (ε : ℝ) : (R : ℝ) < xc S ε ↔ yc R ε < (S : ℝ) := by
  have h1 := xc_mul S ε
  have h2 := yc_mul R ε
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h log3_pos
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_right hc log2_pos.le
    linarith
  · intro h
    have := mul_lt_mul_of_pos_right h log2_pos
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_right hc log3_pos.le
    linarith

/-! ## 7. 随 R 收紧的精度 ε = R^{−k} -/

/-- k > 0、R ≥ 1：S ln2 > R ln3 + k ln R + 1 ⇒ 0 < S ln2 − ln(2^S − 3^R) < R^{−k}。 -/
theorem linear_approx_poly_3R {R : ℕ} (hR : 1 ≤ R) {k : ℝ} (hk : 0 < k) {S : ℕ}
    (hS : R * Real.log 3 + k * Real.log R + 1 < (S : ℝ) * Real.log 2) :
    0 < S * Real.log 2 - Real.log ((2 : ℝ) ^ S - 3 ^ R) ∧
      S * Real.log 2 - Real.log ((2 : ℝ) ^ S - 3 ^ R) < (R : ℝ) ^ (-k) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hε : 0 < (R : ℝ) ^ (-k) := Real.rpow_pos_of_pos hR0 _
  have hε1 : (R : ℝ) ^ (-k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
  have hlog : -Real.log ((R : ℝ) ^ (-k)) = k * Real.log R := by
    rw [Real.log_rpow hR0]; ring
  have hD : Delta2 ((R : ℝ) ^ (-k)) * Real.log 2 ≤ k * Real.log R + 1 := by
    have h := Delta2_le hε
    rw [hlog, le_div_iff₀ log2_pos] at h
    linarith
  have hyc : yc R ((R : ℝ) ^ (-k)) * Real.log 2 =
      R * Real.log 3 + Delta2 ((R : ℝ) ^ (-k)) * Real.log 2 := by
    unfold yc y0
    rw [add_mul, div_mul_cancel₀ _ log2_pos.ne']
  have hSy : yc R ((R : ℝ) ^ (-k)) < (S : ℝ) := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_right h log2_pos.le
    linarith
  exact int_approx_3R hε hSy

/-! ## 8. 计数：固定 R -/

/-- 固定 R 的临界区整数点 {S : y₀(R) < S ≤ y_c(R, ε)}。 -/
noncomputable def critSet3 (R : ℕ) (ε : ℝ) : Finset ℕ :=
  (range (⌊yc R ε⌋₊ + 1)).filter (fun S => y0 R < (S : ℝ) ∧ (S : ℝ) ≤ yc R ε)

/-- 固定 R 的 指数约束区域 {S : 3^R < 2^S ≤ (16/5)^R}（这样的 S ≤ 2R）。 -/
def regionSet3 (R : ℕ) : Finset ℕ :=
  (range (2 * R + 1)).filter (fun S => 3 ^ R < 2 ^ S ∧ 5 ^ R * 2 ^ S ≤ 16 ^ R)

/-- 区域上边界 R·ln(16/5) / ln2。 -/
noncomputable def b16 (R : ℕ) : ℝ := R * Real.log (16 / 5) / Real.log 2

theorem y0_nonneg (R : ℕ) : 0 ≤ y0 R :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) log3_pos.le) log2_pos.le

theorem b16_nonneg (R : ℕ) : 0 ≤ b16 R :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) log_16_5_pos.le) log2_pos.le

theorem b16_le (R : ℕ) : b16 R ≤ 2 * R := by
  rw [b16, div_le_iff₀ log2_pos]
  have h : Real.log (16 / 5) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) R)
  rw [e] at this
  linarith

/-- **临界区至多 Δ₂ + 1 个整数**（与 R 无关）。 -/
theorem card_critSet3_le {R : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ((critSet3 R ε).card : ℝ) ≤ Delta2 ε + 1 := by
  have hyc0 : 0 ≤ yc R ε := (y0_nonneg R).trans (y0_lt_yc hε).le
  have hsub : critSet3 R ε ⊆ Icc ⌈y0 R⌉₊ ⌊yc R ε⌋₊ := by
    intro S hS
    rw [critSet3, mem_filter] at hS
    rw [mem_Icc]
    exact ⟨Nat.ceil_le.mpr hS.2.1.le, Nat.le_floor hS.2.2⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have h1 : (⌊yc R ε⌋₊ : ℝ) ≤ yc R ε := Nat.floor_le hyc0
  have h2 : y0 R ≤ (⌈y0 R⌉₊ : ℝ) := Nat.le_ceil _
  have hD : yc R ε - y0 R = Delta2 ε := by unfold yc; ring
  rcases le_total ⌈y0 R⌉₊ (⌊yc R ε⌋₊ + 1) with h | h
  · have e : ((⌊yc R ε⌋₊ + 1 - ⌈y0 R⌉₊ : ℕ) : ℝ) = (⌊yc R ε⌋₊ : ℝ) + 1 - ⌈y0 R⌉₊ := by
      rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one]
    have hc' : ((critSet3 R ε).card : ℝ) ≤ ((⌊yc R ε⌋₊ + 1 - ⌈y0 R⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast hc
    linarith
  · have e : ⌊yc R ε⌋₊ + 1 - ⌈y0 R⌉₊ = 0 := Nat.sub_eq_zero_of_le h
    rw [e] at hc
    have e2 : (critSet3 R ε).card = 0 := by omega
    rw [e2, Nat.cast_zero]
    have := Delta2_pos hε
    linarith

/-- **指数约束区域内的 S 至少有 b(R) − y₀(R) − 1 个**。 -/
theorem card_regionSet3_ge (R : ℕ) : b16 R - y0 R - 1 ≤ ((regionSet3 R).card : ℝ) := by
  have hsub : Ioc ⌊y0 R⌋₊ ⌊b16 R⌋₊ ⊆ regionSet3 R := by
    intro S hS
    rw [mem_Ioc] at hS
    obtain ⟨h1, h2⟩ := hS
    have h1' : y0 R < S := (Nat.floor_lt (y0_nonneg R)).mp h1
    have h2' : (S : ℝ) ≤ b16 R := (Nat.le_floor_iff (b16_nonneg R)).mp h2
    rw [regionSet3, mem_filter, mem_range]
    refine ⟨?_, (three_pow_lt_iff R S).mpr ?_, (region_upper_iff R S).mpr ?_⟩
    · have : (S : ℝ) < 2 * R + 1 := by have := b16_le R; linarith
      exact_mod_cast this
    · rw [y0, div_lt_iff₀ log2_pos] at h1'
      exact h1'
    · rw [b16, le_div_iff₀ log2_pos] at h2'
      linarith
  have hc := card_le_card hsub
  rw [Nat.card_Ioc] at hc
  have h1 : (⌊y0 R⌋₊ : ℝ) ≤ y0 R := Nat.floor_le (y0_nonneg R)
  have h2 : b16 R < (⌊b16 R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rcases le_total ⌊y0 R⌋₊ ⌊b16 R⌋₊ with h | h
  · have e : ((⌊b16 R⌋₊ - ⌊y0 R⌋₊ : ℕ) : ℝ) = (⌊b16 R⌋₊ : ℝ) - ⌊y0 R⌋₊ := Nat.cast_sub h
    have hc' : ((⌊b16 R⌋₊ - ⌊y0 R⌋₊ : ℕ) : ℝ) ≤ ((regionSet3 R).card : ℝ) := by
      exact_mod_cast hc
    linarith
  · have h' : (⌊b16 R⌋₊ : ℝ) ≤ ⌊y0 R⌋₊ := by exact_mod_cast h
    have := Nat.cast_nonneg (α := ℝ) (regionSet3 R).card
    linarith

/-- b(R) − y₀(R) = R·log₂(16/15)，log₂(16/15) > 0。 -/
theorem b16_sub_y0 (R : ℕ) :
    b16 R - y0 R = R * ((Real.log (16 / 5) - Real.log 3) / Real.log 2) ∧
      0 < (Real.log (16 / 5) - Real.log 3) / Real.log 2 := by
  refine ⟨by unfold b16 y0; ring, div_pos ?_ log2_pos⟩
  have h : Real.log 3 < Real.log (16 / 5) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- **比例**：#临界 · (b − y₀ − 1) ≤ (Δ₂ + 1) · #区域，即比例 O(1/R)。 -/
theorem crit3_ratio_bound {R : ℕ} {ε : ℝ} (hε : 0 < ε) (hR : 0 < b16 R - y0 R - 1) :
    ((critSet3 R ε).card : ℝ) * (b16 R - y0 R - 1) ≤ (Delta2 ε + 1) * (regionSet3 R).card :=
  mul_le_mul (card_critSet3_le hε) (card_regionSet3_ge R) hR.le
    (by have := Delta2_pos hε; linarith)

/-! ## 9. 完全幂 -/

theorem perfect_power_log_form_3R {ε : ℝ} (hε : 0 < ε) {R S X n : ℕ} (hS : yc R ε < (S : ℝ))
    (hD : (2 : ℝ) ^ S - 3 ^ R = (X : ℝ) ^ n) :
    0 < S * Real.log 2 - n * Real.log X ∧ S * Real.log 2 - n * Real.log X < ε := by
  have h := int_approx_3R hε hS
  rwa [hD, Real.log_pow] at h

end G5
end Collatz
