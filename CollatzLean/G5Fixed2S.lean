import Mathlib

/-!
# G5.1：固定 2^S 时 ln(2^S − 3^R) 的 ε–Δ 一致线性近似

G5 不是一个待证命题，而是一种函数观点：把 D = 2^S − 3^R 的两项分开处理。
G5.1 固定 S，把 R 换成实变量 x，研究
  f_S(x) = ln(2^S − 3^x)，  x < x₀(S) = S·ln2 / ln3，
与参考直线 L_S(x) = S·ln2 的距离
  dist_S(x) = S·ln2 − f_S(x) = −ln(1 − e^{x ln3 − S ln2})。

## 内容（全部无条件，只用 Mathlib）

1. `two_pow_sub_rpow`：2^S − 3^x = 2^S·(1 − e^{x ln3 − S ln2})；
   `fS_eq`、`distS_eq`：S ln2 − f_S(x) = dist_S(x)（x < x₀）。
2. 距离函数的性质：`distS_pos`（> 0）、`distS_lt_distS`（严格递增）。
   两个极限写成 ε–δ 形式：`distS_lt_of_lt_xc`（x → −∞ 时 → 0）、
   `le_distS_of_xc_le`（x → x₀⁻ 时 → +∞）。
3. Δ(ε) = −ln(1 − e^{−ε}) / ln3（`Delta`），x_c(S, ε) = x₀(S) − Δ(ε)（`xc`）：
   * `lt_xc_iff`：x < x₀ 时，x < x_c ⇔ dist_S(x) < ε；
   * `distS_xc`、`distS_eq_iff`：dist_S(x) = ε 恰有唯一解 x = x_c。
4. **一致线性近似**（`uniform_linear_approx`）：∀ ε > 0 ∃ Δ > 0（与 S 无关），
   ∀ S R ∈ ℕ，R < S ln2/ln3 − Δ ⇒ S ln2 − ε < ln(2^S − 3^R) < S ln2。
5. Δ 的渐近：`Delta_ge`、`Delta_le`：log₃(1/ε) ≤ Δ(ε) ≤ log₃(1/ε) + ε/ln3；
   `Delta_ten_pow`：ε = 10^{−n} 时 n·log₃10 ≤ Δ ≤ n·log₃10 + 10^{−n}/ln3。
6. 随 S 收紧的精度（`linear_approx_poly`）：k > 0，S ≥ 1，
   R ln3 < S ln2 − k ln S − 1 ⇒ 0 < S ln2 − ln(2^S − 3^R) < S^{−k}。
7. 计数（`critSet`、`regionSet`）：固定 S，
   * 临界区 {R : x_c ≤ R < x₀} 的整数个数 < Δ(ε) + 1（`card_critSet_lt`）；
   * 指数约束区域 3^R < 2^S、5^R·2^S ≤ 16^R 内的 R 个数 ≥ c·S − 1，
     c = ln2·(1/ln3 − 1/ln(16/5)) > 0（`card_regionSet_ge`、`x0_sub_a16`）；
   * 于是 #临界 · (cS − 1) ≤ (Δ + 1) · #区域（`crit_ratio_bound`），比例是 O(1/S)。
8. 完全幂（`perfect_power_log_form`）：线性近似区内若 2^S − 3^R = X^n，
   则 0 < S ln2 − n ln X < ε。

第 5 节的上界 ε/ln3 比 Taylor 展开的 ε/(2 ln3) 粗，但对所有 ε > 0 严格成立。

**已写入 Lean（待 CI 编译确认）。**
-/

namespace Collatz
namespace G5

open Finset

/-! ## 0. 定义 -/

/-- 奇异边界 x₀(S) = S·ln2 / ln3（2^S = 3^{x₀}）。 -/
noncomputable def x0 (S : ℕ) : ℝ := S * Real.log 2 / Real.log 3

/-- f_S(x) = ln(2^S − 3^x)（x 为实数，3^x 为实幂）。 -/
noncomputable def fS (S : ℕ) (x : ℝ) : ℝ := Real.log ((2 : ℝ) ^ S - (3 : ℝ) ^ x)

/-- 与参考直线 S·ln2 的距离 dist_S(x) = −ln(1 − e^{x ln3 − S ln2})。 -/
noncomputable def distS (S : ℕ) (x : ℝ) : ℝ :=
  -Real.log (1 - Real.exp (x * Real.log 3 - S * Real.log 2))

/-- 临界条带宽度 Δ(ε) = −ln(1 − e^{−ε}) / ln3（与 S 无关）。 -/
noncomputable def Delta (ε : ℝ) : ℝ := -Real.log (1 - Real.exp (-ε)) / Real.log 3

/-- ε–临界点 x_c(S, ε) = x₀(S) − Δ(ε)。 -/
noncomputable def xc (S : ℕ) (ε : ℝ) : ℝ := x0 S - Delta ε

theorem log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem log2_lt_log3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)

/-! ## 1. 分离 2^S 与 3^x -/

theorem lt_x0_iff (S : ℕ) (x : ℝ) : x < x0 S ↔ x * Real.log 3 - S * Real.log 2 < 0 := by
  rw [x0, lt_div_iff₀ log3_pos]
  constructor <;> intro h <;> linarith

theorem one_sub_exp_pos {S : ℕ} {x : ℝ} (hx : x < x0 S) :
    0 < 1 - Real.exp (x * Real.log 3 - S * Real.log 2) := by
  have h := Real.exp_lt_one_iff.mpr ((lt_x0_iff S x).mp hx)
  linarith

theorem one_sub_exp_lt_one (S : ℕ) (x : ℝ) :
    1 - Real.exp (x * Real.log 3 - S * Real.log 2) < 1 := by
  have := Real.exp_pos (x * Real.log 3 - S * Real.log 2)
  linarith

/-- 2^S − 3^x = 2^S·(1 − e^{x ln3 − S ln2})。 -/
theorem two_pow_sub_rpow (S : ℕ) (x : ℝ) :
    (2 : ℝ) ^ S - (3 : ℝ) ^ x = 2 ^ S * (1 - Real.exp (x * Real.log 3 - S * Real.log 2)) := by
  have h2pos : (0 : ℝ) < 2 ^ S := by positivity
  have h2 : Real.exp (S * Real.log 2) = (2 : ℝ) ^ S := by
    rw [← Real.log_pow, Real.exp_log h2pos]
  have h3 : Real.exp (x * Real.log 3) = (3 : ℝ) ^ x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
  rw [Real.exp_sub, h2, h3, mul_sub, mul_one, mul_div_cancel₀ _ h2pos.ne']

/-- f_S(x) = S·ln2 + ln(1 − e^{x ln3 − S ln2})（x < x₀）。 -/
theorem fS_eq {S : ℕ} {x : ℝ} (hx : x < x0 S) :
    fS S x = S * Real.log 2 + Real.log (1 - Real.exp (x * Real.log 3 - S * Real.log 2)) := by
  have h2pos : (0 : ℝ) < 2 ^ S := by positivity
  unfold fS
  rw [two_pow_sub_rpow, Real.log_mul h2pos.ne' (one_sub_exp_pos hx).ne', Real.log_pow]

/-- S·ln2 − f_S(x) = dist_S(x)（x < x₀）。 -/
theorem distS_eq {S : ℕ} {x : ℝ} (hx : x < x0 S) : S * Real.log 2 - fS S x = distS S x := by
  rw [fS_eq hx, distS]
  ring

/-! ## 2. 距离函数的性质 -/

theorem distS_pos {S : ℕ} {x : ℝ} (hx : x < x0 S) : 0 < distS S x := by
  unfold distS
  have := Real.log_neg (one_sub_exp_pos hx) (one_sub_exp_lt_one S x)
  linarith

theorem fS_lt {S : ℕ} {x : ℝ} (hx : x < x0 S) : fS S x < S * Real.log 2 := by
  have h1 := distS_eq hx
  have h2 := distS_pos hx
  linarith

/-- dist_S 在 (−∞, x₀) 上严格递增。 -/
theorem distS_lt_distS {S : ℕ} {x y : ℝ} (hxy : x < y) (hy : y < x0 S) :
    distS S x < distS S y := by
  unfold distS
  have hy' := one_sub_exp_pos hy
  have hmul : x * Real.log 3 < y * Real.log 3 := mul_lt_mul_of_pos_right hxy log3_pos
  have he : Real.exp (x * Real.log 3 - S * Real.log 2) <
      Real.exp (y * Real.log 3 - S * Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
  have hl := Real.log_lt_log hy'
    (by linarith : 1 - Real.exp (y * Real.log 3 - S * Real.log 2) <
      1 - Real.exp (x * Real.log 3 - S * Real.log 2))
  linarith

/-! ## 3. ε–Δ 临界点 -/

theorem one_sub_exp_neg_pos {ε : ℝ} (hε : 0 < ε) : 0 < 1 - Real.exp (-ε) := by
  have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)
  linarith

theorem Delta_pos {ε : ℝ} (hε : 0 < ε) : 0 < Delta ε := by
  unfold Delta
  have h1 := one_sub_exp_neg_pos hε
  have h2 : 1 - Real.exp (-ε) < 1 := by have := Real.exp_pos (-ε); linarith
  have := Real.log_neg h1 h2
  exact div_pos (by linarith) log3_pos

theorem xc_mul (S : ℕ) (ε : ℝ) :
    xc S ε * Real.log 3 = S * Real.log 2 + Real.log (1 - Real.exp (-ε)) := by
  unfold xc x0 Delta
  rw [sub_mul, div_mul_cancel₀ _ log3_pos.ne', div_mul_cancel₀ _ log3_pos.ne']
  ring

theorem xc_lt_x0 {S : ℕ} {ε : ℝ} (hε : 0 < ε) : xc S ε < x0 S := by
  unfold xc
  have := Delta_pos hε
  linarith

/-- **ε–Δ 等价**：x < x₀ 时，x < x_c(S, ε) ⇔ dist_S(x) < ε。 -/
theorem lt_xc_iff {S : ℕ} {ε x : ℝ} (hε : 0 < ε) (hx : x < x0 S) :
    x < xc S ε ↔ distS S x < ε := by
  have h1 := one_sub_exp_pos hx
  have h2 := one_sub_exp_neg_pos hε
  have key1 : distS S x < ε ↔
      Real.exp (-ε) < 1 - Real.exp (x * Real.log 3 - S * Real.log 2) := by
    unfold distS
    rw [← Real.lt_log_iff_exp_lt h1]
    constructor <;> intro h <;> linarith
  have key2 : Real.exp (-ε) < 1 - Real.exp (x * Real.log 3 - S * Real.log 2) ↔
      x * Real.log 3 - S * Real.log 2 < Real.log (1 - Real.exp (-ε)) := by
    rw [Real.lt_log_iff_exp_lt h2]
    constructor <;> intro h <;> linarith
  have key3 : x < xc S ε ↔
      x * Real.log 3 - S * Real.log 2 < Real.log (1 - Real.exp (-ε)) := by
    have hm := xc_mul S ε
    constructor
    · intro h
      have := mul_lt_mul_of_pos_right h log3_pos
      linarith
    · intro h
      by_contra hc
      push Not at hc
      have := mul_le_mul_of_nonneg_right hc log3_pos.le
      linarith
  rw [key3, key1, key2]

/-- dist_S(x_c) = ε。 -/
theorem distS_xc {S : ℕ} {ε : ℝ} (hε : 0 < ε) : distS S (xc S ε) = ε := by
  have h2 := one_sub_exp_neg_pos hε
  have ht : xc S ε * Real.log 3 - S * Real.log 2 = Real.log (1 - Real.exp (-ε)) := by
    rw [xc_mul]
    ring
  have h1 : (1 : ℝ) - (1 - Real.exp (-ε)) = Real.exp (-ε) := by ring
  unfold distS
  rw [ht, Real.exp_log h2, h1, Real.log_exp, neg_neg]

/-- **x → −∞ 时 dist → 0（ε–δ 形式）**：x < x_c(S, ε) ⇒ dist_S(x) < ε。 -/
theorem distS_lt_of_lt_xc {S : ℕ} {ε x : ℝ} (hε : 0 < ε) (hx : x < xc S ε) :
    distS S x < ε :=
  (lt_xc_iff hε (hx.trans (xc_lt_x0 hε))).mp hx

/-- **x → x₀⁻ 时 dist → +∞（ε–δ 形式）**：x_c(S, M) ≤ x < x₀ ⇒ dist_S(x) ≥ M。 -/
theorem le_distS_of_xc_le {S : ℕ} {M x : ℝ} (hM : 0 < M) (h1 : xc S M ≤ x) (h2 : x < x0 S) :
    M ≤ distS S x := by
  by_contra h
  push Not at h
  exact absurd ((lt_xc_iff hM h2).mpr h) (not_lt.mpr h1)

/-- **唯一性**：dist_S(x) = ε（x < x₀）⇔ x = x_c(S, ε)。 -/
theorem distS_eq_iff {S : ℕ} {ε x : ℝ} (hε : 0 < ε) (hx : x < x0 S) :
    distS S x = ε ↔ x = xc S ε := by
  constructor
  · intro h
    rcases lt_trichotomy x (xc S ε) with hl | he | hg
    · have := distS_lt_of_lt_xc hε hl
      linarith
    · exact he
    · have := distS_lt_distS hg hx
      rw [distS_xc hε] at this
      linarith
  · rintro rfl
    exact distS_xc hε

/-! ## 4. 一致线性近似（整数点） -/

/-- 整数点版本：R < x_c(S, ε) ⇒ 0 < S ln2 − ln(2^S − 3^R) < ε。 -/
theorem int_approx {ε : ℝ} (hε : 0 < ε) {S R : ℕ} (hR : (R : ℝ) < xc S ε) :
    0 < S * Real.log 2 - Real.log ((2 : ℝ) ^ S - 3 ^ R) ∧
      S * Real.log 2 - Real.log ((2 : ℝ) ^ S - 3 ^ R) < ε := by
  have hx0 : (R : ℝ) < x0 S := hR.trans (xc_lt_x0 hε)
  have he := distS_eq hx0
  have hf : fS S (R : ℝ) = Real.log ((2 : ℝ) ^ S - 3 ^ R) := by
    unfold fS
    rw [Real.rpow_natCast]
  rw [hf] at he
  rw [he]
  exact ⟨distS_pos hx0, distS_lt_of_lt_xc hε hR⟩

/-- **一致线性近似定理**：∀ ε > 0 ∃ Δ > 0（与 S 无关），∀ S R ∈ ℕ，
R < S ln2/ln3 − Δ ⇒ S ln2 − ε < ln(2^S − 3^R) < S ln2。（取 Δ = Δ(ε)。） -/
theorem uniform_linear_approx :
    ∀ ε : ℝ, 0 < ε → ∃ Δ : ℝ, 0 < Δ ∧ ∀ S R : ℕ,
      (R : ℝ) < S * Real.log 2 / Real.log 3 - Δ →
      S * Real.log 2 - ε < Real.log ((2 : ℝ) ^ S - 3 ^ R) ∧
        Real.log ((2 : ℝ) ^ S - 3 ^ R) < S * Real.log 2 := by
  intro ε hε
  refine ⟨Delta ε, Delta_pos hε, fun S R hR => ?_⟩
  have hx : (R : ℝ) < xc S ε := hR
  obtain ⟨h1, h2⟩ := int_approx hε hx
  constructor <;> linarith

/-! ## 5. Δ(ε) 的渐近：log₃(1/ε) ≤ Δ(ε) ≤ log₃(1/ε) + ε/ln3 -/

theorem Delta_ge {ε : ℝ} (hε : 0 < ε) : -Real.log ε / Real.log 3 ≤ Delta ε := by
  unfold Delta
  apply div_le_div_of_nonneg_right _ log3_pos.le
  have h1 := one_sub_exp_neg_pos hε
  have h2 : 1 - Real.exp (-ε) ≤ ε := by have := Real.add_one_le_exp (-ε); linarith
  have := Real.log_le_log h1 h2
  linarith

theorem Delta_le {ε : ℝ} (hε : 0 < ε) : Delta ε ≤ (-Real.log ε + ε) / Real.log 3 := by
  unfold Delta
  apply div_le_div_of_nonneg_right _ log3_pos.le
  have hm : Real.exp (-ε) * Real.exp ε = 1 := by
    rw [← Real.exp_add, show -ε + ε = 0 by ring, Real.exp_zero]
  have hle : ε * Real.exp (-ε) ≤ 1 - Real.exp (-ε) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ε) (Real.exp_pos (-ε)).le
    linarith
  have hpos : 0 < ε * Real.exp (-ε) := mul_pos hε (Real.exp_pos _)
  have hl := Real.log_le_log hpos hle
  rw [Real.log_mul hε.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  linarith

/-- ε = 10^{−n}：n·log₃10 ≤ Δ ≤ n·log₃10 + 10^{−n}/ln3。 -/
theorem Delta_ten_pow (n : ℕ) :
    n * Real.log 10 / Real.log 3 ≤ Delta ((10 : ℝ) ^ n)⁻¹ ∧
      Delta ((10 : ℝ) ^ n)⁻¹ ≤ (n * Real.log 10 + ((10 : ℝ) ^ n)⁻¹) / Real.log 3 := by
  have hε : (0 : ℝ) < ((10 : ℝ) ^ n)⁻¹ := by positivity
  have hlog : -Real.log ((10 : ℝ) ^ n)⁻¹ = n * Real.log 10 := by
    rw [Real.log_inv, Real.log_pow, neg_neg]
  have h1 := Delta_ge hε
  have h2 := Delta_le hε
  rw [hlog] at h1 h2
  exact ⟨h1, h2⟩

/-! ## 6. 随 S 收紧的精度 ε = S^{−k} -/

/-- k > 0、S ≥ 1：R ln3 < S ln2 − k ln S − 1 ⇒ 0 < S ln2 − ln(2^S − 3^R) < S^{−k}。
（Δ(S^{−k}) ≤ (k ln S + S^{−k})/ln3 ≤ (k ln S + 1)/ln3，临界宽度 O(ln S)。） -/
theorem linear_approx_poly {S : ℕ} (hS : 1 ≤ S) {k : ℝ} (hk : 0 < k) {R : ℕ}
    (hR : (R : ℝ) * Real.log 3 < S * Real.log 2 - k * Real.log S - 1) :
    0 < S * Real.log 2 - Real.log ((2 : ℝ) ^ S - 3 ^ R) ∧
      S * Real.log 2 - Real.log ((2 : ℝ) ^ S - 3 ^ R) < (S : ℝ) ^ (-k) := by
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hε : 0 < (S : ℝ) ^ (-k) := Real.rpow_pos_of_pos hS0 _
  have hε1 : (S : ℝ) ^ (-k) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by linarith)
  have hlog : -Real.log ((S : ℝ) ^ (-k)) = k * Real.log S := by
    rw [Real.log_rpow hS0]; ring
  have hD : Delta ((S : ℝ) ^ (-k)) * Real.log 3 ≤ k * Real.log S + 1 := by
    have h := Delta_le hε
    rw [hlog, le_div_iff₀ log3_pos] at h
    linarith
  have hxc : xc S ((S : ℝ) ^ (-k)) * Real.log 3 =
      S * Real.log 2 - Delta ((S : ℝ) ^ (-k)) * Real.log 3 := by
    unfold xc x0
    rw [sub_mul, div_mul_cancel₀ _ log3_pos.ne']
  have hRx : (R : ℝ) < xc S ((S : ℝ) ^ (-k)) := by
    by_contra h
    push Not at h
    have := mul_le_mul_of_nonneg_right h log3_pos.le
    linarith
  exact int_approx hε hRx

/-! ## 7. 计数：临界区 O(1)，指数约束区域 Θ(S) -/

/-- 固定 S 的临界区整数点 {R : x_c(S, ε) ≤ R < x₀(S)}。 -/
noncomputable def critSet (S : ℕ) (ε : ℝ) : Finset ℕ :=
  (range (S + 1)).filter (fun R => xc S ε ≤ (R : ℝ) ∧ (R : ℝ) < x0 S)

/-- 固定 S 的 指数约束区域 {R : 3^R < 2^S ≤ (16/5)^R}。 -/
def regionSet (S : ℕ) : Finset ℕ :=
  (range (S + 1)).filter (fun R => 3 ^ R < 2 ^ S ∧ 5 ^ R * 2 ^ S ≤ 16 ^ R)

/-- 区域下边界 S·ln2 / ln(16/5)。 -/
noncomputable def a16 (S : ℕ) : ℝ := S * Real.log 2 / Real.log (16 / 5)

theorem log_16_5_pos : 0 < Real.log (16 / 5) := Real.log_pos (by norm_num)

theorem three_pow_lt_iff (R S : ℕ) : 3 ^ R < 2 ^ S ↔ (R : ℝ) * Real.log 3 < S * Real.log 2 := by
  have h3 : (0 : ℝ) < 3 ^ R := by positivity
  have h2 : (0 : ℝ) < 2 ^ S := by positivity
  constructor
  · intro h
    have h' : (3 : ℝ) ^ R < 2 ^ S := by exact_mod_cast h
    have := Real.log_lt_log h3 h'
    rwa [Real.log_pow, Real.log_pow] at this
  · intro h
    have h' : Real.log ((3 : ℝ) ^ R) < Real.log ((2 : ℝ) ^ S) := by
      rwa [Real.log_pow, Real.log_pow]
    have := (Real.log_lt_log_iff h3 h2).mp h'
    exact_mod_cast this

theorem region_upper_iff (R S : ℕ) :
    5 ^ R * 2 ^ S ≤ 16 ^ R ↔ (S : ℝ) * Real.log 2 ≤ R * Real.log (16 / 5) := by
  have ha : (0 : ℝ) < 5 ^ R * 2 ^ S := by positivity
  have hb : (0 : ℝ) < 16 ^ R := by positivity
  have hiff : (5 : ℝ) ^ R * 2 ^ S ≤ 16 ^ R ↔
      R * Real.log 5 + S * Real.log 2 ≤ R * Real.log 16 := by
    rw [← Real.log_le_log_iff ha hb,
      Real.log_mul (by positivity : (5 : ℝ) ^ R ≠ 0) (by positivity : (2 : ℝ) ^ S ≠ 0),
      Real.log_pow, Real.log_pow, Real.log_pow]
  rw [Real.log_div (by norm_num : (16 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
  constructor
  · intro h
    have h' : (5 : ℝ) ^ R * 2 ^ S ≤ 16 ^ R := by exact_mod_cast h
    have := hiff.mp h'
    linarith
  · intro h
    have := hiff.mpr (by linarith)
    exact_mod_cast this

theorem x0_nonneg (S : ℕ) : 0 ≤ x0 S :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) log2_pos.le) log3_pos.le

theorem a16_nonneg (S : ℕ) : 0 ≤ a16 S :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) log2_pos.le) log_16_5_pos.le

theorem x0_le (S : ℕ) : x0 S ≤ S := by
  rw [x0, div_le_iff₀ log3_pos]
  exact mul_le_mul_of_nonneg_left log2_lt_log3.le (Nat.cast_nonneg _)

/-- **临界区至多 Δ + 1 个整数**（与 S 无关）。 -/
theorem card_critSet_lt {S : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ((critSet S ε).card : ℝ) < Delta ε + 1 := by
  have hsub : critSet S ε ⊆ Ico ⌈xc S ε⌉₊ ⌈x0 S⌉₊ := by
    intro R hR
    rw [critSet, mem_filter] at hR
    rw [mem_Ico]
    exact ⟨Nat.ceil_le.mpr hR.2.1, Nat.lt_ceil.mpr hR.2.2⟩
  have hc := card_le_card hsub
  rw [Nat.card_Ico] at hc
  have h1 : (⌈x0 S⌉₊ : ℝ) < x0 S + 1 := Nat.ceil_lt_add_one (x0_nonneg S)
  have h2 : xc S ε ≤ (⌈xc S ε⌉₊ : ℝ) := Nat.le_ceil _
  have hD : x0 S - xc S ε = Delta ε := by unfold xc; ring
  rcases le_total ⌈xc S ε⌉₊ ⌈x0 S⌉₊ with h | h
  · have e : ((⌈x0 S⌉₊ - ⌈xc S ε⌉₊ : ℕ) : ℝ) = (⌈x0 S⌉₊ : ℝ) - ⌈xc S ε⌉₊ := Nat.cast_sub h
    have hc' : ((critSet S ε).card : ℝ) ≤ ((⌈x0 S⌉₊ - ⌈xc S ε⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast hc
    linarith
  · have e : ⌈x0 S⌉₊ - ⌈xc S ε⌉₊ = 0 := Nat.sub_eq_zero_of_le h
    rw [e] at hc
    have e2 : (critSet S ε).card = 0 := by omega
    rw [e2, Nat.cast_zero]
    have := Delta_pos hε
    linarith

/-- **指数约束区域内的 R 至少有 x₀(S) − a(S) − 1 个**。 -/
theorem card_regionSet_ge (S : ℕ) : x0 S - a16 S - 1 ≤ ((regionSet S).card : ℝ) := by
  have hsub : Ico ⌈a16 S⌉₊ ⌈x0 S⌉₊ ⊆ regionSet S := by
    intro R hR
    rw [mem_Ico] at hR
    obtain ⟨h1, h2⟩ := hR
    have h1' : a16 S ≤ R := Nat.ceil_le.mp h1
    have h2' : (R : ℝ) < x0 S := Nat.lt_ceil.mp h2
    rw [regionSet, mem_filter, mem_range]
    refine ⟨?_, (three_pow_lt_iff R S).mpr ?_, (region_upper_iff R S).mpr ?_⟩
    · have : (R : ℝ) < S + 1 := by have := x0_le S; linarith
      exact_mod_cast this
    · rw [x0, lt_div_iff₀ log3_pos] at h2'
      exact h2'
    · rw [a16, div_le_iff₀ log_16_5_pos] at h1'
      exact h1'
  have hc := card_le_card hsub
  rw [Nat.card_Ico] at hc
  have h1 : x0 S ≤ (⌈x0 S⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈a16 S⌉₊ : ℝ) < a16 S + 1 := Nat.ceil_lt_add_one (a16_nonneg S)
  rcases le_total ⌈a16 S⌉₊ ⌈x0 S⌉₊ with h | h
  · have e : ((⌈x0 S⌉₊ - ⌈a16 S⌉₊ : ℕ) : ℝ) = (⌈x0 S⌉₊ : ℝ) - ⌈a16 S⌉₊ := Nat.cast_sub h
    have hc' : ((⌈x0 S⌉₊ - ⌈a16 S⌉₊ : ℕ) : ℝ) ≤ ((regionSet S).card : ℝ) := by
      exact_mod_cast hc
    linarith
  · have h' : (⌈x0 S⌉₊ : ℝ) ≤ ⌈a16 S⌉₊ := by exact_mod_cast h
    have := Nat.cast_nonneg (α := ℝ) (regionSet S).card
    linarith

/-- x₀(S) − a(S) = c·S，c = ln2·(1/ln3 − 1/ln(16/5)) > 0。 -/
theorem x0_sub_a16 (S : ℕ) :
    x0 S - a16 S = S * (Real.log 2 * (1 / Real.log 3 - 1 / Real.log (16 / 5))) ∧
      0 < Real.log 2 * (1 / Real.log 3 - 1 / Real.log (16 / 5)) := by
  refine ⟨by unfold x0 a16; ring, mul_pos log2_pos ?_⟩
  have h : Real.log 3 < Real.log (16 / 5) := Real.log_lt_log (by norm_num) (by norm_num)
  have : 1 / Real.log (16 / 5) < 1 / Real.log 3 := one_div_lt_one_div_of_lt log3_pos h
  linarith

/-- **比例**：#临界 · (x₀ − a − 1) ≤ (Δ + 1) · #区域，
即 #临界 / #区域 ≤ (Δ + 1)/(cS − 1) = O(1/S)（x₀ − a − 1 > 0 时）。 -/
theorem crit_ratio_bound {S : ℕ} {ε : ℝ} (hε : 0 < ε) (hS : 0 < x0 S - a16 S - 1) :
    ((critSet S ε).card : ℝ) * (x0 S - a16 S - 1) ≤ (Delta ε + 1) * (regionSet S).card :=
  mul_le_mul (card_critSet_lt hε).le (card_regionSet_ge S) hS.le
    (by have := Delta_pos hε; linarith)

/-! ## 8. 完全幂 -/

/-- 线性近似区内 2^S − 3^R = X^n ⇒ 0 < S ln2 − n ln X < ε。 -/
theorem perfect_power_log_form {ε : ℝ} (hε : 0 < ε) {S R X n : ℕ} (hR : (R : ℝ) < xc S ε)
    (hD : (2 : ℝ) ^ S - 3 ^ R = (X : ℝ) ^ n) :
    0 < S * Real.log 2 - n * Real.log X ∧ S * Real.log 2 - n * Real.log X < ε := by
  have h := int_approx hε hR
  rwa [hD, Real.log_pow] at h

end G5
end Collatz
