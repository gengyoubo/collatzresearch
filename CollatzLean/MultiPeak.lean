import CollatzLean.Basic
import CollatzLean.Logs23.TwoLog

/-!
# G6.B：多峰循环（m-循环）

一个 **峰** 是：从奇数 x 出发连续走 a 个奇数步，再连续走 b 个偶数步，到达 y（a, b ≥ 1）。
一个 **m-循环** 是首尾相接的 m 个峰 n₀ → n₁ → ⋯ → n_{m−1} → n₀（下标在 `Fin m` 中循环）。
记 S = Σ (aᵢ + bᵢ)（总步数），R = Σ aᵢ（奇数步数），Λ = S·log 2 − R·log 3。

## G6.B 的拆分

| 命题 | 内容 | 状态 |
|---|---|---|
| G6.B.1a | 单峰关系：3ᵃ(x + 1) = 2ᵃ(2ᵇ·y + 1)（`peak_relation`） | ✓ |
| G6.B.1b | 2ᵃ ∣ x + 1，所以峰底 x ≥ 2ᵃ − 1（`peak_two_pow_dvd`、`peak_base_ge`） | ✓ |
| G6.B.1c | **多峰对数恒等式**：Λ = Σᵢ log((nᵢ₊₁ + 1)/(nᵢ₊₁ + 2^{−bᵢ}))（`peak_log_identity`） | ✓ |
| G6.B.1d | 0 < Λ < Σᵢ 1/(2^{aᵢ} − 1)（`peak_lam_pos`、`peak_lam_lt`） | ✓ |
| G6.B.2a | 判据：R < qBr′ 时 Σ 1/(2^{aᵢ} − 1) ≤ 10⁻¹⁰¹ ⇒ 不是循环（`no_peak_cycle_of_sum_le`） | ✓ |
| G6.B.2b | 判据：R ≥ qBr′ 时 Σ 1/(2^{aᵢ} − 1) ≤ exp(−10¹²ν⁵) ⇒ 不是循环（`no_peak_cycle_of_sum_le_large`） | ✓ |
| G6.B.2c | R < 6.34·10¹⁰⁰ 且每个上升段 aᵢ ≥ 673 ⇒ 不是循环（`no_peak_cycle_long_ascents_bridge`） | ✓ |
| G6.B.2d | 每个上升段 aᵢ ≥ 10¹³·(⌊log₂ R⌋ + 1)⁵ ⇒ 不是循环（`no_peak_cycle_long_ascents`） | ✓ |
| G6.B.3a | 精确二进赋值 v₂(nᵢ + 1) = aᵢ（`v2_exact`）；对偶地 v₂(3^{aᵢ}uᵢ − 1) = bᵢ（`v2_descent`） | ✓ |
| G6.B.3b | 奇数因子 uᵢ = (nᵢ + 1)/2^{aᵢ}（`u_odd`、`n_add_one_eq`）；加强上界 Λ < Σᵢ 1/(2^{aᵢ}uᵢ − 1)（`lam_lt_u`，每项不超过 B.1d 的对应项：`u_bound_le`） | ✓ |
| G6.B.3c | uᵢ 的循环耦合方程组：3^{aᵢ}uᵢ + 2^{bᵢ} = 2^{a_{i+1}+bᵢ}u_{i+1} + 1（`coupled`），即 3^{aᵢ}uᵢ − 1 = 2^{bᵢ}(2^{a_{i+1}}u_{i+1} − 1)（`coupled_int`） | ✓ |
| G6.B.3d | uᵢ 的整体分布与下界 | 未解决 |
| G6.B.3e | 用行列式或数论下界排除剩余循环 | 未解决 |

下界来自移植的 `CollatzLean/Logs23/`（E. Merle，CC BY 4.0）：`bridge_gap_thm`、`bridge_value_thm`、
`two_log_lower_thm`。
-/

namespace Collatz

open Finset Real

/-! ## G6.B.1：单峰 -/

/-- 一个峰：从 x 出发先走 a 个奇数步，再走 b 个偶数步，到达 y。 -/
def PeakStep (a b x y : ℕ) : Prop :=
  (∀ j < a, T^[j] x % 2 = 1) ∧ (∀ j < b, T^[a + j] x % 2 = 0) ∧ T^[a + b] x = y

/-- 上升段：连续 a 个奇数步后 2ᵃ(Tᵃx + 1) = 3ᵃ(x + 1)。 -/
theorem ascent_relation (a : ℕ) : ∀ x : ℕ, (∀ j < a, T^[j] x % 2 = 1) →
    2 ^ a * (T^[a] x + 1) = 3 ^ a * (x + 1) := by
  induction a with
  | zero => intro x _; simp
  | succ a ih =>
    intro x h
    have hx : x % 2 = 1 := by simpa using h 0 (by omega)
    have h' : ∀ j < a, T^[j] (T x) % 2 = 1 := fun j hj => by
      have := h (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    have ih' := ih (T x) h'
    have hT : 2 * (T x + 1) = 3 * (x + 1) := by rw [T_of_odd hx]; omega
    rw [Function.iterate_succ_apply, pow_succ, pow_succ, mul_comm (2 ^ a) 2, mul_assoc, ih',
      mul_comm (3 ^ a) 3]
    calc 2 * (3 ^ a * (T x + 1)) = 3 ^ a * (2 * (T x + 1)) := by ring
      _ = 3 ^ a * (3 * (x + 1)) := by rw [hT]
      _ = 3 * 3 ^ a * (x + 1) := by ring

/-- 下降段：连续 b 个偶数步后 Tᵃx = 2ᵇ·T^{a+b}x。 -/
theorem descent_relation (a x : ℕ) (b : ℕ) : (∀ j < b, T^[a + j] x % 2 = 0) →
    T^[a] x = 2 ^ b * T^[a + b] x := by
  induction b with
  | zero => intro _; simp
  | succ b ih =>
    intro h
    have ih' := ih fun j hj => h j (by omega)
    have he : T^[a + b] x % 2 = 0 := h b (by omega)
    have hT : T^[a + (b + 1)] x = T^[a + b] x / 2 := by
      rw [show a + (b + 1) = (a + b) + 1 by omega, Function.iterate_succ_apply', T_of_even he]
    rw [ih', hT, pow_succ]
    have : T^[a + b] x = 2 * (T^[a + b] x / 2) := by omega
    conv_lhs => rw [this]
    ring

/-- **G6.B.1a 单峰关系**：3ᵃ(x + 1) = 2ᵃ(2ᵇ·y + 1)。 -/
theorem peak_relation {a b x y : ℕ} (h : PeakStep a b x y) :
    3 ^ a * (x + 1) = 2 ^ a * (2 ^ b * y + 1) := by
  obtain ⟨hodd, heven, hy⟩ := h
  rw [← ascent_relation a x hodd, descent_relation a x b heven, hy]

/-- **G6.B.1b**：2ᵃ ∣ x + 1。 -/
theorem peak_two_pow_dvd {a b x y : ℕ} (h : PeakStep a b x y) : 2 ^ a ∣ x + 1 := by
  have hc : Nat.Coprime (2 ^ a) (3 ^ a) := Nat.Coprime.pow _ _ (by norm_num)
  have : 2 ^ a ∣ 3 ^ a * (x + 1) := ⟨_, peak_relation h⟩
  exact hc.dvd_of_dvd_mul_left this

/-- 峰底 x ≥ 2ᵃ − 1，即 2ᵃ ≤ x + 1。 -/
theorem peak_base_ge {a b x y : ℕ} (h : PeakStep a b x y) : 2 ^ a ≤ x + 1 :=
  Nat.le_of_dvd (by omega) (peak_two_pow_dvd h)

/-- 单峰的奇数因子（G6.B.3 用）：b ≥ 1 时 x + 1 = 2ᵃ·u，u 为奇数，且 3ᵃ·u = 2ᵇ·y + 1，
其中 u = (x + 1)/2ᵃ。 -/
theorem peak_odd_part {a b x y : ℕ} (hb : 1 ≤ b) (h : PeakStep a b x y) :
    x + 1 = 2 ^ a * ((x + 1) / 2 ^ a) ∧ (x + 1) / 2 ^ a % 2 = 1 ∧
      3 ^ a * ((x + 1) / 2 ^ a) = 2 ^ b * y + 1 := by
  obtain ⟨u, hu⟩ := peak_two_pow_dvd h
  have hdiv : (x + 1) / 2 ^ a = u := by rw [hu]; exact Nat.mul_div_cancel_left u (by positivity)
  rw [hdiv]
  have hrel := peak_relation h
  rw [hu] at hrel
  have h3 : 3 ^ a * u = 2 ^ b * y + 1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ a by positivity)
    rw [← hrel]; ring
  refine ⟨hu, ?_, h3⟩
  have hodd : Odd (2 ^ b * y + 1) :=
    ((Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right y).add_one
  rw [← h3] at hodd
  exact Nat.odd_iff.1 (Nat.odd_mul.1 hodd).2

/-! ## G6.B.1：多峰循环 -/

/-- m 个峰首尾相接构成的循环（下标在 `Fin m` 中循环）。 -/
structure PeakCycle (m : ℕ) [NeZero m] where
  a : Fin m → ℕ
  b : Fin m → ℕ
  n : Fin m → ℕ
  ha : ∀ i, 1 ≤ a i
  hb : ∀ i, 1 ≤ b i
  step : ∀ i, PeakStep (a i) (b i) (n i) (n (i + 1))

variable {m : ℕ} [NeZero m]

namespace PeakCycle

/-- 总步数 S。 -/
def S (c : PeakCycle m) : ℕ := ∑ i, (c.a i + c.b i)

/-- 奇数步数 R。 -/
def R (c : PeakCycle m) : ℕ := ∑ i, c.a i

/-- Λ = S·log 2 − R·log 3。 -/
noncomputable def Lam (c : PeakCycle m) : ℝ := (c.S : ℝ) * Real.log 2 - (c.R : ℝ) * Real.log 3

/-- 第 i 个峰的对数项：log((n_{i+1} + 1)/(n_{i+1} + 2^{−bᵢ}))。 -/
noncomputable def term (c : PeakCycle m) (i : Fin m) : ℝ :=
  Real.log (((c.n (i + 1) : ℝ) + 1) / ((c.n (i + 1) : ℝ) + 1 / 2 ^ c.b i))

theorem eps_pos (c : PeakCycle m) (i : Fin m) : (0 : ℝ) < 1 / 2 ^ c.b i := by positivity

theorem eps_lt_one (c : PeakCycle m) (i : Fin m) : (1 : ℝ) / 2 ^ c.b i < 1 := by
  rw [div_lt_one (by positivity)]
  exact one_lt_pow₀ (by norm_num) (by have := c.hb i; omega)

/-- 实数形式的单峰关系：3ᵃ(nᵢ + 1) = 2^{a+b}(n_{i+1} + 2^{−b})。 -/
theorem relation_real (c : PeakCycle m) (i : Fin m) :
    (3 : ℝ) ^ c.a i * ((c.n i : ℝ) + 1) =
      (2 : ℝ) ^ (c.a i + c.b i) * ((c.n (i + 1) : ℝ) + 1 / 2 ^ c.b i) := by
  have h := peak_relation (c.step i)
  have h' : (3 : ℝ) ^ c.a i * ((c.n i : ℝ) + 1) =
      (2 : ℝ) ^ c.a i * ((2 : ℝ) ^ c.b i * (c.n (i + 1) : ℝ) + 1) := by exact_mod_cast h
  rw [h', pow_add]
  field_simp

/-- 对下标平移 i ↦ i + 1 求和不变。 -/
theorem sum_shift (f : Fin m → ℝ) : ∑ i, f (i + 1) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight (1 : Fin m)) _ _ (fun _ => rfl)

theorem prod_shift (f : Fin m → ℝ) : ∏ i, f (i + 1) = ∏ i, f i :=
  Fintype.prod_equiv (Equiv.addRight (1 : Fin m)) _ _ (fun _ => rfl)

/-- **G6.B.1c 多峰对数恒等式**：Λ = Σᵢ log((n_{i+1} + 1)/(n_{i+1} + 2^{−bᵢ}))。 -/
theorem peak_log_identity (c : PeakCycle m) : c.Lam = ∑ i, c.term i := by
  -- 连乘：3^R ∏(nᵢ + 1) = 2^S ∏(n_{i+1} + 2^{−bᵢ})
  have hprod : (3 : ℝ) ^ c.R * ∏ i, ((c.n (i + 1) : ℝ) + 1) =
      (2 : ℝ) ^ c.S * ∏ i, ((c.n (i + 1) : ℝ) + 1 / 2 ^ c.b i) := by
    have := Finset.prod_congr rfl (fun i (_ : i ∈ (univ : Finset (Fin m))) => c.relation_real i)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum] at this
    rw [prod_shift (fun i => (c.n i : ℝ) + 1)]
    exact this
  have hpos1 : ∀ i, (0 : ℝ) < (c.n (i + 1) : ℝ) + 1 := fun i => by positivity
  have hpos2 : ∀ i, (0 : ℝ) < (c.n (i + 1) : ℝ) + 1 / 2 ^ c.b i := fun i => by
    have := c.eps_pos i; positivity
  have hlog := congrArg Real.log hprod
  rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun i _ => (hpos1 i).ne'),
    Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.2 fun i _ => (hpos2 i).ne'),
    Real.log_pow, Real.log_pow, Real.log_prod (fun i _ => (hpos1 i).ne'),
    Real.log_prod (fun i _ => (hpos2 i).ne')] at hlog
  have hterm : ∀ i, c.term i = Real.log ((c.n (i + 1) : ℝ) + 1) -
      Real.log ((c.n (i + 1) : ℝ) + 1 / 2 ^ c.b i) := fun i =>
    Real.log_div (hpos1 i).ne' (hpos2 i).ne'
  simp only [hterm, Finset.sum_sub_distrib]
  unfold Lam
  linarith

/-- 每一项都为正（因为 bᵢ ≥ 1，2^{−bᵢ} < 1）。 -/
theorem term_pos (c : PeakCycle m) (i : Fin m) : 0 < c.term i := by
  have he := c.eps_lt_one i
  have he0 := c.eps_pos i
  apply Real.log_pos
  rw [one_lt_div (by positivity)]
  linarith

/-- 每一项都小于 1/(2^{a_{i+1}} − 1)。 -/
theorem term_lt (c : PeakCycle m) (i : Fin m) :
    c.term i < 1 / ((2 : ℝ) ^ c.a (i + 1) - 1) := by
  have he := c.eps_lt_one i
  have he0 := c.eps_pos i
  set ε : ℝ := 1 / 2 ^ c.b i with hε
  set x : ℝ := (c.n (i + 1) : ℝ) with hx
  have hbase : (2 : ℝ) ^ c.a (i + 1) ≤ x + 1 := by
    have := peak_base_ge (c.step (i + 1)); rw [hx]; exact_mod_cast this
  have h2 : (2 : ℝ) ≤ 2 ^ c.a (i + 1) := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (c.ha (i + 1)); simpa using this
  have hx1 : 1 ≤ x := by linarith
  calc c.term i = Real.log ((x + 1) / (x + ε)) := rfl
    _ ≤ (x + 1) / (x + ε) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = (1 - ε) / (x + ε) := by field_simp; ring
    _ < 1 / x := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    _ ≤ 1 / ((2 : ℝ) ^ c.a (i + 1) - 1) := by
      apply one_div_le_one_div_of_le (by linarith); linarith

/-- **G6.B.1d**：Λ > 0。 -/
theorem peak_lam_pos (c : PeakCycle m) : 0 < c.Lam := by
  rw [peak_log_identity]
  exact Finset.sum_pos (fun i _ => c.term_pos i) Finset.univ_nonempty

/-- **G6.B.1d**：Λ < Σᵢ 1/(2^{aᵢ} − 1)。 -/
theorem peak_lam_lt (c : PeakCycle m) : c.Lam < ∑ i, 1 / ((2 : ℝ) ^ c.a i - 1) := by
  rw [peak_log_identity, ← sum_shift (fun i => 1 / ((2 : ℝ) ^ c.a i - 1))]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => c.term_lt i)

/-! ## G6.B.2：上升段足够长的循环不存在 -/

theorem R_pos (c : PeakCycle m) : 0 < c.R := by
  unfold R
  have : 0 < c.a 0 := c.ha 0
  exact lt_of_lt_of_le this (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ _))

theorem m_le_R (c : PeakCycle m) : m ≤ c.R := by
  unfold R
  calc m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i, c.a i := Finset.sum_le_sum fun i _ => c.ha i

/-- |Λ| = Λ 写成 `Logs23` 的形式。 -/
theorem abs_lam (c : PeakCycle m) :
    |((c.S : ℤ) : ℝ) * Real.log 2 - (c.R : ℝ) * Real.log 3| = c.Lam := by
  have : ((c.S : ℤ) : ℝ) = (c.S : ℝ) := by push_cast; rfl
  rw [this]
  exact abs_of_pos c.peak_lam_pos

/-- **G6.B.2a**：R < qBr′ 且 Σ 1/(2^{aᵢ} − 1) ≤ 10⁻¹⁰¹ 时，不存在这样的循环。 -/
theorem no_peak_cycle_of_sum_le (c : PeakCycle m) (hsmall : c.R < Logs23.qBr')
    (h : ∑ i, 1 / ((2 : ℝ) ^ c.a i - 1) ≤ 1 / 10 ^ 101) : False := by
  have hgap := Logs23.bridge_gap_thm c.R (c.S : ℤ) c.R_pos hsmall
  have hval := Logs23.bridge_value_thm
  rw [c.abs_lam] at hgap
  have := c.peak_lam_lt
  unfold Logs23.bridge_value at hval
  linarith

theorem two_pow_334_le_qBr' : 2 ^ 334 ≤ Logs23.qBr' := by unfold Logs23.qBr'; decide +kernel

/-- **G6.B.2b**：R ≥ qBr′ 且 Σ 1/(2^{aᵢ} − 1) ≤ exp(−10¹²(⌊log₂ R⌋ + 1)⁵) 时，不存在这样的循环。 -/
theorem no_peak_cycle_of_sum_le_large (c : PeakCycle m) (hbig : Logs23.qBr' ≤ c.R)
    (h : ∑ i, 1 / ((2 : ℝ) ^ c.a i - 1) ≤
      Real.exp (-(10 ^ 12 * ((Nat.log 2 c.R + 1 : ℕ) : ℝ) ^ 5))) : False := by
  have hlow := Logs23.two_log_lower_thm c.S c.R (two_pow_334_le_qBr'.trans hbig)
  have habs : |(c.S : ℝ) * Real.log 2 - (c.R : ℝ) * Real.log 3| = c.Lam :=
    abs_of_pos c.peak_lam_pos
  rw [habs] at hlow
  exact lt_irrefl _ (c.peak_lam_lt.trans_le (h.trans hlow))

/-- 每个 aᵢ ≥ A 时，Σ 1/(2^{aᵢ} − 1) ≤ R/(2^A − 1)。 -/
theorem sum_le_of_ascents (c : PeakCycle m) {A : ℕ} (hA : 1 ≤ A) (hlong : ∀ i, A ≤ c.a i) :
    ∑ i, 1 / ((2 : ℝ) ^ c.a i - 1) ≤ (c.R : ℝ) / ((2 : ℝ) ^ A - 1) := by
  have h2A : (1 : ℝ) < 2 ^ A := one_lt_pow₀ (by norm_num) (by omega)
  calc ∑ i, 1 / ((2 : ℝ) ^ c.a i - 1) ≤ ∑ _i : Fin m, 1 / ((2 : ℝ) ^ A - 1) := by
        apply Finset.sum_le_sum
        intro i _
        apply one_div_le_one_div_of_le (by linarith)
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hlong i)
        linarith
    _ = (m : ℝ) / ((2 : ℝ) ^ A - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (c.R : ℝ) / ((2 : ℝ) ^ A - 1) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        exact_mod_cast c.m_le_R

set_option maxRecDepth 10000 in
/-- **G6.B.2c**：R < qBr′（≈ 6.34·10¹⁰⁰）且每个上升段长度 aᵢ ≥ 673 时，不存在这样的循环。 -/
theorem no_peak_cycle_long_ascents_bridge (c : PeakCycle m) (hsmall : c.R < Logs23.qBr')
    (hlong : ∀ i, 673 ≤ c.a i) : False := by
  apply c.no_peak_cycle_of_sum_le hsmall
  refine (c.sum_le_of_ascents (by norm_num) hlong).trans ?_
  have hnat : Logs23.qBr' * 10 ^ 101 ≤ 2 ^ 673 - 1 := by unfold Logs23.qBr'; decide +kernel
  have hR : (c.R : ℝ) * 10 ^ 101 ≤ (2 : ℝ) ^ 673 - 1 := by
    have h1 : c.R * 10 ^ 101 ≤ 2 ^ 673 - 1 :=
      le_trans (Nat.mul_le_mul_right _ hsmall.le) hnat
    have h2 : ((2 ^ 673 - 1 : ℕ) : ℝ) = (2 : ℝ) ^ 673 - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [← h2]; exact_mod_cast h1
  generalize hP : (2 : ℝ) ^ 673 = P at hR ⊢
  have hR1 : (1 : ℝ) ≤ c.R := by exact_mod_cast c.R_pos
  have h10' : (0 : ℝ) < 10 ^ 101 := by positivity
  generalize hQ : (10 : ℝ) ^ 101 = Q at hR h10' ⊢
  have h10 : Q ≤ c.R * Q := le_mul_of_one_le_left h10'.le hR1
  have hpos : 0 < P - 1 := lt_of_lt_of_le h10' (h10.trans hR)
  rw [div_le_div_iff₀ hpos h10', one_mul]
  exact hR

/-- **G6.B.2d**：若每个上升段长度 aᵢ ≥ 10¹³·(⌊log₂ R⌋ + 1)⁵，则不存在这样的循环（对所有 R）。 -/
theorem no_peak_cycle_long_ascents (c : PeakCycle m)
    (hlong : ∀ i, 10 ^ 13 * (Nat.log 2 c.R + 1) ^ 5 ≤ c.a i) : False := by
  obtain ⟨ν, hν⟩ : ∃ ν, ν = Nat.log 2 c.R + 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 10 ^ 12 * ν ^ 5 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 10 ^ 13 * ν ^ 5 := ⟨_, rfl⟩
  rw [← hν, ← hA] at hlong
  have hν1 : 1 ≤ ν := by omega
  have h5 : 1 ≤ ν ^ 5 := Nat.one_le_pow _ _ hν1
  have hν5 : ν ≤ ν ^ 5 := Nat.le_self_pow (by norm_num) ν
  have hA1 : 673 ≤ A := by rw [hA]; nlinarith
  rcases Nat.lt_or_ge c.R Logs23.qBr' with hsmall | hbig
  · exact c.no_peak_cycle_long_ascents_bridge hsmall fun i => hA1.trans (hlong i)
  · apply c.no_peak_cycle_of_sum_le_large hbig
    rw [← hν]
    refine (c.sum_le_of_ascents (by omega) hlong).trans ?_
    have hRlt : (c.R : ℝ) < 2 ^ ν := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) c.R
      rw [Nat.succ_eq_add_one, ← hν] at this
      exact_mod_cast this
    have hexp : Real.exp (N : ℝ) ≤ (2 : ℝ) ^ (2 * N) := by
      have h1 : Real.exp (N : ℝ) = Real.exp 1 ^ N := by rw [← Real.exp_natCast_mul, mul_one]
      rw [h1, pow_mul]
      apply pow_le_pow_left₀ (Real.exp_pos 1).le
      have := Real.exp_one_lt_d9
      norm_num
      linarith
    have hkey : ν + 1 + 2 * N ≤ A := by rw [hA, hN]; nlinarith
    have hpowA : (2 : ℝ) ^ (ν + 1) * (2 : ℝ) ^ (2 * N) ≤ 2 ^ A := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2A : (2 : ℝ) ≤ 2 ^ A := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ A by omega)
      simpa using this
    have hpos : (0 : ℝ) < (2 : ℝ) ^ A - 1 := by linarith
    have hexp_pos : 0 < Real.exp (N : ℝ) := Real.exp_pos _
    have hfin : (c.R : ℝ) * Real.exp (N : ℝ) ≤ (2 : ℝ) ^ A - 1 :=
      calc (c.R : ℝ) * Real.exp (N : ℝ) ≤ 2 ^ ν * (2 : ℝ) ^ (2 * N) :=
            mul_le_mul hRlt.le hexp hexp_pos.le (by positivity)
        _ = (2 : ℝ) ^ (ν + 1) * (2 : ℝ) ^ (2 * N) / 2 := by rw [pow_succ]; ring
        _ ≤ 2 ^ A / 2 := div_le_div_of_nonneg_right hpowA (by norm_num)
        _ ≤ (2 : ℝ) ^ A - 1 := by linarith
    have hcastN : (10 : ℝ) ^ 12 * ((ν : ℕ) : ℝ) ^ 5 = (N : ℝ) := by rw [hN]; push_cast; ring
    rw [hcastN, div_le_iff₀ hpos, Real.exp_neg, inv_mul_eq_div, le_div_iff₀ hexp_pos]
    exact hfin

/-! ## G6.B.3a–c：奇数因子 uᵢ -/

/-- 奇数因子 uᵢ = (nᵢ + 1)/2^{aᵢ}。 -/
def u (c : PeakCycle m) (i : Fin m) : ℕ := (c.n i + 1) / 2 ^ c.a i

theorem n_add_one_eq (c : PeakCycle m) (i : Fin m) : c.n i + 1 = 2 ^ c.a i * c.u i :=
  (peak_odd_part (c.hb i) (c.step i)).1

/-- uᵢ 是奇数。 -/
theorem u_odd (c : PeakCycle m) (i : Fin m) : c.u i % 2 = 1 :=
  (peak_odd_part (c.hb i) (c.step i)).2.1

theorem u_pos (c : PeakCycle m) (i : Fin m) : 1 ≤ c.u i := by have := c.u_odd i; omega

/-- 3^{aᵢ}uᵢ = 2^{bᵢ}n_{i+1} + 1。 -/
theorem u_relation (c : PeakCycle m) (i : Fin m) :
    3 ^ c.a i * c.u i = 2 ^ c.b i * c.n (i + 1) + 1 :=
  (peak_odd_part (c.hb i) (c.step i)).2.2

/-- 每个峰底 nᵢ 都是奇数。 -/
theorem n_odd (c : PeakCycle m) (i : Fin m) : c.n i % 2 = 1 := by
  have h := c.n_add_one_eq i
  have : 2 ∣ c.n i + 1 := by
    rw [h]; exact Dvd.dvd.mul_right (dvd_pow_self 2 (by have := c.ha i; omega)) _
  omega

/-- **G6.B.3a 精确二进赋值**：v₂(nᵢ + 1) = aᵢ。 -/
theorem v2_exact (c : PeakCycle m) (i : Fin m) : padicValNat 2 (c.n i + 1) = c.a i := by
  have hu := c.u_odd i
  rw [c.n_add_one_eq i, padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

/-- G6.B.3a 的对偶：v₂(3^{aᵢ}uᵢ − 1) = bᵢ（下降段长度也由 uᵢ 精确决定）。 -/
theorem v2_descent (c : PeakCycle m) (i : Fin m) :
    padicValNat 2 (3 ^ c.a i * c.u i - 1) = c.b i := by
  have hn := c.n_odd (i + 1)
  rw [c.u_relation i, Nat.add_sub_cancel, padicValNat.mul (by positivity) (by omega),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

/-- 实数形式：nᵢ = 2^{aᵢ}uᵢ − 1。 -/
theorem n_real (c : PeakCycle m) (i : Fin m) :
    (c.n i : ℝ) = (2 : ℝ) ^ c.a i * c.u i - 1 := by
  have h' : (c.n i : ℝ) + 1 = (2 : ℝ) ^ c.a i * (c.u i : ℝ) := by exact_mod_cast c.n_add_one_eq i
  linarith

/-- 每一项都小于 1/n_{i+1}。 -/
theorem term_lt_inv (c : PeakCycle m) (i : Fin m) : c.term i < 1 / (c.n (i + 1) : ℝ) := by
  have he := c.eps_lt_one i
  have he0 := c.eps_pos i
  set ε : ℝ := 1 / 2 ^ c.b i with hε
  set x : ℝ := (c.n (i + 1) : ℝ) with hx
  have hbase : (2 : ℝ) ^ c.a (i + 1) ≤ x + 1 := by
    have := peak_base_ge (c.step (i + 1)); rw [hx]; exact_mod_cast this
  have h2 : (2 : ℝ) ≤ 2 ^ c.a (i + 1) := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (c.ha (i + 1)); simpa using this
  have hx1 : 1 ≤ x := by linarith
  calc c.term i = Real.log ((x + 1) / (x + ε)) := rfl
    _ ≤ (x + 1) / (x + ε) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = (1 - ε) / (x + ε) := by field_simp; ring
    _ < 1 / x := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith

/-- **G6.B.3b**：每一项都小于 1/(2^{a_{i+1}}u_{i+1} − 1)。 -/
theorem term_lt_u (c : PeakCycle m) (i : Fin m) :
    c.term i < 1 / ((2 : ℝ) ^ c.a (i + 1) * c.u (i + 1) - 1) := by
  rw [← c.n_real]; exact c.term_lt_inv i

/-- **G6.B.3b 加强的对数上界**：Λ < Σᵢ 1/(2^{aᵢ}uᵢ − 1)。 -/
theorem lam_lt_u (c : PeakCycle m) : c.Lam < ∑ i, 1 / ((2 : ℝ) ^ c.a i * c.u i - 1) := by
  rw [peak_log_identity, ← sum_shift (fun i => 1 / ((2 : ℝ) ^ c.a i * c.u i - 1))]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => c.term_lt_u i)

/-- 加强版逐项不弱于 B.1d：1/(2^{aᵢ}uᵢ − 1) ≤ 1/(2^{aᵢ} − 1)。 -/
theorem u_bound_le (c : PeakCycle m) (i : Fin m) :
    1 / ((2 : ℝ) ^ c.a i * c.u i - 1) ≤ 1 / ((2 : ℝ) ^ c.a i - 1) := by
  have h2 : (2 : ℝ) ≤ 2 ^ c.a i := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (c.ha i); simpa using this
  have hu : (1 : ℝ) ≤ c.u i := by exact_mod_cast c.u_pos i
  apply one_div_le_one_div_of_le (by linarith)
  nlinarith

/-- **G6.B.3c 循环耦合方程组**：3^{aᵢ}uᵢ + 2^{bᵢ} = 2^{a_{i+1}+bᵢ}u_{i+1} + 1。 -/
theorem coupled (c : PeakCycle m) (i : Fin m) :
    3 ^ c.a i * c.u i + 2 ^ c.b i = 2 ^ (c.a (i + 1) + c.b i) * c.u (i + 1) + 1 := by
  have h1 := c.u_relation i
  have h2 := c.n_add_one_eq (i + 1)
  calc 3 ^ c.a i * c.u i + 2 ^ c.b i = 2 ^ c.b i * (c.n (i + 1) + 1) + 1 := by rw [h1]; ring
    _ = _ := by rw [h2, pow_add]; ring

/-- G6.B.3c 的整数形式：3^{aᵢ}uᵢ − 1 = 2^{bᵢ}(2^{a_{i+1}}u_{i+1} − 1)。 -/
theorem coupled_int (c : PeakCycle m) (i : Fin m) :
    (3 : ℤ) ^ c.a i * c.u i - 1 = 2 ^ c.b i * (2 ^ c.a (i + 1) * c.u (i + 1) - 1) := by
  have h : ((3 ^ c.a i * c.u i + 2 ^ c.b i : ℕ) : ℤ) =
      ((2 ^ (c.a (i + 1) + c.b i) * c.u (i + 1) + 1 : ℕ) : ℤ) := by rw [c.coupled i]
  push_cast at h
  rw [pow_add] at h
  linear_combination h

end PeakCycle

end Collatz
