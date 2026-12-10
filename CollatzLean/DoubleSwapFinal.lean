import CollatzLean.DoubleSwap
import CollatzLean.Logs23.TwoLog

/-!
# G2.E′：两次相邻交换的旋转串没有整数循环（DoubleSwap + Logs23，无条件）

`DoubleSwap.lean` 证明了：若长度 k = m + 2 + l + 2 + n 的串 w 做两次不重叠的相邻交换后
得到自己的一个旋转，则

  G(w) ≤ |±3^{a+1} ± 2^{l+2}|，a = wOdd mid l ≤ l。

这里把它闭合成排除定理：只要间隔 l 不超过另一侧 m + n（两侧总能选短的一侧当 mid），
并且 k ≥ 5（k = 4 只有平凡循环 1010 的两倍），就有 D ∤ c，w 不是整数循环。

证明分成一个纯数值命题和三个特例：

* `main_ineq`：3^R < 2^k、k ≥ 5、(k, R) ∉ {(5,3), (8,5), (16,10)} ⇒ 3^k < (2^k − 3^R)²。
  - 2^k > 2·3^R（k 不是最小的）：D > 2^{k−1}，D² > 4^{k−1} ≥ 3^k；
  - k ≤ 17：内核穷举（`small_check`）；
  - 11 ≤ R ≤ 1110：递推内核检查 `dsGo`（与 `SteinerBaker.sizeGo` 同一思路）；
  - R ≥ 1111：用 Logs23 的线性型下界。R < qBr′ 时 Λ ≥ 10⁻¹⁰¹（`bridge_gap_thm`、
    `bridge_value_thm`），R ≥ qBr′ 时 Λ ≥ exp(−10¹²ν⁵)（`two_log_lower_thm`）；
    再由 D = 2^k(1 − e^{−Λ}) ≥ 2^k·Λ/2 得到 D² > 3^k（`sq_lt_of_lam`）。
* (16,10)：D = 6487，而 l ≤ 6 时 3^{l+1} + 2^{l+2} ≤ 2443。
* (5,3)、(8,5)：直接穷举所有串，D ∤ c（`exc_small`）。

主结果：
* `not_dvd_of_swap_bound`：抽象形式，G ≤ |z| ≤ 3^{l+1} + 2^{l+2}、2l + 4 ≤ k、k ≥ 5 ⇒ D ∤ c；
* `no_cycle_double_swap_rot`：两次相邻交换的旋转串没有整数循环。
-/

namespace Collatz

/-! ## 小工具 -/

theorem wOdd_le_len (w : ℕ → Bool) : ∀ l, wOdd w l ≤ l
  | 0 => by simp [wOdd]
  | l + 1 => by
    have h1 := wOdd_le_len w l
    have h2 := bit_le_one (w l)
    simp only [wOdd]
    omega

theorem R_lt_k_of_pow {k R : ℕ} (h : 3 ^ R < 2 ^ k) : R < k := by
  by_contra hc
  push Not at hc
  have h1 : 2 ^ k ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hc
  have h2 : 2 ^ R ≤ 3 ^ R := Nat.pow_le_pow_left (by norm_num) R
  omega

/-- k ≥ 4 时 3^{k+1} ≤ 4^k。 -/
theorem three_pow_succ_le_four_pow {k : ℕ} (hk : 4 ≤ k) : 3 ^ (k + 1) ≤ 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 3 (k + 1), pow_succ 4 k]
    omega

/-! ## k ≤ 17 的内核穷举 -/

/-- `small_check` 的 Bool 版：对 k, R < 18 逐个检查（只用 `decide` 判定原子比较）。 -/
def smallCheckB : Bool :=
  (List.range 18).all fun k => (List.range 18).all fun R =>
    !decide (3 ^ R < 2 ^ k) || !decide (2 ^ k ≤ 2 * 3 ^ R) || !decide (5 ≤ k) ||
      (decide (k = 5) && decide (R = 3)) || (decide (k = 8) && decide (R = 5)) ||
      (decide (k = 16) && decide (R = 10)) || decide (3 ^ k < (2 ^ k - 3 ^ R) ^ 2)

theorem smallCheckB_eq : smallCheckB = true := by decide +kernel

/-- 最小的 k（2^k ≤ 2·3^R）且 k ≤ 17 时，除去 (5,3)、(8,5)、(16,10) 都有 3^k < D²。 -/
theorem small_check : ∀ k : ℕ, k < 18 → ∀ R : ℕ, R < 18 → 3 ^ R < 2 ^ k → 2 ^ k ≤ 2 * 3 ^ R →
    5 ≤ k → ¬((k = 5 ∧ R = 3) ∨ (k = 8 ∧ R = 5) ∨ (k = 16 ∧ R = 10)) →
    3 ^ k < (2 ^ k - 3 ^ R) ^ 2 := by
  intro k hk R hR h1 h2 h3 h4
  have hall : (List.range 18).all (fun k => (List.range 18).all fun R =>
      !decide (3 ^ R < 2 ^ k) || !decide (2 ^ k ≤ 2 * 3 ^ R) || !decide (5 ≤ k) ||
        (decide (k = 5) && decide (R = 3)) || (decide (k = 8) && decide (R = 5)) ||
        (decide (k = 16) && decide (R = 10)) || decide (3 ^ k < (2 ^ k - 3 ^ R) ^ 2)) = true :=
    smallCheckB_eq
  have h := List.all_eq_true.mp (List.all_eq_true.mp hall k (List.mem_range.mpr hk)) R
    (List.mem_range.mpr hR)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at h
  tauto

/-! ## 11 ≤ R ≤ 1110 的递推内核检查 -/

/-- 状态 (p, t, q) = (3^R, 2^s, 3^s)，s 为满足 3^R < 2^s 的最小指数：
检查 q < (t − p)²，然后走到 R + 1。 -/
def dsGo : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n + 1, p, t, q =>
    (q < (t - p) * (t - p)) &&
      dsGo n (3 * p) (if 3 * p < 2 * t then 2 * t else 4 * t)
        (if 3 * p < 2 * t then 3 * q else 9 * q)

theorem dsGo_spec (n : ℕ) : ∀ a s : ℕ, 3 ^ a < 2 ^ s → 2 ^ s ≤ 2 * 3 ^ a →
    dsGo n (3 ^ a) (2 ^ s) (3 ^ s) = true →
    ∀ i < n, ∃ s', 3 ^ (a + i) < 2 ^ s' ∧ 2 ^ s' ≤ 2 * 3 ^ (a + i) ∧
      3 ^ s' < (2 ^ s' - 3 ^ (a + i)) * (2 ^ s' - 3 ^ (a + i)) := by
  induction n with
  | zero => intro a s _ _ _ i hi; omega
  | succ n ih =>
    intro a s h1 h2 h i hi
    simp only [dsGo, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, hrest⟩ := h
    rcases i with _ | j
    · exact ⟨s, by simpa using h1, by simpa using h2, by simpa using h0⟩
    · have e3 : 3 * 3 ^ a = 3 ^ (a + 1) := by ring
      have es1 : 2 * 2 ^ s = 2 ^ (s + 1) := by ring
      have es2 : 4 * 2 ^ s = 2 ^ (s + 2) := by ring
      have eq1 : 3 * 3 ^ s = 3 ^ (s + 1) := by ring
      have eq2 : 9 * 3 ^ s = 3 ^ (s + 2) := by ring
      have key : ∃ s₁, 3 ^ (a + 1) < 2 ^ s₁ ∧ 2 ^ s₁ ≤ 2 * 3 ^ (a + 1) ∧
          dsGo n (3 ^ (a + 1)) (2 ^ s₁) (3 ^ s₁) = true := by
        split_ifs at hrest with hc
        · refine ⟨s + 1, ?_, ?_, ?_⟩
          · rw [← e3, ← es1]; exact hc
          · rw [← e3, ← es1]; omega
          · rw [← e3, ← es1, ← eq1]; exact hrest
        · refine ⟨s + 2, ?_, ?_, ?_⟩
          · rw [← e3, ← es2]; omega
          · rw [← e3, ← es2]; omega
          · rw [← e3, ← es2, ← eq2]; exact hrest
      obtain ⟨s₁, k1, k2, k3⟩ := key
      have := ih (a + 1) s₁ k1 k2 k3 j (by omega)
      rwa [show a + 1 + j = a + (j + 1) by omega] at this

/-- 内核计算：R = 11, 12, …, 1110 全部通过（起点 3¹¹ < 2¹⁸ ≤ 2·3¹¹）。 -/
theorem dsGo_ok : dsGo 1100 (3 ^ 11) (2 ^ 18) (3 ^ 18) = true := by decide +kernel

/-! ## R ≥ 1111：Logs23 的线性型下界 -/

/-- 若 0 < L ≤ 1、L ≤ Λ = k·log 2 − R·log 3，且 4·3^k < 4^k·L²，则 3^k < (2^k − 3^R)²。
因为 3^R = 2^k·e^{−Λ}，e^{−Λ} ≤ e^{−L} ≤ 1/(1+L) ≤ 1 − L/2，所以 D ≥ 2^k·L/2。 -/
theorem sq_lt_of_lam {k R : ℕ} {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1)
    (hΛ : L ≤ (k : ℝ) * Real.log 2 - (R : ℝ) * Real.log 3)
    (hnum : 4 * (3 : ℝ) ^ k < 4 ^ k * L ^ 2) :
    (3 : ℝ) ^ k < ((2 : ℝ) ^ k - 3 ^ R) ^ 2 := by
  have e2 : Real.exp ((k : ℝ) * Real.log 2) = 2 ^ k := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have e3 : Real.exp ((R : ℝ) * Real.log 3) = 3 ^ R := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h3R : (3 : ℝ) ^ R =
      2 ^ k * Real.exp ((R : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2) := by
    rw [Real.exp_sub, e2, e3, mul_div_cancel₀ _ h2k.ne']
  have hE1 : Real.exp ((R : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2) ≤ Real.exp (-L) :=
    Real.exp_le_exp.mpr (by linarith)
  have hE2 : Real.exp (-L) ≤ 1 - L / 2 := by
    have h1 : L + 1 ≤ Real.exp L := Real.add_one_le_exp L
    have hpos : 0 < Real.exp (-L) := Real.exp_pos _
    have hprod : Real.exp (-L) * Real.exp L = 1 := by
      rw [← Real.exp_add]; simp
    have hx1 : Real.exp (-L) * (L + 1) ≤ 1 := by
      calc Real.exp (-L) * (L + 1) ≤ Real.exp (-L) * Real.exp L :=
            mul_le_mul_of_nonneg_left h1 hpos.le
        _ = 1 := hprod
    have hq : 1 ≤ (1 - L / 2) * (L + 1) := by
      nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr hL1)]
    exact le_of_mul_le_mul_right (hx1.trans hq) (by linarith)
  have hD : 2 ^ k * L / 2 ≤ (2 : ℝ) ^ k - 3 ^ R := by
    rw [h3R]
    have := mul_le_mul_of_nonneg_left (hE1.trans hE2) h2k.le
    rw [mul_sub, mul_one] at this
    linarith
  have hX : (0 : ℝ) ≤ 2 ^ k * L / 2 := by positivity
  have hsq := pow_le_pow_left₀ hX hD 2
  have h4 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
    calc ((2 : ℝ) ^ k) ^ 2 = ((2 : ℝ) ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = 4 ^ k := by norm_num
  have e : ((2 : ℝ) ^ k * L / 2) ^ 2 = 4 ^ k * L ^ 2 / 4 := by
    rw [← h4]; ring
  rw [e] at hsq
  linarith

/-- k ≥ 1622 时 4·10²⁰²·3^k < 4^k。 -/
theorem four_pow_big {k : ℕ} (hk : 1622 ≤ k) : 4 * 10 ^ 202 * 3 ^ k < 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [pow_succ 3 k, pow_succ 4 k]
    have e : 4 * 10 ^ 202 * (3 ^ k * 3) = (4 * 10 ^ 202 * 3 ^ k) * 3 := by ring
    rw [e]
    generalize 4 * 10 ^ 202 * 3 ^ k = X at ih ⊢
    generalize 4 ^ k = Y at ih ⊢
    omega

/-- ν ≥ 335 时 10¹²·ν⁵ ≤ 2^{ν−10}（比 `Logs23.pow5_le_two_pow` 多留 7 个 2 的因子）。 -/
theorem pow5_le_two_pow_sub_ten {n : ℕ} (hn : 335 ≤ n) : 10 ^ 12 * n ^ 5 ≤ 2 ^ (n - 10) := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h1 : (n + 1) ^ 5 ≤ 2 * n ^ 5 := by
      have hn' : (335 : ℝ) ≤ n := by exact_mod_cast hn
      have h0 : (0 : ℝ) ≤ n := by linarith
      have a5 : 335 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
        have := mul_le_mul_of_nonneg_right hn' (pow_nonneg h0 4); nlinarith [this]
      have a4 : 335 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
        have := mul_le_mul_of_nonneg_right hn' (pow_nonneg h0 3); nlinarith [this]
      have a3 : 335 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hn' (pow_nonneg h0 2); nlinarith [this]
      have a2 : 335 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have e : ((n : ℝ) + 1) ^ 5 =
          (n : ℝ) ^ 5 + 5 * n ^ 4 + 10 * n ^ 3 + 10 * n ^ 2 + 5 * n + 1 := by ring
      have hr : ((n : ℝ) + 1) ^ 5 ≤ 2 * (n : ℝ) ^ 5 := by rw [e]; linarith
      exact_mod_cast hr
    have h2 : 2 ^ (n + 1 - 10) = 2 * 2 ^ (n - 10) := by
      rw [show n + 1 - 10 = (n - 10) + 1 by omega, pow_succ]; ring
    rw [h2]
    calc 10 ^ 12 * (n + 1) ^ 5 ≤ 10 ^ 12 * (2 * n ^ 5) := Nat.mul_le_mul_left _ h1
      _ = 2 * (10 ^ 12 * n ^ 5) := by ring
      _ ≤ 2 * 2 ^ (n - 10) := Nat.mul_le_mul_left _ ih

/-- **R ≥ 1111 时的数值不等式**：3^R < 2^k ⇒ 3^k < (2^k − 3^R)²。 -/
theorem big_R_ineq {k R : ℕ} (hR : 1111 ≤ R) (hlt : 3 ^ R < 2 ^ k) :
    3 ^ k < (2 ^ k - 3 ^ R) ^ 2 := by
  have hk : 1761 ≤ k := by
    by_contra h
    push Not at h
    have h1 : 2 ^ k ≤ 2 ^ 1760 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ 1111 ≤ 3 ^ R := Nat.pow_le_pow_right (by norm_num) hR
    have h3 : (2 : ℕ) ^ 1760 < 3 ^ 1111 := by decide +kernel
    omega
  have hRk : R < k := R_lt_k_of_pow hlt
  -- Λ > 0
  have hΛpos : (R : ℝ) * Real.log 3 < (k : ℝ) * Real.log 2 := by
    have h : (3 : ℝ) ^ R < 2 ^ k := by exact_mod_cast hlt
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
  have hreal : (3 : ℝ) ^ k < ((2 : ℝ) ^ k - 3 ^ R) ^ 2 := by
    rcases lt_or_ge R Logs23.qBr' with hq | hq
    · -- R < qBr′：|Λ| ≥ 10⁻¹⁰¹
      have hgap := Logs23.bridge_gap_thm R (k : ℤ) (by omega) hq
      have hval := Logs23.bridge_value_thm
      unfold Logs23.bridge_value at hval
      rw [Int.cast_natCast] at hgap
      have hpos : 0 < (k : ℝ) * Real.log 2 - (R : ℝ) * Real.log 3 := by linarith
      have hL : (1 : ℝ) / 10 ^ 101 ≤ (k : ℝ) * Real.log 2 - (R : ℝ) * Real.log 3 := by
        have := hval.trans hgap
        rwa [abs_of_pos hpos] at this
      refine sq_lt_of_lam (by positivity) (by norm_num) hL ?_
      have hN := four_pow_big (k := k) (by omega)
      -- 10 ^ 101、10 ^ 202 低于 exponentiation.threshold：simp/norm_cast 会把 ℕ 里的它们
      -- 化成字面量，而 ℝ 里的不会，两者的定义等价检查会逐层展开幂、爆递归深度。
      -- 所以先对一般的 M 证明，再代入 M = 10 ^ 101，全程不让策略看到这个大数。
      have key : ∀ M : ℕ, 0 < M → 4 * M ^ 2 * 3 ^ k < 4 ^ k →
          4 * (3 : ℝ) ^ k < 4 ^ k * (1 / (M : ℝ)) ^ 2 := by
        intro M hM0 hM
        have hMR : (0 : ℝ) < M := by exact_mod_cast hM0
        have hM' : 4 * (M : ℝ) ^ 2 * 3 ^ k < 4 ^ k := by exact_mod_cast hM
        rw [div_pow, one_pow, mul_one_div, lt_div_iff₀ (pow_pos hMR 2)]
        calc 4 * (3 : ℝ) ^ k * (M : ℝ) ^ 2 = 4 * (M : ℝ) ^ 2 * 3 ^ k := by ring
          _ < 4 ^ k := hM'
      have hN' : 4 * (10 ^ 101) ^ 2 * 3 ^ k < 4 ^ k := by
        rw [← pow_mul]; exact hN
      have hc : ((10 ^ 101 : ℕ) : ℝ) = (10 : ℝ) ^ 101 := by
        first
          | exact (Nat.cast_pow 10 101).trans (congrArg (· ^ 101) Nat.cast_ofNat)
          | rw [Nat.cast_pow, Nat.cast_ofNat]
      have h := key (10 ^ 101) (by positivity) hN'
      rw [hc] at h
      exact h
    · -- R ≥ qBr′ ≥ 2³³⁴：|Λ| ≥ exp(−10¹²ν⁵)
      have hq334 : 2 ^ 334 ≤ Logs23.qBr' := by unfold Logs23.qBr'; decide +kernel
      have hR334 : 2 ^ 334 ≤ R := hq334.trans hq
      have h := Logs23.two_log_lower_thm k R hR334
      have hR0 : 0 < R := by omega
      set ν := Nat.log 2 R + 1 with hν
      have hν335 : 335 ≤ ν := by
        have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hR334; omega
      have hge : 2 ^ (ν - 1) ≤ R := by
        have := Nat.pow_log_le_self 2 hR0.ne'
        rwa [show ν - 1 = Nat.log 2 R by omega]
      have hpow := pow5_le_two_pow_sub_ten hν335
      have h512 : 512 * 2 ^ (ν - 10) = 2 ^ (ν - 1) := by
        rw [show ν - 1 = (ν - 10) + 9 by omega, pow_add]; ring
      have hMk : 512 * (10 ^ 12 * ν ^ 5) ≤ k := by omega
      set M : ℝ := 10 ^ 12 * (ν : ℝ) ^ 5 with hM
      have hMkR : 512 * M ≤ k := by rw [hM]; exact_mod_cast hMk
      have hM0 : 0 ≤ M := by rw [hM]; positivity
      have hpos : 0 < (k : ℝ) * Real.log 2 - (R : ℝ) * Real.log 3 := by linarith
      have hL : Real.exp (-M) ≤ (k : ℝ) * Real.log 2 - (R : ℝ) * Real.log 3 := by
        rw [abs_of_pos hpos] at h
        exact h
      have hL1 : Real.exp (-M) ≤ 1 := by
        calc Real.exp (-M) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
          _ = 1 := Real.exp_zero
      refine sq_lt_of_lam (Real.exp_pos _) hL1 hL ?_
      have e3 : (3 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 3) := by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      have e4 : (4 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 4) := by
        rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
      have e4' : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
      have esq : Real.exp (-M) ^ 2 = Real.exp (-M + -M) := by rw [sq, Real.exp_add]
      have hl4 : Real.log 4 = 2 * Real.log 2 := by
        have h := Real.log_pow (2 : ℝ) 2
        have e : ((2 : ℝ) ^ 2) = 4 := by norm_num
        rw [e] at h
        exact_mod_cast h
      have hl43 : (1 : ℝ) / 4 ≤ Real.log 4 - Real.log 3 := by
        have h43 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
        rw [Real.log_div (by norm_num) (by norm_num)] at h43
        have e43 : (1 : ℝ) - (4 / 3)⁻¹ = 1 / 4 := by norm_num
        rw [e43] at h43
        exact h43
      have hlog2 := Real.log_two_lt_d9
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hkR : (1761 : ℝ) ≤ k := by exact_mod_cast hk
      have hmul := mul_le_mul_of_nonneg_left hl43 hk0
      rw [mul_sub] at hmul
      calc 4 * (3 : ℝ) ^ k = Real.exp (Real.log 4 + (k : ℝ) * Real.log 3) := by
            rw [Real.exp_add, e4', ← e3]
        _ < Real.exp ((k : ℝ) * Real.log 4 + (-M + -M)) := by
            apply Real.exp_lt_exp.mpr
            linarith
        _ = 4 ^ k * Real.exp (-M) ^ 2 := by
            rw [Real.exp_add, ← e4, esq]
  have hc : ((3 ^ k : ℕ) : ℝ) < (((2 ^ k - 3 ^ R) ^ 2 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hlt.le]
    exact hreal
  exact_mod_cast hc

/-! ## 数值主命题 -/

/-- **数值主命题**：3^R < 2^k、k ≥ 5、(k, R) ∉ {(5,3), (8,5), (16,10)} ⇒ 3^k < (2^k − 3^R)²。 -/
theorem main_ineq {k R : ℕ} (hlt : 3 ^ R < 2 ^ k) (h5 : 5 ≤ k)
    (hex : ¬((k = 5 ∧ R = 3) ∨ (k = 8 ∧ R = 5) ∨ (k = 16 ∧ R = 10))) :
    3 ^ k < (2 ^ k - 3 ^ R) ^ 2 := by
  rcases lt_or_ge (2 * 3 ^ R) (2 ^ k) with hnm | hm
  · -- k 不是最小的：D > 2^{k−1}
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e : 2 ^ (k' + 1) = 2 * 2 ^ k' := by ring
    have hD : 2 ^ k' < 2 ^ (k' + 1) - 3 ^ R := by omega
    have hsq : (2 ^ k') ^ 2 < (2 ^ (k' + 1) - 3 ^ R) ^ 2 := Nat.pow_lt_pow_left hD (by norm_num)
    have h4 : (2 ^ k') ^ 2 = 4 ^ k' := by
      calc (2 ^ k') ^ 2 = (2 ^ 2) ^ k' := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ = 4 ^ k' := by norm_num
    have h34 : 3 ^ (k' + 1) ≤ 4 ^ k' := three_pow_succ_le_four_pow (by omega)
    rw [h4] at hsq
    exact lt_of_le_of_lt h34 hsq
  · rcases lt_or_ge k 18 with hk18 | hk18
    · exact small_check k hk18 R (by have := R_lt_k_of_pow hlt; omega) hlt hm h5 hex
    · rcases lt_or_ge R 1111 with hR | hR
      · have hR11 : 11 ≤ R := by
          by_contra h
          push Not at h
          have h1 : 3 ^ R ≤ 59049 := by
            calc 3 ^ R ≤ 3 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = 59049 := by norm_num
          have h2 : 262144 ≤ 2 ^ k := by
            calc 262144 = 2 ^ 18 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk18
          omega
        obtain ⟨s, h1, h2, h3⟩ :=
          dsGo_spec 1100 11 18 (by norm_num) (by norm_num) dsGo_ok (R - 11) (by omega)
        rw [show 11 + (R - 11) = R by omega] at h1 h2 h3
        have hs : s = k := by
          have a1 : k < s + 1 := by
            by_contra hc
            push Not at hc
            have : 2 ^ (s + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hc
            rw [pow_succ] at this
            omega
          have a2 : s < k + 1 := by
            by_contra hc
            push Not at hc
            have : 2 ^ (k + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hc
            rw [pow_succ] at this
            omega
          omega
        rw [hs] at h3
        rw [sq]
        exact h3
      · exact big_R_ineq hR hlt

/-! ## 特例 (5,3)、(8,5)：穷举所有串 -/

/-- 由有限表给出的串。 -/
def listW (l : List Bool) : ℕ → Bool := fun i => l.getD i false

theorem exc5_key : ∀ b0 b1 b2 b3 b4 : Bool,
    wOdd (listW [b0, b1, b2, b3, b4]) 5 = 3 →
      ¬ 5 ∣ wRem (listW [b0, b1, b2, b3, b4]) 5 := by
  decide +kernel

theorem exc8_key : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    wOdd (listW [b0, b1, b2, b3, b4, b5, b6, b7]) 8 = 5 →
      ¬ 13 ∣ wRem (listW [b0, b1, b2, b3, b4, b5, b6, b7]) 8 := by
  decide +kernel

/-- (k, R) = (5,3) 或 (8,5) 时，任何串都不是整数循环。 -/
theorem exc_small (w : ℕ → Bool) (k : ℕ)
    (h : (k = 5 ∧ wOdd w k = 3) ∨ (k = 8 ∧ wOdd w k = 5)) :
    ¬ wD w k ∣ (wRem w k : ℤ) := by
  rcases h with ⟨rfl, hR⟩ | ⟨rfl, hR⟩
  · have hc := w_congr (w := w) (v := listW [w 0, w 1, w 2, w 3, w 4]) (N := 5)
      (by intro i hi; interval_cases i <;> rfl)
    have hD : wD w 5 = 5 := by unfold wD; rw [hR]; norm_num
    rw [hD]
    intro hdvd
    have hdvd' : 5 ∣ wRem w 5 := by exact_mod_cast hdvd
    rw [hc.1] at hR
    rw [hc.2] at hdvd'
    exact exc5_key _ _ _ _ _ hR hdvd'
  · have hc := w_congr (w := w)
      (v := listW [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7]) (N := 8)
      (by intro i hi; interval_cases i <;> rfl)
    have hD : wD w 8 = 13 := by unfold wD; rw [hR]; norm_num
    rw [hD]
    intro hdvd
    have hdvd' : 13 ∣ wRem w 8 := by exact_mod_cast hdvd
    rw [hc.1] at hR
    rw [hc.2] at hdvd'
    exact exc8_key _ _ _ _ _ _ _ _ hR hdvd'

/-! ## 主定理 -/

/-- **抽象排除**：若 G(w) ≤ |z| ≤ 3^{l+1} + 2^{l+2}，2l + 4 ≤ k，k ≥ 5，D > 0，则 D ∤ c。 -/
theorem not_dvd_of_swap_bound (w : ℕ → Bool) (k l : ℕ) (z : ℤ)
    (hG : (wG w k : ℤ) ≤ |z|) (hz : |z| ≤ 3 ^ (l + 1) + 2 ^ (l + 2))
    (hl : 2 * l + 4 ≤ k) (h5 : 5 ≤ k) (hD : 0 < wD w k) :
    ¬ wD w k ∣ (wRem w k : ℤ) := by
  have hDdef : wD w k = 2 ^ k - 3 ^ wOdd w k := rfl
  have hD' : (0 : ℤ) < 2 ^ k - 3 ^ wOdd w k := by rw [← hDdef]; exact hD
  have hlt : 3 ^ wOdd w k < 2 ^ k := by
    have : (3 : ℤ) ^ wOdd w k < 2 ^ k := by linarith
    exact_mod_cast this
  by_cases hex : (k = 5 ∧ wOdd w k = 3) ∨ (k = 8 ∧ wOdd w k = 5)
  · exact exc_small w k hex
  apply not_dvd_of_G_lt hG
  rw [hDdef]
  by_cases h16 : k = 16 ∧ wOdd w k = 10
  · obtain ⟨hk, hR⟩ := h16
    rw [hR, hk]
    have h1 : (3 : ℤ) ^ (l + 1) ≤ 3 ^ 7 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℤ) ^ (l + 2) ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) (by omega)
    have e7 : (3 : ℤ) ^ 7 = 2187 := by norm_num
    have e8 : (2 : ℤ) ^ 8 = 256 := by norm_num
    have eD : (2 : ℤ) ^ 16 - 3 ^ 10 = 6487 := by norm_num
    rw [e7] at h1
    rw [e8] at h2
    rw [eD]
    linarith
  · have hex' : ¬((k = 5 ∧ wOdd w k = 3) ∨ (k = 8 ∧ wOdd w k = 5) ∨
        (k = 16 ∧ wOdd w k = 10)) := by
      rintro (h | h | h)
      · exact hex (Or.inl h)
      · exact hex (Or.inr h)
      · exact h16 h
    have hmain := main_ineq hlt h5 hex'
    have hmainZ : (3 : ℤ) ^ k < (2 ^ k - 3 ^ wOdd w k) * (2 ^ k - 3 ^ wOdd w k) := by
      have h := (Nat.cast_lt (α := ℤ)).2 hmain
      push_cast [Nat.cast_sub hlt.le] at h
      rw [sq] at h
      exact h
    have h23 : (2 : ℤ) ^ (l + 1) < 3 ^ (l + 1) := by
      exact_mod_cast Nat.pow_lt_pow_left (by norm_num : 2 < 3) (by omega : l + 1 ≠ 0)
    have hzl : |z| < 3 ^ (l + 2) := by
      have e1 : (2 : ℤ) ^ (l + 2) = 2 * 2 ^ (l + 1) := by ring
      have e2 : (3 : ℤ) ^ (l + 2) = 3 * 3 ^ (l + 1) := by ring
      rw [e2]
      rw [e1] at hz
      linarith
    have h3 : (3 : ℤ) ^ (l + 2) * 3 ^ (l + 2) ≤ 3 ^ k := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    by_contra hcon
    push Not at hcon
    have h1 : ((2 : ℤ) ^ k - 3 ^ wOdd w k) * (2 ^ k - 3 ^ wOdd w k) ≤ |z| * |z| :=
      mul_le_mul hcon hcon hD'.le (abs_nonneg z)
    have h2 : |z| * |z| < 3 ^ (l + 2) * 3 ^ (l + 2) := mul_self_lt_mul_self (abs_nonneg z) hzl
    linarith

/-- **两次相邻交换的旋转串没有整数循环（无条件）**：
设 w = pre·(第一对)·mid·(第二对)·suf，长度 k = m + 2 + l + 2 + n。若两对同时反转后得到 w 的
一个旋转，且 l ≤ m + n（mid 取短的一侧）、m + n ≥ 1（排除 k = 4 的平凡循环 1010），
D > 0，则 D ∤ c，即 w 不是整数循环的奇偶串。 -/
theorem no_cycle_double_swap_rot (pre mid suf : ℕ → Bool) (m l n i : ℕ) (b c : Bool)
    (hrot : ∀ j < m + 2 + l + 2 + n,
      rotN (doubleSwapWord pre mid suf m l b c) (m + 2 + l + 2 + n) i j =
        doubleSwapWord pre mid suf m l (!b) (!c) j)
    (hl : l ≤ m + n) (hmn : 0 < m + n)
    (hD : 0 < wD (doubleSwapWord pre mid suf m l b c) (m + 2 + l + 2 + n)) :
    ¬ wD (doubleSwapWord pre mid suf m l b c) (m + 2 + l + 2 + n) ∣
      (wRem (doubleSwapWord pre mid suf m l b c) (m + 2 + l + 2 + n) : ℤ) := by
  have hG := rotation_double_swap_bound pre mid suf m l n i b c hrot
  have ha : wOdd mid l ≤ l := wOdd_le_len mid l
  have hs (q : Bool) : |swapSign q| = 1 := by cases q <;> simp [swapSign]
  refine not_dvd_of_swap_bound _ _ l _ hG ?_ (by omega) (by omega) hD
  calc |swapSign b * 3 ^ (wOdd mid l + 1) + swapSign c * 2 ^ (l + 2)|
      ≤ |swapSign b * 3 ^ (wOdd mid l + 1)| + |swapSign c * 2 ^ (l + 2)| := abs_add_le _ _
    _ = 3 ^ (wOdd mid l + 1) + 2 ^ (l + 2) := by
        rw [abs_mul, abs_mul, hs, hs, one_mul, one_mul,
          abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 3) _),
          abs_of_pos (pow_pos (by norm_num : (0 : ℤ) < 2) _)]
    _ ≤ 3 ^ (l + 1) + 2 ^ (l + 2) := by
        have : (3 : ℤ) ^ (wOdd mid l + 1) ≤ 3 ^ (l + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        linarith

end Collatz
