import Mathlib
import CollatzLean.CycleMin
import CollatzLean.OpenGoals

/-!
# G7：约化多项式 J(t) = S·B(t) − (t − 1)·B′(t) 的矩估计

设 n 在一个非平凡循环上，以最小周期 k = S 计（T 映射下 S 也是循环里除以 2 的次数），
x₁, …, x_R 是循环中的奇数点（R = `oddCount k n`）。定义

* B(t) = ∏ᵢ (1 + xᵢ·t)（`Bpoly`），所以 B(3) = ∏ (1 + 3xᵢ)；
* J(t) = S·B(t) − (t − 1)·B′(t)（`Jpoly`），所以 J(3) = S·B(3) − 2·B′(3)；
* ρ = J(3)/B(3)（`ratio`）。

截图中的 J_k(3)/B(3) 这里取为 ρ^k，即 J_k := J^k / B^{k−1}。在这个读法下截图隐含的下界
J_k(3)/B(3) ≥ ((log₂3 − 1)·R)^k 成立（`ratio_ge`），推导也对得上。
为了不和循环长度 k 重名，下面把截图里的指数 k 记作 p。

**G7**：存在固定的 p ≥ 1 和常数 K > 0、δ > 0，使每个非平凡循环（最小周期）都有
  ρ^p ≤ K·R^{p−δ}。

已证明（全部无条件）：

1. `ratio_eq`：ρ = S − 2·Σᵢ xᵢ/(1 + 3xᵢ)（来自 B′/B = Σ xᵢ/(1 + xᵢt)）。
2. `ratio_ge`：ρ ≥ (log₂3 − 1)·R（用 3^R < 2^S，`cycle_pow_lt`）；
   `ratio_le`：ρ ≤ S ≤ 2R（用 `cycle_len_le`）。所以 ρ 总是和 R 同阶。
3. `R_le_of_moment_bound`：截图方框里的代数推导：
   (aR)^p ≤ K·R^{p−δ}，a, δ, R > 0 ⇒ R ≤ (K / a^p)^{1/δ}。
4. `G3_of_G7`：G7 ⇒ G3（取 a = log₂3 − 1）。
5. `G7_of_G3`：G3 ⇒ G7（取 p = δ = 1，K = 2R₀ + 1，用 ρ ≤ 2R）。
6. `G7_iff_G3`：**G7 ⇔ G3**。

所以 G7 不比 G3 弱也不比 G3 强：因为 ρ 总在 [(log₂3 − 1)R, 2R] 之间，「ρ^p ≤ K·R^{p−δ}」
就是「R 有界」换了个写法。它的价值只在于给 G3 提供一条具体的证明路线
（估计 Σ xᵢ/(1 + 3xᵢ) 或 B′(3)/B(3)），而 G3 的难点（必须用到整数性 D ∣ c）原样保留：
对有理循环 c/D，同样的 B、J 也满足上面的上下界。

（框架文档第 12 节原来的「G7：生成函数路线」已删除，G7 这个编号现在专指本文件的命题。）

**已写入 Lean（待 CI 编译确认）。**
-/

namespace Collatz

namespace G7

/-! ## 定义 -/

/-- 循环里奇数点的位置：0 ≤ i < k 且 Tⁱ(n) 为奇数。 -/
def oddIdx (n k : ℕ) : Finset ℕ := (Finset.range k).filter (fun i => T^[i] n % 2 = 1)

/-- 奇数点的个数就是 R = `oddCount k n`。 -/
theorem card_oddIdx (n k : ℕ) : (oddIdx n k).card = oddCount k n := by
  rw [oddIdx, Finset.card_filter, oddCount_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.mod_two_eq_zero_or_one (T^[i] n) with h | h <;> simp [h]

/-- B(t) = ∏ᵢ (1 + xᵢ·t)，xᵢ 取遍循环中的奇数点。 -/
noncomputable def Bpoly (n k : ℕ) : Polynomial ℝ :=
  ∏ i ∈ oddIdx n k, (1 + Polynomial.C ((T^[i] n : ℕ) : ℝ) * Polynomial.X)

/-- 约化多项式 J(t) = S·B(t) − (t − 1)·B′(t)，S = k。 -/
noncomputable def Jpoly (n k : ℕ) : Polynomial ℝ :=
  (k : Polynomial ℝ) * Bpoly n k - (Polynomial.X - 1) * Polynomial.derivative (Bpoly n k)

/-- ρ = J(3)/B(3)。 -/
noncomputable def ratio (n k : ℕ) : ℝ := (Jpoly n k).eval 3 / (Bpoly n k).eval 3

/-! ## 在 t = 3 处求值 -/

theorem Bpoly_eval (n k : ℕ) (t : ℝ) :
    (Bpoly n k).eval t = ∏ i ∈ oddIdx n k, (1 + (T^[i] n : ℝ) * t) := by
  simp [Bpoly, Polynomial.eval_prod]

theorem factor_pos (n i : ℕ) : 0 < 1 + (T^[i] n : ℝ) * 3 := by positivity

theorem Bpoly_eval_three_pos (n k : ℕ) : 0 < (Bpoly n k).eval 3 := by
  rw [Bpoly_eval]
  exact Finset.prod_pos fun i _ => factor_pos n i

/-- B′(t) = Σᵢ xᵢ·∏_{j≠i} (1 + xⱼ·t)。 -/
theorem Bpoly_derivative_eval (n k : ℕ) (t : ℝ) :
    (Polynomial.derivative (Bpoly n k)).eval t =
      ∑ i ∈ oddIdx n k, (∏ j ∈ (oddIdx n k).erase i, (1 + (T^[j] n : ℝ) * t)) * (T^[i] n : ℝ) := by
  rw [Bpoly, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Polynomial.eval_prod, Polynomial.derivative_C_mul_X]

/-- B′(3) = B(3)·Σᵢ xᵢ/(1 + 3xᵢ)。 -/
theorem Bpoly_derivative_eval_three (n k : ℕ) :
    (Polynomial.derivative (Bpoly n k)).eval 3 =
      (Bpoly n k).eval 3 * ∑ i ∈ oddIdx n k, (T^[i] n : ℝ) / (1 + (T^[i] n : ℝ) * 3) := by
  rw [Bpoly_derivative_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hprod : (∏ j ∈ (oddIdx n k).erase i, (1 + (T^[j] n : ℝ) * 3)) * (1 + (T^[i] n : ℝ) * 3)
      = ∏ j ∈ oddIdx n k, (1 + (T^[j] n : ℝ) * 3) :=
    Finset.prod_erase_mul _ _ hi
  have hf : (1 + (T^[i] n : ℝ) * 3) ≠ 0 := (factor_pos n i).ne'
  rw [Bpoly_eval, ← hprod]
  first
    | (field_simp; done)
    | (field_simp; ring)

/-- J(3) = S·B(3) − 2·B′(3)。 -/
theorem Jpoly_eval_three (n k : ℕ) :
    (Jpoly n k).eval 3 =
      k * (Bpoly n k).eval 3 - 2 * (Polynomial.derivative (Bpoly n k)).eval 3 := by
  simp only [Jpoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_X, Polynomial.eval_one]
  ring

/-- **ρ = S − 2·Σᵢ xᵢ/(1 + 3xᵢ)**。 -/
theorem ratio_eq (n k : ℕ) :
    ratio n k = k - 2 * ∑ i ∈ oddIdx n k, (T^[i] n : ℝ) / (1 + (T^[i] n : ℝ) * 3) := by
  have hB := Bpoly_eval_three_pos n k
  rw [ratio, Jpoly_eval_three, Bpoly_derivative_eval_three, div_eq_iff hB.ne']
  ring

/-! ## ρ 的上下界 -/

theorem term_le (x : ℕ) : (x : ℝ) / (1 + (x : ℝ) * 3) ≤ 1 / 3 := by
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem term_nonneg (x : ℕ) : 0 ≤ (x : ℝ) / (1 + (x : ℝ) * 3) := by positivity

theorem sum_le (n k : ℕ) :
    ∑ i ∈ oddIdx n k, (T^[i] n : ℝ) / (1 + (T^[i] n : ℝ) * 3) ≤ (oddCount k n : ℝ) / 3 := by
  calc ∑ i ∈ oddIdx n k, (T^[i] n : ℝ) / (1 + (T^[i] n : ℝ) * 3)
      ≤ ∑ _i ∈ oddIdx n k, (1 / 3 : ℝ) := Finset.sum_le_sum fun i _ => term_le _
    _ = (oddCount k n : ℝ) / 3 := by
      rw [Finset.sum_const, card_oddIdx, nsmul_eq_mul]; ring

theorem sum_nonneg (n k : ℕ) :
    0 ≤ ∑ i ∈ oddIdx n k, (T^[i] n : ℝ) / (1 + (T^[i] n : ℝ) * 3) :=
  Finset.sum_nonneg fun i _ => term_nonneg _

/-- 循环上 R·ln3 < S·ln2（来自 3^R < 2^S）。 -/
theorem log_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hper : T^[k] n = n) :
    (oddCount k n : ℝ) * Real.log 3 < k * Real.log 2 := by
  have h := cycle_pow_lt hn hk hper
  have h' : ((3 : ℝ) ^ oddCount k n) < (2 : ℝ) ^ k := by exact_mod_cast h
  have := Real.log_lt_log (by positivity) h'
  rwa [Real.log_pow, Real.log_pow] at this

theorem one_lt_logb : 1 < Real.logb 2 3 := by
  rw [Real.logb, one_lt_div (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- **下界**：ρ ≥ (log₂3 − 1)·R。实际上 ρ > S − 2R/3 > (log₂3 − 2/3)·R。 -/
theorem ratio_ge {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hper : T^[k] n = n) :
    (Real.logb 2 3 - 1) * oddCount k n ≤ ratio n k := by
  have hl := log_bound hn hk hper
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR : Real.logb 2 3 * oddCount k n ≤ k := by
    rw [Real.logb, div_mul_eq_mul_div, div_le_iff₀ h2]
    linarith
  have hs := sum_le n k
  have hR0 : (0 : ℝ) ≤ oddCount k n := by positivity
  rw [ratio_eq]
  nlinarith

/-- **上界**：ρ ≤ S ≤ 2R。 -/
theorem ratio_le {n k : ℕ} (hn : 1 ≤ n) (hper : T^[k] n = n) :
    ratio n k ≤ 2 * oddCount k n := by
  have hlen := cycle_len_le hn hper (fun i _ => T_iter_pos hn i) le_rfl
  have hlen' : (k : ℝ) ≤ 2 * oddCount k n := by exact_mod_cast hlen
  have hs := sum_nonneg n k
  rw [ratio_eq]
  linarith

/-! ## 截图方框里的代数推导 -/

/-- (aR)^p ≤ K·R^{p−δ}，a, δ, R > 0 ⇒ R ≤ (K / a^p)^{1/δ}。 -/
theorem R_le_of_moment_bound {a K δ R : ℝ} {p : ℕ} (ha : 0 < a) (hδ : 0 < δ) (hR : 0 < R)
    (hlow : (a * R) ^ p ≤ K * R ^ ((p : ℝ) - δ)) :
    R ≤ (K / a ^ p) ^ (1 / δ) := by
  have hRp : 0 < R ^ p := pow_pos hR p
  have hRd : 0 < R ^ δ := Real.rpow_pos_of_pos hR δ
  have hRd' : R ^ δ ≠ 0 := hRd.ne'
  have hap : 0 < a ^ p := pow_pos ha p
  rw [Real.rpow_sub hR, Real.rpow_natCast, mul_pow] at hlow
  have h2 : K * (R ^ p / R ^ δ) * R ^ δ = K * R ^ p := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  have h3 : (R ^ δ * a ^ p) * R ^ p ≤ K * R ^ p := by
    have h4 := mul_le_mul_of_nonneg_right hlow hRd.le
    calc (R ^ δ * a ^ p) * R ^ p = a ^ p * R ^ p * R ^ δ := by ring
      _ ≤ K * (R ^ p / R ^ δ) * R ^ δ := h4
      _ = K * R ^ p := h2
  have h5 : R ^ δ * a ^ p ≤ K := le_of_mul_le_mul_right h3 hRp
  have h1 : R ^ δ ≤ K / a ^ p := (le_div_iff₀ hap).mpr h5
  have h6 := Real.rpow_le_rpow hRd.le h1 (by positivity : (0 : ℝ) ≤ 1 / δ)
  rwa [← Real.rpow_mul hR.le, mul_one_div_cancel hδ.ne', Real.rpow_one] at h6

end G7

/-! ## G7 与 G3 -/

/-- **G7**：存在固定的 p ≥ 1 和 K > 0、δ > 0，使每个非平凡循环（以最小周期 k = S 计，
R = 奇数步数）都满足 (J(3)/B(3))^p ≤ K·R^{p−δ}。
（截图中的 J_k(3)/B(3) 取为 (J(3)/B(3))^k，截图的 k 在这里记作 p。） -/
def G7 : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
    ∀ n k : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 2 → 1 ≤ k → T^[k] n = n →
      (∀ q, 0 < q → q < k → T^[q] n ≠ n) →
      G7.ratio n k ^ p ≤ K * (oddCount k n : ℝ) ^ ((p : ℝ) - δ)

/-- **G7 ⇒ G3**：R ≤ (K / (log₂3 − 1)^p)^{1/δ}。 -/
theorem G3_of_G7 (h : G7) : G3 := by
  obtain ⟨p, -, K, δ, -, hδ, hb⟩ := h
  have ha : 0 < Real.logb 2 3 - 1 := by linarith [G7.one_lt_logb]
  refine ⟨⌈(K / (Real.logb 2 3 - 1) ^ p) ^ (1 / δ)⌉₊,
    fun n k hn h1 h2 hk hper hmin => ?_⟩
  have hbd := hb n k hn h1 h2 hk hper hmin
  rcases Nat.eq_zero_or_pos (oddCount k n) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · have hR : (0 : ℝ) < oddCount k n := by exact_mod_cast hpos
    have hlow : ((Real.logb 2 3 - 1) * oddCount k n) ^ p ≤ G7.ratio n k ^ p :=
      pow_le_pow_left₀ (mul_pos ha hR).le (G7.ratio_ge hn hk hper) p
    have hfin := G7.R_le_of_moment_bound ha hδ hR (hlow.trans hbd)
    exact_mod_cast hfin.trans (Nat.le_ceil _)

/-- **G3 ⇒ G7**：取 p = δ = 1，K = 2R₀ + 1，用 ρ ≤ 2R ≤ 2R₀。 -/
theorem G7_of_G3 (h : G3) : G7 := by
  obtain ⟨R₀, hR₀⟩ := h
  refine ⟨1, le_rfl, 2 * R₀ + 1, 1, by positivity, one_pos,
    fun n k hn h1 h2 hk hper hmin => ?_⟩
  have hR := hR₀ n k hn h1 h2 hk hper hmin
  have hR' : (oddCount k n : ℝ) ≤ R₀ := by exact_mod_cast hR
  have hle := G7.ratio_le hn hper
  simp only [pow_one, Nat.cast_one, sub_self, Real.rpow_zero, mul_one]
  linarith

/-- **G7 ⇔ G3**。 -/
theorem G7_iff_G3 : G7 ↔ G3 := ⟨G3_of_G7, G7_of_G3⟩

end Collatz
