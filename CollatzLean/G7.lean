import Mathlib
import CollatzLean.CycleMin
import CollatzLean.OpenGoals

/-!
# G7：高阶约化多项式 J_p(t) = (S − (t − 1)·d/dt)^p B(t) 的矩估计

设 n 在一个非平凡循环上，以最小周期 k = S 计（T 映射下 S 也是循环里除以 2 的次数），
x₁, …, x_R 是循环中的奇数点（R = `oddCount k n`）。定义

* B(t) = ∏ᵢ (1 + xᵢ·t)（`Bpoly`），所以 B(3) = ∏ (1 + 3xᵢ)；
* 约化算子 L_S = S − (t − 1)·d/dt（`Lop`）；
* J(t) = L_S B = S·B(t) − (t − 1)·B′(t)（`Jpoly`），J(3) = S·B(3) − 2·B′(3)；
* 高阶约化多项式 J_p = L_S^p B（`Jp`），J₀ = B，J₁ = J；
* ρ_p = J_p(3)/B(3)（`ratioP`），ρ = ρ₁ = J(3)/B(3)（`ratio`）。

**G7**：存在固定的 p ≥ 1 和常数 K > 0、δ > 0，使每个非平凡循环（最小周期）都有
  J_p(3)/B(3) ≤ K·R^{p−δ}。
（截图里的指数 k 在这里记作 p，以免和循环长度 k 重名。）

## 关键公式：换元 u = t − 1

在 u 坐标下 (t − 1)·d/dt = u·d/du，它把 uᵐ 乘以 m，所以 L_S 把 uᵐ 乘以 S − m
（`coeff_Mop`、`Lop_comp`）。把 B 写成 B = Σₘ bₘ·(t − 1)ᵐ（`Bu`，bₘ ≥ 0，m ≤ R），得到

  J_p(3) = Σₘ (S − m)^p·bₘ·2ᵐ，  B(3) = Σₘ bₘ·2ᵐ（`Jp_eval_three`）。

即 J_p(3)/B(3) = E[(S − M)^p]，M 是 R 个独立伯努利变量之和（第 i 个取 1 的概率为 2xᵢ/(1 + 3xᵢ)）。
由 0 ≤ M ≤ R 得 (S − R)^p ≤ J_p(3)/B(3) ≤ S^p（`ratioP_bounds`）。

## 已证明（全部无条件）

1. `ratio_eq`：ρ = S − 2·Σᵢ xᵢ/(1 + 3xᵢ)（p = 1 的情形，来自 B′/B = Σ xᵢ/(1 + xᵢt)）。
2. `ratioP_ge`：J_p(3)/B(3) ≥ ((log₂3 − 1)·R)^p（用 3^R < 2^S，`cycle_pow_lt`）；
   `ratioP_le`：J_p(3)/B(3) ≤ (2R)^p（用 S ≤ 2R，`cycle_len_le`）。
3. `R_le_of_moment_bound`：截图方框里的代数推导：
   (aR)^p ≤ K·R^{p−δ}，a, δ, R > 0 ⇒ R ≤ (K / a^p)^{1/δ}。
4. `G3_of_G7`：G7 ⇒ G3（取 a = log₂3 − 1）。
5. `G7_of_G3`：G3 ⇒ G7（取 p = δ = 1，K = 2R₀ + 1）。
6. `G7_iff_G3`：**G7 ⇔ G3**。

所以 G7 不比 G3 弱也不比 G3 强：J_p(3)/B(3) 总在 [((log₂3 − 1)R)^p, (2R)^p] 之间，
「J_p(3)/B(3) ≤ K·R^{p−δ}」就是「R 有界」换了个写法。它的价值只在于给 G3 提供一条具体的证明路线
（估计 M 的分布），而 G3 的难点（必须用到整数性 D ∣ c）原样保留：
对有理循环 c/D，同样的 B、J_p 也满足上面的上下界。

（框架文档第 12 节原来的「G7：生成函数路线」已删除，G7 这个编号现在专指本文件的命题。）

三项恒等式、求导消元和更强的高阶下界见 `G7Wronskian.lean`。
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

/-- 约化算子 L_S q = S·q − (t − 1)·q′。 -/
noncomputable def Lop (S : ℕ) (q : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (S : ℝ) * q - (Polynomial.X - 1) * Polynomial.derivative q

/-- 约化多项式 J(t) = S·B(t) − (t − 1)·B′(t)，S = k。 -/
noncomputable def Jpoly (n k : ℕ) : Polynomial ℝ := Lop k (Bpoly n k)

/-- 高阶约化多项式 J_p(t) = (S − (t − 1)·d/dt)^p B(t)。 -/
noncomputable def Jp (n k p : ℕ) : Polynomial ℝ := (Lop k)^[p] (Bpoly n k)

theorem Jp_zero (n k : ℕ) : Jp n k 0 = Bpoly n k := rfl

theorem Jp_one (n k : ℕ) : Jp n k 1 = Jpoly n k := rfl

/-- ρ = J(3)/B(3)。 -/
noncomputable def ratio (n k : ℕ) : ℝ := (Jpoly n k).eval 3 / (Bpoly n k).eval 3

/-- ρ_p = J_p(3)/B(3)。 -/
noncomputable def ratioP (n k p : ℕ) : ℝ := (Jp n k p).eval 3 / (Bpoly n k).eval 3

theorem ratioP_one (n k : ℕ) : ratioP n k 1 = ratio n k := rfl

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
  simp only [Jpoly, Lop, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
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

/-- 循环上 log₂3·R ≤ S。 -/
theorem logb_mul_le_len {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hper : T^[k] n = n) :
    Real.logb 2 3 * oddCount k n ≤ k := by
  have hl := log_bound hn hk hper
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_mul_eq_mul_div, div_le_iff₀ h2]
  linarith

/-- **下界**（p = 1）：ρ ≥ (log₂3 − 1)·R。实际上 ρ > S − 2R/3 > (log₂3 − 2/3)·R。 -/
theorem ratio_ge {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hper : T^[k] n = n) :
    (Real.logb 2 3 - 1) * oddCount k n ≤ ratio n k := by
  have hR := logb_mul_le_len hn hk hper
  have hs := sum_le n k
  have hR0 : (0 : ℝ) ≤ oddCount k n := by positivity
  rw [ratio_eq]
  nlinarith

/-- **上界**（p = 1）：ρ ≤ S ≤ 2R。 -/
theorem ratio_le {n k : ℕ} (hn : 1 ≤ n) (hper : T^[k] n = n) :
    ratio n k ≤ 2 * oddCount k n := by
  have hlen := cycle_len_le hn hper (fun i _ => T_iter_pos hn i) le_rfl
  have hlen' : (k : ℝ) ≤ 2 * oddCount k n := by exact_mod_cast hlen
  have hs := sum_nonneg n k
  rw [ratio_eq]
  linarith

/-! ## 高阶：换元 u = t − 1 后 L_S 是对角的 -/

/-- u 坐标下的算子 M_S g = S·g − u·g′：它把 uᵐ 乘以 S − m。 -/
noncomputable def Mop (S : ℕ) (g : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C (S : ℝ) * g - Polynomial.X * Polynomial.derivative g

theorem coeff_Mop (S : ℕ) (g : Polynomial ℝ) (m : ℕ) :
    (Mop S g).coeff m = ((S : ℝ) - m) * g.coeff m := by
  rcases m with _ | j
  · rw [Mop, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero]
    simp
  · rw [Mop, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative]
    push_cast
    ring

theorem coeff_Mop_iterate (S p : ℕ) (g : Polynomial ℝ) (m : ℕ) :
    ((Mop S)^[p] g).coeff m = ((S : ℝ) - m) ^ p * g.coeff m := by
  induction p with
  | zero => simp
  | succ p ih => rw [Function.iterate_succ_apply', coeff_Mop, ih, pow_succ]; ring

/-- 换元：L_S(g(t − 1)) = (M_S g)(t − 1)。 -/
theorem Lop_comp (S : ℕ) (g : Polynomial ℝ) :
    Lop S (g.comp (Polynomial.X - 1)) = (Mop S g).comp (Polynomial.X - 1) := by
  rw [Lop, Mop, Polynomial.derivative_comp, Polynomial.sub_comp, Polynomial.mul_comp,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  simp

theorem Lop_iterate_comp (S p : ℕ) (g : Polynomial ℝ) :
    (Lop S)^[p] (g.comp (Polynomial.X - 1)) = ((Mop S)^[p] g).comp (Polynomial.X - 1) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Lop_comp]

/-- B 在 u = t − 1 坐标下：∏ᵢ (xᵢ·u + (1 + xᵢ))。 -/
noncomputable def Bu (n k : ℕ) : Polynomial ℝ :=
  ∏ i ∈ oddIdx n k,
    (Polynomial.C (T^[i] n : ℝ) * Polynomial.X + Polynomial.C (1 + (T^[i] n : ℝ)))

theorem Bpoly_eq_comp (n k : ℕ) : Bpoly n k = (Bu n k).comp (Polynomial.X - 1) := by
  rw [Bpoly, Bu, Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.C_comp,
    Polynomial.X_comp, map_add, map_one]
  ring

theorem natDegree_Bu_le (n k : ℕ) : (Bu n k).natDegree ≤ oddCount k n := by
  rw [Bu, ← card_oddIdx]
  refine (Polynomial.natDegree_prod_le (oddIdx n k) (fun i =>
    Polynomial.C (T^[i] n : ℝ) * Polynomial.X + Polynomial.C (1 + (T^[i] n : ℝ)))).trans ?_
  calc ∑ i ∈ oddIdx n k, (Polynomial.C (T^[i] n : ℝ) * Polynomial.X
          + Polynomial.C (1 + (T^[i] n : ℝ))).natDegree
      ≤ ∑ _i ∈ oddIdx n k, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        compute_degree
    _ = (oddIdx n k).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]

/-- 系数全非负的多项式之积，系数仍全非负。 -/
theorem coeff_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (h : ∀ i ∈ s, ∀ m, 0 ≤ (f i).coeff m) (m : ℕ) : 0 ≤ (∏ i ∈ s, f i).coeff m := by
  refine Finset.prod_induction f (fun q : Polynomial ℝ => ∀ m, 0 ≤ q.coeff m) ?_ ?_ h m
  · intro a b ha hb m
    rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ha _) (hb _)
  · intro m
    rw [Polynomial.coeff_one]
    split_ifs <;> norm_num

theorem coeff_factor_nonneg (x m : ℕ) :
    0 ≤ (Polynomial.C (x : ℝ) * Polynomial.X + Polynomial.C (1 + (x : ℝ))).coeff m := by
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  split_ifs <;> positivity

theorem coeff_Bu_nonneg (n k m : ℕ) : 0 ≤ (Bu n k).coeff m := by
  rw [Bu]
  exact coeff_prod_nonneg _ _ (fun i _ m' => coeff_factor_nonneg _ m') m

/-- **J_p(3) = Σₘ (S − m)^p·bₘ·2ᵐ**，bₘ 是 B 在 u = t − 1 下的系数，m ≤ R。 -/
theorem Jp_eval_three (n k p : ℕ) :
    (Jp n k p).eval 3 = ∑ m ∈ Finset.range (oddCount k n + 1),
      ((k : ℝ) - m) ^ p * ((Bu n k).coeff m * 2 ^ m) := by
  have hdeg := natDegree_Bu_le n k
  have hdeg' : ((Mop k)^[p] (Bu n k)).natDegree < oddCount k n + 1 := by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN => ?_)
    rw [coeff_Mop_iterate, Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hN),
      mul_zero]
  have h2 : (Polynomial.X - 1 : Polynomial ℝ).eval 3 = 2 := by norm_num
  rw [Jp, Bpoly_eq_comp, Lop_iterate_comp, Polynomial.eval_comp, h2,
    Polynomial.eval_eq_sum_range' hdeg']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_Mop_iterate]
  ring

/-- B(3) = Σₘ bₘ·2ᵐ（p = 0 的情形）。 -/
theorem Bpoly_eval_three_sum (n k : ℕ) :
    (Bpoly n k).eval 3 = ∑ m ∈ Finset.range (oddCount k n + 1), (Bu n k).coeff m * 2 ^ m := by
  simpa [Jp] using Jp_eval_three n k 0

/-- (S − R)^p·B(3) ≤ J_p(3) ≤ S^p·B(3)。 -/
theorem Jp_eval_three_bounds {n k : ℕ} (hRk : oddCount k n ≤ k) (p : ℕ) :
    ((k : ℝ) - oddCount k n) ^ p * (Bpoly n k).eval 3 ≤ (Jp n k p).eval 3 ∧
    (Jp n k p).eval 3 ≤ (k : ℝ) ^ p * (Bpoly n k).eval 3 := by
  have hRk' : ((oddCount k n : ℕ) : ℝ) ≤ k := by exact_mod_cast hRk
  rw [Jp_eval_three, Bpoly_eval_three_sum, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun m hm => ?_
    have hm' : (m : ℝ) ≤ oddCount k n := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hc : 0 ≤ (Bu n k).coeff m * 2 ^ m := mul_nonneg (coeff_Bu_nonneg n k m) (by positivity)
    have h1 : (0 : ℝ) ≤ (k : ℝ) - oddCount k n := by linarith
    have h2 : (k : ℝ) - oddCount k n ≤ (k : ℝ) - m := by linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1 h2 p) hc
  · refine Finset.sum_le_sum fun m hm => ?_
    have hm' : (m : ℝ) ≤ oddCount k n := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hc : 0 ≤ (Bu n k).coeff m * 2 ^ m := mul_nonneg (coeff_Bu_nonneg n k m) (by positivity)
    have h0 : (0 : ℝ) ≤ (k : ℝ) - m := by linarith
    have h3 : (k : ℝ) - m ≤ (k : ℝ) := by
      have : (0 : ℝ) ≤ m := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h3 p) hc

/-- (S − R)^p ≤ J_p(3)/B(3) ≤ S^p。 -/
theorem ratioP_bounds {n k : ℕ} (hRk : oddCount k n ≤ k) (p : ℕ) :
    ((k : ℝ) - oddCount k n) ^ p ≤ ratioP n k p ∧ ratioP n k p ≤ (k : ℝ) ^ p := by
  have hB := Bpoly_eval_three_pos n k
  obtain ⟨h1, h2⟩ := Jp_eval_three_bounds hRk p
  exact ⟨(le_div_iff₀ hB).mpr h1, (div_le_iff₀ hB).mpr h2⟩

/-- **下界**：J_p(3)/B(3) ≥ ((log₂3 − 1)·R)^p。 -/
theorem ratioP_ge {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hper : T^[k] n = n) (p : ℕ) :
    ((Real.logb 2 3 - 1) * oddCount k n) ^ p ≤ ratioP n k p := by
  have hR := logb_mul_le_len hn hk hper
  have hpos : 0 ≤ (Real.logb 2 3 - 1) * oddCount k n :=
    mul_nonneg (by linarith [one_lt_logb]) (by positivity)
  refine (pow_le_pow_left₀ hpos ?_ p).trans (ratioP_bounds (oddCount_le n k) p).1
  linarith

/-- **上界**：J_p(3)/B(3) ≤ (2R)^p。 -/
theorem ratioP_le {n k : ℕ} (hn : 1 ≤ n) (hper : T^[k] n = n) (p : ℕ) :
    ratioP n k p ≤ (2 * oddCount k n : ℝ) ^ p := by
  have hlen := cycle_len_le hn hper (fun i _ => T_iter_pos hn i) le_rfl
  have hlen' : (k : ℝ) ≤ 2 * oddCount k n := by exact_mod_cast hlen
  exact (ratioP_bounds (oddCount_le n k) p).2.trans
    (pow_le_pow_left₀ (by positivity) hlen' p)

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
R = 奇数步数）都满足 J_p(3)/B(3) ≤ K·R^{p−δ}，其中 J_p = (S − (t − 1)·d/dt)^p B。
（截图的指数 k 在这里记作 p。） -/
def G7 : Prop :=
  ∃ p : ℕ, 1 ≤ p ∧ ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
    ∀ n k : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 2 → 1 ≤ k → T^[k] n = n →
      (∀ q, 0 < q → q < k → T^[q] n ≠ n) →
      G7.ratioP n k p ≤ K * (oddCount k n : ℝ) ^ ((p : ℝ) - δ)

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
    have hlow := G7.ratioP_ge hn hk hper p
    have hfin := G7.R_le_of_moment_bound ha hδ hR (hlow.trans hbd)
    exact_mod_cast hfin.trans (Nat.le_ceil _)

/-- **G3 ⇒ G7**：取 p = δ = 1，K = 2R₀ + 1，用 J₁(3)/B(3) ≤ 2R ≤ 2R₀。 -/
theorem G7_of_G3 (h : G3) : G7 := by
  obtain ⟨R₀, hR₀⟩ := h
  refine ⟨1, le_rfl, 2 * R₀ + 1, 1, by positivity, one_pos,
    fun n k hn h1 h2 hk hper hmin => ?_⟩
  have hR := hR₀ n k hn h1 h2 hk hper hmin
  have hR' : (oddCount k n : ℝ) ≤ R₀ := by exact_mod_cast hR
  have hle := G7.ratioP_le hn hper 1
  simp only [pow_one, Nat.cast_one, sub_self, Real.rpow_zero, mul_one] at hle ⊢
  linarith

/-- **G7 ⇔ G3**。 -/
theorem G7_iff_G3 : G7 ↔ G3 := ⟨G3_of_G7, G7_of_G3⟩

end Collatz
