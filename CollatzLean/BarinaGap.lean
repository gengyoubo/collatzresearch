import CollatzLean.Barina

/-!
# 第 2 层：循环差的精确恒等式与有限证书

截图中的结论是：结合 Bařina 验证，所有非平凡正整数循环（按最小周期计算）满足
  Σ_Γ (S_Γ·ln2 − R_Γ·ln3) < 0.282 < ln 2，
从而每个循环都有 S = ⌈R·log₂3⌉。本文件把这一步拆成：

* **2a 精确恒等式**（`cycle_gap_eq_sum_log`）：
  S·ln2 − R·ln3 = Σ_{循环上的奇数点 x} ln(1 + 1/(3x)) ≤ Σ 1/(3x)。
* **2b 按最小周期求和**（`cycle_gap_le_sum_cycleOddPts`）：
  取 S 为最小周期时，前 S 个轨道点互不相同，右边就是循环上不同奇数点的和；
  不同循环的点集不相交（`cycleOddPts_disjoint`），所以多个循环的差之和
  不超过所有循环奇数点的 Σ 1/(3x)。
* **2c 有限证书**（`GapSumCertificate B W`）：所有元素 ≥ B 的循环上，任意有限个不同奇数点的
  Σ 1/(3x) ≤ W。`g3_1/cycle_point_bound.py` 对 B = 2⁷¹+1 算出 W ≈ 0.1388。
  这一条目前作为命题传入，它的证明（奇偶串与剩余类的双射、计数算法、数值检查、
  无限尾部的归纳）是下一阶段的工作。

最终结论 `cycles_gap_sum_lt_log_two`、`minimal_cycle_S_eq_ceil` 只依赖
`BarinaVerified B` 与 `GapSumCertificate B W`（W < ln 2）两个假设。
-/

namespace Collatz

open Real Finset

/-! ## 2a：精确恒等式 -/

/-- 单步对数恒等式：ln 2 + ln T(x) − ln x = [x 奇]·(ln 3 + ln(1 + 1/(3x)))。 -/
theorem log_step {x : ℕ} (hx : 1 ≤ x) :
    log 2 + log (T x : ℝ) - log (x : ℝ) =
      ((x % 2 : ℕ) : ℝ) * (log 3 + log (1 + 1 / (3 * (x : ℝ)))) := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  have hT0 : (0 : ℝ) < T x := by exact_mod_cast T_pos hx
  have hu : (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)) := by positivity
  have hmul : log ((2 : ℝ) * T x) = log 2 + log (T x : ℝ) :=
    log_mul (by norm_num) hT0.ne'
  have hT := two_mul_T x
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [h, pow_zero, one_mul, add_zero] at hT
    have e : (2 : ℝ) * T x = x := by exact_mod_cast hT
    rw [h, Nat.cast_zero, zero_mul]
    rw [e] at hmul
    linarith
  · rw [h, pow_one] at hT
    have e0 : (2 : ℝ) * T x = 3 * x + 1 := by exact_mod_cast hT
    have hinv : (3 * (x : ℝ)) * (1 / (3 * (x : ℝ))) = 1 := mul_one_div_cancel (mul_pos (by norm_num) hx0).ne'
    have e : (2 : ℝ) * T x = 3 * (1 + 1 / (3 * (x : ℝ))) * x := by
      rw [e0]
      linear_combination -hinv
    have h3 : log (3 * (1 + 1 / (3 * (x : ℝ))) * x) =
        log 3 + log (1 + 1 / (3 * (x : ℝ))) + log (x : ℝ) := by
      rw [log_mul (by positivity) hx0.ne', log_mul (by norm_num) hu.ne']
    rw [h, Nat.cast_one, one_mul]
    rw [e, h3] at hmul
    linarith

/-- **循环差的精确恒等式**：若 Tˢ(n) = n，则
S·ln2 − R·ln3 = Σ_{i<S} [Tⁱn 奇]·ln(1 + 1/(3·Tⁱn))。 -/
theorem cycle_gap_eq_sum_log {n S : ℕ} (hn : 1 ≤ n) (hper : T^[S] n = n) :
    (S : ℝ) * log 2 - oddCount S n * log 3 =
      ∑ i ∈ range S, ((T^[i] n % 2 : ℕ) : ℝ) * log (1 + 1 / (3 * (T^[i] n : ℝ))) := by
  have hstep : ∀ i ∈ range S, log 2 + (log (T^[i + 1] n : ℝ) - log (T^[i] n : ℝ)) =
      ((T^[i] n % 2 : ℕ) : ℝ) * log 3 +
        ((T^[i] n % 2 : ℕ) : ℝ) * log (1 + 1 / (3 * (T^[i] n : ℝ))) := by
    intro i _
    have h := log_step (T_iter_pos hn i)
    rw [Function.iterate_succ_apply']
    linarith
  have hR : (oddCount S n : ℝ) = ∑ i ∈ range S, ((T^[i] n % 2 : ℕ) : ℝ) := by
    rw [oddCount_eq_sum, Nat.cast_sum]
  have htel : ∑ i ∈ range S, (log (T^[i + 1] n : ℝ) - log (T^[i] n : ℝ)) = 0 := by
    have h := Finset.sum_range_sub (fun i => log (T^[i] n : ℝ)) S
    simp only [hper, Function.iterate_zero_apply, sub_self] at h
    exact h
  have hL : ∑ i ∈ range S, (log 2 + (log (T^[i + 1] n : ℝ) - log (T^[i] n : ℝ))) =
      S * log 2 := by
    rw [Finset.sum_add_distrib, htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      add_zero]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_mul, ← hR] at hL
  linarith

/-- 用 ln(1+u) ≤ u 放大：S·ln2 − R·ln3 ≤ Σ_{i<S} [Tⁱn 奇]/(3·Tⁱn)。 -/
theorem cycle_gap_le_sum_inv {n S : ℕ} (hn : 1 ≤ n) (hper : T^[S] n = n) :
    (S : ℝ) * log 2 - oddCount S n * log 3 ≤
      ∑ i ∈ range S, ((T^[i] n % 2 : ℕ) : ℝ) / (3 * (T^[i] n : ℝ)) := by
  rw [cycle_gap_eq_sum_log hn hper]
  apply Finset.sum_le_sum
  intro i _
  have hb : (0 : ℝ) ≤ ((T^[i] n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hx : (0 : ℝ) < T^[i] n := by exact_mod_cast T_iter_pos hn i
  have hlog : log (1 + 1 / (3 * (T^[i] n : ℝ))) ≤ 1 / (3 * (T^[i] n : ℝ)) := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (T^[i] n : ℝ)) by positivity)
    linarith
  calc ((T^[i] n % 2 : ℕ) : ℝ) * log (1 + 1 / (3 * (T^[i] n : ℝ)))
      ≤ ((T^[i] n % 2 : ℕ) : ℝ) * (1 / (3 * (T^[i] n : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog hb
    _ = ((T^[i] n % 2 : ℕ) : ℝ) / (3 * (T^[i] n : ℝ)) := by ring

/-! ## 2b：按最小周期求和 -/

/-- 循环上的奇数点：前 S 步中奇数位置的轨道值组成的集合。 -/
def cycleOddPts (n S : ℕ) : Finset ℕ :=
  ((range S).filter (fun i => T^[i] n % 2 = 1)).image (fun i => T^[i] n)

/-- 取 S 为最小周期时，前 S 个轨道点互不相同，所以按下标求和等于按奇数点求和。 -/
theorem sum_range_eq_sum_cycleOddPts (n : ℕ) :
    ∑ i ∈ range (Function.minimalPeriod T n),
        ((T^[i] n % 2 : ℕ) : ℝ) / (3 * (T^[i] n : ℝ)) =
      ∑ x ∈ cycleOddPts n (Function.minimalPeriod T n), (1 : ℝ) / (3 * (x : ℝ)) := by
  have hinj : Set.InjOn (fun i => T^[i] n)
      ↑((range (Function.minimalPeriod T n)).filter (fun i => T^[i] n % 2 = 1)) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).1
    exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hi') (Set.mem_Iio.2 hj') hij
  unfold cycleOddPts
  rw [Finset.sum_image hinj, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases Nat.mod_two_eq_zero_or_one (T^[i] n) with h | h <;> simp [h]

/-- 周期点 n 的最小周期 ≥ 1。 -/
theorem one_le_minimalPeriod {n k : ℕ} (hk : 1 ≤ k) (hper : T^[k] n = n) :
    1 ≤ Function.minimalPeriod T n :=
  Function.IsPeriodicPt.minimalPeriod_pos hk hper

/-- **单个循环**：按最小周期 S，S·ln2 − R·ln3 ≤ Σ_{循环上的奇数点 x} 1/(3x)。 -/
theorem cycle_gap_le_sum_cycleOddPts {n : ℕ} (hn : 1 ≤ n) :
    (Function.minimalPeriod T n : ℝ) * log 2 -
        oddCount (Function.minimalPeriod T n) n * log 3 ≤
      ∑ x ∈ cycleOddPts n (Function.minimalPeriod T n), (1 : ℝ) / (3 * (x : ℝ)) := by
  rw [← sum_range_eq_sum_cycleOddPts]
  exact cycle_gap_le_sum_inv hn Function.iterate_minimalPeriod

/-- 周期点沿轨道回到自己：Tᵏ(n) = n、k ≥ 1 ⇒ T^{k·t−t}(Tᵗ n) = n。 -/
theorem iterate_back {n k : ℕ} (hk : 1 ≤ k) (hper : T^[k] n = n) (t : ℕ) :
    T^[k * t - t] (T^[t] n) = n := by
  have hper' : Function.IsPeriodicPt T k n := hper
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left t hk)]
  exact (hper'.mul_const t).eq

/-- 两个循环最小元素若共享一个循环点，则它们相等。 -/
theorem cycle_min_eq_of_common {m₁ m₂ k₁ k₂ i j : ℕ}
    (hk₁ : 1 ≤ k₁) (hper₁ : T^[k₁] m₁ = m₁) (hmin₁ : ∀ t, m₁ ≤ T^[t] m₁)
    (hk₂ : 1 ≤ k₂) (hper₂ : T^[k₂] m₂ = m₂) (hmin₂ : ∀ t, m₂ ≤ T^[t] m₂)
    (hij : T^[i] m₁ = T^[j] m₂) : m₁ = m₂ := by
  have h₂ : m₂ = T^[k₂ * j - j + i] m₁ := by
    rw [Function.iterate_add_apply, hij, iterate_back hk₂ hper₂]
  have h₁ : m₁ = T^[k₁ * i - i + j] m₂ := by
    rw [Function.iterate_add_apply, ← hij, iterate_back hk₁ hper₁]
  have hle₁ : m₁ ≤ m₂ := h₂ ▸ hmin₁ _
  have hle₂ : m₂ ≤ m₁ := h₁ ▸ hmin₂ _
  omega

/-- 不同循环最小元素的奇数点集互不相交。 -/
theorem cycleOddPts_disjoint {m₁ m₂ k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hper₁ : T^[k₁] m₁ = m₁) (hmin₁ : ∀ t, m₁ ≤ T^[t] m₁)
    (hk₂ : 1 ≤ k₂) (hper₂ : T^[k₂] m₂ = m₂) (hmin₂ : ∀ t, m₂ ≤ T^[t] m₂) (hne : m₁ ≠ m₂) :
    Disjoint (cycleOddPts m₁ (Function.minimalPeriod T m₁))
      (cycleOddPts m₂ (Function.minimalPeriod T m₂)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx₁
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx₂
  exact hne (cycle_min_eq_of_common hk₁ hper₁ hmin₁ hk₂ hper₂ hmin₂ hj.symm)

/-! ## 2c：有限证书（命题）与最终结论 -/

/-- x 在一个每个元素都 ≥ B 的正整数循环上。 -/
def OnCycleAbove (B x : ℕ) : Prop :=
  1 ≤ x ∧ (∃ k, 1 ≤ k ∧ T^[k] x = x) ∧ ∀ t, B ≤ T^[t] x

/-- **第 2 层的有限证书**：在所有元素都 ≥ B 的循环上，任意有限个不同奇数循环点 x 的
Σ 1/(3x) ≤ W。`g3_1/cycle_point_bound.py` 对 B = 2⁷¹+1 给出 W ≈ 0.1388。
这里先作为命题传入，证明是下一阶段的工作。 -/
def GapSumCertificate (B : ℕ) (W : ℝ) : Prop :=
  ∀ P : Finset ℕ, (∀ x ∈ P, x % 2 = 1 ∧ OnCycleAbove B x) →
    ∑ x ∈ P, (1 : ℝ) / (3 * (x : ℝ)) ≤ W

/-- Bařina ⇒ 非平凡循环上每个点都满足 `OnCycleAbove B`。 -/
theorem onCycleAbove_of_barina {B n k : ℕ} (hB : BarinaVerified B) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hper : T^[k] n = n) (hn1 : n ≠ 1) (hn2 : n ≠ 2) (i : ℕ) :
    OnCycleAbove B (T^[i] n) := by
  refine ⟨T_iter_pos hn i, ⟨k, hk, T_iter_periodic hper i⟩, fun t => ?_⟩
  rw [← Function.iterate_add_apply]
  exact cycle_mem_ge_of_barina hB hn hk hper hn1 hn2 (t + i)

/-- 循环奇数点集里的点都是满足证书前提的奇数点。 -/
theorem cycleOddPts_certified {B n k : ℕ} (hB : BarinaVerified B) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hper : T^[k] n = n) (hn1 : n ≠ 1) (hn2 : n ≠ 2) (S : ℕ) :
    ∀ x ∈ cycleOddPts n S, x % 2 = 1 ∧ OnCycleAbove B x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨(Finset.mem_filter.1 hi).2, onCycleAbove_of_barina hB hn hk hper hn1 hn2 i⟩

/-- **Bařina + 证书 ⇒ 单个非平凡循环（按最小周期）的差 ≤ W。** -/
theorem cycle_gap_le_of_certificate {B n k : ℕ} {W : ℝ} (hB : BarinaVerified B)
    (hC : GapSumCertificate B W) (hn : 1 ≤ n) (hk : 1 ≤ k) (hper : T^[k] n = n)
    (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    (Function.minimalPeriod T n : ℝ) * log 2 -
        oddCount (Function.minimalPeriod T n) n * log 3 ≤ W :=
  (cycle_gap_le_sum_cycleOddPts hn).trans
    (hC _ (cycleOddPts_certified hB hn hk hper hn1 hn2 _))

/-- **截图中的结论（求和形式）**：对任意有限个不同的非平凡循环（以各自的最小元素 m 表示），
按最小周期计算的差之和 Σ (S·ln2 − R·ln3) ≤ W。 -/
theorem cycles_gap_sum_le_of_certificate {B : ℕ} {W : ℝ} (hB : BarinaVerified B)
    (hC : GapSumCertificate B W) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 1 ≤ m ∧ m ≠ 1 ∧ m ≠ 2 ∧ (∃ k, 1 ≤ k ∧ T^[k] m = m) ∧
      ∀ t, m ≤ T^[t] m) :
    ∑ m ∈ M, ((Function.minimalPeriod T m : ℝ) * log 2 -
        oddCount (Function.minimalPeriod T m) m * log 3) ≤ W := by
  have hdisj : Set.PairwiseDisjoint (↑M) (fun m => cycleOddPts m (Function.minimalPeriod T m)) := by
    intro m₁ h₁ m₂ h₂ hne
    obtain ⟨-, -, -, ⟨k₁, hk₁, hper₁⟩, hmin₁⟩ := hM m₁ (Finset.mem_coe.1 h₁)
    obtain ⟨-, -, -, ⟨k₂, hk₂, hper₂⟩, hmin₂⟩ := hM m₂ (Finset.mem_coe.1 h₂)
    exact cycleOddPts_disjoint hk₁ hper₁ hmin₁ hk₂ hper₂ hmin₂ hne
  calc ∑ m ∈ M, ((Function.minimalPeriod T m : ℝ) * log 2 -
          oddCount (Function.minimalPeriod T m) m * log 3)
      ≤ ∑ m ∈ M, ∑ x ∈ cycleOddPts m (Function.minimalPeriod T m), (1 : ℝ) / (3 * (x : ℝ)) :=
        Finset.sum_le_sum (fun m hm => cycle_gap_le_sum_cycleOddPts (hM m hm).1)
    _ = ∑ x ∈ M.biUnion (fun m => cycleOddPts m (Function.minimalPeriod T m)),
          (1 : ℝ) / (3 * (x : ℝ)) := (Finset.sum_biUnion hdisj).symm
    _ ≤ W := by
      apply hC
      intro x hx
      obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨hm1, hmne1, hmne2, ⟨k, hk, hper⟩, -⟩ := hM m hm
      exact cycleOddPts_certified hB hm1 hk hper hmne1 hmne2 _ x hxm

/-- 求和形式配上 W < ln 2：Σ_Γ (S_Γ·ln2 − R_Γ·ln3) < ln 2。 -/
theorem cycles_gap_sum_lt_log_two {B : ℕ} {W : ℝ} (hB : BarinaVerified B)
    (hC : GapSumCertificate B W) (hW : W < log 2) (M : Finset ℕ)
    (hM : ∀ m ∈ M, 1 ≤ m ∧ m ≠ 1 ∧ m ≠ 2 ∧ (∃ k, 1 ≤ k ∧ T^[k] m = m) ∧
      ∀ t, m ≤ T^[t] m) :
    ∑ m ∈ M, ((Function.minimalPeriod T m : ℝ) * log 2 -
        oddCount (Function.minimalPeriod T m) m * log 3) < log 2 :=
  (cycles_gap_sum_le_of_certificate hB hC M hM).trans_lt hW

/-- **最终结论**：Bařina + 证书（W < ln 2）⇒ 每个非平凡循环按最小周期 S 满足 S = ⌈R·log₂3⌉。
因此每个 R 至多只有一个可能的 S。 -/
theorem minimal_cycle_S_eq_ceil {B n k : ℕ} {W : ℝ} (hB : BarinaVerified B)
    (hC : GapSumCertificate B W) (hW : W < log 2) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hper : T^[k] n = n) (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    (Function.minimalPeriod T n : ℤ) =
      ⌈(oddCount (Function.minimalPeriod T n) n : ℝ) * logb 2 3⌉ :=
  cycle_S_eq_ceil hn (one_le_minimalPeriod hk hper) Function.iterate_minimalPeriod
    ((cycle_gap_le_of_certificate hB hC hn hk hper hn1 hn2).trans_lt hW)

end Collatz
