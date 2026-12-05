import CollatzLean.OpenGoals

/-!
# G3 的拆分：G3.0 – G3.3

记 xₖ = Tᵏ(n)，Rₖ = `oddCount k n`（前 k 步奇数步个数），ρ = ln2/ln3 = log₃2，
Hₖ = Rₖ·ln3 − k·ln2（`Hdev k n`，T 映射版本的「对数偏差」）。

* **G3.0**（已证）：发散（无界）轨道上的值两两不同（`orbit_injective_of_unbounded`），
  且趋于无穷（`orbit_tendsto_of_unbounded`）。
* **G3.3**（已证）：
  - 对任何轨道，ln xₖ ≤ ln n + Hₖ + Eₖ，Eₖ = Σ_{i<k, xᵢ 奇} 1/(3xᵢ)（`orbit_log_le`）。
  - 发散轨道上奇数值两两不同，按重排不等式 Eₖ ≤ (1/3)·Σ_{j<k} 1/(2j+1)
    ≤ (1/3)(1 + ½·ln(2k+1))（`G33_error`）。
  - 发散轨道有无穷多个「记录下标」i 使 xᵢ > i（`exists_record`），由此
    lim sup Hₖ / ln k ≥ 5/6（`G33_limsup`：对任何 c < 5/6，Hₖ > c·ln k 无穷多次）。
* **G3.1**（未证，`G31`）：对所有轨道 lim sup Rₖ/k ≤ ρ。
* **G3.2**（未证，`G32`）：Rₖ/k → ρ 的轨道满足 lim sup Hₖ / ln k < 5/6。
* **G3.2′**（未证，`G32'`）：同样的界对所有轨道成立（不加 Rₖ/k → ρ 的前提）。

已证明的归约：
* `G3_of_G32'`、`G32'_of_G3`、`G3_iff_G32'`：**G3 ⇔ G3.2′**。
* `G3_of_G31_G32`、`G31_of_G3`、`G3_iff_G31_G32`：**G3 ⇔ G3.1 ∧ G3.2**。
  （发散轨道上 G3.3 已给出 Rₖ/k ≥ ρ − o(1)（`ratio_lower`），G3.1 补上界后 Rₖ/k → ρ，
  于是 G3.2 适用，与 G3.3 矛盾。）
* G3.1 在逻辑上是多余的：G3.2′ 单独就 ⇔ G3；G3.1 只是把 G3.2 的适用范围缩小到
  Rₖ/k → ρ 的轨道。
-/

namespace Collatz

/-! ## 定义 -/

/-- ρ = ln2 / ln3 = log₃2。 -/
noncomputable def logRatio : ℝ := Real.log 2 / Real.log 3

/-- Hₖ = Rₖ·ln3 − k·ln2。 -/
noncomputable def Hdev (k n : ℕ) : ℝ := (oddCount k n : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2

/-- 第 i 步的误差项：奇数步为 1/(3xᵢ)，偶数步为 0（写成 b/(3ᵇ·xᵢ)，b = xᵢ mod 2）。 -/
noncomputable def errTerm (n i : ℕ) : ℝ :=
  ((T^[i] n % 2 : ℕ) : ℝ) / ((3 : ℝ) ^ (T^[i] n % 2) * (T^[i] n : ℝ))

/-- 奇数倒数的部分和 Σ_{j<m} 1/(2j+1)。 -/
noncomputable def OH (m : ℕ) : ℝ := ∑ j ∈ Finset.range m, 1 / (2 * (j : ℝ) + 1)

/-- **G3.1**：对所有正整数轨道 lim sup Rₖ/k ≤ ρ。 -/
def G31 : Prop :=
  ∀ n, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k, K ≤ k →
    (oddCount k n : ℝ) ≤ (logRatio + ε) * k

/-- **G3.2**：奇数步比例收敛到 ρ 的轨道满足 lim sup Hₖ / ln k < 5/6。 -/
def G32 : Prop :=
  ∀ n, 1 ≤ n →
    (∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k, K ≤ k → |(oddCount k n : ℝ) - logRatio * k| ≤ ε * k) →
    ∃ c : ℝ, c < 5 / 6 ∧ ∃ K : ℕ, ∀ k, K ≤ k → Hdev k n ≤ c * Real.log k

/-- **G3.2′**：对所有正整数轨道 lim sup Hₖ / ln k < 5/6。 -/
def G32' : Prop :=
  ∀ n, 1 ≤ n → ∃ c : ℝ, c < 5 / 6 ∧ ∃ K : ℕ, ∀ k, K ≤ k → Hdev k n ≤ c * Real.log k

/-! ## 基本恒等式 -/

theorem logRatio_mul : logRatio * Real.log 3 = Real.log 2 := by
  have hL : Real.log 3 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
  unfold logRatio
  field_simp

/-- Hₖ = (Rₖ − ρk)·ln3。 -/
theorem Hdev_eq (k n : ℕ) : Hdev k n = ((oddCount k n : ℝ) - logRatio * k) * Real.log 3 := by
  unfold Hdev
  linear_combination (k : ℝ) * logRatio_mul

/-! ## G3.0：发散轨道互不重复，且趋于无穷 -/

theorem orbit_shift {n i j : ℕ} (hij : i < j) (h : T^[i] n = T^[j] n) :
    ∀ k, i ≤ k → T^[k + (j - i)] n = T^[k] n := by
  intro k hk
  have e1 : k + (j - i) = (k - i) + j := by omega
  calc T^[k + (j - i)] n = T^[(k - i) + j] n := by rw [e1]
    _ = T^[k - i] (T^[j] n) := Function.iterate_add_apply _ _ _ _
    _ = T^[k - i] (T^[i] n) := by rw [h]
    _ = T^[(k - i) + i] n := (Function.iterate_add_apply _ _ _ _).symm
    _ = T^[k] n := by rw [Nat.sub_add_cancel hk]

theorem orbit_mem_prefix {n i j : ℕ} (hij : i < j) (h : T^[i] n = T^[j] n) :
    ∀ k, ∃ m < j, T^[k] n = T^[m] n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < j
    · exact ⟨k, hk, rfl⟩
    · obtain ⟨m, hm, hmk⟩ := ih (k - (j - i)) (by omega)
      refine ⟨m, hm, ?_⟩
      have e : k = k - (j - i) + (j - i) := by omega
      rw [e, orbit_shift hij h (k - (j - i)) (by omega)]
      exact hmk

/-- 轨道上出现重复值 ⇒ 轨道有界。 -/
theorem bounded_of_repeat {n i j : ℕ} (hij : i < j) (h : T^[i] n = T^[j] n) :
    ∃ B, ∀ k, T^[k] n ≤ B := by
  refine ⟨∑ m ∈ Finset.range j, T^[m] n, fun k => ?_⟩
  obtain ⟨m, hm, hk⟩ := orbit_mem_prefix hij h k
  rw [hk]
  exact Finset.single_le_sum (f := fun m => T^[m] n) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hm)

/-- **G3.0（i）**：无界轨道上的值两两不同。 -/
theorem orbit_injective_of_unbounded {n : ℕ} (hu : ¬ ∃ B, ∀ k, T^[k] n ≤ B) :
    Function.Injective (fun i => T^[i] n) := by
  intro i j hij
  have hij' : T^[i] n = T^[j] n := hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hu (bounded_of_repeat h hij')
  · exact hu (bounded_of_repeat h hij'.symm)

/-- **G3.0（ii）**：无界轨道趋于无穷。 -/
theorem orbit_tendsto_of_unbounded {n : ℕ} (hu : ¬ ∃ B, ∀ k, T^[k] n ≤ B) (B : ℕ) :
    ∃ K, ∀ k, K ≤ k → B < T^[k] n := by
  have hinj := orbit_injective_of_unbounded hu
  have hfin : Set.Finite {k | T^[k] n ≤ B} := (Set.finite_Iic B).preimage hinj.injOn
  obtain ⟨K, hK⟩ := hfin.bddAbove
  refine ⟨K + 1, fun k hk => ?_⟩
  by_contra hle
  push_neg at hle
  have hmem : k ∈ {k | T^[k] n ≤ B} := hle
  have : k ≤ K := hK hmem
  omega

/-! ## G3.3（一）：对数恒等式与误差项 -/

/-- ln(a + e) ≤ ln a + e/a。 -/
theorem log_add_le {a e : ℝ} (ha : 0 < a) (he : 0 ≤ e) :
    Real.log (a + e) ≤ Real.log a + e / a := by
  have hae : 0 < a + e := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hae ha)
  rw [Real.log_div hae.ne' ha.ne'] at h1
  have h2 : (a + e) / a - 1 = e / a := by
    rw [add_div, div_self ha.ne']; ring
  linarith

/-- 对任何轨道：ln xₖ ≤ ln n + Hₖ + Σ_{i<k} errTerm。 -/
theorem orbit_log_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Real.log (T^[k] n) ≤ Real.log n + Hdev k n + ∑ i ∈ Finset.range k, errTerm n i := by
  induction k with
  | zero => simp [Hdev, oddCount]
  | succ k ih =>
    have hxk1 : (1 : ℝ) ≤ (T^[k] n : ℝ) := by exact_mod_cast T_iter_pos hn k
    have hx'1 : (1 : ℝ) ≤ (T^[k + 1] n : ℝ) := by exact_mod_cast T_iter_pos hn (k + 1)
    have hxk : (0 : ℝ) < (T^[k] n : ℝ) := by linarith
    have hx' : (0 : ℝ) < (T^[k + 1] n : ℝ) := by linarith
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (T^[k] n % 2) := by positivity
    have h2 : (2 : ℝ) * (T^[k + 1] n : ℝ) =
        (3 : ℝ) ^ (T^[k] n % 2) * (T^[k] n : ℝ) + ((T^[k] n % 2 : ℕ) : ℝ) := by
      rw [Function.iterate_succ_apply']
      exact_mod_cast two_mul_T (T^[k] n)
    have hle := log_add_le (mul_pos h3 hxk) (Nat.cast_nonneg (T^[k] n % 2))
    rw [← h2, Real.log_mul two_ne_zero hx'.ne', Real.log_mul h3.ne' hxk.ne',
      Real.log_pow] at hle
    have hH : Hdev (k + 1) n = Hdev k n + ((T^[k] n % 2 : ℕ) : ℝ) * Real.log 3 - Real.log 2 := by
      unfold Hdev
      rw [oddCount]
      push_cast
      ring
    have herr : errTerm n k =
        ((T^[k] n % 2 : ℕ) : ℝ) / ((3 : ℝ) ^ (T^[k] n % 2) * (T^[k] n : ℝ)) := rfl
    rw [Finset.sum_range_succ, hH, herr]
    linarith

/-! ## G3.3（二）：奇数倒数和的上界（重排不等式） -/

theorem OH_succ (m : ℕ) : OH (m + 1) = OH m + 1 / (2 * (m : ℝ) + 1) := by
  unfold OH
  rw [Finset.sum_range_succ]

theorem OH_mono {m k : ℕ} (h : m ≤ k) : OH m ≤ OH k := by
  unfold OH
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun j _ _ => by positivity)

/-- Σ_{j≤m} 1/(2j+1) ≤ 1 + ½·ln(2m+1)。 -/
theorem OH_succ_le (m : ℕ) : OH (m + 1) ≤ 1 + 1 / 2 * Real.log (2 * m + 1) := by
  induction m with
  | zero => norm_num [OH]
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have ha : (0 : ℝ) < 2 * m + 1 := by linarith
    have hb : (0 : ℝ) < 2 * m + 3 := by linarith
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div, one_sub_div hb.ne'] at hlog
    have hfrac : (2 * (m : ℝ) + 3 - (2 * m + 1)) / (2 * m + 3) = 2 * (1 / (2 * m + 3)) := by
      ring
    rw [hfrac] at hlog
    rw [OH_succ (m + 1)]
    push_cast
    have e : 2 * ((m : ℝ) + 1) + 1 = 2 * m + 3 := by ring
    rw [e]
    linarith

theorem OH_le (m : ℕ) : OH m ≤ 1 + 1 / 2 * Real.log (2 * m + 1) := by
  rcases m with _ | m
  · norm_num [OH]
  · have h := OH_succ_le m
    have : Real.log (2 * (m : ℝ) + 1) ≤ Real.log (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
      exact Real.log_le_log (by positivity) (by push_cast; linarith)
    linarith

/-- 重排不等式：互不相同的奇数 y 的倒数和 ≤ Σ_{j<|s|} 1/(2j+1)。 -/
theorem sum_inv_odd_le (s : Finset ℕ) :
    (∀ y ∈ s, y % 2 = 1) → ∑ y ∈ s, 1 / (y : ℝ) ≤ OH s.card := by
  induction s using Finset.induction_on_max with
  | empty => intro _; simp [OH]
  | insert a s ha ih =>
    intro hs
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hodd : a % 2 = 1 := hs a (Finset.mem_insert_self a s)
    have ih' := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    have hcard : s.card ≤ a / 2 := by
      have := Finset.card_le_card_of_injOn (fun y => y / 2) (s := s) (t := Finset.range (a / 2))
        (fun y hy => by
          have hy' : y ∈ s := Finset.mem_coe.mp hy
          have hy1 : y % 2 = 1 := hs y (Finset.mem_insert_of_mem hy')
          have hya : y < a := ha y hy'
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
        (fun y1 hy1 y2 hy2 h => by
          have h1 : y1 % 2 = 1 := hs y1 (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy1))
          have h2 : y2 % 2 = 1 := hs y2 (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy2))
          have h' : y1 / 2 = y2 / 2 := h
          omega)
      simpa using this
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, OH_succ]
    have hle : (2 * (s.card : ℝ) + 1) ≤ (a : ℝ) := by
      have : 2 * s.card + 1 ≤ a := by omega
      exact_mod_cast this
    have hpos : (0 : ℝ) < 2 * (s.card : ℝ) + 1 := by positivity
    have := one_div_le_one_div_of_le hpos hle
    linarith

/-- 轨道互不重复时：Σ_{i<k} errTerm ≤ (1/3)·Σ_{j<k} 1/(2j+1)。 -/
theorem err_sum_le {n : ℕ} (hinj : Function.Injective (fun i => T^[i] n)) (k : ℕ) :
    ∑ i ∈ Finset.range k, errTerm n i ≤ 1 / 3 * OH k := by
  have hterm : ∀ i ∈ Finset.range k, errTerm n i =
      if T^[i] n % 2 = 1 then 1 / 3 * (1 / (T^[i] n : ℝ)) else 0 := by
    intro i _
    unfold errTerm
    rcases Nat.mod_two_eq_zero_or_one (T^[i] n) with h | h
    · rw [h, if_neg (by norm_num : (0 : ℕ) ≠ 1)]; simp
    · rw [h, if_pos (rfl : (1 : ℕ) = 1)]; push_cast; ring
  have hEq : ∑ i ∈ Finset.range k, errTerm n i =
      ∑ i ∈ (Finset.range k).filter (fun i => T^[i] n % 2 = 1), 1 / 3 * (1 / (T^[i] n : ℝ)) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl hterm
  rw [hEq, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  set F := (Finset.range k).filter (fun i => T^[i] n % 2 = 1) with hF
  have himg : ∑ y ∈ F.image (fun i => T^[i] n), 1 / (y : ℝ) = ∑ i ∈ F, 1 / (T^[i] n : ℝ) :=
    Finset.sum_image (fun a _ b _ h => hinj h)
  have hodd : ∀ y ∈ F.image (fun i => T^[i] n), y % 2 = 1 := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hi).2
  have hcard : (F.image (fun i => T^[i] n)).card ≤ k :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (Finset.card_range k).le)
  rw [← himg]
  exact (sum_inv_odd_le _ hodd).trans (OH_mono hcard)

/-- **G3.3（累积误差的对数上界）**：发散轨道上
ln xₖ ≤ ln n + Hₖ + (1/3)(1 + ½·ln(2k+1))，即 Eₖ ≤ (1/6)·ln k + O(1)。 -/
theorem G33_error {n : ℕ} (hn : 1 ≤ n) (hu : ¬ ∃ B, ∀ k, T^[k] n ≤ B) (k : ℕ) :
    Real.log (T^[k] n) ≤
      Real.log n + Hdev k n + 1 / 3 * (1 + 1 / 2 * Real.log (2 * k + 1)) := by
  have h1 := orbit_log_le hn k
  have h2 := err_sum_le (orbit_injective_of_unbounded hu) k
  have h3 := OH_le k
  linarith

/-! ## G3.3（三）：记录下标与偏差下界 -/

/-- 发散轨道有无穷多个下标 i 使 xᵢ > i。 -/
theorem exists_record {n : ℕ} (hn : 1 ≤ n) (hu : ¬ ∃ B, ∀ k, T^[k] n ≤ B) (K : ℕ) :
    ∃ i, K ≤ i ∧ i < T^[i] n := by
  have hinj := orbit_injective_of_unbounded hu
  by_contra hcon
  push_neg at hcon
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ m ∈ Finset.range K, T^[m] n := ⟨_, rfl⟩
  have hbound : ∀ i, i ≤ M + K → T^[i] n ≤ M + K := by
    intro i hi
    by_cases hiK : i < K
    · have : T^[i] n ≤ ∑ m ∈ Finset.range K, T^[m] n :=
        Finset.single_le_sum (f := fun m => T^[m] n) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hiK)
      omega
    · have := hcon i (by omega)
      omega
  have hcard := Finset.card_le_card_of_injOn (fun i => T^[i] n)
    (s := Finset.range (M + K + 1)) (t := Finset.Icc 1 (M + K))
    (fun i hi => by
      have hi' : i < M + K + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨T_iter_pos hn i, hbound i (by omega)⟩))
    (fun a _ b _ h => hinj h)
  simp only [Finset.card_range, Nat.card_Icc] at hcard
  omega

/-- **G3.3（偏差下界）**：发散轨道上 lim sup Hₖ / ln k ≥ 5/6，
即对任何 c < 5/6，Hₖ > c·ln k 对无穷多个 k 成立。 -/
theorem G33_limsup {n : ℕ} (hn : 1 ≤ n) (hu : ¬ ∃ B, ∀ k, T^[k] n ≤ B)
    {c : ℝ} (hc : c < 5 / 6) (K : ℕ) : ∃ k, K ≤ k ∧ c * Real.log k < Hdev k n := by
  have hd : (0 : ℝ) < 5 / 6 - c := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.log n + 1 / 3 + Real.log 3 / 6 := ⟨_, rfl⟩
  obtain ⟨i, hi, hrec⟩ := exists_record hn hu (max K (⌈Real.exp (A / (5 / 6 - c))⌉₊ + 1))
  refine ⟨i, le_trans (le_max_left _ _) hi, ?_⟩
  have hiN : ⌈Real.exp (A / (5 / 6 - c))⌉₊ + 1 ≤ i := le_trans (le_max_right _ _) hi
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have hipos : (0 : ℝ) < i := by linarith
  have hexp : Real.exp (A / (5 / 6 - c)) < i := by
    have h1 := Nat.le_ceil (Real.exp (A / (5 / 6 - c)))
    have h2 : ((⌈Real.exp (A / (5 / 6 - c))⌉₊ + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hiN
    push_cast at h2
    linarith
  have hlogi : A / (5 / 6 - c) < Real.log i := by
    have := Real.log_lt_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have hbig : A < Real.log i * (5 / 6 - c) := (div_lt_iff₀ hd).mp hlogi
  have hexpand : Real.log i * (5 / 6 - c) = 5 / 6 * Real.log i - c * Real.log i := by ring
  rw [hexpand] at hbig
  have herr := G33_error hn hu i
  have hx : (i : ℝ) < (T^[i] n : ℝ) := by exact_mod_cast hrec
  have hlogx : Real.log i < Real.log (T^[i] n) := Real.log_lt_log hipos hx
  have h3 : Real.log (2 * (i : ℝ) + 1) ≤ Real.log 3 + Real.log i := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hipos.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  linarith

/-! ## 归约：G3 ⇔ G3.2′，G3 ⇔ G3.1 ∧ G3.2 -/

/-- **G3.2′ ⇒ G3**。 -/
theorem G3_of_G32' (h : G32') : G3 := by
  intro n hn
  by_contra hu
  obtain ⟨c, hc, K, hK⟩ := h n hn
  obtain ⟨k, hk, hlt⟩ := G33_limsup hn hu hc K
  linarith [hK k hk]

/-- ln k ≤ ε·k 对充分大的 k 成立。 -/
theorem log_le_eps_mul (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → Real.log k ≤ ε * k := by
  have h := Real.isLittleO_log_id_atTop.bound hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  simp only [Real.norm_eq_abs, id_eq] at h1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_of_nonneg hk0] at h1
  exact (le_abs_self _).trans h1

/-- 发散轨道上 Rₖ ≥ ρk − εk 对充分大的 k 成立（由 G3.3 的误差上界）。 -/
theorem ratio_lower {n : ℕ} (hn : 1 ≤ n) (hu : ¬ ∃ B, ∀ k, T^[k] n ≤ B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k, K ≤ k → logRatio * k - ε * k ≤ (oddCount k n : ℝ) := by
  have hL : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hεL : 0 < ε * Real.log 3 := mul_pos hε hL
  obtain ⟨N1, hN1⟩ := log_le_eps_mul (ε * Real.log 3) hεL
  obtain ⟨N2, hN2⟩ := Archimedean.arch (Real.log n + 1 / 3 + Real.log 3 / 6) (half_pos hεL)
  rw [nsmul_eq_mul] at hN2
  refine ⟨max 1 (max N1 N2), fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hkN1 : N1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkN2 : N2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < k := by linarith
  have hN2k : (N2 : ℝ) ≤ k := by exact_mod_cast hkN2
  have herr := G33_error hn hu k
  have hx0 : 0 ≤ Real.log (T^[k] n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast T_iter_pos hn k)
  have h3 : Real.log (2 * (k : ℝ) + 1) ≤ Real.log 3 + Real.log k := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hkpos.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hlogk := hN1 k hkN1
  have hB : (N2 : ℝ) * (ε * Real.log 3 / 2) ≤ k * (ε * Real.log 3 / 2) :=
    mul_le_mul_of_nonneg_right hN2k (by positivity)
  have hprod : 0 ≤ ε * k * Real.log 3 := by positivity
  have hHeq := Hdev_eq k n
  have hlow : (-(ε * k)) * Real.log 3 ≤ ((oddCount k n : ℝ) - logRatio * k) * Real.log 3 := by
    rw [← hHeq]
    linarith
  have := le_of_mul_le_mul_right hlow hL
  linarith

/-- **G3.1 ∧ G3.2 ⇒ G3**。 -/
theorem G3_of_G31_G32 (h1 : G31) (h2 : G32) : G3 := by
  intro n hn
  by_contra hu
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k, K ≤ k →
      |(oddCount k n : ℝ) - logRatio * k| ≤ ε * k := by
    intro ε hε
    obtain ⟨K1, hK1⟩ := h1 n hn ε hε
    obtain ⟨K2, hK2⟩ := ratio_lower hn hu ε hε
    refine ⟨max K1 K2, fun k hk => abs_le.mpr ⟨?_, ?_⟩⟩
    · have := hK2 k (le_trans (le_max_right _ _) hk)
      linarith
    · have := hK1 k (le_trans (le_max_left _ _) hk)
      linarith
  obtain ⟨c, hc, K, hK⟩ := h2 n hn hconv
  obtain ⟨k, hk, hlt⟩ := G33_limsup hn hu hc K
  linarith [hK k hk]

/-- 有界轨道（xₖ ≤ B）上 Hₖ ≤ ln B。 -/
theorem Hdev_le_of_bounded {n B : ℕ} (hn : 1 ≤ n) (hB : ∀ k, T^[k] n ≤ B) (k : ℕ) :
    Hdev k n ≤ Real.log B := by
  have hB1 : 1 ≤ B := le_trans hn (by simpa using hB 0)
  have e := k_step n k
  have h1 : 3 ^ oddCount k n ≤ 2 ^ k * B := by
    calc 3 ^ oddCount k n = 3 ^ oddCount k n * 1 := (Nat.mul_one _).symm
      _ ≤ 3 ^ oddCount k n * n := Nat.mul_le_mul_left _ hn
      _ ≤ 3 ^ oddCount k n * n + rem k n := Nat.le_add_right _ _
      _ = 2 ^ k * T^[k] n := e.symm
      _ ≤ 2 ^ k * B := Nat.mul_le_mul_left _ (hB k)
  have h2 : (3 : ℝ) ^ oddCount k n ≤ (2 : ℝ) ^ k * B := by exact_mod_cast h1
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB1
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul h2k.ne' hBpos.ne', Real.log_pow] at h3
  unfold Hdev
  linarith

/-- **G3 ⇒ G3.2′**（有界轨道上 Hₖ 有界，取 c = 1/2）。 -/
theorem G32'_of_G3 (h : G3) : G32' := by
  intro n hn
  obtain ⟨B, hB⟩ := h n hn
  have hB1 : 1 ≤ B := le_trans hn (by simpa using hB 0)
  refine ⟨1 / 2, by norm_num, B * B, fun k hk => ?_⟩
  have hH := Hdev_le_of_bounded hn hB k
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB1
  have hkr : ((B * B : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at hkr
  have hlog := Real.log_le_log (by positivity) hkr
  rw [Real.log_mul hBpos.ne' hBpos.ne'] at hlog
  linarith

/-- **G3 ⇒ G3.1**。 -/
theorem G31_of_G3 (h : G3) : G31 := by
  intro n hn ε hε
  obtain ⟨B, hB⟩ := h n hn
  have hL : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := Archimedean.arch (Real.log B / Real.log 3) hε
  rw [nsmul_eq_mul] at hN
  refine ⟨N, fun k hk => ?_⟩
  have hH := Hdev_le_of_bounded hn hB k
  rw [Hdev_eq] at hH
  have hNk : (N : ℝ) * ε ≤ k * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hε.le
  have h2 : (oddCount k n : ℝ) - logRatio * k ≤ Real.log B / Real.log 3 := by
    rw [le_div_iff₀ hL]
    exact hH
  linarith

/-- G3.2′ ⇒ G3.2（G3.2 只是 G3.2′ 限制在 Rₖ/k → ρ 的轨道上）。 -/
theorem G32_of_G32' (h : G32') : G32 := by
  intro n hn _
  exact h n hn

/-- **G3 ⇔ G3.2′**。 -/
theorem G3_iff_G32' : G3 ↔ G32' := ⟨G32'_of_G3, G3_of_G32'⟩

/-- **G3 ⇔ G3.1 ∧ G3.2**。 -/
theorem G3_iff_G31_G32 : G3 ↔ G31 ∧ G32 :=
  ⟨fun h => ⟨G31_of_G3 h, G32_of_G32' (G32'_of_G3 h)⟩, fun h => G3_of_G31_G32 h.1 h.2⟩

end Collatz
