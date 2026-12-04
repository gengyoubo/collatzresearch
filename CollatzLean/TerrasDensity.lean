import CollatzLean.Structure
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Terras 定理：几乎所有正整数都有有限停时

`StopsBelow n`（存在 k ≥ 1 使 Tᵏ(n) < n）的自然密度为 1：

  #{n < N : StopsBelow n} / N → 1。

证明（Terras 1976 / Everett 1977 的思路）：

1. **权重和**（`sum_wt`）：令 wt k r = 3^{jₖ(r)}·2^{k−jₖ(r)}，则 Σ_{r<2ᵏ} wt k r = 5ᵏ。
   由 Terras 引理，r 与 r + 2ᵏ 前 k 步奇偶相同，第 k 步奇偶相反，所以每升一层权重和乘以 3 + 2。
2. **坏余数很少**（`bad_card`）：坏余数指 3^{jₖ(r)} ≥ 2ᵏ。这时 5jₖ ≥ 3k，所以 wt⁵ ≥ 108ᵏ，
   于是 (#坏)⁵·108ᵏ ≤ 3125ᵏ，坏余数所占比例 ≤ (3125/3456)^{k/5} → 0（`bad_frac_tendsto`）。
3. **好余数类中的大数都会下降**（`stops_of_good`）：n mod 2ᵏ = r 为好余数且 n > c(r) 时，
   2ᵏ·Tᵏ(n) = 3^{jₖ}·n + c < 2ᵏ·n。
4. **计数**（`terras_density`）：不下降的 n < N 至多 C + 1 + #坏·(N/2ᵏ + 1) 个。

这是"几乎所有"层面的真定理；要从"几乎所有"推到"所有"就是考拉兹猜想本身。
-/

namespace Collatz

open Filter Finset
open scoped Topology

/-! ## 1. 权重和 -/

/-- 权重 wt k n = 3^{jₖ}·2^{k−jₖ}。 -/
def wt (k n : ℕ) : ℕ := 3 ^ oddCount k n * 2 ^ (k - oddCount k n)

theorem wt_succ (k n : ℕ) :
    wt (k + 1) n = wt k n * (if T^[k] n % 2 = 1 then 3 else 2) := by
  have hle := oddCount_le n k
  unfold wt
  rw [oddCount]
  rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with h | h
  · rw [h, if_neg (by norm_num), Nat.add_zero, show k + 1 - oddCount k n = (k - oddCount k n) + 1 by omega,
      pow_succ]
    ring
  · rw [h, if_pos rfl, show k + 1 - (oddCount k n + 1) = k - oddCount k n by omega, pow_succ]
    ring

/-- r 与 r + 2ᵏ：前 k 步奇偶相同，所以 jₖ 相同。 -/
theorem oddCount_add_two_pow (k r : ℕ) : oddCount k (r + 2 ^ k) = oddCount k r := by
  have h := (oddCount_rem_congr (a := r + 2 ^ k * 1) (b := r) (k := k)
    (fun i hi => terras_parity r 1 k i hi)).1
  simpa using h

/-- 第 k 步：r + 2ᵏ 与 r 奇偶相反。 -/
theorem parity_add_two_pow (k r : ℕ) : T^[k] (r + 2 ^ k) % 2 ≠ T^[k] r % 2 := by
  have h := T_iter_add r 1 k 0
  simp only [Nat.add_zero, pow_zero, one_mul, mul_one] at h
  rw [h]
  have hodd : 3 ^ oddCount k r % 2 = 1 := Nat.pow_mod 3 _ 2 ▸ by simp
  omega

theorem wt_pair (k r : ℕ) : wt (k + 1) r + wt (k + 1) (r + 2 ^ k) = 5 * wt k r := by
  rw [wt_succ, wt_succ]
  have hw : wt k (r + 2 ^ k) = wt k r := by unfold wt; rw [oddCount_add_two_pow]
  rw [hw]
  have hp := parity_add_two_pow k r
  rcases Nat.mod_two_eq_zero_or_one (T^[k] r) with h | h
  · have h' : T^[k] (r + 2 ^ k) % 2 = 1 := by omega
    rw [h, h', if_neg (by norm_num), if_pos rfl]; ring
  · have h' : T^[k] (r + 2 ^ k) % 2 = 0 := by omega
    rw [h, h', if_pos rfl, if_neg (by norm_num)]; ring

/-- **权重和**：Σ_{r<2ᵏ} 3^{jₖ(r)}·2^{k−jₖ(r)} = 5ᵏ。 -/
theorem sum_wt (k : ℕ) : ∑ r ∈ range (2 ^ k), wt k r = 5 ^ k := by
  induction k with
  | zero => simp [wt, oddCount]
  | succ k ih =>
    rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, sum_range_add, pow_succ, ← ih, mul_comm,
      mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [add_comm (2 ^ k) r, wt_pair]

/-! ## 2. 坏余数很少 -/

/-- 坏余数：r < 2ᵏ 且 3^{jₖ(r)} ≥ 2ᵏ。 -/
def badSet (k : ℕ) : Finset ℕ := (range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ oddCount k r)

/-- 坏余数的权重 ≥ 108^{k/5}：wt⁵ ≥ 108ᵏ。 -/
theorem bad_wt {k r : ℕ} (h : 2 ^ k ≤ 3 ^ oddCount k r) : 108 ^ k ≤ wt k r ^ 5 := by
  set j := oddCount k r with hj
  have hjk : j ≤ k := oddCount_le r k
  -- 5j ≥ 3k
  have h35 : 3 * k ≤ 5 * j := by
    by_contra hlt
    push Not at hlt
    have h1 : 3 ^ (5 * j) < 3 ^ (3 * k) := Nat.pow_lt_pow_right (by norm_num) hlt
    have h2 : 3 ^ (3 * k) ≤ 2 ^ (5 * k) := by
      rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) k
    have h3 : (3 ^ j) ^ 5 < (2 ^ k) ^ 5 := by
      rw [← pow_mul, ← pow_mul, mul_comm j, mul_comm k]; omega
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (5 : ℕ) ≠ 0)).1 h3
    omega
  set m := 5 * j - 3 * k
  have e1 : 5 * j = 3 * k + m := by omega
  have e2 : 5 * (k - j) + m = 2 * k := by omega
  unfold wt
  rw [← hj, mul_pow, ← pow_mul, ← pow_mul, mul_comm j 5, mul_comm (k - j) 5, e1, pow_add]
  have h108 : 108 ^ k = 3 ^ (3 * k) * (2 ^ (5 * (k - j)) * 2 ^ m) := by
    rw [← pow_add, e2, pow_mul, pow_mul, ← mul_pow]
    norm_num
  rw [h108]
  have h32 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
  calc 3 ^ (3 * k) * (2 ^ (5 * (k - j)) * 2 ^ m)
      ≤ 3 ^ (3 * k) * (2 ^ (5 * (k - j)) * 3 ^ m) := by gcongr
    _ = 3 ^ (3 * k) * 3 ^ m * 2 ^ (5 * (k - j)) := by ring

/-- (#坏)⁵·108ᵏ ≤ 3125ᵏ。 -/
theorem bad_card (k : ℕ) : (badSet k).card ^ 5 * 108 ^ k ≤ 3125 ^ k := by
  rcases (badSet k).eq_empty_or_nonempty with he | hne
  · simp [he]
  obtain ⟨r0, hr0, hmin⟩ := (badSet k).exists_min_image (wt k) hne
  have hsum : ∑ r ∈ badSet k, wt k r ≤ 5 ^ k := by
    rw [← sum_wt k]
    exact sum_le_sum_of_subset (filter_subset _ _)
  have hlow : (badSet k).card * wt k r0 ≤ ∑ r ∈ badSet k, wt k r := by
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hmin
  have hr0' : 108 ^ k ≤ wt k r0 ^ 5 := bad_wt (mem_filter.1 hr0).2
  calc (badSet k).card ^ 5 * 108 ^ k
      ≤ (badSet k).card ^ 5 * wt k r0 ^ 5 := by gcongr
    _ = ((badSet k).card * wt k r0) ^ 5 := by ring
    _ ≤ (5 ^ k) ^ 5 := by gcongr; exact hlow.trans hsum
    _ = 3125 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- 坏余数所占比例 → 0。 -/
theorem bad_frac_tendsto :
    Tendsto (fun k => ((badSet k).card : ℝ) / 2 ^ k) atTop (𝓝 0) := by
  have hbound (k : ℕ) : (((badSet k).card : ℝ) / 2 ^ k) ^ 5 ≤ (3125 / 3456 : ℝ) ^ k := by
    have h := bad_card k
    have hR : ((badSet k).card : ℝ) ^ 5 * 108 ^ k ≤ 3125 ^ k := by exact_mod_cast h
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity), ← pow_mul,
      mul_comm k 5, pow_mul, show (3456 : ℝ) = 108 * 32 by norm_num, mul_pow]
    norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 32) k]
  have h5 : Tendsto (fun k : ℕ => (3125 / 3456 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun k => lt_of_lt_of_le ha (by positivity), ?_⟩
  intro ε hε
  filter_upwards [h5.eventually (gt_mem_nhds (pow_pos hε 5))] with k hk
  by_contra hge
  push Not at hge
  have := pow_le_pow_left₀ hε.le hge 5
  linarith [hbound k]

/-! ## 3. 好余数类中的大数都会下降 -/

theorem stops_of_good {k n : ℕ} (hk : 1 ≤ k) (hgood : 3 ^ oddCount k (n % 2 ^ k) < 2 ^ k)
    (hbig : rem k (n % 2 ^ k) < n) : StopsBelow n := by
  set r := n % 2 ^ k
  have hn : n = r + 2 ^ k * (n / 2 ^ k) := (Nat.mod_add_div n (2 ^ k)).symm
  obtain ⟨hj, hc⟩ := oddCount_rem_congr (a := n) (b := r) (k := k)
    (fun i hi => by rw [hn]; exact terras_parity r _ k i hi)
  have e := k_step n k
  rw [hj, hc] at e
  refine ⟨k, hk, ?_⟩
  have h2 : 2 ^ k * T^[k] n < 2 ^ k * n := by
    rw [e]
    have : (3 ^ oddCount k r + 1) * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n hgood
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left h2

/-! ## 4. 计数 -/

theorem card_filter_mod_le (N m r : ℕ) (_hm : 0 < m) :
    ((range N).filter (fun n => n % m = r)).card ≤ N / m + 1 := by
  rw [← card_range (N / m + 1)]
  apply card_le_card_of_injOn (fun n => n / m)
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hn
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.le)
  · intro a ha b hb hab
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb
    simp only at hab
    rw [← Nat.mod_add_div a m, ← Nat.mod_add_div b m, ha.2, hb.2, hab]

open Classical in
/-- **Terras 定理**：#{n < N : n 有有限停时} / N → 1。 -/
theorem terras_density :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => StopsBelow n)).card : ℝ) / N)
      atTop (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, a = 1 - ε := ⟨1 - a, by linarith, by ring⟩
    obtain ⟨k, hk1, hk2⟩ :=
      ((bad_frac_tendsto.eventually (gt_mem_nhds (half_pos hε))).and
        (eventually_ge_atTop 1)).exists
    set b := (badSet k).card with hb
    set C := ∑ r ∈ range (2 ^ k), rem k r with hC
    filter_upwards [eventually_gt_atTop ⌈2 * ((C : ℝ) + 1 + b) / ε⌉₊] with N hN
    have hNR : 2 * ((C : ℝ) + 1 + b) / ε < N := Nat.lt_of_ceil_lt hN
    have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hNR
    -- 不下降的 n 的个数
    have hsub : (range N).filter (fun n => ¬ StopsBelow n) ⊆
        range (C + 1) ∪ (badSet k).biUnion (fun r => (range N).filter (fun n => n % 2 ^ k = r)) := by
      intro n hn
      rw [mem_filter, mem_range] at hn
      by_contra hcon
      simp only [mem_union, mem_range, mem_biUnion, mem_filter, not_or, not_exists,
        not_and] at hcon
      apply hn.2
      have hr : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
      have hgood : 3 ^ oddCount k (n % 2 ^ k) < 2 ^ k := by
        by_contra hbad
        push Not at hbad
        exact hcon.2 (n % 2 ^ k) (mem_filter.2 ⟨mem_range.2 hr, hbad⟩) hn.1 rfl
      have hrem : rem k (n % 2 ^ k) ≤ C :=
        single_le_sum (f := fun r => rem k r) (fun _ _ => Nat.zero_le _) (mem_range.2 hr)
      exact stops_of_good hk2 hgood (by omega)
    have hcard : ((range N).filter (fun n => ¬ StopsBelow n)).card ≤ C + 1 + b * (N / 2 ^ k + 1) := by
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      rw [card_range]
      refine Nat.add_le_add_left ((card_biUnion_le).trans ?_) _
      calc ∑ r ∈ badSet k, ((range N).filter (fun n => n % 2 ^ k = r)).card
          ≤ ∑ _r ∈ badSet k, (N / 2 ^ k + 1) :=
            sum_le_sum fun r _ => card_filter_mod_le N _ r (by positivity)
        _ = b * (N / 2 ^ k + 1) := by rw [sum_const, smul_eq_mul]
    have htot := card_filter_add_card_filter_not (s := range N) (p := fun n => StopsBelow n)
    rw [card_range] at htot
    -- 转到 ℝ
    set S := ((range N).filter (fun n => StopsBelow n)).card
    have hdiv : ((N / 2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) / 2 ^ k := by
      have := Nat.cast_div_le (α := ℝ) (m := N) (n := 2 ^ k)
      simpa using this
    have hSR : (N : ℝ) - (C + 1 + b) - b * ((N : ℝ) / 2 ^ k) ≤ S := by
      have h1 : ((((range N).filter (fun n => ¬ StopsBelow n)).card : ℕ) : ℝ) ≤
          (C : ℝ) + 1 + b * ((N / 2 ^ k : ℕ) + 1) := by exact_mod_cast hcard
      have h2 : (S : ℝ) + (((range N).filter (fun n => ¬ StopsBelow n)).card : ℝ) = N := by
        exact_mod_cast htot
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      nlinarith
    have hfrac : (b : ℝ) / 2 ^ k < ε / 2 := hk1
    have hsmall : ((C : ℝ) + 1 + b) / N < ε / 2 := by
      rw [div_lt_iff₀ hNpos]
      rw [div_lt_iff₀ hε] at hNR
      linarith
    rw [lt_div_iff₀ hNpos]
    have e1 : (b : ℝ) * ((N : ℝ) / 2 ^ k) = (b / 2 ^ k) * N := by ring
    have e2 : ((C : ℝ) + 1 + b) = ((C : ℝ) + 1 + b) / N * N := by field_simp
    nlinarith
  · intro a ha
    refine Eventually.of_forall fun N => lt_of_le_of_lt ?_ ha
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · rw [div_le_one (by exact_mod_cast h)]
      exact_mod_cast (card_filter_le _ _).trans (card_range N).le

end Collatz
