import CollatzLean.CycleMin

/-! # 奇数步级数的发散刻画 -/

namespace Collatz

open Filter
open scoped Topology

/-- jₐ₊ᵦ(n) = jₐ(n) + jᵦ(Tᵃ(n))。 -/
theorem oddCount_add (a b n : ℕ) : oddCount (a + b) n = oddCount a n + oddCount b (T^[a] n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← add_assoc, oddCount, ih, oddCount, add_assoc, ← Function.iterate_add_apply,
      add_comm b a]

/-- 周期点：j_{q·p}(m) = q·jₚ(m)。 -/
theorem oddCount_mul_of_periodic {m p : ℕ} (hper : T^[p] m = m) (q : ℕ) :
    oddCount (q * p) m = q * oddCount p m := by
  induction q with
  | zero => simp [oddCount]
  | succ q ih =>
    have hq : T^[q * p] m = m := by
      have h : Function.IsPeriodicPt T p m := hper
      simpa [mul_comm] using (h.mul_const q).eq
    rw [Nat.succ_mul, oddCount_add, ih, hq, Nat.succ_mul]

/-- 合并映射前 `i` 步对应的级数通项。 -/
noncomputable def oddStepSeriesTerm (n i : ℕ) : ℝ := (2 : ℝ) ^ i / (4 : ℝ) ^ oddCount i n

private theorem oddStepSeriesTerm_pos (n i : ℕ) : 0 < oddStepSeriesTerm n i := by
  unfold oddStepSeriesTerm
  positivity

/-- 轨道从未到达 1 时，奇数步的乘数 `3 + 1/x` 至多为 `10/3`。 -/
private theorem oddStepSeries_orbit_bound {n : ℕ} (hn : 1 ≤ n) (h : ¬ TReachesOne n)
    (i : ℕ) : (2 : ℝ) ^ i * (T^[i] n : ℝ) ≤ (n : ℝ) * (10 / 3 : ℝ) ^ oddCount i n := by
  have hmin (j : ℕ) : 3 ≤ T^[j] n := by
    have hj := T_iter_pos hn j
    have h₁ : T^[j] n ≠ 1 := fun he => h ⟨j, he⟩
    have h₂ : T^[j] n ≠ 2 := by
      intro he
      apply h
      exact ⟨j + 1, by rw [Function.iterate_succ_apply', he, T_two]⟩
    omega
  have hbound : (2 : ℝ) ^ i * 3 ^ oddCount i n * (T^[i] n : ℝ) ≤
      (10 : ℝ) ^ oddCount i n * (n : ℝ) := by
    exact_mod_cast orbit_bound n 3 i (fun j _ => hmin j)
  apply (mul_le_mul_iff_left₀ (show 0 < (3 : ℝ) ^ oddCount i n by positivity)).mp
  calc
    (2 : ℝ) ^ i * (T^[i] n : ℝ) * 3 ^ oddCount i n =
      (2 : ℝ) ^ i * 3 ^ oddCount i n * (T^[i] n : ℝ) := by ring
    _ ≤ (10 : ℝ) ^ oddCount i n * (n : ℝ) := hbound
    _ = (n : ℝ) * (10 / 3 : ℝ) ^ oddCount i n * 3 ^ oddCount i n := by
      rw [mul_assoc, ← mul_pow]
      norm_num [mul_comm]

/-- 未到达 1 的轨道，其通项可由几何级数控制。 -/
theorem oddStepSeries_summable_of_not_TReachesOne {n : ℕ} (hn : 1 ≤ n)
    (h : ¬ TReachesOne n) : Summable (oddStepSeriesTerm n) := by
  let q : ℝ := 11 / 12
  have hq₀ : 0 < q := by norm_num [q]
  have hq₁ : q < 1 := by norm_num [q]
  refine Summable.of_nonneg_of_le (fun i => (oddStepSeriesTerm_pos n i).le)
    (fun i => ?_) ((summable_geometric_of_lt_one hq₀.le hq₁).mul_left ((n : ℝ) / q ^ n))
  have ht : (1 : ℝ) ≤ (T^[i] n : ℝ) := by exact_mod_cast T_iter_pos hn i
  have hp : (2 : ℝ) ^ i ≤ (n : ℝ) * (10 / 3 : ℝ) ^ oddCount i n := by
    exact (le_mul_of_one_le_right (by positivity) ht).trans (oddStepSeries_orbit_bound hn h i)
  have hcount : i ≤ n + 2 * oddCount i n := by
    apply (pow_le_pow_iff_right₀ (show (1 : ℝ) < 2 by norm_num)).mp
    have hn' : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    calc
      (2 : ℝ) ^ i ≤ (n : ℝ) * (10 / 3 : ℝ) ^ oddCount i n := hp
      _ ≤ (2 : ℝ) ^ n * (4 : ℝ) ^ oddCount i n :=
        mul_le_mul hn' (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (n + 2 * oddCount i n) := by rw [pow_add, pow_mul]; norm_num
  have hterm : oddStepSeriesTerm n i ≤ (n : ℝ) * (5 / 6 : ℝ) ^ oddCount i n := by
    unfold oddStepSeriesTerm
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      (2 : ℝ) ^ i ≤ (n : ℝ) * (10 / 3 : ℝ) ^ oddCount i n := hp
      _ = (n : ℝ) * (5 / 6 : ℝ) ^ oddCount i n * (4 : ℝ) ^ oddCount i n := by
        rw [mul_assoc, ← mul_pow]
        norm_num
  have hdecay : q ^ (2 * oddCount i n) ≤ q ^ i / q ^ n := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← pow_add, add_comm]
    exact pow_le_pow_of_le_one hq₀.le hq₁.le hcount
  calc
    oddStepSeriesTerm n i ≤ (n : ℝ) * (5 / 6 : ℝ) ^ oddCount i n := hterm
    _ ≤ (n : ℝ) * q ^ (2 * oddCount i n) := by
      rw [pow_mul]
      gcongr
      norm_num [q]
    _ ≤ (n : ℝ) * (q ^ i / q ^ n) := mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = (n : ℝ) / q ^ n * q ^ i := by ring

/-- 到达 1 后，间隔两步的通项恒等于到达时的正通项。 -/
theorem oddStepSeries_not_summable_of_TReachesOne {n : ℕ} (h : TReachesOne n) :
    ¬ Summable (oddStepSeriesTerm n) := by
  obtain ⟨k, hk⟩ := h
  have hconst (j : ℕ) : oddStepSeriesTerm n (k + j * 2) = oddStepSeriesTerm n k := by
    have hper : T^[2] 1 = 1 := by decide
    have hodd : oddCount 2 1 = 1 := by decide
    have hc : oddCount (k + j * 2) n = oddCount k n + j := by
      rw [oddCount_add, hk, oddCount_mul_of_periodic hper, hodd, mul_one]
    unfold oddStepSeriesTerm
    rw [hc, pow_add, pow_add, mul_comm j 2, pow_mul]
    norm_num
    field_simp
  intro hs
  have hi : Function.Injective (fun j : ℕ => k + j * 2) := by
    intro a b hab
    change k + a * 2 = k + b * 2 at hab
    omega
  have hh : Summable (fun _ : ℕ => oddStepSeriesTerm n k) := (hs.comp_injective hi).congr hconst
  have hz := tendsto_nhds_unique tendsto_const_nhds hh.tendsto_atTop_zero
  exact (oddStepSeriesTerm_pos n k).ne' hz

/-- 部分和从 `i = 1` 起算，与图中的无穷级数一致。 -/
noncomputable def oddStepSeriesPartialSum (n N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, oddStepSeriesTerm n (i + 1)

/-- 对每个正整数，到达 1 当且仅当所给级数的部分和趋于正无穷。 -/
theorem TReachesOne_iff_oddStepSeries_diverges {n : ℕ} (hn : 1 ≤ n) :
    TReachesOne n ↔ Tendsto (oddStepSeriesPartialSum n) atTop atTop := by
  unfold oddStepSeriesPartialSum
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => (oddStepSeriesTerm_pos n (i + 1)).le), summable_nat_add_iff 1]
  exact ⟨oddStepSeries_not_summable_of_TReachesOne,
    fun h => by_contra fun hn' => h (oddStepSeries_summable_of_not_TReachesOne hn hn')⟩

/-- 考拉兹猜想的奇数步级数发散形式。 -/
theorem collatzConjecture_iff_oddStepSeries_diverges :
    CollatzConjecture ↔ ∀ n, 1 ≤ n → Tendsto (oddStepSeriesPartialSum n) atTop atTop := by
  exact forall_congr' fun n => forall_congr' fun hn : 1 ≤ n =>
    (reachesOne_iff_T n).trans (TReachesOne_iff_oddStepSeries_diverges hn)

end Collatz
