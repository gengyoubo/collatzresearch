import CollatzLean.NearMechanicalCycle

/-! # 最小旋转失配数与整数循环 -/

namespace Collatz

open Real

/-- 在前 S 位上比较原串与循环移位 q 的串，统计两者失配的位数。 -/
def rotationMismatchCount (S : ℕ) (w : ℕ → Bool) (q : ℕ) : ℕ :=
  ((Finset.range S).filter fun t => w t ≠ w ((t + q) % S)).card

/-- 在非零循环移位中取最少的失配位数。长度至多为 1 时取 0。 -/
def minRotationMismatchCount (S : ℕ) (w : ℕ → Bool) : ℕ :=
  if h : (Finset.Ico 1 S).Nonempty then
    (Finset.Ico 1 S).inf' h (rotationMismatchCount S w)
  else 0

theorem exists_rotationMismatchCount_eq_min {S : ℕ} (hS : 1 < S) (w : ℕ → Bool) :
    ∃ q, 0 < q ∧ q < S ∧ rotationMismatchCount S w q = minRotationMismatchCount S w := by
  have hI : (Finset.Ico 1 S).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hS⟩⟩
  obtain ⟨q, hq, he⟩ := Finset.exists_mem_eq_inf' hI (rotationMismatchCount S w)
  have hq' := Finset.mem_Ico.mp hq
  exact ⟨q, hq'.1, hq'.2, by simp only [minRotationMismatchCount, dite_eq_left hI, he]⟩

theorem minRotationMismatchCount_le {S q : ℕ} (hq0 : 0 < q) (hq : q < S) (w : ℕ → Bool) :
    minRotationMismatchCount S w ≤ rotationMismatchCount S w q := by
  have hq' : q ∈ Finset.Ico 1 S := Finset.mem_Ico.mpr ⟨hq0, hq⟩
  have hI : (Finset.Ico 1 S).Nonempty := ⟨q, hq'⟩
  simp only [minRotationMismatchCount, dite_eq_left hI]
  exact Finset.inf'_le (rotationMismatchCount S w) hq'

/-- 每个失配点至多破坏 L 个长度为 L 的循环窗口。 -/
theorem shared_window_of_mul_rotationMismatchCount_lt {S q L : ℕ} {w : ℕ → Bool}
    (hq0 : 0 < q) (hq : q < S) (hL : L ≤ S)
    (hm : rotationMismatchCount S w q * L < S) :
    ∃ i j : ℕ, i < S ∧ j < S ∧ i ≠ j ∧ SharedCyclicWindow w S i j L := by
  let D := (Finset.range S).filter fun t => w t ≠ w ((t + q) % S)
  let bad := (D ×ˢ Finset.range L).image fun p : ℕ × ℕ => (p.1 + (S - p.2)) % S
  have hbad : bad.card < (Finset.range S).card := by
    have hcard : bad.card ≤ D.card * L := by
      exact Finset.card_image_le.trans (by simp)
    simpa only [Finset.card_range] using hcard.trans_lt hm
  obtain ⟨i, hi, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  have hiS := Finset.mem_range.mp hi
  have hjS : (i + q) % S < S := Nat.mod_lt _ (by omega)
  have hne : i ≠ (i + q) % S := by
    intro he
    have h : i + q ≡ i + 0 [MOD S] := by
      change (i + q) % S = (i + 0) % S
      rw [Nat.add_zero, ← he, Nat.mod_eq_of_lt hiS]
    have hh := Nat.ModEq.add_left_cancel' i h
    have : q = 0 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hq] using hh
    omega
  refine ⟨i, (i + q) % S, hiS, hjS, hne, ?_⟩
  intro t ht
  rw [Nat.mod_add_mod, show i + q + t = i + t + q by omega]
  by_contra h
  let p := (i + t) % S
  have hp : p ∈ D := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), by simpa only [p, Nat.mod_add_mod] using h⟩
  apply hgood
  refine Finset.mem_image.mpr ⟨(p, t), Finset.mem_product.mpr ⟨hp, Finset.mem_range.mpr ht⟩, ?_⟩
  dsimp only [p]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (ht.le.trans hL),
    Nat.add_mod_right, Nat.mod_eq_of_lt hiS]

/-- 最小周期的奇偶串在每个非零循环移位下都至少有一个失配。 -/
theorem rotationMismatchCount_pos_of_minimalPeriod {n S q : ℕ} {w : ℕ → Bool}
    (hperiod : Function.minimalPeriod T n = S) (hagree : ∀ t < S, w t = trajWord n t)
    (hq0 : 0 < q) (hq : q < S) : 0 < rotationMismatchCount S w q := by
  by_contra! h
  have hempty : ((Finset.range S).filter fun t => w t ≠ w ((t + q) % S)) = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  have hsame (t : ℕ) (ht : t < S) : w t = w ((t + q) % S) := by
    by_contra hne
    have hm : t ∈ (Finset.range S).filter (fun i => w i ≠ w ((i + q) % S)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hne⟩
    rw [hempty] at hm
    exact Finset.notMem_empty _ hm
  have hper : T^[S] n = n := hperiod ▸ (Function.isPeriodicPt_minimalPeriod T n).eq
  have hp : Function.Periodic (trajWord n) S := by
    intro t
    unfold trajWord
    rw [Function.iterate_add_apply, hper]
  have hshift : Function.IsPeriodicPt T q n := by
    apply periodic_of_shift_parity
    intro t
    have he := hsame (t % S) (Nat.mod_lt _ (by omega))
    rw [Nat.mod_add_mod] at he
    rw [hagree _ (Nat.mod_lt _ (by omega)), hagree _ (Nat.mod_lt _ (by omega)),
      hp.map_mod_nat, hp.map_mod_nat] at he
    simpa only [bit_trajWord] using congrArg bit he.symm
  have hq' := hshift.minimalPeriod_le hq0
  omega

/-- 前缀宽度包含起点和终点，因此控制整圈对数差。 -/
theorem cycleDefect_le_wordDrift_width {S : ℕ} {w : ℕ → Bool} {W : ℝ}
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W) :
    cycleDefect S (wOdd w S) ≤ W := by
  have h := hwidth 0 (Nat.zero_le S) S le_rfl
  unfold cycleDefect
  simpa only [wordDrift, wOdd, Nat.cast_zero, zero_mul, sub_zero, zero_sub, neg_sub] using h

/-- 最小失配数给出无需 Rhin 型下界的循环必要条件。
用失配点覆盖窗口起点，分母中的取整损失只需加 1。 -/
theorem cycle_min_rotation_mismatch_lower {n S : ℕ} {w : ℕ → Bool} {W : ℝ}
    (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W) :
    (S : ℝ) / (W + cycleDefect S (wOdd w S) + logb 2 n + 1) < minRotationMismatchCount S w := by
  let H := minRotationMismatchCount S w
  let L := (S - 1) / H
  obtain ⟨q, hq0, hq, hqH⟩ := exists_rotationMismatchCount_eq_min hS w
  have hH : 0 < H := by
    change 0 < minRotationMismatchCount S w
    rw [← hqH]
    exact rotationMismatchCount_pos_of_minimalPeriod hperiod hagree hq0 hq
  have hL : L ≤ S := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hmul : H * L < S := by
    have h := Nat.div_mul_le_self (S - 1) H
    change L * H ≤ S - 1 at h
    rw [mul_comm] at h
    omega
  obtain ⟨i, j, hi, hj, hne, hw⟩ := shared_window_of_mul_rotationMismatchCount_lt hq0 hq hL
    (by rw [hqH]; exact hmul)
  obtain ⟨hδ, _, hbound⟩ := cycle_word_window_necessary hn hperiod hmin hagree hi hj hne hw
    (localRepeatWidth_le_of_pairwise hi.le hj.le hwidth)
  have hcover : S ≤ H * (L + 1) := by
    have hmod := Nat.mod_lt (S - 1) hH
    have he := Nat.mod_add_div (S - 1) H
    change (S - 1) % H + H * L = S - 1 at he
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hW : 0 ≤ W := by simpa using hwidth 0 (Nat.zero_le S) 0 (Nat.zero_le S)
  have hlog : 0 ≤ logb 2 n := logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hden : 0 < W + cycleDefect S (wOdd w S) + logb 2 n + 1 := by
    linarith only [hW, hδ, hlog]
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  apply (div_lt_iff₀ hden).mpr
  calc
    (S : ℝ) ≤ (H : ℝ) * ((L : ℝ) + 1) := by exact_mod_cast hcover
    _ < _ := mul_lt_mul_of_pos_left (by linarith only [hbound]) hHr

/-- 用两个端点消去 δ，再用 Rhin 型上界消去循环最小元素。 -/
theorem cycle_min_rotation_mismatch_rhin_lower_upTo {C μ : ℝ} {K : ℕ} (hC : 0 < C)
    (hRhin : RhinBoundUpTo C μ K)
    {n S : ℕ} {w : ℕ → Bool} {W : ℝ} (hSK : S ≤ K)
    (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W) :
    (S : ℝ) / (2 * W + (μ + 1) * logb 2 S - logb 2 (3 * C) + 1) <
      minRotationMismatchCount S w := by
  have hbase := cycle_min_rotation_mismatch_lower hn hS hperiod hmin hagree hwidth
  have hper : T^[S] n = n := hperiod ▸ (Function.isPeriodicPt_minimalPeriod T n).eq
  have hδW := cycleDefect_le_wordDrift_width hwidth
  have hδ : 0 < cycleDefect S (wOdd w S) := by
    rw [(w_congr hagree).1, wOdd_trajWord]
    exact cycleDefect_pos hn hS.le hper
  have hlog := cycle_log_min_le_of_rhin_upTo hC hRhin hn hS.le hSK hper hmin
  have hlogn : 0 ≤ logb 2 n := logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hden : 0 < W + cycleDefect S (wOdd w S) + logb 2 n + 1 := by
    linarith only [hδW, hδ, hlogn]
  exact (div_le_div_of_nonneg_left (by positivity) hden
    (by linarith only [hδW, hlog])).trans_lt hbase
/-- 完整 Rhin 假设的版本（`cycle_min_rotation_mismatch_rhin_lower_upTo` 取 K = S）。 -/
theorem cycle_min_rotation_mismatch_rhin_lower {C μ : ℝ} (hC : 0 < C) (hRhin : RhinBound C μ)
    {n S : ℕ} {w : ℕ → Bool} {W : ℝ}
    (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W) :
    (S : ℝ) / (2 * W + (μ + 1) * logb 2 S - logb 2 (3 * C) + 1) <
      minRotationMismatchCount S w :=
  cycle_min_rotation_mismatch_rhin_lower_upTo hC (hRhin.upTo S) le_rfl hn hS hperiod hmin hagree hwidth


/-- 项目中使用的显式 Rhin 型常数给出的最小旋转失配下界。 -/
theorem cycle_min_rotation_mismatch_rhin14_lower_upTo {K : ℕ} (hRhin : RhinBoundUpTo (1 / 4096) 14 K)
    {n S : ℕ} {w : ℕ → Bool} {W : ℝ} (hSK : S ≤ K)
    (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W) :
    (S : ℝ) / (2 * W + 15 * logb 2 S + logb 2 (4096 / 3) + 1) <
      minRotationMismatchCount S w := by
  have hrecip : -logb 2 (3 * (1 / 4096)) = logb 2 (4096 / 3) := by
    rw [← logb_inv]
    norm_num
  simpa only [show (14 : ℝ) + 1 = 15 by norm_num, sub_eq_add_neg, hrecip] using
    cycle_min_rotation_mismatch_rhin_lower_upTo (by norm_num) hRhin hSK hn hS hperiod hmin hagree hwidth
/-- 完整 Rhin 假设的版本（`cycle_min_rotation_mismatch_rhin14_lower_upTo` 取 K = S）。 -/
theorem cycle_min_rotation_mismatch_rhin14_lower (hRhin : RhinBound (1 / 4096) 14)
    {n S : ℕ} {w : ℕ → Bool} {W : ℝ}
    (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W) :
    (S : ℝ) / (2 * W + 15 * logb 2 S + logb 2 (4096 / 3) + 1) <
      minRotationMismatchCount S w :=
  cycle_min_rotation_mismatch_rhin14_lower_upTo (hRhin.upTo S) le_rfl hn hS hperiod hmin hagree hwidth


/-- 固定偏差上界 W₀ 后，H_min 在所有 S ≥ 2 的候选循环上至少按 S/log₂ S 增长。 -/
theorem cycle_min_rotation_mismatch_log_lower_upTo {K : ℕ} (hRhin : RhinBoundUpTo (1 / 4096) 14 K)
    {n S : ℕ} {w : ℕ → Bool} {W₀ : ℝ} (hSK : S ≤ K)
    (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W₀) :
    (S : ℝ) / ((2 * W₀ + 28) * logb 2 S) < minRotationMismatchCount S w := by
  have hbase := cycle_min_rotation_mismatch_rhin14_lower_upTo hRhin hSK hn hS hperiod hmin hagree hwidth
  have hW₀ : 0 ≤ W₀ := by simpa using hwidth 0 (Nat.zero_le S) 0 (Nat.zero_le S)
  have hlS : 1 ≤ logb 2 S := by
    have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ S by exact_mod_cast (show 2 ≤ S by omega))
    simpa only [logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hlog₀ : 0 ≤ logb 2 (4096 / 3) := logb_nonneg (by norm_num) (by norm_num)
  have hlog₁ : logb 2 (4096 / 3) ≤ 12 := by
    have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4096 / 3)
      (show (4096 : ℝ) / 3 ≤ 2 ^ (12 : ℕ) by norm_num)
    rw [logb_pow, logb_self_eq_one (by norm_num), mul_one] at h
    exact h
  have hprod := mul_le_mul_of_nonneg_left hlS (show 0 ≤ 2 * W₀ + 13 by positivity)
  have hden : 0 < 2 * W₀ + 15 * logb 2 S + logb 2 (4096 / 3) + 1 := by
    linarith only [hW₀, hlS, hlog₀]
  exact (div_le_div_of_nonneg_left (by positivity) hden
    (by nlinarith only [hlog₁, hprod])).trans_lt hbase
/-- 完整 Rhin 假设的版本（`cycle_min_rotation_mismatch_log_lower_upTo` 取 K = S）。 -/
theorem cycle_min_rotation_mismatch_log_lower (hRhin : RhinBound (1 / 4096) 14)
    {n S : ℕ} {w : ℕ → Bool} {W₀ : ℝ}
    (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W₀) :
    (S : ℝ) / ((2 * W₀ + 28) * logb 2 S) < minRotationMismatchCount S w :=
  cycle_min_rotation_mismatch_log_lower_upTo (hRhin.upTo S) le_rfl hn hS hperiod hmin hagree hwidth


/-- 同时限制偏差与最小失配数，就得到与具体奇偶串无关的显式周期上界。 -/
theorem cycle_period_bounded_of_rotation_mismatches_upTo {K : ℕ} (hRhin : RhinBoundUpTo (1 / 4096) 14 K)
    {n S B : ℕ} {w : ℕ → Bool} {W₀ : ℝ} (hSK : S ≤ K)
    (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W₀)
    (hm : minRotationMismatchCount S w ≤ B) :
    (S : ℝ) < (3 * B * (2 * W₀ + 28)) ^ 2 := by
  have h := cycle_min_rotation_mismatch_log_lower_upTo hRhin hSK hn hS hperiod hmin hagree hwidth
  have hW₀ : 0 ≤ W₀ := by simpa using hwidth 0 (Nat.zero_le S) 0 (Nat.zero_le S)
  have hSr : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hlS : 0 < logb 2 S := logb_pos (by norm_num) (by exact_mod_cast hS)
  have hlinear : (S : ℝ) < B * ((2 * W₀ + 28) * logb 2 S) := by
    apply (div_lt_iff₀ (by positivity)).mp
    exact h.trans_le (by exact_mod_cast hm)
  have hln : (2 : ℝ) / 3 < log 2 := by linarith only [Real.log_two_gt_d9]
  have hlog : logb 2 S ≤ 3 * √(S : ℝ) := by
    have hb := log_le_rpow_div hSr.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← sqrt_eq_rpow] at hb
    unfold logb
    apply (div_le_iff₀ (by positivity : 0 < log 2)).mpr
    calc
      _ ≤ √(S : ℝ) / (1 / 2) := hb
      _ = 2 * √(S : ℝ) := by ring
      _ ≤ (3 * log 2) * √(S : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hln]) (sqrt_nonneg _)
      _ = _ := by ring
  have hroot : √(S : ℝ) < 3 * B * (2 * W₀ + 28) := by
    apply (mul_lt_mul_iff_right₀ (sqrt_pos.mpr hSr)).mp
    calc
      _ = (S : ℝ) := mul_self_sqrt hSr.le
      _ < B * ((2 * W₀ + 28) * logb 2 S) := hlinear
      _ ≤ B * ((2 * W₀ + 28) * (3 * √(S : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
      _ = _ := by ring
  rw [← sq_sqrt hSr.le]
  exact pow_lt_pow_left₀ hroot (sqrt_nonneg _) (by decide)
/-- 完整 Rhin 假设的版本（`cycle_period_bounded_of_rotation_mismatches_upTo` 取 K = S）。 -/
theorem cycle_period_bounded_of_rotation_mismatches (hRhin : RhinBound (1 / 4096) 14)
    {n S B : ℕ} {w : ℕ → Bool} {W₀ : ℝ}
    (hn : 1 ≤ n) (hS : 1 < S) (hperiod : Function.minimalPeriod T n = S)
    (hmin : ∀ t < S, n ≤ T^[t] n) (hagree : ∀ t < S, w t = trajWord n t)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift w x - wordDrift w y ≤ W₀)
    (hm : minRotationMismatchCount S w ≤ B) :
    (S : ℝ) < (3 * B * (2 * W₀ + 28)) ^ 2 :=
  cycle_period_bounded_of_rotation_mismatches_upTo (hRhin.upTo S) le_rfl hn hS hperiod hmin hagree
    hwidth hm


end Collatz
