import CollatzLean.WordDiscrepancy

/-! # 偏差有界而交换距离线性增长的奇偶串 -/

namespace Collatz

open Real

/-- 每六位为 00111，再接外层机械词的一位。 -/
def zeroPairBlockWord (k r i : ℕ) : Bool :=
  if i % 6 < 2 then false
  else if i % 6 < 5 then true
  else mechanicalWord k r 0 (i / 6)

private theorem zeroPairBlockWord_at (k r b j : ℕ) (hj : j < 6) :
    zeroPairBlockWord k r (6 * b + j) =
      if j < 2 then false else if j < 5 then true else mechanicalWord k r 0 b := by
  have hm : (6 * b + j) % 6 = j := by omega
  have hd : (6 * b + j) / 6 = b := by omega
  simp only [zeroPairBlockWord, hm, hd]

private theorem wOdd_add_shift (w : ℕ → Bool) (a b : ℕ) :
    wOdd w (a + b) = wOdd w a + wOdd (fun i => w (a + i)) b := by
  induction b with
  | zero => simp [wOdd]
  | succ b ih =>
    change wOdd w (a + b + 1) = wOdd w a + wOdd (fun i => w (a + i)) (b + 1)
    rw [wOdd, wOdd, ih, Nat.add_assoc]

private theorem zeroPair_partial_count (k r b j : ℕ) (hj : j ≤ 5) :
    wOdd (fun i => zeroPairBlockWord k r (6 * b + i)) j = min (j - 2) 3 := by
  have hzero : zeroPairBlockWord k r (6 * b) = false := by
    simpa using zeroPairBlockWord_at k r b 0 (by decide)
  interval_cases j <;> simp (disch := decide) [wOdd, zeroPairBlockWord_at, hzero, bit]

private theorem zeroPair_block_count (k r b : ℕ) :
    wOdd (zeroPairBlockWord k r) (6 * b) = 3 * b + wOdd (mechanicalWord k r 0) b := by
  induction b with
  | zero => simp [wOdd]
  | succ b ih =>
    rw [show 6 * (b + 1) = 6 * b + 6 by omega, wOdd_add_shift, ih]
    have h : wOdd (fun i => zeroPairBlockWord k r (6 * b + i)) 6 =
        3 + bit (mechanicalWord k r 0 b) := by
      rw [wOdd, zeroPair_partial_count k r b 5 (by decide),
        zeroPairBlockWord_at k r b 5 (by decide)]
      rfl
    rw [h, wOdd]
    omega

theorem zeroPairBlockWord_count {k r : ℕ} (hr : r < k) :
    wOdd (zeroPairBlockWord k r) (6 * k) = 3 * k + r := by
  rw [zeroPair_block_count, mechanical_word_wOdd hr]

private def zeroPairMask (k : ℕ) : Finset ℕ := (Finset.range (6 * k)).filter fun i => i % 6 < 2

private theorem sum_zeroPairMask (f : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ zeroPairMask k, f i = ∑ i ∈ Finset.range k, (f (6 * i) + f (6 * i + 1)) := by
  induction k with
  | zero => simp [zeroPairMask]
  | succ k ih =>
    unfold zeroPairMask at *
    rw [Finset.sum_filter, show 6 * (k + 1) = 6 * k + 6 by omega, Finset.sum_range_add,
      ← Finset.sum_filter, ih, Finset.sum_range_succ]
    have hm (i : ℕ) (hi : i < 6) : (6 * k + i) % 6 = i := by omega
    norm_num [Finset.sum_range_succ, hm, show (6 * k) % 6 = 0 by omega]

private def maskedOdd (A : Finset ℕ) (w : ℕ → Bool) : ℤ := ∑ i ∈ A, (bit (w i) : ℤ)

private theorem maskedOdd_swap_down (A : Finset ℕ) (w : ℕ → Bool) (p q : ℕ) :
    maskedOdd A w ≤ maskedOdd A (fun t => w (Equiv.swap p q t)) + 1 := by
  by_cases hpq : p = q
  · simp [hpq, maskedOdd]
  have he :
      maskedOdd A w - maskedOdd A (fun t => w (Equiv.swap p q t)) =
        (if p ∈ A then (bit (w p) : ℤ) - bit (w q) else 0) +
        (if q ∈ A then (bit (w q) : ℤ) - bit (w p) else 0) := by
    unfold maskedOdd
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ t ∈ A, ((if t = p then (bit (w p) : ℤ) - bit (w q) else 0) +
          (if t = q then (bit (w q) : ℤ) - bit (w p) else 0)) := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t = p
        · subst t
          simp [hpq]
        by_cases hq : t = q
        · subst t
          simp [ht]
        simp [ht, hq, Equiv.swap_apply_of_ne_of_ne ht hq]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
  have hp := bit_le_one (w p)
  have hq := bit_le_one (w q)
  split_ifs at he <;> omega

private theorem maskedOdd_chain_le {S d : ℕ} {A : Finset ℕ} {u v : ℕ → Bool}
    (h : CyclicSwapChain S u d v) : maskedOdd A u ≤ maskedOdd A v + d := by
  induction h with
  | base => simp
  | @swap d w _ p _ ih =>
    have h := maskedOdd_swap_down A w p ((p + 1) % S)
    push_cast
    omega

private theorem mechanicalWord_pair_count {S R : ℕ} (hr : R < S) (hhalf : S ≤ 2 * R)
    (a i : ℕ) :
    1 ≤ bit (mechanicalWord S R a i) + bit (mechanicalWord S R a (i + 1)) := by
  by_contra! h
  have h₀ : mechanicalWord S R a i = false := by
    cases he : mechanicalWord S R a i <;> simp [he, bit] at h ⊢
  have h₁ : mechanicalWord S R a (i + 1) = false := by
    cases he : mechanicalWord S R a (i + 1) <;> simp [he, bit] at h ⊢
  have hx : (i * R + a) % S < S - R := by simpa only [mechanicalWord, decide_eq_false_iff_not, not_le] using h₀
  have hy : ((i + 1) * R + a) % S < S - R := by simpa only [mechanicalWord, decide_eq_false_iff_not, not_le] using h₁
  rw [show (i + 1) * R + a = (i * R + a) + R by ring, ← Nat.mod_add_mod,
    Nat.mod_eq_of_lt (by omega : (i * R + a) % S + R < S)] at hy
  omega

/-- 每个 00 对都必须从同斜率机械词中移走至少一个 1，故至少需要 k 次交换。
该下界对所有截距和所有循环换位链成立。 -/
theorem zeroPairBlockWord_swap_lower {k r a d : ℕ} {v : ℕ → Bool} (hr : r < k)
    (h : CyclicSwapChain (6 * k) (mechanicalWord (6 * k) (3 * k + r) a) d v)
    (hv : ∀ t < 6 * k, v t = zeroPairBlockWord k r t) : k ≤ d := by
  have hb := maskedOdd_chain_le (A := zeroPairMask k) h
  have hz : maskedOdd (zeroPairMask k) v = 0 := by
    unfold maskedOdd
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨hi, hj⟩ := Finset.mem_filter.mp ht
    rw [hv t (Finset.mem_range.mp hi)]
    simp [zeroPairBlockWord, hj, bit]
  rw [hz, zero_add] at hb
  have hk : (k : ℤ) ≤ maskedOdd (zeroPairMask k) (mechanicalWord (6 * k) (3 * k + r) a) := by
    rw [maskedOdd, sum_zeroPairMask]
    calc
      (k : ℤ) = ∑ _i ∈ Finset.range k, (1 : ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        exact_mod_cast mechanicalWord_pair_count (by omega : 3 * k + r < 6 * k)
          (by omega : 6 * k ≤ 2 * (3 * k + r)) a (6 * i)
  exact_mod_cast hk.trans hb

private theorem logb_two_three_interval : (3 : ℝ) / 2 < logb 2 3 ∧ logb 2 3 < (5 : ℝ) / 3 := by
  constructor
  · have h := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < 2 ^ (3 : ℕ))
      (show (2 : ℝ) ^ (3 : ℕ) < 3 ^ (2 : ℕ) by norm_num)
    rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at h
    norm_num at h
    linarith
  · have h := logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity : (0 : ℝ) < 3 ^ (3 : ℕ))
      (show (3 : ℝ) ^ (3 : ℕ) < 2 ^ (5 : ℕ) by norm_num)
    rw [logb_pow, logb_pow, logb_self_eq_one (by norm_num), mul_one] at h
    norm_num at h
    linarith

private theorem zeroPairBlockWord_drift {k r : ℕ} (hr : r < k)
    (hδ0 : 0 ≤ (6 : ℝ) * k - (3 * (k : ℝ) + r) * logb 2 3)
    (hδ1 : (6 : ℝ) * k - (3 * (k : ℝ) + r) * logb 2 3 ≤ logb 2 3)
    {i : ℕ} (hi : i ≤ 6 * k) :
    -(2 * logb 2 3 + 2) ≤ wordDrift (zeroPairBlockWord k r) i ∧
      wordDrift (zeroPairBlockWord k r) i ≤ 0 := by
  let α := logb 2 3
  let δ := (6 : ℝ) * k - (3 * (k : ℝ) + r) * α
  let b := i / 6
  let j := i % 6
  have hj : j < 6 := Nat.mod_lt _ (by decide)
  have he : 6 * b + j = i := by dsimp only [b, j]; omega
  have hb : b ≤ k := by omega
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hα := logb_two_three_interval
  have hαpos : 0 ≤ α := by dsimp only [α]; linarith only [hα.1]
  let rem := (b * r) % k
  have hfloor : (rem : ℝ) + (wOdd (mechanicalWord k r 0) b : ℝ) * k = (b : ℝ) * r := by
    have hh := Nat.mod_add_div (b * r + 0) k
    rw [← mechanical_word_prefix_count hr 0 b] at hh
    simp only [Nat.zero_div, add_zero, Nat.mul_comm k] at hh
    exact_mod_cast hh
  have hmain : wordDrift (zeroPairBlockWord k r) (6 * b) =
      - ((b : ℝ) / k) * δ - ((rem : ℝ) / k) * α := by
    unfold wordDrift
    rw [zeroPair_block_count]
    push_cast
    dsimp only [δ, α]
    field_simp
    linear_combination Real.logb 2 3 * hfloor
  have hbr : (b : ℝ) / k ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast hb)
  have hrem : (rem : ℝ) / k ≤ 1 :=
    (div_le_one hk).mpr (by exact_mod_cast (Nat.mod_lt _ (by omega : 0 < k)).le)
  have hbδ := mul_le_mul_of_nonneg_right hbr hδ0
  have hrα := mul_le_mul_of_nonneg_right hrem hαpos
  have hb0 : 0 ≤ (b : ℝ) / k * δ := mul_nonneg (by positivity) hδ0
  have hr0 : 0 ≤ (rem : ℝ) / k * α := by positivity
  have hbase : -(2 * α) ≤ wordDrift (zeroPairBlockWord k r) (6 * b) ∧
      wordDrift (zeroPairBlockWord k r) (6 * b) ≤ 0 := by
    change 0 ≤ δ at hδ0
    change δ ≤ α at hδ1
    rw [hmain]
    constructor <;> linarith only [hbδ, hrα, hb0, hr0, hδ0, hδ1]
  have htail :
      wordDrift (zeroPairBlockWord k r) i =
        wordDrift (zeroPairBlockWord k r) (6 * b) + (min (j - 2) 3 : ℕ) * α - j := by
    rw [← he]
    simp only [wordDrift, wOdd_add_shift, zeroPair_partial_count k r b j (by omega)]
    push_cast
    ring
  have htailBounds : -(2 : ℝ) ≤ (min (j - 2) 3 : ℕ) * α - j ∧
      (min (j - 2) 3 : ℕ) * α - j ≤ 0 := by
    have ha₁ : (3 : ℝ) / 2 < α := hα.1
    have ha₂ : α < (5 : ℝ) / 3 := hα.2
    interval_cases j <;> norm_num <;> constructor <;> linarith only [ha₁, ha₂]
  rw [htail]
  change -(2 * α + 2) ≤ _ ∧ _ ≤ 0
  constructor <;> linarith only [hbase.1, hbase.2, htailBounds.1, htailBounds.2]

/-- 对每个块数 k 都存在一个总偏差宽度有统一上界的例子。
其名义斜率趋近于 1/log₂3，到同斜率任意截距机械词的交换距离至少为 S/6。 -/
theorem bounded_wordDrift_linear_swap_distance {k : ℕ} (hk : 0 < k) :
    ∃ r < k,
      wOdd (zeroPairBlockWord k r) (6 * k) = 3 * k + r ∧
      (∀ i ≤ 6 * k, ∀ j ≤ 6 * k, wordDrift (zeroPairBlockWord k r) i -
        wordDrift (zeroPairBlockWord k r) j ≤ 2 * logb 2 3 + 2) ∧
      (∀ a d v, CyclicSwapChain (6 * k) (mechanicalWord (6 * k) (3 * k + r) a) d v →
        (∀ t < 6 * k, v t = zeroPairBlockWord k r t) → k ≤ d) := by
  let α := logb 2 3
  let x : ℝ := (6 / α - 3) * k
  let r := ⌊x⌋₊
  have hα : 0 < α := by unfold α; linarith only [logb_two_three_interval.1]
  have hαlo : (3 : ℝ) / 2 < α := logb_two_three_interval.1
  have hαhi : α < (5 : ℝ) / 3 := logb_two_three_interval.2
  have hx0 : 0 ≤ x :=
    mul_nonneg (sub_nonneg.mpr ((le_div_iff₀ hα).mpr (by linarith))) (by positivity)
  have hxk : x < k := by
    dsimp only [x]
    have hp : (6 : ℝ) / α < 4 := (div_lt_iff₀ hα).mpr (by linarith)
    simpa using mul_lt_mul_of_pos_right (show (6 : ℝ) / α - 3 < 1 by linarith)
      (show (0 : ℝ) < k by exact_mod_cast hk)
  have hfloor : (r : ℝ) ≤ x := Nat.floor_le hx0
  have hr : r < k := by exact_mod_cast hfloor.trans_lt hxk
  have hx1 : x < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hδ : (6 : ℝ) * k - (3 * (k : ℝ) + r) * α = (x - r) * α := by
    dsimp only [x]
    field_simp
    ring
  have hδ0 : 0 ≤ (6 : ℝ) * k - (3 * (k : ℝ) + r) * α := by
    rw [hδ]
    exact mul_nonneg (sub_nonneg.mpr hfloor) hα.le
  have hδ1 : (6 : ℝ) * k - (3 * (k : ℝ) + r) * α ≤ α := by
    rw [hδ]
    simpa using mul_le_mul_of_nonneg_right (show x - r ≤ 1 by linarith) hα.le
  refine ⟨r, hr, zeroPairBlockWord_count hr, ?_, ?_⟩
  · intro i hi j hj
    have hi' := zeroPairBlockWord_drift hr hδ0 hδ1 hi
    have hj' := zeroPairBlockWord_drift hr hδ0 hδ1 hj
    linarith only [hi'.2, hj'.1]
  · intro a d v h hv
    exact zeroPairBlockWord_swap_lower hr h hv

private theorem zeroPairBlockWord_mismatch {k r q i : ℕ} (hk : 0 < k)
    (hne : zeroPairBlockWord k r i ≠ zeroPairBlockWord k r ((i + 6 * q) % (6 * k))) :
    i % 6 = 5 ∧
      mechanicalWord k r 0 (i / 6) ≠ mechanicalWord k r 0 ((i / 6 + q) % k) := by
  let b := i / 6
  let j := i % 6
  have hj : j < 6 := Nat.mod_lt _ (by decide)
  have hi : i = 6 * b + j := by dsimp only [b, j]; omega
  have hr : (b + q) % k < k := Nat.mod_lt _ hk
  have he : (i + 6 * q) % (6 * k) = 6 * ((b + q) % k) + j := by
    have he' : i + 6 * q = (6 * k) * ((b + q) / k) + (6 * ((b + q) % k) + j) := by
      calc
        i + 6 * q = 6 * (b + q) + j := by rw [hi]; ring
        _ = 6 * ((b + q) % k + k * ((b + q) / k)) + j := by rw [Nat.mod_add_div]
        _ = _ := by ring
    rw [he', Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [he, zeroPairBlockWord_at k r _ _ hj] at hne
  have hw : zeroPairBlockWord k r i =
      if j < 2 then false else if j < 5 then true else mechanicalWord k r 0 b := by
    rw [hi, zeroPairBlockWord_at k r _ _ hj]
  rw [hw] at hne
  split_ifs at hne with h₂ h₅
  · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)
  · exact ⟨by omega, hne⟩

/-- 即使相邻交换距离线性增长，这个词族仍有失配至多两处的非零旋转。 -/
theorem zeroPairBlockWord_rotation_mismatches {k r : ℕ} (hk : 1 < k) (hr : r < k) :
    ∃ q, 0 < q ∧ q < 6 * k ∧
      ((Finset.range (6 * k)).filter fun t =>
        zeroPairBlockWord k r t ≠ zeroPairBlockWord k r ((t + q) % (6 * k))).card ≤ 2 := by
  by_cases hcop : Nat.Coprime r k
  · have hr0 : 0 < r := by
      by_contra! h
      have he : r = 0 := Nat.eq_zero_of_le_zero h
      simp [he, Nat.Coprime] at hcop
      omega
    obtain ⟨q, p, hq0, hq, _, hp⟩ := mechanical_word_close_rotation hr0 hr hcop 0
    refine ⟨6 * q, by omega, by omega, ?_⟩
    calc
      _ ≤ ({6 * p + 5, 6 * ((p + 1) % k) + 5} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro i hi
        obtain ⟨hi, hne⟩ := Finset.mem_filter.mp hi
        obtain ⟨hj, hm⟩ := zeroPairBlockWord_mismatch (by omega : 0 < k) hne
        have hi' : i / 6 < k := by have := Finset.mem_range.mp hi; omega
        have hindex : i = 6 * (i / 6) + 5 := by omega
        rw [hindex]
        rcases hp (i / 6) hi' hm with h | h
        · simp [h]
        · simp [h]
      _ ≤ 2 := Finset.card_le_two
  · obtain ⟨q, hq0, hq, hh⟩ := mechanical_word_exact_short_rotation hr hcop 0
    refine ⟨6 * q, by omega, by omega, ?_⟩
    have he : ((Finset.range (6 * k)).filter fun t =>
        zeroPairBlockWord k r t ≠ zeroPairBlockWord k r ((t + 6 * q) % (6 * k))) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hm := (zeroPairBlockWord_mismatch (by omega : 0 < k) (Finset.mem_filter.mp hi).2).2
      exact hm (hh (i / 6)).symm
    simp [he]

/-- 旋转失配判据对这一族给出线性长度的公共未来窗口。 -/
theorem zeroPairBlockWord_shared_window {k r : ℕ} (hk : 1 < k) (hr : r < k) :
    ∃ i j : ℕ, i < 6 * k ∧ j < 6 * k ∧ i ≠ j ∧
      SharedCyclicWindow (zeroPairBlockWord k r) (6 * k) i j (2 * k - 1) := by
  obtain ⟨q, hq0, hq, hm⟩ := zeroPairBlockWord_rotation_mismatches hk hr
  have hh := shared_window_of_rotation_mismatches (w := zeroPairBlockWord k r) (K := 3)
    hq0 hq (Nat.lt_succ_of_le hm)
  rwa [show 6 * k / 3 = 2 * k by omega] at hh

end Collatz
