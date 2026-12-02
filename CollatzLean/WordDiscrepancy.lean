import CollatzLean.NearMechanical

/-! # 前缀计数差与相邻交换 -/

namespace Collatz

/-- 沿固定切口的前缀计数差总和。 -/
def prefixCountCost (S : ℕ) (u v : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range S, ((wOdd u i : ℤ) - wOdd v i).natAbs

private theorem prefix_run_count_lt {u v : ℕ → Bool} {p q : ℕ}
    (he : wOdd u p = wOdd v p) (hm : u p ≠ v p) (hpq : p < q)
    (hc : ∀ t, p ≤ t → t < q → v t = v p) :
    if v p then wOdd u q < wOdd v q else wOdd v q < wOdd u q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [wOdd, wOdd]
    by_cases hp : p = q
    · subst q
      cases hv : v p <;> cases hu : u p <;> simp_all [bit]
    · have hp' : p < q := by omega
      have hlt := ih hp' (fun t hpt ht => hc t hpt (by omega))
      have hvq := hc q (by omega) (by omega)
      rw [hvq]
      have hb := bit_le_one (u q)
      cases hv : v p <;> simp [hv, bit] at hlt ⊢ <;> cases hu : u q <;> simp [hu] at * <;> omega

private theorem exists_prefix_cost_decreasing_swap {S : ℕ} {u v : ℕ → Bool}
    (hc : wOdd u S = wOdd v S) (hne : ∃ p, p < S ∧ u p ≠ v p) :
    ∃ q, 0 < q ∧ q < S ∧
      prefixCountCost S u (fun t => v (Equiv.swap (q - 1) q t)) + 1 = prefixCountCost S u v := by
  let p := Nat.find hne
  have hp : p < S ∧ u p ≠ v p := Nat.find_spec hne
  have hprefix : wOdd u p = wOdd v p :=
    (w_congr fun t ht => by
      by_contra he
      exact Nat.find_min hne ht ⟨ht.trans hp.1, he⟩).1
  have hex : ∃ q, p ≤ q ∧ q < S ∧ v q ≠ v p := by
    by_contra! hh
    have hlt := prefix_run_count_lt hprefix hp.2 hp.1 (fun t hpt ht => hh t hpt ht)
    rw [hc] at hlt
    split at hlt <;> omega
  let q := Nat.find hex
  have hq : p ≤ q ∧ q < S ∧ v q ≠ v p := Nat.find_spec hex
  have hpq : p < q := lt_of_le_of_ne hq.1 fun he => hq.2.2 (congrArg v he.symm)
  have hconst (t : ℕ) (hpt : p ≤ t) (ht : t < q) : v t = v p := by
    by_contra he
    exact Nat.find_min hex ht ⟨hpt, ht.trans hq.2.1, he⟩
  have hnear := hconst (q - 1) (by omega) (by omega)
  have hsign := prefix_run_count_lt hprefix hp.2 hpq hconst
  let v' := fun t => v (Equiv.swap (q - 1) q t)
  have hdiff (i : ℕ) : (wOdd v' i : ℤ) - wOdd v i =
      if i = q then (bit (v q) : ℤ) - bit (v p) else 0 := by
    unfold v'
    rw [odd_swap_error (by omega : q - 1 < q), hnear]
    have he : (q - 1 < i ∧ i ≤ q) ↔ i = q := by omega
    simp only [he]
  have hrest (i : ℕ) (hi : i ≠ q) : wOdd v' i = wOdd v i := by
    have h := hdiff i
    simp only [ite_eq_right hi] at h
    omega
  have hcost :
      ((wOdd u q : ℤ) - wOdd v' q).natAbs + 1 = ((wOdd u q : ℤ) - wOdd v q).natAbs := by
    have h := hdiff q
    simp only [ite_true] at h
    have hne' := hq.2.2
    cases hpv : v p <;> cases hqv : v q <;>
      simp [hpv, hqv, bit] at h hsign hne' <;> omega
  refine ⟨q, by omega, hq.2.1, ?_⟩
  change prefixCountCost S u v' + 1 = prefixCountCost S u v
  unfold prefixCountCost
  have hmem : q ∈ Finset.range S := Finset.mem_range.mpr hq.2.1
  rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
  rw [add_assoc, hcost]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hrest i (Finset.ne_of_mem_erase hi)]

/-- 两个等权串之间可以只用不跨切口的相邻交换，且步数恰好是前缀计数差的总和。
两串在长度 S 以外一致时，交换链的终点就是目标词本身。 -/
theorem cyclic_swap_chain_of_prefix_cost {S : ℕ} {u v : ℕ → Bool}
    (hc : wOdd u S = wOdd v S) (htail : ∀ t, S ≤ t → u t = v t) :
    CyclicSwapChain S u (prefixCountCost S u v) v := by
  generalize he : prefixCountCost S u v = d
  induction d using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    by_cases h : ∃ i, i < S ∧ u i ≠ v i
    · obtain ⟨q, hq0, hqS, hcost⟩ := exists_prefix_cost_decreasing_swap hc h
      let v' := fun t => v (Equiv.swap (q - 1) q t)
      change prefixCountCost S u v' + 1 = prefixCountCost S u v at hcost
      have htotal : wOdd u S = wOdd v' S := by
        have h := odd_swap_error (by omega : q - 1 < q) v S
        simp [show ¬ S ≤ q by omega] at h
        change wOdd u S = wOdd (fun t => v (Equiv.swap (q - 1) q t)) S
        omega
      have htail' (t : ℕ) (ht : S ≤ t) : u t = v' t := by
        simp only [v', Equiv.swap_apply_of_ne_of_ne (show t ≠ q - 1 by omega) (show t ≠ q by omega)]
        exact htail t ht
      have hv' := ih (prefixCountCost S u v') (by omega) htotal htail' rfl
      have hv := hv'.swap (q - 1) (by omega : q - 1 < S)
      have hnext : (q - 1 + 1) % S = q := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mod_eq_of_lt hqS]
      rw [hnext] at hv
      have he' : prefixCountCost S u v' + 1 = d := hcost.trans he
      simpa only [he', v', Equiv.swap_apply_self] using hv
    · have huv : u = v := by
        funext t
        by_cases ht : t < S
        · by_contra hh
          exact h ⟨t, ht, hh⟩
        · exact htail t (by omega)
      subst v
      rw [← he, show prefixCountCost S u u = 0 by simp [prefixCountCost]]
      exact .base

/-- 只比较前 S 位时，仍能用同样的步数达到目标前缀。 -/
theorem cyclic_swap_chain_prefix_agreement {S : ℕ} {u v : ℕ → Bool}
    (hc : wOdd u S = wOdd v S) :
    ∃ w, CyclicSwapChain S u (prefixCountCost S u v) w ∧ ∀ t < S, w t = v t := by
  let w := fun t => if t < S then v t else u t
  have hw (t : ℕ) (ht : t < S) : w t = v t := ite_eq_left ht
  have hcost : prefixCountCost S u w = prefixCountCost S u v := by
    unfold prefixCountCost
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [(w_congr fun t ht => hw t (ht.trans hi')).1]
  have htotal : wOdd u S = wOdd w S := hc.trans (w_congr hw).1.symm
  have hp (t : ℕ) (ht : S ≤ t) : u t = w t := (ite_eq_right (not_lt_of_ge ht)).symm
  exact ⟨w, hcost ▸ cyclic_swap_chain_of_prefix_cost htotal hp, hw⟩

/-- 偏差宽度控制每个前缀相对于同斜率机械词的奇步计数误差。 -/
theorem prefix_count_error_le_of_wordDrift {S R a i : ℕ} {v : ℕ → Bool} {W : ℝ}
    (hRS : R < S) (hR : wOdd v S = R) (hiS : i ≤ S)
    (hwidth : ∀ x ≤ S, ∀ y ≤ S, wordDrift v x - wordDrift v y ≤ W) :
    |(wOdd (mechanicalWord S R a) i : ℝ) - wOdd v i| ≤ W / Real.logb 2 3 + 1 := by
  let u := mechanicalWord S R a
  let α := Real.logb 2 3
  have hα : 0 < α := Real.logb_pos (by norm_num) (by norm_num)
  have hS : (0 : ℝ) < S := by exact_mod_cast (show 0 < S by omega)
  have hzero : wordDrift v 0 = 0 := by simp [wordDrift, wOdd]
  have hcount (i : ℕ) :
      (wOdd u i : ℝ) * S + ((i * R + a) % S : ℕ) = (i : ℝ) * R + (a % S : ℕ) := by
    have hi := Nat.mod_add_div (i * R + a) S
    rw [← mechanical_word_prefix_count hRS a i] at hi
    have ha := Nat.mod_add_div a S
    have hiR : (((i * R + a) % S : ℕ) : ℝ) +
        (S : ℝ) * ((wOdd u i : ℝ) + ((a / S : ℕ) : ℝ)) = (i : ℝ) * R + a := by
      exact_mod_cast hi
    have haR : ((a % S : ℕ) : ℝ) + (S : ℝ) * ((a / S : ℕ) : ℝ) = a := by
      exact_mod_cast ha
    linear_combination hiR - haR
  let t : ℝ := (i : ℝ) / S
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have ht1 : t ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast hiS)
  have hv0 : |wordDrift v i| ≤ W := by
    have h₁ := hwidth i hiS 0 (Nat.zero_le S)
    have h₂ := hwidth 0 (Nat.zero_le S) i hiS
    rw [hzero] at h₁ h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hvS : |wordDrift v i - wordDrift v S| ≤ W :=
    abs_le.mpr ⟨by linarith only [hwidth S le_rfl i hiS], hwidth i hiS S le_rfl⟩
  have hchord : |(1 - t) * wordDrift v i + t * (wordDrift v i - wordDrift v S)| ≤ W :=
    calc
      _ ≤ |(1 - t) * wordDrift v i| + |t * (wordDrift v i - wordDrift v S)| := abs_add_le _ _
      _ ≤ (1 - t) * W + t * W := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
        exact add_le_add (mul_le_mul_of_nonneg_left hv0 (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left hvS ht0)
      _ = W := by ring
  have hv : |(wOdd v i : ℝ) - (i : ℝ) * R / S| ≤ W / α := by
    have he : ((wOdd v i : ℝ) - (i : ℝ) * R / S) * α =
        (1 - t) * wordDrift v i + t * (wordDrift v i - wordDrift v S) := by
      dsimp only [wordDrift, t, α]
      rw [hR]
      field_simp
      ring
    rw [← he, abs_mul, abs_of_pos hα] at hchord
    exact (le_div_iff₀ hα).mpr hchord
  have hu : |(wOdd u i : ℝ) - (i : ℝ) * R / S| ≤ 1 := by
    have hri : (((i * R + a) % S : ℕ) : ℝ) ≤ S :=
      by exact_mod_cast (Nat.mod_lt _ (by omega : 0 < S)).le
    have hra : (((a % S : ℕ) : ℝ)) ≤ S :=
      by exact_mod_cast (Nat.mod_lt _ (by omega : 0 < S)).le
    have h₁ : (wOdd u i : ℝ) * S - (i : ℝ) * R ≤ S := by
      have : (0 : ℝ) ≤ ((i * R + a) % S : ℕ) := by positivity
      linarith only [hcount i, hra, this]
    have h₂ : -(S : ℝ) ≤ (wOdd u i : ℝ) * S - (i : ℝ) * R := by
      have : (0 : ℝ) ≤ (a % S : ℕ) := by positivity
      linarith only [hcount i, hri, this]
    apply abs_le.mpr
    constructor
    · have h := (le_div_iff₀ hS).mpr (show (-(1 : ℝ) - wOdd u i) * S ≤ -(i : ℝ) * R by
        linarith only [h₂])
      rw [neg_mul, neg_div] at h
      linarith
    · have h := (le_div_iff₀ hS).mpr (show ((wOdd u i : ℝ) - 1) * S ≤ (i : ℝ) * R by
        linarith only [h₁])
      linarith
  calc
    |(wOdd u i : ℝ) - wOdd v i| ≤
        |(wOdd u i : ℝ) - (i : ℝ) * R / S| + |(wOdd v i : ℝ) - (i : ℝ) * R / S| := by
      simpa only [abs_sub_comm ((i : ℝ) * R / S) (wOdd v i)] using
        abs_sub_le (wOdd u i : ℝ) ((i : ℝ) * R / S) (wOdd v i)
    _ ≤ W / α + 1 := by linarith only [hu, hv]

/-- 把逐前缀的计数界相加，得到到同斜率机械词的线性运输代价上界。 -/
theorem prefix_cost_le_of_wordDrift {S R a : ℕ} {v : ℕ → Bool} {W : ℝ}
    (hRS : R < S) (hR : wOdd v S = R)
    (hwidth : ∀ i ≤ S, ∀ j ≤ S, wordDrift v i - wordDrift v j ≤ W) :
    (prefixCountCost S (mechanicalWord S R a) v : ℝ) ≤
      S * (W / Real.logb 2 3 + 1) := by
  let u := mechanicalWord S R a
  unfold prefixCountCost
  push_cast
  calc
    _ ≤ ∑ _i ∈ Finset.range S, (W / Real.logb 2 3 + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      change (((wOdd u i : ℤ) - wOdd v i).natAbs : ℝ) ≤ _
      calc
        _ = |(wOdd u i : ℝ) - wOdd v i| := by
          rw [← Int.cast_natCast (R := ℝ), ← Int.abs_eq_natAbs]
          push_cast
          rfl
        _ ≤ _ := prefix_count_error_le_of_wordDrift hRS hR (Finset.mem_range.mp hi).le hwidth
    _ = _ := by simp [mul_add]

/-- 只需前 S 位一致的意义下，低偏差串可以用线性步数从同斜率机械词得到。 -/
theorem near_mechanical_of_small_wordDrift {S R a : ℕ} {v : ℕ → Bool} {W : ℝ}
    (hRS : R < S) (hR : wOdd v S = R)
    (hwidth : ∀ i ≤ S, ∀ j ≤ S, wordDrift v i - wordDrift v j ≤ W) :
    ∃ d w, CyclicSwapChain S (mechanicalWord S R a) d w ∧ (∀ t < S, w t = v t) ∧
      (d : ℝ) ≤ S * (W / Real.logb 2 3 + 1) := by
  obtain ⟨w, hw, hprefix⟩ := cyclic_swap_chain_prefix_agreement
    ((mechanical_word_wOdd hRS a).trans hR.symm)
  exact ⟨_, w, hw, hprefix, prefix_cost_le_of_wordDrift hRS hR hwidth⟩

/-- 从前缀奇步数中扣除名义密度 R/S，再乘 S，得到整数偏差。 -/
def scaledPrefixDiscrepancy (S R : ℕ) (w : ℕ → Bool) (i : ℕ) : ℤ :=
  (S : ℤ) * wOdd w i - (R : ℤ) * i

/-- 扣除线性趋势后，前缀计数偏差的宽度小于 1，恰好刻画同斜率机械词。
条件在整数尺度上写成宽度小于 S。 -/
theorem small_scaled_discrepancy_iff_mechanical {S R : ℕ} {w : ℕ → Bool} (hRS : R < S) :
    (∀ i ≤ S, ∀ j ≤ S, scaledPrefixDiscrepancy S R w i - scaledPrefixDiscrepancy S R w j < S) ↔
      ∃ a < S, ∀ t < S, w t = mechanicalWord S R a t := by
  let f := scaledPrefixDiscrepancy S R w
  have hzero : f 0 = 0 := by simp [f, scaledPrefixDiscrepancy, wOdd]
  constructor
  · intro h
    let I := Finset.range (S + 1)
    have hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    let A := I.sup' hI f
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' hI f
    have hAj : A = f j := he
    have hj' : j ≤ S := by
      have := Finset.mem_range.mp hj
      omega
    have hmax (i : ℕ) (hi : i ≤ S) : f i ≤ A :=
      Finset.le_sup' f (Finset.mem_range.mpr (by omega) : i ∈ I)
    have hA0 : 0 ≤ A := by simpa only [hzero] using hmax 0 (Nat.zero_le S)
    have hAS : A < S := by
      have hh := h j hj' 0 (Nat.zero_le S)
      change f j - f 0 < (S : ℤ) at hh
      simpa only [hAj, hzero, sub_zero] using hh
    let a := A.toNat
    have ha : (a : ℤ) = A := Int.toNat_of_nonneg hA0
    have haS : a < S := by exact_mod_cast (ha.symm ▸ hAS)
    have hprefix (i : ℕ) (hi : i ≤ S) : wOdd w i = wOdd (mechanicalWord S R a) i := by
      have hlo : f i ≤ (a : ℤ) := ha ▸ hmax i hi
      have hhi : (a : ℤ) - f i < S := by
        simpa only [ha, hAj] using h j hj' i hi
      have hdiv : (i * R + a) / S = wOdd w i := by
        apply Nat.div_eq_of_lt_le
        · exact_mod_cast (show (wOdd w i : ℤ) * S ≤ (i : ℤ) * R + a by
            dsimp only [f, scaledPrefixDiscrepancy] at hlo
            linarith only [hlo])
        · exact_mod_cast (show (i : ℤ) * R + a < ((wOdd w i : ℤ) + 1) * S by
            dsimp only [f, scaledPrefixDiscrepancy] at hhi
            linarith only [hhi])
      simpa only [hdiv, Nat.div_eq_of_lt haS, add_zero] using
        (mechanical_word_prefix_count hRS a i).symm
    refine ⟨a, haS, ?_⟩
    intro t ht
    apply bit_inj
    have h := hprefix (t + 1) (by omega)
    rw [wOdd, wOdd, hprefix t ht.le] at h
    omega
  · rintro ⟨a, ha, hword⟩ i hi j hj
    have hcount (t : ℕ) (ht : t ≤ S) :
        f t = (a : ℤ) - ((t * R + a) % S : ℕ) := by
      have hprefix := (w_congr fun x hx => hword x (hx.trans_le ht)).1
      have hdiv := mechanical_word_prefix_count hRS a t
      rw [Nat.div_eq_of_lt ha, add_zero, ← hprefix] at hdiv
      have hmod := Nat.mod_add_div (t * R + a) S
      rw [← hdiv] at hmod
      have hmod' : (((t * R + a) % S : ℕ) : ℤ) + (S : ℤ) * wOdd w t = (t : ℤ) * R + a :=
        by exact_mod_cast hmod
      dsimp only [f, scaledPrefixDiscrepancy]
      linarith only [hmod']
    change f i - f j < S
    rw [hcount i hi, hcount j hj]
    have h := Nat.mod_lt (j * R + a) (by omega : 0 < S)
    omega

end Collatz
