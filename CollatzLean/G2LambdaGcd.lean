import CollatzLean.G8Split

/-! # 本原串的 ΛG 界，适用于任意约分分母
奇步旋转余项除以 G 后是不同的正奇数。按大小排列，用调和数控制倒数和。
-/
namespace Collatz.G2Lambda
open Real Finset

private theorem odd_sum (A : Finset ℕ) :
    (∑ k ∈ A, (1 : ℝ)/(2*k+1)) ≤ 1 + (harmonic (A.card-1) : ℝ)/2 := by
  induction A using Finset.induction_on_max with
  | empty => simp [harmonic]
  | insert a A ha ih =>
    have h : a ∉ A := fun hh => lt_irrefl a (ha a hh)
    rw [sum_insert h, card_insert_of_notMem h, Nat.add_sub_cancel]
    have hc : A.card ≤ a := by
      simpa using card_le_card (show A ⊆ range a from fun i hi => mem_range.mpr (ha i hi))
    cases he : A.card with
    | zero =>
      have hz := card_eq_zero.mp he
      rw [hz, sum_empty, add_zero]
      simpa [harmonic] using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
        (show (1 : ℝ) ≤ 2*a+1 by linarith [Nat.cast_nonneg (α := ℝ) a]))
    | succ m =>
      rw [he, Nat.add_sub_cancel] at ih
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      have hma : ((m+1 : ℕ) : ℝ) ≤ a := by exact_mod_cast (he ▸ hc : m+1 ≤ a)
      have hb := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2*((m+1 : ℕ) : ℝ))
        (show 2*((m+1 : ℕ) : ℝ) ≤ 2*a+1 by linarith)
      rw [one_div, one_div, mul_inv_rev] at hb
      rw [one_div]
      norm_num at hb ih ⊢
      linarith

private theorem rem_pos (w : ℕ → Bool) (S : ℕ) (hr : 1 ≤ wOdd w S) :
    0 < wRem w S := by
  induction S with
  | zero => simp [wOdd] at hr
  | succ S ih =>
    rw [wOdd] at hr
    rw [wRem]
    by_cases h : bit (w S) = 0
    · simp [h, ih (by omega)]
    · have : 0 < bit (w S) := by omega
      positivity

def cRot (w : ℕ → Bool) (S i : ℕ) := wRem (rotN w S i) S

private theorem rotAt (w : ℕ → Bool) {S : ℕ} (i j : ℕ) (hj : j < S) :
    rotN w S i j = w ((j+i)%S) := by
  induction i generalizing j with
  | zero => simp [rotN, Nat.mod_eq_of_lt hj]
  | succ i ih =>
    rw [rotN, rotW]
    split
    · rename_i h
      rw [ih _ h, show j+1+i = j+(i+1) by omega]
    · rw [ih 0 (by omega), show j+(i+1) = S+i by omega, Nat.add_mod_left, zero_add]

theorem cRot_inj {w : ℕ → Bool} {S : ℕ} (hw : WordPrimitive w S) :
    Set.InjOn (cRot w S) ↑(range S) := by
  suffices aux : ∀ i j : ℕ, i < j → j < S → cRot w S i ≠ cRot w S j by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (aux i j h (mem_range.mp hj) he).elim
    · exact h
    · exact (aux j i h (mem_range.mp hi) he.symm).elim
  intro i j hij hj he
  obtain ⟨n,rfl⟩ : ∃ n, S = n+1 := ⟨S-1, by omega⟩
  obtain ⟨t,ht,ht'⟩ := hw (j-i) (by omega) (by omega)
  have eq := word_determined (n+1) (rotN w (n+1) i) (rotN w (n+1) j)
    (by rw [wOdd_rotN, wOdd_rotN]) he ((t+(n+1)-i)%(n+1)) (Nat.mod_lt _ (by omega))
  rw [rotAt _ _ _ (Nat.mod_lt _ (by omega)), rotAt _ _ _ (Nat.mod_lt _ (by omega)),
    Nat.mod_add_mod, Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
    Nat.mod_eq_of_lt ht, show t+(n+1)-i+j = t+(j-i)+(n+1) by omega, Nat.add_mod_right] at eq
  exact ht' eq.symm

def oddIdx (w : ℕ → Bool) (S : ℕ) := (range S).filter fun i => bit (w i) = 1

theorem oddIdx_card (w : ℕ → Bool) (S : ℕ) : (oddIdx w S).card = wOdd w S := by
  unfold oddIdx
  induction S with
  | zero => simp [wOdd]
  | succ S ih =>
    rw [range_add_one, filter_insert, wOdd]
    have h := bit_le_one (w S)
    split
    · rw [card_insert_of_notMem (by simp), ih]; omega
    · omega

theorem gap_rot {w : ℕ → Bool} {S : ℕ} (hr : 1 ≤ wOdd w S)
    (hd : 3^wOdd w S < 2^S) :
    (S : ℝ)*log 2 - wOdd w S*log 3 =
      ∑ i ∈ oddIdx w S, log (1 + (wD w S : ℝ)/(3*cRot w S i)) := by
  have hs : 0 < S := by
    cases S with
    | zero => simp [wOdd] at hr
    | succ => omega
  have cp (i : ℕ) : (0 : ℝ) < cRot w S i := by
    obtain ⟨n,rfl⟩ : ∃ n, S = n+1 := ⟨S-1, by omega⟩
    exact_mod_cast rem_pos (rotN w (n+1) i) (n+1) (by rw [wOdd_rotN]; exact hr)
  have dp : (0 : ℝ) < wD w S := by exact_mod_cast G8.Split.Dz_pos w hd
  let f := fun i => log (cRot w S i : ℝ)
  have step (i : ℕ) (hi : i ∈ range S) :
      log 2 + (f (i+1) - f i) =
      if bit (w i) = 1 then log 3 + log (1 + (wD w S : ℝ)/(3*cRot w S i)) else 0 := by
    have e := congrArg (Int.cast : ℤ → ℝ) (G8.Split.rot_step w (mem_range.mp hi))
    change ((2 * (cRot w S (i+1) : ℤ) : ℤ) : ℝ) =
      ((3^bit (w i) * (cRot w S i : ℤ) + bit (w i) * wD w S : ℤ) : ℝ) at e
    simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] at e
    have hp := cp i
    have hp' := cp (i+1)
    unfold f
    rw [← add_sub_assoc, ← log_mul (by norm_num) hp'.ne', e]
    split
    · rename_i h
      rw [h, pow_one, Nat.cast_one, one_mul]
      have hm : 3*(cRot w S i : ℝ) + wD w S =
          3*(cRot w S i : ℝ)*(1+(wD w S : ℝ)/(3*cRot w S i)) := by field_simp
      rw [hm, log_mul (by positivity) (by positivity), log_mul (by norm_num) hp.ne']
      ring
    · rename_i h
      have h0 : bit (w i) = 0 := by have := bit_le_one (w i); omega
      simp [h0]
  have hh := sum_congr (rfl : range S = range S) step
  have hf : f S = f 0 := by simp [f, cRot, G8.Split.rot_period, rotN]
  rw [sum_add_distrib, sum_range_sub f, hf, sub_self, add_zero, sum_const, card_range,
    nsmul_eq_mul, ← sum_filter, sum_add_distrib, sum_const, nsmul_eq_mul] at hh
  change (S : ℝ)*log 2 = ((oddIdx w S).card : ℝ)*log 3 + _ at hh
  rw [oddIdx_card] at hh
  exact sub_eq_iff_eq_add'.mpr hh


/-- 以奇数点的半整数下标 k=(cᵢ/G-1)/2 作无重复计数。 -/
theorem lambda_gcd_harmonic {w : ℕ → Bool} {S : ℕ} (hw : WordPrimitive w S)
    (hr : 1 ≤ wOdd w S) (hd : 3^wOdd w S < 2^S) :
    ((S : ℝ)*log 2 - wOdd w S*log 3) * wG w S ≤
      (wD w S : ℝ)/3 * (1 + (harmonic (wOdd w S-1) : ℝ)/2) := by
  rw [gap_rot hr hd, sum_mul]
  obtain ⟨n,rfl⟩ : ∃ n, S = n+1 := by
    cases S with
    | zero => simp [wOdd] at hr
    | succ n => exact ⟨n,rfl⟩
  let G := wG w (n+1)
  let D : ℝ := wD w (n+1)
  let A := oddIdx w (n+1)
  let k := fun i => cRot w (n+1) i / G / 2
  have dp : 0 < D := by unfold D; exact_mod_cast G8.Split.Dz_pos w hd
  have eq (i : ℕ) (hi : i ∈ A) : cRot w (n+1) i = G * (2*k i+1) := by
    have h := mem_filter.mp hi
    have hl := mem_range.mp h.1
    have hp : cRot w (n+1) i % 2 = 1 := by
      rw [cRot, wRem_mod_two, rotAt _ _ _ (by omega), zero_add, Nat.mod_eq_of_lt hl, h.2]
    have hv : G ∣ cRot w (n+1) i := Int.natCast_dvd_natCast.mp (G_dvd_rotN w n i)
    have hm := Nat.mul_div_cancel' hv
    have ho : cRot w (n+1) i / G % 2 = 1 := by
      have he := congrArg (fun a : ℕ => a % 2) hm

      rw [Nat.mul_mod, hp] at he
      by_contra! hne
      rw [show cRot w (n+1) i / G % 2 = 0 by omega] at he
      simp at he
    unfold k
    rw [show 2*(cRot w (n+1) i / G / 2)+1 = cRot w (n+1) i / G by omega, hm]
  have hinj : Set.InjOn k ↑A := by
    intro i hi j hj he
    apply cRot_inj hw (mem_filter.mp hi).1 (mem_filter.mp hj).1
    rw [eq i hi, eq j hj, he]
  have hu := odd_sum (A.image k)
  rw [card_image_of_injOn hinj, sum_image hinj, show A.card = wOdd w (n+1) from oddIdx_card _ _] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (show 0 ≤ D/3 by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have cp : (0 : ℝ) < cRot w (n+1) i := by
    exact_mod_cast rem_pos (rotN w (n+1) i) (n+1) (by rw [wOdd_rotN]; exact hr)
  have hlog := log_le_sub_one_of_pos (show 0 < 1+D/(3*cRot w (n+1) i) by positivity)
  rw [add_sub_cancel_left] at hlog
  refine le_trans (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg G)) (le_of_eq ?_)
  have he : (cRot w (n+1) i : ℝ) = G * (2*(k i : ℝ)+1) := by exact_mod_cast eq i hi
  field_simp
  rw [he]
  ring

/-- 对所有分母同时成立的显式范围。 -/
theorem lambda_gcd_lt_six {w : ℕ → Bool} {S : ℕ} (hw : WordPrimitive w S)
    (hr : 1 ≤ wOdd w S) (hd : 3^wOdd w S < 2^S) (hR : wOdd w S ≤ 2^47) :
    ((S : ℝ)*log 2 - wOdd w S*log 3) * wG w S < 6 * (wD w S : ℝ) := by
  have dp : (0 : ℝ) < wD w S := by exact_mod_cast G8.Split.Dz_pos w hd
  have hh : (harmonic (wOdd w S-1) : ℝ) < 34 := by
    apply lt_of_le_of_lt (harmonic_le_one_add_log _)
    by_cases hz : wOdd w S-1 = 0
    · simp [hz]
    have hl : (0 : ℝ) < (↑(wOdd w S-1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hu : (↑(wOdd w S-1 : ℕ) : ℝ) ≤ 2^47 := by exact_mod_cast ((Nat.sub_le _ _).trans hR)
    have h := Real.log_le_log hl hu
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  refine lt_of_le_of_lt (lambda_gcd_harmonic hw hr hd) ?_
  nlinarith [mul_lt_mul_of_pos_left hh dp]

end Collatz.G2Lambda
