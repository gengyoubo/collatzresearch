import CollatzLean.G8_1

/-! # G8.1：当 2^S / 3^R 趋于 1 时，非零进位所占区间的限制。
用整数幂比较保留严格不等式。所有结论均允许非本原串。 -/

namespace Collatz.G8.SmallGap
open Split

/-- 若从 L 到 S 没有进位，累积进位只乘以这一段的 3 的幂。 -/
theorem zero_tail (w : ℕ → Bool) (κ : ℕ → ℤ) {L S : ℕ}
    (hl : L ≤ S) (ht : ∀ t, L ≤ t → t < S → κ t = 0) :
    3^wOdd w L * carryNum w κ S = 3^wOdd w S * carryNum w κ L := by
  induction S, hl using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have h := ih (fun t h1 h2 => ht t h1 (by omega))
    rw [carryNum, ht i hi (by omega), mul_zero, add_zero, wOdd, pow_add]
    linear_combination (3:ℤ)^bit (w i) * h

/-- 取起点使非零进位全部落在前 L 步。Z 为这 L 步进位加权分子的相反数。 -/
theorem block (w : ℕ → Bool) {S L : ℕ} (hlt : 3^wOdd w S < 2^S)
    (hl : L ≤ S) (ht : ∀ t, L ≤ t → t < S → fcarry w S t = 0)
    {Z : ℤ} (hz : carryNum w (fcarry w S) L = -Z) :
    3^wOdd w L * rmd w S 0 = 3^wOdd w S * Z ∧
    2^L * rmd w S L = 2^S * Z := by
  have hh := zero_tail w (fcarry w S) hl ht
  rw [carryNum_fcarry w hlt, hz] at hh
  have hm := carryNum_mul w (D := Dz w S) (κ := fcarry w S) (r := rmd w S) L
    (fun t h => fcarry_mul w (h.trans_le hl))
  rw [hz] at hm
  unfold Dz at hm
  constructor
  · linear_combination -hh
  · linear_combination hm - hh

theorem block_bounds (w : ℕ → Bool) {S L : ℕ} (hlt : 3^wOdd w S < 2^S)
    (hr : 0 < rmd w S 0) (hl : L ≤ S)
    (ht : ∀ t, L ≤ t → t < S → fcarry w S t = 0) :
    (3:ℤ)^wOdd w S < 3^wOdd w L * Dz w S ∧
    (2:ℤ)^S < 2^L * Dz w S := by
  let Z := -carryNum w (fcarry w S) L
  obtain ⟨h1,h2⟩ := block w hlt hl ht (Z := Z) (by simp [Z])
  have hp : 0 < (3:ℤ)^wOdd w S * Z := by rw [← h1]; positivity
  have hz : 1 ≤ Z := by
    have := pos_of_mul_pos_right hp (by positivity)
    omega
  have hd := Dz_pos w hlt
  constructor
  · calc
      _ ≤ (3:ℤ)^wOdd w S * Z := le_mul_of_one_le_right (by positivity) hz
      _ = _ := h1.symm
      _ < _ := mul_lt_mul_of_pos_left (show rmd w S 0 < Dz w S from
        Int.emod_lt_of_pos _ hd) (by positivity)
  · calc
      _ ≤ (2:ℤ)^S * Z := le_mul_of_one_le_right (by positivity) hz
      _ = _ := h2.symm
      _ < _ := mul_lt_mul_of_pos_left (show rmd w S L < Dz w S from
        Int.emod_lt_of_pos _ hd) (by positivity)

/-- 一次 −1 和一次正进位 j，其余均为 0。两个端点同时限制 Z = 3^v − j·2^h。 -/
theorem pair_bounds (w : ℕ → Bool) {S h v : ℕ} (hlt : 3^wOdd w S < 2^S)
    (hp : 0 < h) (hs : h < S) (hn : fcarry w S 0 = -1)
    (hz : ∀ t, 0 < t → t < S → t ≠ h → fcarry w S t = 0)
    (hv : wOdd w (h+1) = bit (w 0) + v)
    {j : ℤ} (hj : fcarry w S h = j) (hpos : j = 1 ∨ j = 2) :
    let Z := (3:ℤ)^v - j*2^h
    0 < Z ∧ 3^wOdd w S * Z < 3^v * Dz w S ∧
    j*2^S * Z < 2^(h+1) * Dz w S := by
  let Z := (3:ℤ)^v - j*2^h
  have hd := Dz_pos w hlt
  have hr (t : ℕ) : rmd w S t < Dz w S := Int.emod_lt_of_pos _ hd
  have he := fcarry_mul w (show 0 < S by omega)
  rw [hn] at he
  have hc : carryNum w (fcarry w S) (h+1) = -Z := by
    have hh := zero_tail w (fcarry w S) (L := 1) (S := h) hp
      (fun t ht ht' => hz t ht (by omega) (by omega))
    have hc1 : carryNum w (fcarry w S) 1 = -1 := by simp [carryNum, hn]
    rw [wOdd_one, hc1] at hh
    have hpow : (3:ℤ)^wOdd w h * 3^bit (w h) = 3^bit (w 0) * 3^v := by
      have heq : wOdd w h + bit (w h) = bit (w 0) + v := hv
      rw [← pow_add, heq, pow_add]
    rw [carryNum, hj]
    apply mul_left_cancel₀ (show (3:ℤ)^bit (w 0) ≠ 0 by positivity)
    unfold Z
    linear_combination (3:ℤ)^bit (w h) * hh - hpow
  obtain ⟨h1,h2⟩ := block w hlt hs (fun t ht ht' =>
    hz t (by omega) ht' (by omega)) hc
  rw [hv, pow_add] at h1
  have hfirst : (3:ℤ)^bit (w 0) * rmd w S 0 < Dz w S := by linarith [hr 1]
  have hlast : j * rmd w S (h+1) < Dz w S := by
    have eq := fcarry_mul w hs
    rw [hj] at eq
    rcases hpos with rfl | rfl
    · simpa using hr (h+1)
    · cases hbit : w h <;> simp [hbit, bit] at eq <;> linarith [hr h, hd]
  have hne : rmd w S 0 ≠ 0 := by
    intro hr0
    rw [hr0, mul_zero] at he
    have := Dz_odd w (show 1 ≤ S by omega)
    apply this
    exact ⟨rmd w S 1, by linarith⟩
  have hp0 : 0 < rmd w S 0 :=
    lt_of_le_of_ne (Int.emod_nonneg _ hd.ne') (Ne.symm hne)
  change 0 < Z ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · have hz' : 0 < (3:ℤ)^wOdd w S * Z := by rw [← h1]; positivity
    exact pos_of_mul_pos_right hz' (by positivity)
  · rw [← h1, mul_comm ((3:ℤ)^bit (w 0)), mul_assoc]
    exact mul_lt_mul_of_pos_left hfirst (by positivity)
  · rw [mul_assoc, ← h2, mul_left_comm]
    exact mul_lt_mul_of_pos_left hlast (by positivity)

end Collatz.G8.SmallGap
