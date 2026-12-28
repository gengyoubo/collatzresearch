import CollatzLean.GcdBound

/-! 同时覆盖正负号的循环整性判据。u 是有符号分子，分母 q 为正。
    所有整除和取余均按欧几里得除法。 -/
namespace Collatz.FloorCycle

def err (w : ℕ → Bool) (u : ℕ → ℤ) (q : ℤ) (i : ℕ) : ℤ :=
  2*(u (i+1) / q) - (3:ℤ)^bit (w i)*(u i / q) - bit (w i)

theorem err_identity {w : ℕ → Bool} {u : ℕ → ℤ} {q : ℤ} {i : ℕ}
    (hs : 2*u (i+1) = (3:ℤ)^bit (w i)*u i + q*bit (w i)) :
    2*(u (i+1) % q) + q * err w u q i = (3:ℤ)^bit (w i)*(u i % q) := by
  unfold err
  rw [Int.emod_def, Int.emod_def]
  linear_combination hs

theorem err_range {w : ℕ → Bool} {u : ℕ → ℤ} {q : ℤ} {i : ℕ}
    (hq : 0 < q) (hs : 2*u (i+1) = (3:ℤ)^bit (w i)*u i + q*bit (w i)) :
    -2 < err w u q i ∧ err w u q i < (3:ℤ)^bit (w i) := by
  have he := err_identity (w:=w) hs
  have a := Int.emod_nonneg (u i) hq.ne'
  have b := Int.emod_lt_of_pos (u i) hq
  have c := Int.emod_nonneg (u (i+1)) hq.ne'
  have d := Int.emod_lt_of_pos (u (i+1)) hq
  have hp : 0 < (3:ℤ)^bit (w i) := by positivity
  constructor
  · apply lt_of_mul_lt_mul_left _ hq.le
    linarith [mul_nonneg hp.le a]
  · apply lt_of_mul_lt_mul_left _ hq.le
    linarith [mul_lt_mul_of_pos_left b hp]

/-- 正分母差时，非整数解在某一步向下取整后出现 -1。 -/
theorem deficit {w : ℕ → Bool} {u : ℕ → ℤ} {q : ℤ} {S : ℕ}
    (hq : 0 < q) (hc : u S = u 0)
    (hs : ∀ i < S, 2*u (i+1) = (3:ℤ)^bit (w i)*u i + q*bit (w i))
    (hd : (3:ℤ)^wOdd w S < 2^S) (hn : ¬ q ∣ u 0) :
    ∃ i < S, err w u q i = -1 := by
  by_contra! bad
  have aux : ∀ i ≤ S, (2:ℤ)^i * (u i % q) ≤ 3^wOdd w i * (u 0 % q) := by
    intro i hi
    induction i with
    | zero => simp [wOdd]
    | succ i ih =>
      have hi' : i < S := hi
      have he := err_identity (w:=w) (hs i hi')
      have hr := (err_range (w:=w) hq (hs i hi')).1
      have hz : 0 ≤ err w u q i := by specialize bad i hi'; omega
      rw [pow_succ, wOdd, pow_add]
      have ht : 2*(u (i+1)%q) ≤ (3:ℤ)^bit (w i)*(u i%q) := by
        linarith [mul_nonneg hq.le hz]
      linear_combination (2:ℤ)^i * ht + (3:ℤ)^bit (w i) * (ih hi'.le)
  have h := aux S le_rfl
  rw [hc] at h
  have hp : 0 < u 0 % q :=
    lt_of_le_of_ne (Int.emod_nonneg _ hq.ne') (Ne.symm (mt Int.dvd_of_emod_eq_zero hn))
  exact (mul_lt_mul_of_pos_right hd hp).not_ge h

/-- 负分母差时，非整数解在某个奇步出现正误差。 -/
theorem surplus {w : ℕ → Bool} {u : ℕ → ℤ} {q : ℤ} {S : ℕ}
    (hq : 0 < q) (hc : u S = u 0)
    (hs : ∀ i < S, 2*u (i+1) = (3:ℤ)^bit (w i)*u i + q*bit (w i))
    (hd : (2:ℤ)^S < 3^wOdd w S) (hn : ¬ q ∣ u 0) :
    ∃ i < S, 0 < err w u q i := by
  by_contra! bad
  have aux : ∀ i ≤ S, (3:ℤ)^wOdd w i * (u 0 % q) ≤ 2^i * (u i % q) := by
    intro i hi
    induction i with
    | zero => simp [wOdd]
    | succ i ih =>
      have hi' : i < S := hi
      have he := err_identity (w:=w) (hs i hi')
      rw [pow_succ, wOdd, pow_add]
      have ht : (3:ℤ)^bit (w i)*(u i%q) ≤ 2*(u (i+1)%q) := by
        linarith [mul_nonpos_of_nonneg_of_nonpos hq.le (bad i hi')]
      linear_combination (2:ℤ)^i * ht + (3:ℤ)^bit (w i) * (ih hi'.le)
  have h := aux S le_rfl
  rw [hc] at h
  have hp : 0 < u 0 % q :=
    lt_of_le_of_ne (Int.emod_nonneg _ hq.ne') (Ne.symm (mt Int.dvd_of_emod_eq_zero hn))
  exact (mul_lt_mul_of_pos_right hd hp).not_ge h

theorem positive_test {w : ℕ → Bool} {u : ℕ → ℤ} {q : ℤ} {S : ℕ}
    (hq : 0 < q) (hc : u S = u 0)
    (hs : ∀ i < S, 2*u (i+1) = (3:ℤ)^bit (w i)*u i + q*bit (w i))
    (hd : (3:ℤ)^wOdd w S < 2^S)
    (test : ∀ i < S, (u i / q) % 2 = bit (w i)) : q ∣ u 0 := by
  by_contra hn
  obtain ⟨i,hi,he⟩ := deficit hq hc hs hd hn
  specialize test i hi
  unfold err at he
  cases h : w i <;> simp [h,bit] at he test <;> omega

theorem negative_test {w : ℕ → Bool} {u : ℕ → ℤ} {q : ℤ} {S : ℕ}
    (hq : 0 < q) (hc : u S = u 0)
    (hs : ∀ i < S, 2*u (i+1) = (3:ℤ)^bit (w i)*u i + q*bit (w i))
    (hd : (2:ℤ)^S < 3^wOdd w S)
    (test : ∀ i < S, w i = true → (u (i+1) / q) % 3 = 2) : q ∣ u 0 := by
  by_contra hn
  obtain ⟨i,hi,he⟩ := surplus hq hc hs hd hn
  have hr := (err_range (w:=w) hq (hs i hi)).2
  unfold err at he hr
  cases h : w i with
  | false => simp [h,bit] at he hr; omega
  | true =>
    specialize test i hi h
    simp [h,bit] at he hr
    omega

end Collatz.FloorCycle
