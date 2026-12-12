import CollatzLean.AffineGcd

namespace Collatz

private theorem word_odd_le_length (w : ℕ → Bool) (n : ℕ) : wOdd w n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wOdd]
    have := bit_le_one (w n)
    omega

/-- The affine constant of a block plus its denominator is at most `2^e * 3^r`,
where `e` and `r` count the even and odd steps of the block. -/
theorem wRem_add_pow_le (w : ℕ → Bool) (n : ℕ) :
    wRem w n + 2 ^ n ≤ 2 ^ (n - wOdd w n) * 3 ^ wOdd w n := by
  induction n with
  | zero => simp [wRem, wOdd]
  | succ n ih =>
    have h := word_odd_le_length w n
    cases hw : w n with
    | false =>
      have hb : bit (w n) = 0 := by simp [hw, bit]
      simp only [wRem, wOdd, hb, pow_zero, one_mul, zero_mul, add_zero]
      rw [show n + 1 - wOdd w n = (n - wOdd w n) + 1 by omega, pow_succ, pow_succ]
      nlinarith only [ih, Nat.zero_le (wRem w n)]
    | true =>
      have hb : bit (w n) = 1 := by simp [hw, bit]
      simp only [wRem, wOdd, hb, pow_one, one_mul, Nat.succ_sub_succ_eq_sub]
      rw [pow_succ (3 : ℕ), pow_succ (2 : ℕ) n]
      nlinarith only [ih]

private theorem rem_eq_of_dvd {D q t x y : ℕ} (hq : D.Coprime q)
    (hx : x < D) (hy : y < D) (hdx : D ∣ q * x + t) (hdy : D ∣ q * y + t) : x = y := by
  have sub_eq_zero {a b : ℕ} (ha : a < D) (hdiv : D ∣ a - b) : a - b = 0 := by
    by_contra hzero
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hzero) hdiv
    omega
  have hdiv {a b : ℕ} (ha : D ∣ q * a + t) (hb : D ∣ q * b + t) : D ∣ a - b := by
    apply hq.dvd_mul_left.mp
    have hsub := Nat.dvd_sub ha hb
    rwa [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib] at hsub
  have hxy := sub_eq_zero hx (hdiv hdx hdy)
  have hyx := sub_eq_zero hy (hdiv hdy hdx)
  omega

/-- At fixed block length and odd count, a prefix with `2^e * 3^r ≤ D` is determined
by its suffix and the full word's numerator divisibility by `D`. -/
theorem word_prefix_unique_of_dvd {D : ℕ} (h3 : D.Coprime 3)
    {m n : ℕ} {x y suf : ℕ → Bool} (ho : wOdd x m = wOdd y m)
    (hD : 2 ^ (m - wOdd x m) * 3 ^ wOdd x m ≤ D)
    (hx : D ∣ wRem (appendW m x suf) (m + n))
    (hy : D ∣ wRem (appendW m y suf) (m + n)) : ∀ i < m, x i = y i := by
  have hx' := wRem_add_pow_le x m
  have hy' := wRem_add_pow_le y m
  rw [← ho] at hy'
  have hpos : 0 < (2 : ℕ) ^ m := by positivity
  rw [wRem_append] at hx hy
  exact word_determined m x y ho
    (rem_eq_of_dvd (h3.pow_right _) (by omega) (by omega) hx hy)

end Collatz
