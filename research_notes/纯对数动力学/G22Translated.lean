import CollatzLean.OpenGoals

/-! Finite ingredients for the translated interval bound. -/
namespace Collatz.Translated

/-- At a new minimum of the multiplier the affine error is at most a/3. -/
theorem first_minimum {x t : ℕ}
    (hl : ∀ i < t, 2^i * 3^oddCount t x ≤ 2^t * 3^oddCount i x) :
    3 * rem t x ≤ oddCount t x * 2^t := by
  have aux (k : ℕ) (hk : k ≤ t) :
      3 * rem k x * 3^oddCount t x ≤ oddCount k x * 2^t * 3^oddCount k x := by
    induction k with
    | zero => simp [rem, oddCount]
    | succ k ih =>
      have h := ih (by omega)
      rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with he|he
      · simpa [rem,oddCount,he] using h
      · rw [rem,oddCount,he,pow_one,pow_succ]
        linarith only [h, hl k hk]
  exact le_of_mul_le_mul_right (aux t le_rfl) (by positivity)

/-- Both ends use the same translate, regardless of its bit length. -/
theorem image_strip {x t m M : ℕ} (hlo : m ≤ x) (hhi : x < m + M)
    (hl : ∀ i < t, 2^i * 3^oddCount t x ≤ 2^t * 3^oddCount i x) :
    3^oddCount t x * m ≤ 2^t * T^[t] x ∧
    3 * (2^t * T^[t] x) <
      3 * (3^oddCount t x * (m+M)) + oddCount t x * 2^t := by
  rw [k_step]
  constructor
  · exact (Nat.mul_le_mul_left _ hlo).trans (Nat.le_add_right _ _)
  · have h := Nat.mul_lt_mul_of_pos_left hhi (by positivity : 0 < 3^oddCount t x)
    linarith only [h, first_minimum hl]

theorem survives_earlier {A : Set ℕ} {t n : ℕ}
    (h : Set.InjOn T^[n] A) (ht : t ≤ n) : Set.InjOn T^[t] A := by
  intro x hx y hy e
  apply h hx hy
  rw [← Nat.sub_add_cancel ht, Function.iterate_add_apply,
      Function.iterate_add_apply, e]

theorem time_left {b t : ℕ} (hb : 300000 ≤ b) (ht : t ≤ 4*b) :
    t + 300000*(b-b/60000) ≤ 300000*b := by omega

/-- Tangents to the three square roots in the entropy comparison. -/
theorem strict_gap {g a f d B z : ℝ}
    (hg : 0 ≤ g)
    (hd : d = 0.0011 + 3.1*g)
    (ha : a^2 = 0.42^2 * (0.00105-g))
    (hf : f^2 = 0.6^2 * d)
    (hB : B = 0.0501 + 2.4*f + d + 1.6*(a+0.65*g+0.00005))
    (hz : z^2 = B*d) :
    0.07*B + 0.56*z + d + 2.4*a + 0.55*g + 0.00005 < 0.049 := by
  have h1 : 0.06*a ≤ 0.42*(0.00105-g+0.03^2) := by
    linarith only [ha,sq_nonneg (a-0.42*0.03)]
  have h2 : 0.076*f ≤ 0.6*(d+0.038^2) := by
    linarith only [hf,sq_nonneg (f-0.6*0.038)]
  have hb : 0 ≤ B := by
    have hpos : 0 < d := by linarith only [hd,hg]
    exact nonneg_of_mul_nonneg_left (hz ▸ sq_nonneg z) hpos
  have h3 : 2*0.11*z ≤ 0.11^2*B+d := by
    by_cases h : B = 0
    · rw [h,zero_mul] at hz
      have he : z = 0 := by nlinarith
      rw [he,h]
      linarith only [hd,hg]
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hb (Ne.symm h))
    linarith only [hz, sq_nonneg (z-0.11*B)]
  linarith only [hg,hd,hB,h1,h2,h3]

end Collatz.Translated
