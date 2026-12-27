import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace Collatz.GridGap

/-- If all errors stay in the 1/7 window, there can be no nonzero carry. -/
theorem no_carry {D a b : ℤ} {p : ℕ} (hp : p = 1 ∨ p = 2)
    (ha : 7 * |a| < D) (hb : 7 * |b| < D)
    (hc : D ∣ (2:ℤ)^p * b - 3*a) : (2:ℤ)^p * b = 3*a := by
  have a1 := le_abs_self a
  have a2 := neg_le_abs a
  have b1 := le_abs_self b
  have b2 := neg_le_abs b
  have lo : -D < (2:ℤ)^p * b - 3*a := by
    rcases hp with h|h <;> rw [h] <;> norm_num <;> omega
  have hi : (2:ℤ)^p * b - 3*a < D := by
    rcases hp with h|h <;> rw [h] <;> norm_num <;> omega
  have hd : 0 < D := by omega
  rcases lt_trichotomy ((2:ℤ)^p * b - 3*a) 0 with hn|hz|hp
  · have ht := Int.le_of_dvd (neg_pos.mpr hn) (by obtain ⟨k,hk⟩ := hc; exact (show D ∣ -((2:ℤ)^p * b - 3*a) from ⟨-k, by rw [hk, mul_neg]⟩))
    omega
  · exact sub_eq_zero.mp hz
  · have ht := Int.le_of_dvd hp hc
    omega

/-- At odd cuts the accumulated binary exponent m advances by 1 or 2.
A closed sequence of errors with these congruences and small gaps is zero. -/
theorem gap {R : ℕ} (m : ℕ → ℕ) (e : ℕ → ℤ) (D : ℤ)
    (hm : m 0 = 0) (hclose : e R = e 0)
    (hprod : (3:ℤ)^R < 2^m R)
    (hs : ∀ i < R, m (i+1) = m i + 1 ∨ m (i+1) = m i + 2)
    (hc : ∀ i < R, D ∣ (2:ℤ)^(m (i+1) - m i) * e (i+1) - 3 * e i)
    (hsmall : ∀ i ≤ R, 7 * |e i| < D) : e 0 = 0 := by
  have aux (i : ℕ) (hi : i ≤ R) : (2:ℤ)^m i * e i = 3^i * e 0 := by
    induction i with
    | zero => simp [hm]
    | succ i ih =>
      have h := hs i hi
      have step := no_carry (p := m (i+1) - m i) (by omega)
        (hsmall i (by omega)) (hsmall (i+1) hi) (hc i hi)
      calc
        _ = (2:ℤ)^m i * (2^(m (i+1) - m i) * e (i+1)) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (show m i ≤ m (i+1) by omega)]
        _ = 3 * (2^m i * e i) := by rw [step]; ring
        _ = _ := by rw [ih (by omega), pow_succ]; ring
  have h := aux R le_rfl
  rw [hclose] at h
  exact (mul_eq_zero.mp (show ((2:ℤ)^m R - 3^R)*e 0 = 0 by
    rw [sub_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr (ne_of_gt hprod))

end Collatz.GridGap
#print axioms Collatz.GridGap.gap

