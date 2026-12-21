import CollatzLean.AffineGcd
import CollatzLean.OddStepSeries

/-! Exact suffix reachability for integer orbits. We keep the target on the
right side of an equality to avoid truncated natural-number subtraction. -/
namespace Collatz

def SuffixReach (l n z y : ℕ) : Prop :=
  ∃ w : ℕ → Bool, wOdd w l = n ∧ 3 ^ n * z + wRem w l = 2 ^ l * y

theorem suffixReach_iff (l n z y : ℕ) :
    SuffixReach l n z y ↔ T^[l] z = y ∧ oddCount l z = n := by
  constructor
  · rintro ⟨w, hw, he⟩
    have ha : wAff w z l = 2 ^ l * y := by
      unfold wAff
      rw [hw, he]
    have hd : 2 ^ l ∣ wAff w z l := ⟨y, ha⟩
    have hp : ∀ i < l, trajWord z i = w i := by
      intro i hi
      apply bit_inj
      rw [bit_trajWord]
      exact wAff_parity hd i hi
    constructor
    · rw [wAff_orbit hd l le_rfl, ha, Nat.mul_div_cancel_left _ (by positivity)]
    · rw [← wOdd_trajWord, (w_congr hp).1, hw]
  · rintro ⟨hy, hn⟩
    refine ⟨trajWord z, (wOdd_trajWord z l).trans hn, ?_⟩
    rw [wRem_trajWord, ← hn, ← k_step, hy]

theorem suffixReach_cut (t l n y : ℕ) :
    SuffixReach l n (T^[t] y) y ↔
      T^[t+l] y = y ∧ oddCount (t+l) y = oddCount t y + n := by
  rw [suffixReach_iff, oddCount_add, Nat.add_right_inj]
  rw [show T^[t+l] y = T^[l] (T^[t] y) by
    rw [Nat.add_comm t l, Function.iterate_add_apply]]

theorem suffixReach_all_or_none (S R y t : ℕ) (ht : t ≤ S) :
    (∃ n, oddCount t y + n = R ∧ SuffixReach (S-t) n (T^[t] y) y) ↔
      T^[S] y = y ∧ oddCount S y = R := by
  simp only [suffixReach_cut, Nat.add_sub_of_le ht]
  constructor
  · rintro ⟨n, hn, h, hc⟩
    exact ⟨h, hc.trans hn⟩
  · rintro ⟨h, hc⟩
    have ha := oddCount_add t (S-t) y
    rw [Nat.add_sub_of_le ht] at ha
    exact ⟨_, ha.symm.trans hc, h, ha⟩

/-- A prefix modulus and a ternary modulus on the same difference. -/
theorem suffix_gap_zero {a b h k : ℕ}
    (h2 : 2 ^ h ∣ a-b) (h3 : 3 ^ k ∣ a-b)
    (hs : a-b < 2 ^ h * 3 ^ k) : a ≤ b := by
  have hp : Nat.Coprime (2^h) (3^k) :=
    ((by decide : Nat.Coprime 2 3).pow_left h).pow_right k
  have hd := hp.mul_dvd_of_dvd_of_dvd h2 h3
  by_contra! he
  exact Nat.not_le_of_lt hs (Nat.le_of_dvd (by omega) hd)

end Collatz

#print axioms Collatz.suffixReach_iff
#print axioms Collatz.suffixReach_cut
#print axioms Collatz.suffixReach_all_or_none
#print axioms Collatz.suffix_gap_zero
