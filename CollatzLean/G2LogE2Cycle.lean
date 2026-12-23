import CollatzLean.G2LogE2Hit
import CollatzLean.Structure

/-! # G2：项目中 T 周期点的窄带排除定理 -/
namespace Collatz.G2LogE2
open Orbit
noncomputable section
variable {S n : ℕ}

def ofCycle (hn : 1 ≤ n) (h : T^[S] n = n) : Orbit S where
  x i := T^[i] n
  w i := (T^[i] n % 2 : ℕ)
  pos i := by exact_mod_cast (show 0 < T^[i] n from T_iter_pos hn i)
  bit i := by exact_mod_cast Nat.mod_two_eq_zero_or_one (T^[i] n)
  periodic i := by rw [Function.iterate_add_apply,h]
  repeatBit i := by rw [Function.iterate_add_apply,h]
  step i := by
    rw [Function.iterate_succ_apply']
    have e := two_mul_T (T^[i] n)
    rcases Nat.mod_two_eq_zero_or_one (T^[i] n) with a|a <;>
      rw [a] at e ⊢ <;> norm_num at e ⊢ <;> exact_mod_cast e

theorem count_ofCycle (hn : 1 ≤ n) (h : T^[S] n = n) (i : ℕ) :
    (ofCycle hn h).count 0 i = oddCount i n := by
  induction i with
  | zero => simp [Orbit.count,oddCount]
  | succ i ih =>
    rw [Orbit.cs,ih,oddCount,Nat.cast_add,Nat.zero_add]
    rfl


theorem Orbit.extend_band (o : Orbit S) (hs : S = period) (hr : o.count 0 S = ones)
    {L W : ℝ} (band : ∀ t < S, L ≤ o.height slope t ∧ o.height slope t ≤ L+W) :
    ∀ t, L ≤ o.height slope t ∧ o.height slope t ≤ L+W := by
  have step (i : ℕ) : o.height slope (i+S) = o.height slope i := by
    unfold height
    rw [Nat.add_comm i S, o.count_add, hr]
    have rep : o.count S i = o.count 0 i := by
      simpa using o.count_periodic 0 i
    rw [rep, Nat.cast_add]
    have v : (ones:ℝ) = slope*S := by rw [hs]; norm_num [ones,slope,period]
    rw [v]
    ring
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t < S
    · exact band t h
    have pos : 0 < S := by rw [hs]; decide
    have e := step (t-S)
    rw [Nat.sub_add_cancel (by omega : S ≤ t)] at e
    rw [e]
    exact ih _ (by omega)

/-- No minimal-period hypothesis is required. The band is on
the unscaled odd-step discrepancy, with one constant offset L. -/
theorem no_narrow_cycle (hn : 1 ≤ n) (hs : S = period)
    (hr : oddCount S n = ones) {L W : ℝ}
    (band : ∀ t < S, L ≤ (oddCount t n : ℝ) - slope*t ∧
      (oddCount t n : ℝ) - slope*t ≤ L+W)
    (width : W < widthLimit) : T^[S] n ≠ n := by
  intro h
  apply (ofCycle hn h).short_not_integer hs (by rw [count_ofCycle,hr]) (L:=L) (W:=W)
    ((ofCycle hn h).extend_band hs (by rw [count_ofCycle,hr])
      (by intro t ht; rw [height,count_ofCycle]; exact band t ht)) width
  intro i
  exact ⟨(T^[i] n : ℤ),by simp [ofCycle]⟩

end
end Collatz.G2LogE2
