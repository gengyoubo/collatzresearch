import CollatzLean.G2LogE2
import CollatzLean.G2LogBounds

/-! # G2：短补伙伴的数值证书 -/
namespace Collatz.G2LogE2.Orbit
open Real Finset
noncomputable section

abbrev period : ℕ := 342624982812
abbrev ones : ℕ := 216172295973
abbrev shortP : ℕ := 10439860591
abbrev shortQ : ℕ := 6586818670

theorem short_cert {S : ℕ} (o : Orbit S) (hs : (S : ℝ) = 342624982812) (hr : o.count 0 S = ones) :
    ∃ U : ℝ, -U ≤ shift shortP shortQ ∧ shift shortP shortQ + o.gap ≤ U ∧
    (S : ℝ)*(exp U-1)^2 < (0.65 : ℝ)*(4*o.gap) ∧
    0.65 ≤ 15/23 * exp (-o.gap-2*|shift shortP shortQ|) := by
  obtain ⟨a,b⟩ := Collatz.Stage4.log2_cert
  obtain ⟨c,d⟩ := Collatz.Stage4.log3_cert
  have hg : 0.0000000000162 < o.gap ∧ o.gap < 0.0000000000169 := by
    unfold gap
    rw [hr,hs]
    norm_num [ones]
    constructor <;> linarith
  have he : -0.00000000001021 < shift shortP shortQ ∧
      shift shortP shortQ < -0.0000000000100 := by
    norm_num [shift, shortP, shortQ]
    constructor <;> linarith
  refine ⟨0.00000000001021, by linarith, by linarith, ?_, ?_⟩
  · have hi := exp_bound_div_one_sub_of_interval (x := 0.00000000001021)
      (by norm_num) (by norm_num)
    have lo := add_one_le_exp 0.00000000001021
    have hsq : (exp 0.00000000001021 - 1)^2 ≤ (0.00000000001022 : ℝ)^2 := by
      apply pow_le_pow_left₀ <;> linarith
    have aux (n g y : ℝ) (hn : n = 342624982812) (hg' : 0.0000000000162 < g)
        (hy : y ≤ (0.00000000001022 : ℝ)^2) : n*y < 0.65*(4*g) := by
      rw [hn]
      linarith only [hg',hy]
    exact aux S o.gap _ hs hg.1 hsq
  · rw [abs_of_neg (by linarith : shift shortP shortQ < 0)]
    linarith [add_one_le_exp (-o.gap-2*(-shift shortP shortQ))]

end
end Collatz.G2LogE2.Orbit
