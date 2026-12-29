import Std

/-! 第三十篇。相邻三进尺度的误差一致性与第 2000 位的有限证书。 -/
namespace Collatz.NestedPair

/-- 量纲已放大八倍。u 是放大后的校正上界，q 是小模数。 -/
theorem same_error {q u a b : Int} (hq : 0 < q) (hu : u < 4*q)
    (ha : -q ≤ a ∧ a ≤ q+u) (hb : -(3*q) ≤ b ∧ b ≤ 3*q+u)
    (hm : 8*q ∣ b-a) : a = b := by
  obtain ⟨k, hk⟩ := hm
  have tri : k < 0 ∨ k = 0 ∨ 0 < k := by omega
  rcases tri with hn | hz | hp
  · have t : 8*q*k ≤ 8*q*(-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · rw [hz, Int.mul_zero] at hk
    omega
  · have t : 8*q*1 ≤ 8*q*k :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

def atCut (x q : Nat) : Nat × Nat :=
  ((8*3*x / (4*q)) % 8, (8*9*x / (256*q)) % 8)

def candidate (i : Nat) : Nat := 16146893+729*i

def cert (i : Nat) : Bool :=
  let x := candidate i
  decide ((atCut x 243 = (2,5) ↔ i = 25) ∧
          (atCut x 729 = (6,1) ↔ i = 13 ∨ i = 41))

theorem exhaustive : (List.range 44).all cert = true := by
  decide +kernel

theorem joint_empty {x : Nat} (lo : 16146513 ≤ x) (hi : x ≤ 16178851)
    (hm : x % 729 = 272)
    (a : atCut x 243 = (2,5)) (b : atCut x 729 = (6,1)) : False := by
  let i := (x-16146893)/729
  have h : i < 44 := by unfold i; omega
  have e : candidate i = x := by unfold candidate i; omega
  have t := List.all_eq_true.mp exhaustive i (List.mem_range.mpr h)
  change decide ((atCut (candidate i) 243 = (2,5) ↔ i = 25) ∧
      (atCut (candidate i) 729 = (6,1) ↔ i = 13 ∨ i = 41)) = true at t
  have k := of_decide_eq_true t
  rw [e] at k
  have h1 := k.1.mp a
  have h2 := k.2.mp b
  omega

end Collatz.NestedPair
