import Std

/-! Part XXXIV. The three blocks encode bits in chronological order, low bit first. -/
namespace Collatz.SingleMinimum

/-- All interior minimizers of nearby windows coincide in absolute coordinates. -/
theorem stable {s t b B d i j : Nat} {v : Nat → Nat}
    (hst : s ≤ t) (ht : t ≤ s+d)
    (hi : s+b+d ≤ i ∧ i+d ≤ s+B)
    (hj : t+b+d ≤ j ∧ j+d ≤ t+B)
    (mi : ∀ k, s+b ≤ k → k ≤ s+B → i ≠ k → v i < v k)
    (mj : ∀ k, t+b ≤ k → k ≤ t+B → j ≠ k → v j < v k) :
    i = j := by
  by_cases h : i = j
  · exact h
  · have x := mi j (by omega) (by omega) h
    have y := mj i (by omega) (by omega) (Ne.symm h)
    omega

/-- Integer form of ψ(3x) ≤ 3ψ(x), with x = a/n. -/
theorem overlap {a n : Nat} (ha : a < n) :
    ((3*a)%n) * (n-(3*a)%n) ≤ 3*a*(n-a) := by
  have hn : n > 0 := by omega
  by_cases h : 3*a < n
  · rw [Nat.mod_eq_of_lt h]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mod_eq_sub_mod (by omega : n ≤ 3*a)]
  by_cases g : 3*a < 2*n
  · rw [Nat.mod_eq_of_lt (by omega : 3*a-n < n)]
    by_cases l : 2*a ≤ n
    · have v : 3*a-n ≤ a := by omega
      have w : n-(3*a-n) ≤ 3*(n-a) := by omega
      have t := Nat.mul_le_mul v w
      rw [← Nat.mul_assoc, Nat.mul_comm a 3] at t
      exact t
    · have v : 3*a-n ≤ 3*a := by omega
      have w : n-(3*a-n) ≤ n-a := by omega
      exact Nat.mul_le_mul v w
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ 3*a-n)]
    rw [Nat.mod_eq_of_lt (by omega : 3*a-n-n < n)]
    have v : 3*a-n-n ≤ a := by omega
    have w : n-(3*a-n-n) ≤ 3*(n-a) := by omega
    have t := Nat.mul_le_mul v w
    rw [← Nat.mul_assoc, Nat.mul_comm a 3] at t
    exact t

def affine (x : Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | i+1 =>
    let (p,c) := affine x i
    if x / 2^i % 2 = 1 then (3*p,3*c+2^i) else (p,c)

def layer (p : Nat) : List Nat :=
  (List.range 128).filterMap fun x =>
    let (q,c) := affine x 7
    if q == p && c/q == 1 then some c else none

/-- 011000 has multiplier numerator 9 and constant 10. -/
def endpoint (a b c : Nat) : Nat :=
  let t := 9*(81*(81*a+128*b)+16384*c)+2097152*10
  (t*((3^15+1)/2)^27)%(3^15)

def values := (layer 243).flatMap fun a =>
  (layer 81).flatMap fun b => (layer 81).map fun c => endpoint a b c

def fstBox (y : Nat) := y / 3^13 % 9
def sndBox (y : Nat) := y / 3^8 % 9
def trdBox (y : Nat) := y / 3^4 % 9

theorem drops :
    values.length = 2197 ∧
    (values.filter (fun y => sndBox y == 0 && trdBox y ≤ 1)).length = 13 ∧
    (values.filter (fun y => fstBox y == 0 && trdBox y ≤ 1)).length = 15 ∧
    (values.filter (fun y => fstBox y == 0 && sndBox y == 0)).length = 22 ∧
    (values.filter (fun y => fstBox y == 0 && sndBox y == 0 && trdBox y ≤ 2)) = [] := by
  native_decide

theorem firstPossible : ∀ t : Fin 243,
    fstBox t.val = 0 ∧ sndBox t.val = 0 ∧ trdBox t.val ≤ 2 := by
  native_decide

theorem excess : 243*2^50 > (47+100)*3^32 ∧ 47*(2^54-3^34) < 4*3^34 := by
  decide +kernel

end Collatz.SingleMinimum
