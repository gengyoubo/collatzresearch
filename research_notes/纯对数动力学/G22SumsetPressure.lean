import Std

/-! 第三十五篇，八个切口的余数差集。下标为从零起算的二进步。 -/
namespace Collatz.SumsetPressure

def word := "111101011011111011001101011010011101111010101110100100".toList

def positions : List Nat := [7,10,5,35,25,44,28,23]

def power (j : Nat) : Nat := 3^((word.take j).count '1')

def lower (j : Nat) : Nat := 47*power j/2^j+1

def follows (x j : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let b := x%2
    (word[j]? == some (if b == 0 then '0' else '1')) &&
      follows ((3^b*x+b)/2) (j+1) n

/-- The preceding two symbols are 10. They force 4y ≡ 1 (mod 3). -/
def residues (j : Nat) : List Nat :=
  (List.range 96).filter fun x => (4*x)%3 == 1 && follows x j 5

def centered : List Nat :=
  positions.flatMap fun j => (residues j).map fun x => (x+96-lower j%96)%96

def diffs (xs : List Nat) :=
  xs.flatMap fun a => xs.map fun b => (a+96-b)%96

theorem inputs :
    (positions.all fun j =>
      ((word.drop (j-2)).take 2 == ['1','0']) &&
      decide (power j * 8388608 ≤ 43046721 * 2^j) &&
      decide (47 * 2^(54-j) / 3^((word.drop j).count '1') ≤ lower j + 18)) = true ∧
    positions.map residues = [[91],[31],[25],[79],[43],[7],[61],[25]] ∧
    centered = [1,26,2,46,54,15,49,71] := by
  native_decide

theorem cardinalities :
    (diffs centered).eraseDups.length = 50 ∧
    (diffs (List.range 19)).eraseDups.length = 37 ∧
    (diffs (List.range 25)).eraseDups.length = 49 ∧
    25 ∈ diffs centered := by
  native_decide

/-- Uniformly translated integer lifts cannot have diameter at most 24. -/
theorem spread (shift : Nat)
    (realizes : ∀ a ∈ centered, ∃ x : Nat, (x+shift) % 96 = a ∧ x ≤ 24) :
    False := by
  have h := cardinalities.2.2.2
  obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp rest
  obtain ⟨x,hx,ux⟩ := realizes a ha
  obtain ⟨y,hy,uy⟩ := realizes b hb
  omega

theorem excess :
    25 * 8388608 * 3^34 > 47 * (2^54 - 3^34) * 43046721 := by
  decide +kernel

end Collatz.SumsetPressure
