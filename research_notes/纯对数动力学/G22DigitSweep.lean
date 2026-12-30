import Std

/-! 同一初段的连续终点。d i 是两个常数类在第 i 个尺度的有符号差。 -/
namespace Collatz.DigitSweep

theorem small_multiple {q t : Int} (hq : 0 < q)
    (hd : q ∣ t) (h : -q < t ∧ t < q) : t = 0 := by
  obtain ⟨z,hz⟩ := hd
  have tri : z < 0 ∨ z = 0 ∨ 0 < z := by omega
  rcases tri with a|a|a
  · have aux := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show 0 ≤ q by omega)
    omega
  · rw [hz,a,Int.mul_zero]
  · have aux := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show 0 ≤ q by omega)
    omega

theorem doubling {q : Int} (hq : 0 < q) (d : Nat → Int) (n : Nat)
    (step : ∀ i, i < n → q ∣ 2*d (i+1)-d i)
    (narrow : ∀ i, i ≤ n → -q < 3*d i ∧ 3*d i < q) :
    d 0 = 2^n*d n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := narrow n (by omega)
    have v := narrow (n+1) (by omega)
    have eq := small_multiple hq (step n (by omega)) (by omega)
    have recn := ih (fun i h => step i (by omega)) (fun i h => narrow i (by omega))
    have sub : d n = 2*d (n+1) := by omega
    rw [recn,sub,Int.pow_succ,Int.mul_assoc]

/-- n+1 个短圆弧确定起初的常数类。 -/
theorem unique {q : Int} (hq : 0 < q) (d : Nat → Int) (n : Nat)
    (step : ∀ i, i < n → q ∣ 2*d (i+1)-d i)
    (narrow : ∀ i, i ≤ n → -q < 3*d i ∧ 3*d i < q)
    (enough : q ≤ 3*2^n) : d 0 = 0 := by
  have eq := doubling hq d n step narrow
  have z := narrow 0 (by omega)
  have pos : (0:Int) < 2^n := by omega
  exact small_multiple pos ⟨d n,eq⟩ (by omega)

/-- 以公分母清除分数后的单向极差估计。 -/
theorem forced {p l w g x y r : Int} (hp : 0 < p)
    (hx : l ≤ x ∧ x ≤ l+w) (hy : x ≤ y)
    (hr : g ≤ r ∧ r < p) (hc : p ∣ y-l-r) :
    g-w ≤ y-x := by
  obtain ⟨k,hk⟩ := hc
  by_cases a : k < 0
  · have aux := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ p by omega)
    omega
  · have aux := Int.mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ k by omega)
    omega

/-- Bit i of x is the parity symbol at time i. -/
def prefixData (x : Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | i+1 =>
    let (p,c) := prefixData x i
    if x / 2^i % 2 = 1 then (3*p,3*c+2^i) else (p,c)

/-- 011010011 reads forward from the least significant bit. -/
def tails (f : Nat) := prefixData 406 (f-12)

def fails (c f : Nat) : Bool :=
  let (m,t) := tails f
  let p := 6561*m
  let y := ((c*m+4096*t)*((p+1)/2)^f)%p
  let jump := (2^f*y+2^f*p-226*p)%(2^f*p)
  decide (2^(f-2)*p ≤ jump)

def survivors (ends : List Nat) : List Nat :=
  ((List.range 4096).map (fun x => prefixData x 12)).filterMap fun (q,c) =>
    if q == 6561 && c / q == 1 && ends.all (fun f => !(fails c f))
    then some (c%q) else none

def points := [14,15,17,18,21]

theorem five_tests :
    (survivors []).length = 121 ∧ survivors points = [] ∧
    points.map (fun f => survivors (points.erase f)) =
      [[1216],[2000],[5348],[3536],[6052]] := by
  native_decide

theorem budget : 4081*4096 > 849*19683 ∧ 47*(2^54-3^34) < 4*3^34 := by
  decide +kernel

end Collatz.DigitSweep
