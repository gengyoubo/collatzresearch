import CollatzLean.AffineGcd

/-! Algebraic ingredients for the conditional residue argument. -/
namespace Collatz.CoprimeTransfer

def mask (m k x : ℕ) := (3^oddCount k x * x) % m
def raw (m k x : ℕ) := mask m k x + rem k x

theorem residue (m k x : ℕ) :
    raw m k x % m = (2^k * (T^[k] x % m)) % m := by
  unfold raw mask
  rw [Nat.mod_add_mod, Nat.mul_mod_mod, k_step]

theorem low_digit {m k x y : ℕ}
    (he : T^[k] x % m = T^[k] y % m)
    (ht : raw m k x / m = raw m k y / m) :
    raw m k x = raw m k y := by
  have h : raw m k x % m = raw m k y % m := by rw [residue, residue, he]
  have e := Nat.mod_add_div (raw m k x) m
  rw [h,ht,Nat.mod_add_div] at e
  exact e.symm

/-- Given the start residue, weight, end residue and quotient, the entire word is fixed. -/
theorem recover {m k x y : ℕ} (hs : x % m = y % m)
    (ha : oddCount k x = oddCount k y) (he : T^[k] x % m = T^[k] y % m)
    (ht : raw m k x / m = raw m k y / m) :
    ∀ i < k, trajWord x i = trajWord y i := by
  have hm : mask m k x = mask m k y := by
    unfold mask
    rw [← Nat.mul_mod_mod,hs,Nat.mul_mod_mod,ha]
  have hr := low_digit he ht
  unfold raw at hr
  rw [hm] at hr
  have hc := Nat.add_left_cancel hr
  have hd : 2^k ∣ wAff (trajWord y) x k := by
    rw [wAff,wOdd_trajWord,wRem_trajWord,← hc,← ha,← k_step]
    exact dvd_mul_right _ _
  intro i hi
  apply bit_inj
  rw [bit_trajWord,wAff_parity hd i hi]

/-- A hidden homogeneous prediction adds no correction to the difference. -/
theorem difference {m x y z t P N C a b : ℤ}
    (hx : N*y = P*x + C + m*a) (hz : N*t = P*z + m*b) :
    N*(y-t) = P*(x-z) + C + m*(a-b) := by
  linear_combination hx - hz

theorem absorb {B d z : ℝ} (hB : 0 ≤ B) (hd : 0 ≤ d) (hz : z^2 = B*d) :
    0.07*B + 0.56*z + d ≤ 0.35*B + 1.28*d := by
  have h : 2*z ≤ B+d := by
    by_cases e : B = 0
    · rw [e,zero_mul] at hz
      have he : z = 0 := by nlinarith
      linarith
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hB (Ne.symm e))
    linarith only [sq_nonneg (z-B),hz]
  linarith only [h]

end Collatz.CoprimeTransfer
