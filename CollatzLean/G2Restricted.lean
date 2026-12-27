import CollatzLean.G2BoolPoly

/-!
受限布尔层的切口排除。左右段只需分别给出常数项的上下界。
-/
namespace Collatz.BoolPoly

theorem aff_unit {y : ℕ} (hy : ¬ 3 ∣ y) (w : ℕ → Bool) (i : ℕ) :
    ¬ 3 ∣ wAff w y i := by
  induction i with
  | zero => simpa [wAff_zero] using hy
  | succ i ih =>
    rw [wAff_succ]
    cases w i
    · simpa [bit] using ih
    · rw [show bit true = 1 by rfl, pow_one, one_mul]
      intro h
      have h2 : 3 ∣ 2^i := (Nat.dvd_add_right (dvd_mul_right 3 _)).mp h
      have hcop : Nat.Coprime 3 (2^i) := Nat.Coprime.pow_right _ (by norm_num)
      exact absurd (hcop.eq_one_of_dvd h2) (by decide)

/-- 若中段精确到达 z，则中间高度是同一个整数。 -/
theorem cut_height (p q : ℕ → Bool) (i k y z : ℕ)
    (he : wAff (appendW i p q) y (i+k) = 2^(i+k)*z) :
    ∃ x : ℕ, wAff p y i = 2^i*x ∧ wAff q x k = 2^k*z := by
  have ha : 3^wOdd q k * wAff p y i + 2^i * wRem q k = 2^i*(2^k*z) := by
    rw [wAff, wOdd_append, wRem_append, pow_add, pow_add] at he
    unfold wAff
    linear_combination he
  have hd : 2^i ∣ 3^wOdd q k * wAff p y i := by
    apply (Nat.dvd_add_left (dvd_mul_right (2^i) (wRem q k))).mp
    rw [ha]
    exact dvd_mul_right _ _
  have hc : Nat.Coprime (2^i) (3^wOdd q k) := Nat.Coprime.pow _ _ (by norm_num)
  obtain ⟨x,hx⟩ := hc.dvd_of_dvd_mul_left hd
  refine ⟨x, hx, ?_⟩
  rw [hx] at ha
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^i by positivity)
  unfold wAff
  linear_combination ha

/-- 顶点区间没有模 3 非零的公共整数时，可排除所有经过该点的中段。 -/
theorem cut_nonzero (p q : ℕ → Bool) (i k y z a b c d : ℕ)
    (hy : ¬ 3 ∣ y)
    (hp : a ≤ wRem p i ∧ wRem p i ≤ b)
    (hq : c ≤ wRem q k ∧ wRem q k ≤ d)
    (hm : ¬ ∃ x : ℕ, ¬ 3 ∣ x ∧
      3^wOdd p i*y + a ≤ 2^i*x ∧ 2^i*x ≤ 3^wOdd p i*y + b ∧
      3^wOdd q k*x + c ≤ 2^k*z ∧ 2^k*z ≤ 3^wOdd q k*x + d) :
    wAff (appendW i p q) y (i+k) ≠ 2^(i+k)*z := by
  intro he
  obtain ⟨x,hx,ht⟩ := cut_height p q i k y z he
  apply hm
  refine ⟨x, ?_, ?_⟩
  · intro h3
    apply aff_unit hy p i
    rw [hx]
    exact dvd_mul_of_dvd_right h3 _
  · rw [← hx, ← ht]
    unfold wAff
    exact ⟨Nat.add_le_add_left hp.1 _, Nat.add_le_add_left hp.2 _,
      Nat.add_le_add_left hq.1 _, Nat.add_le_add_left hq.2 _⟩

end Collatz.BoolPoly
