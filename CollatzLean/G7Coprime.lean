import CollatzLean.G7ThreeCuts

/-! # 互素步数的高度多项式
有限代数部分。半模构造与乘法阶的下界见 G7-coprime.md。
-/
namespace Collatz.G7.Coprime
open Finset
variable {A : Type*} [CommRing A]

/-- 偶步上升 R，奇步下降 b。对整条闭路作差。 -/
theorem height_balance (x : A) (S R b : ℕ) (w : ℕ → Bool) (d : ℕ → ℕ)
    (hc : d S = d 0)
    (hs : ∀ i < S, if w i then d i = d (i+1) + b else d (i+1) = d i + R) :
    (x^R - 1) * (∑ i ∈ range S, if w i then 0 else x^(d i)) =
    (x^b - 1) * (∑ i ∈ range S, if w i then x^(d (i+1)) else 0) := by
  rw [← sub_eq_zero, mul_sum, mul_sum, ← sum_sub_distrib]
  trans ∑ i ∈ range S, (x^(d (i+1)) - x^(d i))
  · apply sum_congr rfl
    intro i hi
    have h := hs i (mem_range.mp hi)
    cases hw : w i <;> simp only [hw, Bool.false_eq_true, if_false, if_true] at h ⊢
    · rw [h, pow_add]; ring
    · rw [h, pow_add]; ring
  · rw [sum_range_sub (fun i => x^(d i)), hc, sub_self]

/-- 在 θ^R = 2 的商环中，几何和与 θ−1 互逆。 -/
theorem remove_geom (x y : A) (R : ℕ) (hx : x^R = 2) :
    (x - 1) * ((∑ i ∈ range R, x^i) * y) = y := by
  rw [← mul_assoc, mul_comm (x - 1), geom_sum_mul, hx]
  ring

theorem odd_vanish_iff (x y : A) (R k : ℕ) (hx : x^R = 2) (hu : IsUnit x) :
    x^k * ((∑ i ∈ range R, x^i) * y) = 0 ↔ y = 0 := by
  constructor
  · intro h
    have hz := (hu.pow k).mul_right_inj.mp (h.trans (mul_zero _).symm)
    simpa only [hz, mul_zero] using (remove_geom x y R hx).symm
  · intro h
    rw [h, mul_zero, mul_zero]

/-- 在固定两个幂的切向方程中，互素指数排除非零切向量。 -/
theorem fixed_tangent (z : A) (R S u v : ℕ) (hb : u*R = v*S + 1)
    (hr : (R : A)*z = 0) (hs : (S : A)*z = 0) : z = 0 := by
  have he : (u : A)*R = (v : A)*S + 1 := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : A)) hb
  have hh := congrArg (fun a : A => a*z) he
  simp only [add_mul, mul_assoc, hr, hs, mul_zero, one_mul, zero_add] at hh
  exact hh.symm

open Polynomial in
theorem period_of_dvd (x : A) (f : Polynomial ℤ) (m : ℕ)
    (hf : f ∣ X^m - 1) (hz : eval₂ (Int.castRingHom A) x f = 0) : x^m = 1 := by
  obtain ⟨g, h⟩ := hf
  have ha := congrArg (eval₂ (Int.castRingHom A) x) h
  simpa [eval₂_mul, hz, sub_eq_zero] using ha

/-- 对数界最后一步，a = log 2，b = log 3，g = log G，d = log D。 -/
theorem log_comparison (a b g d m r t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : 4*a < 3*b)
    (hs : 0 < r + t) (hm : m ≤ r*t) (hg : 3*g^2 ≤ 4*m*a*b)
    (hd : (r+t)*b < 2*d) : g < d := by
  have hp := mul_pos hs hb
  have h1 : 4*m ≤ (r+t)^2 := by nlinarith [sq_nonneg (r-t)]
  have h2 := mul_le_mul_of_nonneg_right h1 (mul_pos ha hb).le
  have h3 := mul_lt_mul_of_pos_right hab (mul_pos (pow_pos hs 2) hb)
  by_contra! h
  have h4 : ((r+t)*b)^2 < (2*g)^2 := by nlinarith
  nlinarith

end Collatz.G7.Coprime
