import CollatzLean.G2Ellipse

/-! 约去公共因子后的椭圆内积及非碰撞下界。 -/
namespace Collatz.TripleDot.NormDot

def norm (a b : ℤ) := a^2-a*b+b^2
def dot2 (a b x y : ℤ) := 2*a*x-a*y-b*x+2*b*y
def F (P Q a b : ℤ) := P*a+Q*b
def J (P Q a b : ℤ) := (P+Q)*a-P*b

theorem gram (P Q a b : ℤ) :
    (dot2 a b Q (-P))^2 + 3*(F P Q a b)^2 = 4*H P Q*norm a b := by
  unfold dot2 F H norm
  ring

theorem projection (P Q a b : ℤ) :
    norm (J P Q a b) (F P Q a b) = H P Q * norm a b := by
  unfold J F norm H
  ring

theorem gap {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    (norm x y = 3 ∧ (x = 2*y ∨ y = 2*x ∨ x+y = 0)) ∨ 7 ≤ norm x y := by
  unfold norm
  by_cases h : 7 ≤ x^2-x*y+y^2
  · exact Or.inr h
  left
  have h1 : x^2 ≤ 8 := by nlinarith [sq_nonneg (x-2*y)]
  have h2 : y^2 ≤ 8 := by nlinarith [sq_nonneg (y-2*x)]
  have hx1 : -2 ≤ x := by nlinarith
  have hx2 : x ≤ 2 := by nlinarith
  have hy1 : -2 ≤ y := by nlinarith
  have hy2 : y ≤ 2 := by nlinarith
  interval_cases x <;> interval_cases y <;> norm_num at *

/-- 若 N | qF，则 N | qJ。这里 N = H/t，q 可取 N/gcd(N,F)。 -/
theorem project_dvd {P Q N a b q : ℤ} (hp : IsCoprime N P) (hn : N ∣ H P Q)
    (hf : N ∣ q*F P Q a b) : N ∣ q*J P Q a b := by
  apply hp.dvd_of_dvd_mul_left
  rw [show P*(q*J P Q a b) = (q*F P Q a b)*(P+Q) - H P Q*(q*b) by
    unfold J F H; ring]
  exact dvd_sub (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left hn _)

/-- 若 norm a b = kN，得到离散间隙 q²tk = 3 或 q²tk ≥ 7。 -/
theorem reduced_gap {P Q N t a b k q : ℤ} (hp : IsCoprime N P)
    (hn : N ≠ 0) (hq : q ≠ 0) (ht : H P Q = t*N) (hk : norm a b = k*N)
    (hf : N ∣ q*F P Q a b) (hj : J P Q a b ≠ 0) (hl : F P Q a b ≠ 0)
    (hne : J P Q a b ≠ F P Q a b) :
    (q^2*t*k = 3 ∧ (J P Q a b = 2*F P Q a b ∨ F P Q a b = 2*J P Q a b ∨
      J P Q a b + F P Q a b = 0)) ∨ 7 ≤ q^2*t*k := by
  obtain ⟨x,hx⟩ := project_dvd hp (by rw [ht]; exact dvd_mul_left _ _) hf
  obtain ⟨y,hy⟩ := hf
  have he : q^2*t*k = norm x y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    calc
      _ = q^2*(H P Q * norm a b) := by rw [ht,hk]; ring
      _ = norm (q*J P Q a b) (q*F P Q a b) := by rw [← projection]; unfold norm; ring
      _ = _ := by rw [hx,hy]; unfold norm; ring
  rw [he]
  have hgap : (norm x y = 3 ∧ (x = 2*y ∨ y = 2*x ∨ x+y = 0)) ∨ 7 ≤ norm x y := by
    apply gap
    · intro h
      rw [h,mul_zero] at hx
      exact mul_ne_zero hq hj hx
    · intro h
      rw [h,mul_zero] at hy
      exact mul_ne_zero hq hl hy
    · intro h
      exact hne (mul_left_cancel₀ hq (by rw [hx,hy,h]))
  rcases hgap with ⟨h,hxy⟩|h
  · left
    refine ⟨h,?_⟩
    rcases hxy with h1|h1|h1
    · left
      apply mul_left_cancel₀ hq
      rw [hx,h1,mul_left_comm q,hy,mul_left_comm]
    · right; left
      apply mul_left_cancel₀ hq
      rw [hy,h1,mul_left_comm q,hx,mul_left_comm]
    · right; right
      apply mul_left_cancel₀ hq
      rw [mul_add,hx,hy,← mul_add,h1,mul_zero,mul_zero]
  · exact Or.inr h

end Collatz.TripleDot.NormDot

