import CollatzLean.G2Ellipse

/-! 三块内积和交换两个差分坐标后的 gcd 乘积。 -/
namespace Collatz.TripleDot.Mirror

private theorem prod_iff (n h x y : ℤ) :
    n ∣ (Int.gcd h x : ℤ) * (Int.gcd h y : ℤ) ↔
    n ∣ h*h ∧ n ∣ h*x ∧ n ∣ h*y ∧ n ∣ x*y := by
  constructor
  · intro hd
    refine ⟨hd.trans (mul_dvd_mul (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)), ?_,
      hd.trans (mul_dvd_mul (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)),
      hd.trans (mul_dvd_mul (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _))⟩
    rw [mul_comm h x]
    exact hd.trans (mul_dvd_mul (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))
  · rintro ⟨hh,hx,hy,hxy⟩
    rw [Int.gcd_eq_gcd_ab h x, Int.gcd_eq_gcd_ab h y]
    convert dvd_add (dvd_add (dvd_mul_of_dvd_left hh (Int.gcdA h x * Int.gcdA h y))
        (dvd_mul_of_dvd_left hx (Int.gcdB h x * Int.gcdA h y)))
      (dvd_add (dvd_mul_of_dvd_left hy (Int.gcdA h x * Int.gcdB h y))
        (dvd_mul_of_dvd_left hxy (Int.gcdB h x * Int.gcdB h y))) using 1
    ring

/-- 等价于 h₊ h₋ = gcd(H²,Ha,Hb,a²−ab+b²)，以全部公因子的形式表述。 -/
theorem product {P Q : ℤ} (hdet : IsCoprime (H P Q) (Q^2-P^2))
    (hpq : IsCoprime (H P Q) (P*Q)) (n a b : ℤ) :
    n ∣ (Int.gcd (H P Q) (P*a+Q*b) : ℤ) * (Int.gcd (H P Q) (Q*a+P*b) : ℤ) ↔
    n ∣ H P Q * H P Q ∧ n ∣ H P Q*a ∧ n ∣ H P Q*b ∧ n ∣ a^2-a*b+b^2 := by
  rw [prod_iff]
  have eq : (P*a+Q*b)*(Q*a+P*b) = P*Q*(a^2-a*b+b^2) + H P Q*a*b := by
    unfold H
    ring
  constructor
  · rintro ⟨hh,hx,hy,hxy⟩
    have h2 : n ∣ H P Q ^ 2 := by rwa [pow_two]
    have hc := (hdet.pow_left (m := 2)).of_isCoprime_of_dvd_left h2
    have ha : n ∣ H P Q*a := by
      apply hc.dvd_of_dvd_mul_left
      rw [show (Q^2-P^2)*(H P Q*a) = H P Q*(Q*a+P*b)*Q - H P Q*(P*a+Q*b)*P by ring]
      exact dvd_sub (dvd_mul_of_dvd_left hy _) (dvd_mul_of_dvd_left hx _)
    have hb : n ∣ H P Q*b := by
      apply hc.dvd_of_dvd_mul_left
      rw [show (Q^2-P^2)*(H P Q*b) = H P Q*(P*a+Q*b)*Q - H P Q*(Q*a+P*b)*P by ring]
      exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)
    rw [eq, dvd_add_left (dvd_mul_of_dvd_left ha b)] at hxy
    exact ⟨hh,ha,hb,((hpq.pow_left (m := 2)).of_isCoprime_of_dvd_left h2).dvd_of_dvd_mul_left hxy⟩
  · rintro ⟨hh,ha,hb,he⟩
    refine ⟨hh,?_,?_,?_⟩
    · rw [show H P Q*(P*a+Q*b) = H P Q*a*P + H P Q*b*Q by ring]
      exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
    · rw [show H P Q*(Q*a+P*b) = H P Q*a*Q + H P Q*b*P by ring]
      exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
    · rw [eq]
      exact dvd_add (dvd_mul_of_dvd_right he _) (dvd_mul_of_dvd_left ha _)

theorem det_coprime {P Q : ℤ} (hp : IsCoprime (H P Q) P)
    (h3 : IsCoprime (Q-P) 3) : IsCoprime (H P Q) (Q^2-P^2) := by
  have hh : IsCoprime (Q-P) (H P Q) := by
    have hp' : IsCoprime (Q-P) P := by
      obtain ⟨x,y,h⟩ := hp
      refine ⟨x*(Q+2*P),3*x*P+y,?_⟩
      unfold H at h
      linear_combination h
    rw [show H P Q = 3*P^2+(Q-P)*(Q+2*P) by unfold H; ring]
    exact (h3.mul_right hp'.pow_right).add_mul_left_right _
  have ha : IsCoprime (H P Q) (Q+P) := by
    obtain ⟨x,y,h⟩ := (hp.pow_right (n := 2))
    refine ⟨x+y,-y*Q,?_⟩
    unfold H at *
    linear_combination h
  rw [sq_sub_sq, mul_comm]
  exact hh.symm.mul_right ha

theorem mixed_example :
    H 81 256 = 92833 ∧ E 73 286 422 = 92833 ∧
    Int.gcd (H 81 256) (L 81 256 73 286 422) = 37 ∧
    Int.gcd (H 81 256) (L 81 256 286 73 422) = 2509 := by decide +kernel

end Collatz.TripleDot.Mirror
