import CollatzLean.G2TripleDot

/-! 带符号内积是行列式。整除时，平移后的椭圆内只有中心可以出现。 -/
namespace Collatz.TripleDot

theorem dual_identity (P Q a b : ℤ) :
    4 * H P Q * (a^2-a*b+b^2) =
      3 * (P*a+Q*b)^2 + ((P+2*Q)*a-(2*P+Q)*b)^2 := by
  unfold H
  ring

theorem lattice_iff {P Q a b : ℤ} (hp : IsCoprime (H P Q) P) (hh : 0 < H P Q) :
    H P Q ∣ P*a+Q*b ↔ ∃ m n : ℤ, a = Q*m+P*n ∧ b = -P*m+(P+Q)*n := by
  constructor
  · intro hd
    have he : H P Q ∣ (P+Q)*a-P*b := by
      apply hp.dvd_of_dvd_mul_left
      rw [show P*((P+Q)*a-P*b) = (P+Q)*(P*a+Q*b)-H P Q*b by unfold H; ring]
      exact dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)
    obtain ⟨m,hm⟩ := he
    obtain ⟨n,hn⟩ := hd
    refine ⟨m,n,?_,?_⟩
    · apply mul_left_cancel₀ hh.ne'
      rw [mul_add, mul_left_comm (H P Q) Q m, mul_left_comm (H P Q) P n, ← hm, ← hn]
      unfold H
      ring
    · apply mul_left_cancel₀ hh.ne'
      rw [mul_add, mul_left_comm (H P Q) (-P) m, mul_left_comm (H P Q) (P+Q) n, ← hm, ← hn]
      unfold H
      ring
  · rintro ⟨m,n,rfl,rfl⟩
    exact ⟨n, by unfold H; ring⟩

theorem ellipse_center {P Q a b : ℤ} (hp : IsCoprime (H P Q) P)
    (hd : H P Q ∣ P*a+Q*b) (hi : a^2-a*b+b^2 < H P Q) : a = 0 ∧ b = 0 := by
  have he : H P Q ∣ a^2-a*b+b^2 := by
    have h := necessary_energy P Q a b 0 hp (by simpa [L] using hd)
    convert h using 1
    unfold E
    ring
  have hz : a^2-a*b+b^2 = 0 := by
    have hnn : 0 ≤ a^2-a*b+b^2 := by nlinarith [sq_nonneg (a-b)]
    by_contra h
    exact (not_le.mpr hi) (Int.le_of_dvd (by omega) he)
  have ha : a^2 ≤ 0 := by nlinarith [sq_nonneg (a-b),sq_nonneg b]
  have hb : b^2 ≤ 0 := by nlinarith [sq_nonneg (a-b),sq_nonneg a]
  constructor <;> nlinarith

/-- 只要平移后的点位于椭圆内且不等于中心，即可排除整除。 -/
theorem translated_test {P Q a b : ℤ} (hp : IsCoprime (H P Q) P) (m n : ℤ)
    (hi : let x := a-(Q*m+P*n)
          let y := b-(-P*m+(P+Q)*n)
          0 < x^2-x*y+y^2 ∧ x^2-x*y+y^2 < H P Q) :
    ¬ H P Q ∣ P*a+Q*b := by
  intro hd
  dsimp only at hi
  have ht : H P Q ∣ P*(a-(Q*m+P*n))+Q*(b-(-P*m+(P+Q)*n)) := by
    rw [show P*(a-(Q*m+P*n))+Q*(b-(-P*m+(P+Q)*n)) =
        (P*a+Q*b)-H P Q*n by unfold H; ring]
    exact dvd_sub hd (dvd_mul_right _ _)
  obtain ⟨hx,hy⟩ := ellipse_center hp ht hi.2
  have h := hi.1
  rw [hx,hy] at h
  norm_num at h

end Collatz.TripleDot
