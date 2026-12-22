import CollatzLean.G2Constant

/-! 乘上公共分母 D 后，每个奇步的 +1 变为 +D。
X,Y,Z 是相邻奇数切口的旋转分子。第二个间距 b=e+2。 -/
namespace Collatz.PlusOne

theorem adjacent {X Y D : ℤ} {a : ℕ} (ho : Odd X)
    (h : 2^a*Y = 3*X+D) : Int.gcd X Y = Int.gcd X D := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd (Int.gcd_dvd_left _ _)
    rw [show D = 2^a*Y-3*X by linarith]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
  · apply Int.dvd_gcd (Int.gcd_dvd_left _ _)
    have hc : IsCoprime X 2 := by
      obtain ⟨k,hk⟩ := ho
      exact ⟨1,-k,by linarith⟩
    apply ((hc.of_isCoprime_of_dvd_left (Int.gcd_dvd_left X D)).pow_right
      (n := a)).dvd_of_dvd_mul_left
    rw [h]
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _) (Int.gcd_dvd_right _ _)

theorem recover {A B X D : ℤ} (ho : Odd X)
    (hx : X = A+2*B) (hd : D = 3*A-2*B) :
    Int.gcd A B = Int.gcd X D := by
  apply Nat.dvd_antisymm
  · have ha := Int.gcd_dvd_left A B
    have hb := Int.gcd_dvd_right A B
    rw [hx,hd]
    exact Int.dvd_gcd (dvd_add ha (dvd_mul_of_dvd_right hb _))
      (dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _))
  · have hu := Int.gcd_dvd_left X D
    have hv := Int.gcd_dvd_right X D
    have hc : IsCoprime X 2 := by
      obtain ⟨k,hk⟩ := ho
      exact ⟨1,-k,by linarith⟩
    have h4 := (hc.of_isCoprime_of_dvd_left hu).pow_right (n := 2)
    apply Int.dvd_gcd
    · apply h4.dvd_of_dvd_mul_left
      rw [show 2^2*A = X+D by linarith]
      exact dvd_add hu hv
    · have h8 := (hc.of_isCoprime_of_dvd_left hu).pow_right (n := 3)
      apply h8.dvd_of_dvd_mul_left
      rw [show 2^3*B = 3*X-D by linarith]
      exact dvd_sub (dvd_mul_of_dvd_right hu _) hv

theorem peak {X Y Z D : ℤ} {e : ℕ} (ho : Odd X)
    (h : 2*Y = 3*X+D) (h' : 2^(e+2)*Z = 3*Y+D) :
    let A := (Y-X)/2
    let B := Y-2^e*Z
    X+D = 4*A ∧ Y-D = 4*B ∧ D = 3*A-2*B ∧
    Int.gcd A B = Int.gcd X D ∧
    Int.gcd (X+D) (Y-D) = 4*Int.gcd X D := by
  dsimp only
  rw [pow_add] at h'
  have hz : 4*(2^e*Z) = 3*Y+D := by linarith
  have hA : X+D = 4*((Y-X)/2) := by omega
  have hB : Y-D = 4*(Y-2^e*Z) := by linarith
  have hd : D = 3*((Y-X)/2)-2*(Y-2^e*Z) := by linarith
  have hg := recover ho (by linarith : X = ((Y-X)/2)+2*(Y-2^e*Z)) hd
  refine ⟨hA,hB,hd,hg,?_⟩
  rw [hA,hB,Int.gcd_mul_left,hg]
  rfl



theorem gap12 {X Y Z D : ℤ} (ho : Odd X) (hy : Odd Y) (hz : Odd Z)
    (h : 2*Y = 3*X+D) (h' : 4*Z = 3*Y+D) :
    Int.gcd (Y-X) (Y-Z) = 2*Int.gcd X D := by
  have hh := peak (e := 0) (Z := Z) ho h (by norm_num; exact h')
  dsimp only at hh
  simp only [pow_zero, one_mul] at hh
  obtain ⟨_,_,hd,hg,_⟩ := hh
  let A := (Y-X)/2
  let C := (Y-Z)/2
  have he : Y-X = 2*A := by unfold A; rw [Int.odd_iff] at ho hy; omega
  have hf : Y-Z = 2*C := by unfold C; rw [Int.odd_iff] at hy hz; omega
  have ha : IsCoprime A 2 := by
    obtain ⟨t,ht⟩ := ho
    refine ⟨1,-(t-(Y-Z)),?_⟩
    change D = 3*A-2*(Y-Z) at hd
    linarith
  have hc : Int.gcd A C = Int.gcd A (2*C) := by
    apply Nat.dvd_antisymm
    · exact Int.dvd_gcd (Int.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    · exact Int.dvd_gcd (Int.gcd_dvd_left _ _)
        ((ha.of_isCoprime_of_dvd_left (Int.gcd_dvd_left A (2*C))).dvd_of_dvd_mul_left
          (Int.gcd_dvd_right _ _))
  change Int.gcd A (Y-Z) = _ at hg
  rw [he,hf,Int.gcd_mul_left,hc,← hf,hg]
  rfl

end Collatz.PlusOne
