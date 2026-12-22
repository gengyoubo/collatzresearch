import CollatzLean.G2PlusOne
import CollatzLean.G2TripleDot

/-! 移动第一刀时的两个投影。C 是移动前的旋转分子。 -/
namespace Collatz.TripleDot.Join

theorem shift (P Q u v w : ℤ) :
    (3*u-P)+3*v+(3*w+Q) = (Q-P)+3*(u+v+w) ∧
    L P Q (3*u-P) (3*v) (3*w+Q) = -H P Q + 3*L P Q u v w ∧
    C P Q (3*u-P) (3*v) (3*w+Q) = 3*C P Q u v w+(Q^3-P^3) := by
  unfold L C H
  constructor
  · ring
  constructor <;> ring

private theorem remove_unit {p n : ℤ} (hp : IsCoprime n p) (x : ℤ) :
    Int.gcd (p*x) n = Int.gcd x n := by
  apply Nat.dvd_antisymm
  · have h := Int.gcd_dvd_right (p*x) n
    exact Int.dvd_gcd ((hp.of_isCoprime_of_dvd_left h).dvd_of_dvd_mul_left
      (Int.gcd_dvd_left _ _)) h
  · exact Int.dvd_gcd (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _) (Int.gcd_dvd_right _ _)

theorem two_gcd {P Q : ℤ} (hp : IsCoprime (Q^3-P^3) P) (h3 : IsCoprime (Q-P) 3)
    (u v w : ℤ) :
    Int.gcd (C P Q u v w) (Q^3-P^3) =
    Int.gcd (u+v+w) ((3*u-P)+3*v+(3*w+Q)) *
    Int.gcd (L P Q u v w) (L P Q (3*u-P) (3*v) (3*w+Q)) := by
  have fact : Q^3-P^3 = (Q-P)*H P Q := by unfold H; ring
  rw [fact] at hp ⊢
  have hdp := hp.of_isCoprime_of_dvd_left (dvd_mul_right (Q-P) (H P Q))
  have hhp := hp.of_isCoprime_of_dvd_left (dvd_mul_left (H P Q) (Q-P))
  have cop : IsCoprime (Q-P) (H P Q) := by
    rw [show H P Q = 3*P^2+(Q-P)*(Q+2*P) by unfold H; ring]
    exact (h3.mul_right hdp.pow_right).add_mul_left_right _
  have hc : Nat.Coprime (Q-P).natAbs (H P Q).natAbs :=
    Int.isCoprime_iff_gcd_eq_one.mp cop
  have hmul : Int.gcd (C P Q u v w) ((Q-P)*H P Q) =
      Int.gcd (C P Q u v w) (Q-P) * Int.gcd (C P Q u v w) (H P Q) := by
    simp only [Int.gcd_eq_natAbs, Int.natAbs_mul]
    exact Nat.Coprime.gcd_mul _ hc
  have left : Int.gcd (C P Q u v w) (Q-P) = Int.gcd (u+v+w) (Q-P) := by
    rw [show C P Q u v w = P^2*(u+v+w)+(P*v+(Q+P)*w)*(Q-P) by unfold C; ring,
        Int.gcd_comm, Int.gcd_add_mul_right_right, Int.gcd_comm, remove_unit hdp.pow_right]
  have right : Int.gcd (C P Q u v w) (H P Q) = Int.gcd (L P Q u v w) (H P Q) := by
    rw [show C P Q u v w = P*L P Q u v w+w*H P Q by unfold L C H; ring,
      Int.gcd_comm, Int.gcd_add_mul_right_right, Int.gcd_comm, remove_unit hhp]
  obtain ⟨hm,hl,_⟩ := shift P Q u v w
  rw [hm,hl,Int.gcd_add_mul_right_right,Int.gcd_add_mul_right_right,Int.gcd_neg,hmul,left,right]

theorem join110 {P Q X Y Z D : ℤ} {e : ℕ}
    (hp : IsCoprime (Q^3-P^3) P) (h3 : IsCoprime (Q-P) 3)
    (u v w : ℤ) (hx : X = C P Q u v w) (hd : D = Q^3-P^3)
    (ho : Odd X) (h : 2*Y = 3*X+D) (h' : 2^(e+2)*Z = 3*Y+D) :
    Int.gcd (X+D) (Y-D) =
      4 * (Int.gcd (u+v+w) ((3*u-P)+3*v+(3*w+Q)) *
          Int.gcd (L P Q u v w) (L P Q (3*u-P) (3*v) (3*w+Q))) := by
  rw [(PlusOne.peak ho h h').2.2.2.2,hx,hd,two_gcd hp h3]

/-- 任意奇位起点的统一公式，不要求下一位也为奇。 -/
theorem local_factor {X Y D : ℤ} (h2 : IsCoprime D 2) (h3 : IsCoprime D 3)
    (h : 2*Y = 3*X+D) :
    Int.gcd (X+D) (Y-D) = Int.gcd (Y-D) 4 * Int.gcd X D := by
  have hc : IsCoprime (Y-D) 3 := by
    obtain ⟨a,b,hab⟩ := h3
    refine ⟨-2*a,b+a*X,?_⟩
    linear_combination hab - a*h
  have hy : Int.gcd (Y-D) D = Int.gcd X D := by
    rw [← remove_unit h2 (Y-D),show 2*(Y-D) = 3*X+(-1)*D by linarith,
      Int.gcd_comm,Int.gcd_add_mul_right_right,Int.gcd_comm,remove_unit h3]
  have h4 : IsCoprime (4:ℤ) D := by
    rw [show (4:ℤ) = 2^2 by norm_num]
    exact h2.symm.pow_left
  have hmul : Int.gcd (Y-D) (4*D) = Int.gcd (Y-D) 4 * Int.gcd (Y-D) D := by
    simp only [Int.gcd_eq_natAbs, Int.natAbs_mul]
    exact Nat.Coprime.gcd_mul _ (Int.isCoprime_iff_gcd_eq_one.mp h4)
  rw [← remove_unit hc (X+D),Int.gcd_comm,
    show 3*(X+D) = 4*D+2*(Y-D) by linarith,Int.gcd_add_mul_right_right,hmul,hy]

end Collatz.TripleDot.Join
