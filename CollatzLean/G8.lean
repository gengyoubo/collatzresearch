import CollatzLean.G7Defect

/-! # G8：共同候选整数的接合矩阵满秩猜想

G8 是待证命题。这里证明行列式公式、满秩判据和 G8 的整除等价形式。
-/

namespace Collatz.G8
open G7.HalfWindow G7.Defect Polynomial Matrix

/-- 所有总长度为 ⌊S/2⌋ 的窗口共享同一个整圈商候选 a。 -/
def Common (S R : ℕ) (w : ℕ → Bool) (a : ℕ) : Prop :=
  ∀ k l : ℕ, k+l = S/2 →
    ∃ v u, Fits S R k l w v ∧ Fits S R k l w u ∧
      wRem v S ≤ a*(2^S-3^R) ∧ a*(2^S-3^R) ≤ wRem u S ∧
      a*(2^S-3^R) ≡ wRem w S [MOD step S R k l w]

/-- 第一行是 F(-2+Z) 的系数，以下每行按顺序排列 −5 和 1。 -/
noncomputable def B (R : ℕ) (F : Polynomial ℤ) : Matrix (Fin (R+1)) (Fin (R+1)) ℚ :=
  Matrix.of fun i j => Fin.cases (↑((taylor (-2) F).coeff j.val) : ℚ)
    (fun k : Fin R => (if k.succ = j then 1 else 0) -
      (if k.castSucc = j then 5 else 0)) i

/-- 右乘这个单位下三角矩阵，消去所有次对角线元素。 -/
private def L (R : ℕ) : Matrix (Fin (R+1)) (Fin (R+1)) ℚ :=
  Matrix.of fun i j => if j ≤ i then 5^(i.val-j.val) else 0

private theorem det_L (R : ℕ) : (L R).det = 1 := by
  have hl : (L R).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [L, not_le.mpr hij]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  simp [L]

private theorem row {R : ℕ} (F : Polynomial ℤ) (i : Fin R) (j : Fin (R+1)) :
    (B R F * L R) i.succ j = L R i.succ j - 5*L R i.castSucc j := by
  simp [Matrix.mul_apply, B, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem det_B {R : ℕ} (F : Polynomial ℤ) (hF : F.natDegree ≤ R) :
    (B R F).det = (F.eval 3 : ℚ) := by
  have hu : (B R F * L R).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    cases i using Fin.cases with
    | zero => omega
    | succ i =>
      rw [row]
      have h : j ≤ i.castSucc := by omega
      simp only [L, of_apply, if_pos h, if_pos hij.le, Fin.val_succ, Fin.val_castSucc]
      rw [show i.val + 1 - j.val = i.val - j.val + 1 by omega, pow_succ']
      ring
  have hd (i : Fin R) : (B R F * L R) i.succ i.succ = 1 := by
    rw [row]
    simp [L, show ¬ i.succ ≤ i.castSucc by omega]
  have h0 : (B R F * L R) 0 0 = (F.eval 3 : ℚ) := by
    have deg : (taylor (-2) F).natDegree < R+1 := by rw [natDegree_taylor]; omega
    have he := (taylor (-2) F).eval_eq_sum_range' deg 5
    rw [taylor_eval, show (5 : ℤ) + -2 = 3 by decide] at he
    rw [he, ← Fin.sum_univ_eq_sum_range]
    simp [Matrix.mul_apply, B, L]
  have he := Matrix.det_of_isUpperTriangular hu
  rw [Matrix.det_mul, det_L, mul_one, Fin.prod_univ_succ, h0] at he
  simpa [hd] using he

theorem degree_defect (w : ℕ → Bool) (a : ℤ) (s : ℕ) :
    (defectPoly w a s).natDegree ≤ wOdd w s := by
  have hh : (horner w a s).natDegree ≤ wOdd w s := by
    induction s with
    | zero => simp [horner, wOdd]
    | succ i ih =>
      cases h : w i with
      | false => simpa [horner,h,wOdd,bit] using ih
      | true =>
        rw [horner, if_pos h, wOdd, h]
        refine natDegree_add_le_of_degree_le ?_ ?_
        · exact natDegree_mul_le.trans (by simp [bit]; omega)
        · simp
  unfold defectPoly
  exact (natDegree_sub_le _ _).trans (by simp [hh])

theorem rank_iff {R : ℕ} (F : Polynomial ℤ) (hF : F.natDegree ≤ R) :
    (B R F).rank = R+1 ↔ F.eval 3 ≠ 0 := by
  have h : (B R F).rank = Fintype.card (Fin (R+1)) ↔ F.eval 3 ≠ 0 := by
    rw [← Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.mulVec_surjective_iff_isUnit,
        Matrix.isUnit_iff_isUnit_det, det_B F hF, isUnit_iff_ne_zero]
    simp
  simpa using h

end Collatz.G8

namespace Collatz
open G7.HalfWindow G7.Defect

/-- G8（待证）：每个共同候选的接合矩阵均满秩。 -/
def G8 : Prop :=
  ∀ S R, Admissible S R → ∀ w, Peak S R w → ∀ a : ℕ, G8.Common S R w a →
    (G8.B R (defectPoly w a S)).rank = R+1

theorem G8.rank_iff_defect {S R : ℕ} {w : ℕ → Bool} (hw : Peak S R w)
    {a M d : ℤ} (hm : M ≠ 0)
    (hd : (wRem w S : ℤ) - a*(2^S-3^R) = M*d) :
    (G8.B R (defectPoly w a S)).rank = R+1 ↔ d ≠ 0 := by
  rw [G8.rank_iff _ ((G8.degree_defect w a S).trans hw.1.le),
      eval_defect, hw.1, hd]
  simp [hm]

theorem G8_iff_not_dvd : G8 ↔
    ∀ S R, Admissible S R → ∀ w, Peak S R w → ¬ (2^S-3^R) ∣ wRem w S := by
  have key : ∀ S R, Admissible S R → ∀ w, Peak S R w → ∀ a : ℕ,
      (G8.B R (defectPoly w a S)).rank = R+1 ↔ wRem w S ≠ a*(2^S-3^R) := by
    intro S R ha w hw a
    rw [G8.rank_iff _ ((G8.degree_defect w a S).trans hw.1.le), eval_defect, hw.1,
        sub_ne_zero]
    have hp : 3^R ≤ 2^S := ha.2.2.2.2.le
    rw [show (2:ℤ)^S-3^R = ((2^S-3^R : ℕ) : ℤ) by
      rw [Nat.cast_sub hp]; push_cast; rfl]
    exact_mod_cast Iff.rfl
  constructor
  · intro h S R ha w hw hdiv
    obtain ⟨a,he⟩ := hdiv
    rw [mul_comm] at he
    have hc : G8.Common S R w a := by
      intro k l _
      have hf : Fits S R k l w w := ⟨hw,fun _ _ _ => rfl⟩
      exact ⟨w,w,hf,hf,he.le,he.ge,by rw [he]⟩
    exact (key S R ha w hw a).mp (h S R ha w hw a hc) he
  · intro h S R ha w hw a _
    apply (key S R ha w hw a).mpr
    intro he
    exact h S R ha w hw ⟨a,he.trans (mul_comm _ _)⟩

end Collatz
