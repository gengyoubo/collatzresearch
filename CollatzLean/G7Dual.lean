import CollatzLean.G7ThreeCuts

/-! # 三切口的对偶数、模 25 实例与消去公共因子的判据 -/
namespace Collatz.G7
open DualNumber

/-- 在特征 5 的对偶数环里，x=y=ε，D=−6ε 为非零切向解。 -/
theorem dual_solution (A : DualNumber (ZMod 5)) (hA : IsUnit A) :
    ∃ x y D : DualNumber (ZMod 5), x ≠ 0 ∧ x^2 = 0 ∧
      2*y = 3*x + D ∧ A*(D+6*x)-9*x^2 = 0 ∧
      A*(D+6*y)-9*y^2 = 0 ∧ A*(25*D+90*x)-81*x^2 = 0 := by
  have h5 : (5 : DualNumber (ZMod 5)) = 0 := by
    change ((5 : ℕ) : DualNumber (ZMod 5)) = 0
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_natCast, TrivSqZeroExt.fst_zero]
      decide
    · rw [TrivSqZeroExt.snd_natCast, TrivSqZeroExt.snd_zero]
  have h6 : (6 : DualNumber (ZMod 5)) = 1 := by linear_combination h5
  let x : DualNumber (ZMod 5) := ε
  have hx : x ≠ 0 := by
    intro h
    have he := congrArg TrivSqZeroExt.snd h
    change (1 : ZMod 5) = 0 at he
    exact (by decide : (1 : ZMod 5) ≠ 0) he
  have hr : 2*x = 3*x + -6*x := by linear_combination x*h5
  refine ⟨x, x, -6*x, hx, eps_pow_two, hr, ?_⟩
  apply (three_cut_relations A (-6*x) x x hA (h6.symm ▸ isUnit_one) hr).mpr
  exact ⟨by ring, by rw [h5, zero_mul], eps_pow_two⟩

/-- 间距串 (1,1,3,2,4) 给出的整数模 25 例子。 -/
theorem mod25_example :
    let x : ZMod 25 := 395
    let D : ZMod 25 := 1805
    x ≠ 0 ∧ x^2 = 0 ∧ 5*x = 0 ∧ D+6*x = 0 := by
  decide +kernel

/-- 在公共因子 U 的零点，UV 的一阶系数非零、UW 的一阶系数为零，
则 V 的常数项非零而 W 的常数项为零。 -/
theorem dual_cancel {K : Type*} [Field K] (U V W : DualNumber K)
    (hu : U.fst = 0) (hv : (U*V).snd ≠ 0) (hw : (U*W).snd = 0) :
    V.fst ≠ 0 ∧ W.fst = 0 := by
  rw [DualNumber.snd_mul, hu, zero_mul, zero_add] at hv hw
  exact ⟨right_ne_zero_of_mul hv, (mul_eq_zero.mp hw).resolve_left (left_ne_zero_of_mul hv)⟩

/-- 在约去公共因子后，把 T 化为三项式。E、F 分别为两个几何和。 -/
theorem compress_three {K : Type*} [CommRing K] (z C E F u v : K) (m n : ℕ)
    (he : (z-1)*E = z^m-1) (hf : (z-1)*F = z^n-1) :
    (z-1)*(C*E*F + u*F + v*E) - C*((z-1)*E*F) =
      u*z^n + v*z^m - (u+v) := by
  linear_combination u*hf + v*he

/-- 两个周期分量的分子合并后，E、F 均与合并分子互素。 -/
theorem grid_coprime {E F u v : ℕ} (C : ℕ) (hef : E.Coprime F)
    (hu : E.Coprime u) (hv : F.Coprime v) :
    (E*F).Coprime (C*E*F + u*F + v*E) := by
  apply Nat.Coprime.mul_left
  · rw [Nat.coprime_add_mul_right_right, mul_right_comm C E F,
      Nat.coprime_mul_right_add_right]
    exact hu.mul_right hef
  · rw [add_assoc, Nat.coprime_mul_right_add_right, Nat.coprime_mul_right_add_right]
    exact hv.mul_right hef.symm

/-- qT=N(a−b)EF 时，约分后分母保留 E 与 F。 -/
theorem grid_denom {E F u v q n B : ℕ} (C : ℕ) (hef : E.Coprime F)
    (hu : E.Coprime u) (hv : F.Coprime v)
    (heq : q*(C*E*F + u*F + v*E) = n*B*(E*F)) : E*F ∣ q := by
  apply (grid_coprime C hef hu hv).dvd_mul_right.mp
  rw [heq]
  exact dvd_mul_left _ _

end Collatz.G7
