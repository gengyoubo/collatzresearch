import CollatzLean.G7Elimination

/-! # 三切口：理想、模 5 消元、周期段求和

只验证有限代数部分。Grieve–Wang 定理及渐近结论见 G7-three-cuts.md。
-/

namespace Collatz.G7

/-- 在任意商环中，三式同时为零等价于三个低次关系。
不假设环约化，故保留 x²=0。 -/
theorem three_cut_relations {K : Type*} [CommRing K] (A D x y : K)
    (hA : IsUnit A) (h6 : IsUnit (6 : K)) (hr : 2*y = 3*x + D) :
    (A*(D + 6*x) - 9*x^2 = 0 ∧ A*(D + 6*y) - 9*y^2 = 0 ∧
      A*(25*D + 90*x) - 81*x^2 = 0) ↔
    (D + 6*x = 0 ∧ 5*x = 0 ∧ x^2 = 0) := by
  constructor
  · rintro ⟨h1,h2,h3⟩
    obtain ⟨h5,hD⟩ := three_cut_elimination A D x y hA h6 hr h1 h2 h3
    have h9 : 9*x^2 = A*(D + 6*x) := by linear_combination -h1
    have hd : 16*D + 36*x = 0 := by
      apply hA.mul_left_cancel
      linear_combination h3 - 9*h1
    have hdx : D + 6*x = 0 := by
      linear_combination hd - 3*hD - 6*h5
    have hx : x^2 = 0 := by
      apply (h6.pow 2).mul_left_cancel
      linear_combination 4*h9 + 4*A*hdx
    exact ⟨hdx,h5,hx⟩
  · rintro ⟨hd,h5,hx⟩
    have he : y = x := by
      apply h6.mul_left_cancel
      linear_combination 3*hr + 3*hd - 3*h5
    rw [he]
    exact ⟨by rw [hd,hx]; ring, by rw [hd,hx]; ring,
      by linear_combination 25*A*hd - 12*A*h5 - 81*hx⟩

/-- v=x/5，d=D/5；提出 G 后第三张证书给出的必要条件。 -/
theorem extra_five_necessary (A v d : ZMod 5)
    (h1 : d + 6*v = 0) (h3 : 18*A - 81*v = 0) :
    d = 2*A ∧ v = 3*A := by
  revert A v d
  decide +kernel

/-- 反向代入，第三式已除以 25，检查是否还含一个 5。 -/
theorem extra_five_sufficient (A : ZMod 5) :
    2*A + 6*(3*A) = 0 ∧ A*(5*(2*A)+18*(3*A))-81*(3*A)^2 = 0 := by
  revert A
  decide +kernel

/-- p 是把 b 向后循环移动一位所得的系数。 -/
theorem cyclic_summation {K : Type*} [CommRing K] (a b p : ℕ → K) (k : ℕ)
    (hstep : ∀ i < k, p (i+1) = b i) (hclose : p k = p 0) :
    (∑ i ∈ Finset.range k, b i * (a (i+1) - a i)) - p 0 * (a k - a 0) =
      ∑ i ∈ Finset.range k, (p i - b i) * a i := by
  have ht : (∑ i ∈ Finset.range k, (b i * (a (i+1) - a i) - (p i - b i) * a i)) =
      p 0 * (a k - a 0) := by
    calc
      _ = ∑ i ∈ Finset.range k, (p (i+1)*a (i+1) - p i*a i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hstep i (Finset.mem_range.mp hi)]
        ring
      _ = _ := by
        rw [Finset.sum_range_sub (fun i => p i * a i), hclose]
        ring
  rw [Finset.sum_sub_distrib] at ht
  linear_combination ht

end Collatz.G7
