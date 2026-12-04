import CollatzLean.Structure
import Mathlib.NumberTheory.FLT.MasonStothers

/-!
# Q_x、D_x 的多项式恒等式与 Mason–Stothers 约束

对到达 1 的轨道，生成函数 Q_x = (1 − 2a)·f_x 和 D_x 都是多项式，且两者都含因子 a。
这里直接用递推定义去掉因子 a 之后的多项式（变量记作 X）：

* `Qt`：Qt(1) = 1；偶数 x：Qt(x) = 2·Qt(T x)；奇数 x：Qt(x) = (1 − 2X) + X·Qt(T x)。
* `Dt`：Dt(1) = 0；偶数 x：Dt(x) = 2·Dt(T x)；奇数 x：Dt(x) = (x − 1)/2 + X·Dt(T x)。

参数 k 是步数：若 Tᵏ(x) = 1，`Qt k x`、`Dt k x` 就是 x 对应的多项式（Q_x = X·Qt，D_x = X·Dt）。

* `Qt_eq`：**Qt = x + (3X − 2)·Dt**（即 (1 − 2a)f_x = a·x + (3a − 2)D_x 除以 a）。
* `Qt_eval_two_thirds`：Qt(2/3) = x（Bernstein 公式的多项式版本）。
* `mason_Qt`：由 Mason–Stothers 定理（多项式 ABC，Mathlib 已有），若 Dt ≠ 0，则
  deg Qt + 1 ≤ deg rad((3X − 2)·Dt·Qt)，且 deg Dt + 2 ≤ deg rad((3X − 2)·Dt·Qt)。
  也就是说 Qt、Dt 不能有很多重根。
-/

namespace Collatz

open Polynomial UniqueFactorizationMonoid

/-- Qt k x（去掉因子 X 的 Q_x）。 -/
noncomputable def Qt : ℕ → ℕ → ℚ[X]
  | 0, _ => 1
  | k + 1, x => if x % 2 = 0 then 2 * Qt k (T x) else (1 - 2 * X) + X * Qt k (T x)

/-- Dt k x（去掉因子 X 的 D_x）。 -/
noncomputable def Dt : ℕ → ℕ → ℚ[X]
  | 0, _ => 0
  | k + 1, x => if x % 2 = 0 then 2 * Dt k (T x) else ((x / 2 : ℕ) : ℚ[X]) + X * Dt k (T x)

/-- **Qt = x + (3X − 2)·Dt**（Tᵏ(x) = 1 时）。 -/
theorem Qt_eq (k x : ℕ) (h : T^[k] x = 1) :
    Qt k x = (x : ℚ[X]) + (3 * X - 2) * Dt k x := by
  induction k generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at h
    subst h
    simp [Qt, Dt]
  | succ k ih =>
    have h' : T^[k] (T x) = 1 := by rwa [Function.iterate_succ_apply] at h
    have ih' := ih (T x) h'
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hTx : x = 2 * T x := by rw [T_of_even hx]; omega
      have hc : (x : ℚ[X]) = 2 * (T x : ℚ[X]) := by
        have := congrArg (fun n : ℕ => (n : ℚ[X])) hTx
        push_cast at this
        exact this
      rw [Qt, Dt, if_pos hx, if_pos hx, ih', hc]
      ring
    · obtain ⟨a, rfl⟩ : ∃ a, x = 2 * a + 1 := ⟨x / 2, by omega⟩
      have hTx : T (2 * a + 1) = 3 * a + 2 := by rw [T_of_odd hx]; omega
      have hdiv : (2 * a + 1) / 2 = a := by omega
      have hx' : ¬ (2 * a + 1) % 2 = 0 := by omega
      rw [Qt, Dt, if_neg hx', if_neg hx', ih', hTx, hdiv]
      push_cast
      ring

/-- **Qt(2/3) = x**：Bernstein 公式的多项式版本。 -/
theorem Qt_eval_two_thirds (k x : ℕ) (h : T^[k] x = 1) :
    (Qt k x).eval (2 / 3 : ℚ) = x := by
  rw [Qt_eq k x h]
  simp only [eval_add, eval_mul, eval_sub, eval_natCast, eval_X, eval_ofNat]
  norm_num

/-- 1 ≤ x 时 Qt ≠ 0（因为 Qt(2/3) = x ≠ 0）。 -/
theorem Qt_ne_zero {k x : ℕ} (hx : 1 ≤ x) (h : T^[k] x = 1) : Qt k x ≠ 0 := by
  intro h0
  have := Qt_eval_two_thirds k x h
  rw [h0, eval_zero] at this
  have : (1 : ℚ) ≤ x := by exact_mod_cast hx
  linarith

theorem natDegree_three_X_sub_two : (3 * X - 2 : ℚ[X]).natDegree = 1 := by
  compute_degree!

theorem three_X_sub_two_ne_zero : (3 * X - 2 : ℚ[X]) ≠ 0 := by
  intro h
  have := natDegree_three_X_sub_two
  rw [h, natDegree_zero] at this
  exact absurd this (by norm_num)

/-- **Mason–Stothers 约束**：若 Tᵏ(x) = 1、x ≥ 1 且 Dt ≠ 0，则
deg Qt + 1 ≤ deg rad((3X − 2)·Dt·Qt) 且 deg Dt + 2 ≤ deg rad((3X − 2)·Dt·Qt)。 -/
theorem mason_Qt {k x : ℕ} (hx : 1 ≤ x) (h : T^[k] x = 1) (hD : Dt k x ≠ 0) :
    (Qt k x).natDegree + 1 ≤ (radical ((3 * X - 2) * Dt k x * Qt k x)).natDegree ∧
      (Dt k x).natDegree + 2 ≤ (radical ((3 * X - 2) * Dt k x * Qt k x)).natDegree := by
  have hxQ : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
  have haC : (x : ℚ[X]) = Polynomial.C (x : ℚ) := (map_natCast Polynomial.C x).symm
  have haU : IsUnit (x : ℚ[X]) := by rw [haC]; exact isUnit_C.2 (isUnit_iff_ne_zero.2 hxQ)
  have hb : (3 * X - 2) * Dt k x ≠ 0 := mul_ne_zero three_X_sub_two_ne_zero hD
  have hc : -Qt k x ≠ 0 := neg_ne_zero.2 (Qt_ne_zero hx h)
  have hab : IsCoprime (x : ℚ[X]) ((3 * X - 2) * Dt k x) :=
    ⟨Polynomial.C (x : ℚ)⁻¹, 0, by rw [haC, zero_mul, add_zero, ← C_mul, inv_mul_cancel₀ hxQ, C_1]⟩
  have hsum : (x : ℚ[X]) + (3 * X - 2) * Dt k x + -Qt k x = 0 := by rw [Qt_eq k x h]; ring
  have hbdeg : ((3 * X - 2) * Dt k x).natDegree = (Dt k x).natDegree + 1 := by
    rw [natDegree_mul three_X_sub_two_ne_zero hD, natDegree_three_X_sub_two]; ring
  have hrad : radical ((x : ℚ[X]) * ((3 * X - 2) * Dt k x) * -Qt k x) =
      radical ((3 * X - 2) * Dt k x * Qt k x) := by
    rw [show (x : ℚ[X]) * ((3 * X - 2) * Dt k x) * -Qt k x =
      (-(x : ℚ[X])) * ((3 * X - 2) * Dt k x * Qt k x) by ring]
    exact radical_mul_of_isUnit_left haU.neg
  rcases Polynomial.abc haU.ne_zero hb hc hab hsum with ⟨_, h2, h3⟩ | ⟨_, hdb, _⟩
  · rw [hrad, hbdeg] at h2
    rw [hrad, natDegree_neg] at h3
    exact ⟨h3, by omega⟩
  · -- b′ = 0 不可能：char 0 中 b′ = 0 ⇒ deg b = 0，但 deg b ≥ 1
    have := derivative_eq_zero.1 hdb
    omega

end Collatz
