import CollatzLean.G7_1Counterexample

/-! # 接合差 d 的多项式与模 25 一阶判据 -/
namespace Collatz.G7.Defect
open Polynomial

/-- 沿奇数位置作 Horner 递推，起始系数为候选 a。 -/
noncomputable def horner (w : ℕ → Bool) (a : ℤ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.C a
  | i+1 => if w i then X * horner w a i + Polynomial.C (2^i : ℤ) else horner w a i

noncomputable def defectPoly (w : ℕ → Bool) (a : ℤ) (s : ℕ) : Polynomial ℤ :=
  horner w a s - Polynomial.C (a*2^s)

theorem eval_horner (w : ℕ → Bool) (a : ℤ) (s : ℕ) :
    (horner w a s).eval 3 = 3^(wOdd w s)*a + (wRem w s : ℤ) := by
  induction s with
  | zero => simp [horner, wOdd, wRem]
  | succ i ih =>
    cases h : w i <;> simp [horner, wOdd, wRem, h, bit, ih, pow_succ]
    ring

theorem eval_defect (w : ℕ → Bool) (a : ℤ) (s : ℕ) :
    (defectPoly w a s).eval 3 = (wRem w s : ℤ) - a*(2^s - 3^(wOdd w s)) := by
  rw [defectPoly, eval_sub, eval_C, eval_horner]
  ring

/-- 5 在模 25 下平方为零。 -/
theorem taylor25 (p : Polynomial ℤ) :
    aeval (3 : ZMod 25) p =
    aeval (-2 : ZMod 25) p + aeval (-2 : ZMod 25) p.derivative * 5 := by
  have h := Polynomial.aeval_add_of_sq_eq_zero p (-2 : ZMod 25) 5 (by decide)
  rw [show (-2 : ZMod 25) + 5 = 3 by decide] at h
  exact h

/-- 若一阶检验不为零，则整数接合差也不为零。 -/
theorem nonzero_of_jet {w : ℕ → Bool} {s : ℕ} {a M d : ℤ}
    (hd : (wRem w s : ℤ) - a*(2^s - 3^(wOdd w s)) = M*d)
    (hj : aeval (-2 : ZMod 25) (defectPoly w a s) +
      aeval (-2 : ZMod 25) (defectPoly w a s).derivative * 5 ≠ 0) : d ≠ 0 := by
  intro hz
  apply hj
  rw [← taylor25]
  have h := (eval_defect w a s).trans hd
  rw [hz,mul_zero] at h
  have he := congrArg (algebraMap ℤ (ZMod 25)) h
  rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at he
  simpa using he

/-- 连续的两次奇数步对平移量贡献因子 X+2。 -/
theorem pair (w : ℕ → Bool) (a : ℤ) (i : ℕ) (h : w i = true) (h' : w (i+1) = true) :
    horner w a (i+2) = X^2*horner w a i + Polynomial.C (2^i : ℤ)*(X+2) := by
  rw [horner, if_pos h', horner, if_pos h, pow_succ, map_mul, map_ofNat]
  ring

/-- 两端接合的恒等式，U、E、W 表示三段平移量。 -/
theorem join_identity (U E W A B P a L r t h : ℤ)
    (hf : L*P = r*a+U) (hb : h*B = L*a-W) :
    h*(t*U+L*E)+L*A*W - a*(L^2*A-r*t*h) = L*h*(t*P+E-A*B) := by
  linear_combination -h*t*hf + L*A*hb

end Collatz.G7.Defect
