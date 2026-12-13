import CollatzLean.G8

/-! # G8 接合矩阵的四块分解与下取整进位

B = N + H + P + I₊：N 为次对角线 −5 的幂零阵，H + P 为只有第 0 行的秩一阵，
I₊ 为去掉第 0 行的幂等投影。下面 R 行合起来是 J = N + I₊ = I₊(I + N)。

第二部分是纯整数代数：把有理循环点 c/D 写成 q + r/D，相邻两点的下取整之间产生
进位 κ。κ 与余数 r 同奇偶，整圈的进位加权分子恰好是 −r₀。
用 `odd_rotation_iff` 的旋转递推 2c' = 3^b c + bD 代入，即得：
满秩 ⇔ 某个进位为奇数 ⇔ 某处下取整的奇偶与串不符。说明见 G8-split.md。
-/

namespace Collatz.G8.Split
open Polynomial Matrix

/-! ## 矩阵的四块 -/

/-- J = N + I₊：第 0 行为零，第 k+1 行在第 k+1 列为 1、第 k 列为 −5。 -/
def J (R : ℕ) : Matrix (Fin (R+1)) (Fin (R+1)) ℚ :=
  Matrix.of fun i j => Fin.cases 0
    (fun k : Fin R => (if k.succ = j then 1 else 0) - (if k.castSucc = j then 5 else 0)) i

/-- H + P：只有第 0 行，即 F(−2+Z) 的系数。 -/
noncomputable def top (R : ℕ) (F : Polynomial ℤ) : Matrix (Fin (R+1)) (Fin (R+1)) ℚ :=
  Matrix.of fun i j => if i = 0 then ((taylor (-2) F).coeff j.val : ℚ) else 0

theorem B_eq (R : ℕ) (F : Polynomial ℤ) : B R F = J R + top R F := by
  ext i j
  cases i using Fin.cases <;> simp [B, J, top, Fin.succ_ne_zero]

/-- J 的核方向 κ = (1, 5, …, 5^R)，与串无关。 -/
theorem J_mulVec_kappa (R : ℕ) : (J R).mulVec (fun j => (5 : ℚ) ^ j.val) = 0 := by
  ext i
  cases i using Fin.cases with
  | zero => simp [J, Matrix.mulVec, dotProduct]
  | succ k =>
    simp [J, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]
    try ring

/-! ## 下取整进位（整数代数） -/

/-- 一步进位：若 2c' = m·c + b·D，c = qD + r，c' = q'D + r'，
则 κ = 2q' − m q − b 满足 κD = m r − 2 r'。 -/
theorem carry_step {D m b c c' q q' r r' : ℤ}
    (h1 : 2*c' = m*c + b*D) (h2 : c = q*D + r) (h3 : c' = q'*D + r') :
    (2*q' - m*q - b)*D = m*r - 2*r' := by
  linear_combination h1 + m*h2 - 2*h3

/-- 余数都取在 [0, D) 时，进位落在 [−1, m)。 -/
theorem carry_bounds {D m κ r r' : ℤ} (hD : 0 < D) (hm : 0 < m)
    (hr : 0 ≤ r) (hr' : r < D) (hs : 0 ≤ r') (hs' : r' < D)
    (h : κ*D = m*r - 2*r') : -1 ≤ κ ∧ κ < m := by
  constructor
  · by_contra hk
    push_neg at hk
    have : κ*D ≤ -2*D := by nlinarith
    nlinarith [mul_nonneg hm.le hr]
  · by_contra hk
    push_neg at hk
    have : m*D ≤ κ*D := by nlinarith
    nlinarith [mul_pos hm (sub_pos.mpr hr')]

/-- D、m 都为奇数时，进位与当前余数同奇偶。 -/
theorem carry_parity {D m κ r r' : ℤ} (hD : ¬ Even D) (hm : ¬ Even m)
    (h : κ*D = m*r - 2*r') : Even κ ↔ Even r := by
  have he := congrArg Even h
  simpa [Int.even_mul, Int.even_sub, hD, hm] using he

/-- D 为奇数时，余数的奇偶 = 分子奇偶 + 下取整奇偶。 -/
theorem rem_parity {D c q r : ℤ} (hD : ¬ Even D) (h : c = q*D + r) :
    Even r ↔ (Even c ↔ Even q) := by
  rw [show r = c - q*D by linarith, Int.even_sub, Int.even_mul]
  simp [hD]

/-- 进位加权的分子：与 wRem 同一递推，只是权重由 bit (w t) 换成 κ t。 -/
def carryNum (w : ℕ → Bool) (κ : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | t+1 => 3^bit (w t) * carryNum w κ t + 2^t * κ t

theorem carryNum_mul (w : ℕ → Bool) {D : ℤ} {κ r : ℕ → ℤ}
    (h : ∀ t, κ t * D = 3^bit (w t) * r t - 2 * r (t+1)) (t : ℕ) :
    carryNum w κ t * D = 3^wOdd w t * r 0 - 2^t * r t := by
  induction t with
  | zero => simp [carryNum, wOdd]
  | succ t ih =>
    rw [carryNum, wOdd]
    linear_combination (3:ℤ)^bit (w t) * ih + 2^t * h t

/-- 整圈闭合时，进位加权分子恰好等于 −r₀。 -/
theorem carryNum_cycle (w : ℕ → Bool) {S : ℕ} {D : ℤ} {κ r : ℕ → ℤ}
    (hD : D = 2^S - 3^wOdd w S) (hD0 : D ≠ 0)
    (h : ∀ t, κ t * D = 3^bit (w t) * r t - 2 * r (t+1)) (hS : r S = r 0) :
    carryNum w κ S = -r 0 := by
  have hm := carryNum_mul w h S
  rw [hS] at hm
  have hz : (carryNum w κ S + r 0) * D = 0 := by
    linear_combination hm + r 0 * hD
  rcases mul_eq_zero.mp hz with hz | hz
  · linarith
  · exact absurd hz hD0

/-- 余数全为零时，进位全为零。 -/
theorem carry_zero_of_rem_zero {D : ℤ} {w : ℕ → Bool} {κ r : ℕ → ℤ} (hD0 : D ≠ 0)
    (h : ∀ t, κ t * D = 3^bit (w t) * r t - 2 * r (t+1)) (hr : ∀ t, r t = 0) (t : ℕ) :
    κ t = 0 := by
  have := h t
  rw [hr t, hr (t+1)] at this
  simpa [hD0] using this

theorem carryNum_zero (w : ℕ → Bool) {κ : ℕ → ℤ} (hκ : ∀ t, κ t = 0) (t : ℕ) :
    carryNum w κ t = 0 := by
  induction t with
  | zero => simp [carryNum]
  | succ t ih => simp [carryNum, ih, hκ]

/-- 反过来，整圈上进位全为零时，余数 r₀ 为零：整数循环 ⇔ 没有进位。 -/
theorem rem_zero_of_carry_zero (w : ℕ → Bool) {S : ℕ} {D : ℤ} {κ r : ℕ → ℤ}
    (hD : D = 2^S - 3^wOdd w S) (hD0 : D ≠ 0)
    (h : ∀ t, κ t * D = 3^bit (w t) * r t - 2 * r (t+1)) (hS : r S = r 0)
    (hκ : ∀ t, κ t = 0) : r 0 = 0 := by
  have h1 := carryNum_cycle w hD hD0 h hS
  rw [carryNum_zero w hκ] at h1
  linarith

end Collatz.G8.Split
