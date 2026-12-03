import Mathlib

/-!
# 交替幂级数 F(z) = −1 + Σ_{n≥2} (−1)ⁿ n^k z^{n−1}（k 为常数）与 Euler 多项式

−1 正好是 n = 1 那一项，所以 F(z) = Σ_{n≥1} (−1)ⁿ n^k z^{n−1}。

* `eul k i`：Euler 数 E(k, i)，递推 E(k+1, i+1) = (i+2)·E(k, i+1) + (k−i)·E(k, i)。
  Euler 多项式 A_k(z) = Σᵢ E(k, i) zⁱ（`eulPS k`）：A₁ = 1，A₂ = 1 + z，A₃ = 1 + 4z + z²，…
* `powPS_mul`（形式幂级数）：(Σ_{n≥1} nᵏ zⁿ)·(1 − z)^{k+1} = z·A_k(z)。
* `FPS_mul`：**F(z)·(1 + z)^{k+1} = −A_k(−z)**，即 F(z) = −A_k(−z)/(1 + z)^{k+1}。
* `eul_eq_zero`：i ≥ k（且 i ≥ 1）时 E(k, i) = 0，所以 A_k 是 k − 1 次多项式。
* `eul_palindrome`（**函数方程**）：E(k, i) = E(k, k−1−i)，系数回文，A_k 关于 z ↔ 1/z 对称。

未形式化（已知定理或数值）：A_k 的零点全是负实数（Frobenius 1910）；z → 1 时 F → −η(−k)。
-/

namespace Collatz

open PowerSeries

/-- Euler 数 E(k, i)。 -/
def eul : ℕ → ℕ → ℤ
  | 0, i => if i = 0 then 1 else 0
  | k + 1, 0 => eul k 0
  | k + 1, i + 1 => (i + 2) * eul k (i + 1) + ((k : ℤ) - i) * eul k i

/-- Euler 多项式 A_k（作为形式幂级数）。 -/
noncomputable def eulPS (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (fun i => eul k i)

/-- Σ_{n≥1} nᵏ zⁿ。 -/
noncomputable def powPS (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then 0 else (n : ℤ) ^ k)

/-- F(z) = Σ_{m≥0} (−1)^{m+1} (m+1)^k z^m（即 −1 + Σ_{n≥2} (−1)ⁿ nᵏ z^{n−1}）。 -/
noncomputable def FPS (k : ℕ) : ℤ⟦X⟧ := PowerSeries.mk (fun m => (-1) ^ (m + 1) * ((m + 1 : ℕ) : ℤ) ^ k)

theorem FPS_coeff_zero (k : ℕ) : coeff 0 (FPS k) = -1 := by simp [FPS]

/-- Euler 多项式的递推：A_{k+1} = (1 + kz)·A_k + z(1 − z)·A_k′。 -/
theorem eulPS_succ (k : ℕ) :
    eulPS (k + 1) = eulPS k + C (k : ℤ) * (X * eulPS k) + X * d⁄dX (eulPS k) -
      X * (X * d⁄dX (eulPS k)) := by
  ext n
  rcases n with _ | n
  · simp [eulPS, eul]
  · rcases n with _ | m
    · simp [eulPS, eul, coeff_succ_X_mul, coeff_derivative]; ring
    · simp [eulPS, eul, coeff_succ_X_mul, coeff_derivative]; ring

/-- 乘 n：Σ n^{k+1} zⁿ = z·d/dz (Σ nᵏ zⁿ)。 -/
theorem powPS_succ (k : ℕ) : powPS (k + 1) = X * d⁄dX (powPS k) := by
  ext n
  rcases n with _ | n
  · simp [powPS]
  · simp [powPS, coeff_succ_X_mul, coeff_derivative]; ring

theorem powPS_zero_mul : powPS 0 * (1 - X) = X * eulPS 0 := by
  ext n
  rcases n with _ | n
  · simp [powPS, eulPS, mul_sub]
  · rcases n with _ | m
    · simp [powPS, eulPS, eul, mul_sub, coeff_succ_X_mul, coeff_succ_mul_X]
    · simp [powPS, eulPS, eul, mul_sub, coeff_succ_X_mul, coeff_succ_mul_X]

/-- **(Σ_{n≥1} nᵏ zⁿ)·(1 − z)^{k+1} = z·A_k(z)**。 -/
theorem powPS_mul (k : ℕ) : powPS k * (1 - X) ^ (k + 1) = X * eulPS k := by
  induction k with
  | zero => simpa using powPS_zero_mul
  | succ k ih =>
    have hd := congrArg (d⁄dX) ih
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      derivative_X, Derivation.map_one_eq_zero] at hd
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, zero_sub] at hd
    push_cast at hd
    have hC : (C (k : ℤ) : ℤ⟦X⟧) = (k : ℤ⟦X⟧) := map_natCast C k
    rw [powPS_succ, eulPS_succ, hC]
    linear_combination (X * (1 - X)) * hd + (((k : ℤ⟦X⟧) + 1) * X) * ih

theorem X_mul_FPS (k : ℕ) : X * FPS k = rescale (-1 : ℤ) (powPS k) := by
  ext n
  rcases n with _ | n
  · simp [powPS]
  · simp [FPS, powPS, coeff_succ_X_mul, coeff_rescale]

/-- **F(z)·(1 + z)^{k+1} = −A_k(−z)**，即 F(z) = −A_k(−z)/(1 + z)^{k+1}。 -/
theorem FPS_mul (k : ℕ) : FPS k * (1 + X) ^ (k + 1) = -rescale (-1 : ℤ) (eulPS k) := by
  have h := congrArg (rescale (-1 : ℤ)) (powPS_mul k)
  rw [map_mul, map_mul, map_pow, map_sub, map_one, rescale_X, ← X_mul_FPS] at h
  simp only [map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add] at h
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  rw [← mul_assoc, h]; ring

/-! ## Euler 数的性质 -/

/-- 统一的递推形式。 -/
theorem eul_succ' (k i : ℕ) :
    eul (k + 1) i = (i + 1) * eul k i + ((k : ℤ) + 1 - i) * (if i = 0 then 0 else eul k (i - 1)) := by
  rcases i with _ | i
  · simp [eul]
  · simp only [eul, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; push_cast; ring

/-- i ≥ k 且 i ≥ 1 时 E(k, i) = 0：A_k 的次数是 k − 1。 -/
theorem eul_eq_zero : ∀ k i : ℕ, k ≤ i → 1 ≤ i → eul k i = 0
  | 0, i, _, hi => by simp [eul]; omega
  | k + 1, 0, h, _ => by omega
  | k + 1, j + 1, h, _ => by
    rw [eul, eul_eq_zero k (j + 1) (by omega) (by omega)]
    rcases j with _ | j
    · have : k = 0 := by omega
      subst this; simp
    · rw [eul_eq_zero k (j + 1) (by omega) (by omega)]; ring

/-- **回文性（函数方程）**：i < k 时 E(k, i) = E(k, k−1−i)。 -/
theorem eul_palindrome : ∀ k i : ℕ, i < k → eul k i = eul k (k - 1 - i)
  | 0, i, h => by omega
  | k + 1, i, h => by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have : i = 0 := by omega
      subst this; rfl
    rw [show k + 1 - 1 - i = k - i by omega, eul_succ', eul_succ']
    -- E(k, k−i) = [i ≥ 1]·E(k, i−1)
    have h1 : eul k (k - i) = if i = 0 then 0 else eul k (i - 1) := by
      split_ifs with hi
      · subst hi; simpa using eul_eq_zero k k le_rfl hk
      · rw [eul_palindrome k (i - 1) (by omega), show k - 1 - (i - 1) = k - i by omega]
    -- [k − i ≥ 1]·E(k, k−i−1) = E(k, i)
    have h2 : (if k - i = 0 then 0 else eul k (k - i - 1)) = eul k i := by
      split_ifs with hi
      · have : i = k := by omega
        subst this; exact (eul_eq_zero i i le_rfl hk).symm
      · rw [eul_palindrome k i (by omega), show k - 1 - i = k - i - 1 by omega]
    rw [h1, ← h2]
    have hcast : ((k - i : ℕ) : ℤ) = (k : ℤ) - i := by push_cast [show i ≤ k by omega]; ring
    rw [hcast]
    ring

end Collatz
