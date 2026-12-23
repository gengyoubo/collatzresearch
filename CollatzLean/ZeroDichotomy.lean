import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# 二择定理的抽象骨架（signed_lower §3–4）

记号对应 `research_notes/E2 上界与 GCD 判据/signed_lower.md`：
`I t` 是带权二阶差的整数化 `I_t = A₀*·z_t`，`y t = 1/(A₀* x_t) > 0`，
`d t`、`J t` 来自单步递推 `2 d_t I_{t+1} = 3 I_t + J_t`，`K t = 1 + [v₀ = v₂]`。

本文件只做组合部分，不涉及轨道：

* 情况 A：存在 `t` 使 `I t = 0`（精确零点）；
* 情况 B：存在 `t` 使 `0 < |I t| < 1`（非零小量，与整数性矛盾）。

`either_or`：若 `J_t < 3 + 2d_t`（两层转移表，见 `TwoLayerTable.lean`）、
`0 < ∑ I_t y_t`、`∑ I_t y_t < ∑ K_t y_t`，并且在 `|I_t| ≥ 1` 时有 `K_t ≤ |I_t|`，
则 A 或 B 成立。

证明：若 A、B 都不成立，则每个 `I_t` 满足 `I_t ≤ -1` 或 `I_t ≥ 1`。
由 `J_t < 3 + 2d_t`，`I_t ≤ -1` 推出 `I_{t+1} < 1`，于是 `I_{t+1} ≤ -1`；
沿循环传播后要么全负（与 `∑ I y > 0` 矛盾），要么全正（与 `∑ I y < ∑ K y` 矛盾）。

`exists_zero_of_int`：`I` 取整数值时 B 不可能，所以必有精确零点。
-/

namespace Collatz.ZeroDichotomy
open Finset

variable {S : ℕ}

/-- 周期函数沿整周期平移不变。 -/
theorem periodic_add {f : ℕ → ℝ} (hf : ∀ t, f (t+S) = f t) (n r : ℕ) :
    f (r + S*n) = f r := by
  induction n with
  | zero => simp
  | succ n ih => rw [show S*(n+1) = S*n + S by ring, ← Nat.add_assoc, hf, ih]

theorem periodic_mod {f : ℕ → ℝ} (hf : ∀ t, f (t+S) = f t) (t : ℕ) :
    f t = f (t % S) := by
  have h := periodic_add hf (t / S) (t % S)
  rw [Nat.mod_add_div] at h
  exact h

/-- 负值向前传播：`I_t ≤ -1` 且 `J_t < 3 + 2d_t` 时 `I_{t+1} < 1`。 -/
theorem next_lt_one {d J a b : ℝ} (hd : 0 < d) (hrec : 2*d*b = 3*a + J)
    (hJ : J < 3 + 2*d) (ha : a ≤ -1) : b < 1 := by
  by_contra hc
  push_neg at hc
  have h := mul_le_mul_of_nonneg_left hc (by linarith : (0:ℝ) ≤ 2*d)
  rw [mul_one] at h
  linarith

/-- 二择定理（抽象形式）：精确零点（A）或非零小量（B）。 -/
theorem either_or (hS : 0 < S) (I y K d J : ℕ → ℝ)
    (hIp : ∀ t, I (t+S) = I t)
    (hy : ∀ t, 0 < y t) (hd : ∀ t, 0 < d t)
    (hrec : ∀ t, 2*d t*I (t+1) = 3*I t + J t)
    (hJ : ∀ t, J t < 3 + 2*d t)
    (hK : ∀ t, I t ≠ 0 → 1 ≤ |I t| → K t ≤ |I t|)
    (hpos : 0 < ∑ t ∈ range S, I t * y t)
    (hlt : ∑ t ∈ range S, I t * y t < ∑ t ∈ range S, K t * y t) :
    (∃ t < S, I t = 0) ∨ (∃ t < S, 0 < |I t| ∧ |I t| < 1) := by
  by_contra hc
  push_neg at hc
  obtain ⟨hA, hB⟩ := hc
  -- 扩展到所有 t
  have hne : ∀ t, I t ≠ 0 := by
    intro t
    rw [periodic_mod hIp t]
    exact hA _ (Nat.mod_lt t hS)
  have hbig : ∀ t, 1 ≤ |I t| := by
    intro t
    rw [periodic_mod hIp t]
    exact hB _ (Nat.mod_lt t hS) (abs_pos.mpr (hA _ (Nat.mod_lt t hS)))
  have hgap : ∀ t, I t ≤ -1 ∨ 1 ≤ I t := by
    intro t
    rcases le_or_lt 0 (I t) with h | h
    · right; have := hbig t; rwa [abs_of_nonneg h] at this
    · left; have := hbig t; rw [abs_of_neg h] at this; linarith
  have prop : ∀ t, I t ≤ -1 → I (t+1) ≤ -1 := by
    intro t ht
    have h1 := next_lt_one (hd t) (hrec t) (hJ t) ht
    rcases hgap (t+1) with h | h
    · exact h
    · linarith
  by_cases hneg : ∃ t, I t ≤ -1
  · obtain ⟨t0, ht0⟩ := hneg
    have all0 : ∀ k, I (t0 + k) ≤ -1 := by
      intro k
      induction k with
      | zero => simpa using ht0
      | succ k ih => rw [← Nat.add_assoc]; exact prop _ ih
    have allneg : ∀ s, I s ≤ -1 := by
      intro s
      have hle : t0 ≤ S*t0 := Nat.le_mul_of_pos_left t0 hS
      have e : s + S*t0 = t0 + (s + S*t0 - t0) := by
        generalize S*t0 = m at hle ⊢
        omega
      rw [← periodic_add hIp t0 s, e]
      exact all0 _
    have hsum : ∑ t ∈ range S, I t * y t < ∑ t ∈ range S, (0:ℝ) :=
      sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hS.ne') fun i _ =>
        mul_neg_of_neg_of_pos (by linarith [allneg i]) (hy i)
    rw [sum_const_zero] at hsum
    linarith
  · push_neg at hneg
    have hle : ∑ t ∈ range S, K t * y t ≤ ∑ t ∈ range S, I t * y t := by
      apply sum_le_sum
      intro t _
      have hp : 1 ≤ I t := by
        rcases hgap t with h | h
        · linarith [hneg t]
        · exact h
      have hk := hK t (hne t) (hbig t)
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ I t)] at hk
      exact mul_le_mul_of_nonneg_right hk (hy t).le
    linarith

/-- 整数值时情况 B 不可能：必有精确零点。 -/
theorem exists_zero_of_int (hS : 0 < S) (I y K d J : ℕ → ℝ)
    (hint : ∀ t, ∃ n : ℤ, I t = n)
    (hIp : ∀ t, I (t+S) = I t)
    (hy : ∀ t, 0 < y t) (hd : ∀ t, 0 < d t)
    (hrec : ∀ t, 2*d t*I (t+1) = 3*I t + J t)
    (hJ : ∀ t, J t < 3 + 2*d t)
    (hK : ∀ t, I t ≠ 0 → 1 ≤ |I t| → K t ≤ |I t|)
    (hpos : 0 < ∑ t ∈ range S, I t * y t)
    (hlt : ∑ t ∈ range S, I t * y t < ∑ t ∈ range S, K t * y t) :
    ∃ t < S, I t = 0 := by
  rcases either_or hS I y K d J hIp hy hd hrec hJ hK hpos hlt with h | ⟨t, -, h0, h1⟩
  · exact h
  · exfalso
    obtain ⟨n, hn⟩ := hint t
    rw [hn] at h0 h1
    have h1' : |n| < 1 := by exact_mod_cast h1
    rw [abs_lt] at h1'
    have hn0 : n = 0 := by omega
    rw [hn0] at h0
    simp at h0

end Collatz.ZeroDichotomy
