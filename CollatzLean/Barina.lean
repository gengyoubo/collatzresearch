import CollatzLean.CycleMin
import CollatzLean.NearMechanicalCycle

/-!
# Bařina 的收敛验证与 S = ⌈R·log₂3⌉

本文件对应框架中「结合 Bařina 对 2⁷¹ 以下起点的收敛验证，每个 R 至多只剩一个可能的 S」
那一段。推理分三层：

1. **Bařina 验证（假设）**：`BarinaVerified B` 说 B 以下的正整数都到达 1。这是外部的
   大规模计算，Lean 无法重跑，所以和 `RhinBound` 一样写成命题、作为参数传入，不用 `axiom`。
   由它推出：非平凡循环上的每个元素都 ≥ B（`cycle_mem_ge_of_barina`）。
2. **差的上界**：由 Bařina 推出循环的差 S·ln2 − R·ln3 < ln 2。完整版本依赖
   `g3_1/cycle_point_bound.py` 的有限证书，另行形式化。本文件先给出一个无需证书的部分结果：
   R < 3B·ln 2 时，`cycle_log_bound` 直接给出这个上界。
3. **取上整**：0 < S − R·log₂3 < 1 ⇒ S = ⌈R·log₂3⌉（`eq_ceil_of_cycleDefect`）。
-/

namespace Collatz

open Real

/-! ## 第 1 层：Bařina 验证 -/

/-- **Bařina 的收敛验证（假设）**：B 以下的正整数，T-轨道都到达 1。
Bařina 的计算覆盖 B = 2⁷¹；这里不在 Lean 中证明，只作为假设传入。 -/
def BarinaVerified (B : ℕ) : Prop :=
  ∀ n, 1 ≤ n → n < B → TReachesOne n

/-- 1 或 2 的 T-轨道永远停在 {1, 2}。 -/
theorem T_iter_mem_one_two {x : ℕ} (hx : x = 1 ∨ x = 2) (k : ℕ) :
    T^[k] x = 1 ∨ T^[k] x = 2 := by
  rcases hx with rfl | rfl
  · exact T_iter_one k
  · have h := T_iter_one (k + 1)
    rwa [Function.iterate_add_apply, Function.iterate_one, T_one] at h

/-- 周期点的轨道值仍是同一周期的周期点。 -/
theorem T_iter_periodic {n k : ℕ} (hper : T^[k] n = n) (t : ℕ) :
    T^[k] (T^[t] n) = T^[t] n := by
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper]

/-- 到达 1 的周期点只能是 1 或 2。 -/
theorem periodic_reach_one {x k : ℕ} (hk : 1 ≤ k) (hper : T^[k] x = x)
    (h : TReachesOne x) : x = 1 ∨ x = 2 := by
  obtain ⟨k', hk'⟩ := h
  have hper' : Function.IsPeriodicPt T k x := hper
  have hmul : T^[k * k'] x = x := (hper'.mul_const k').eq
  have hle : k' ≤ k * k' := Nat.le_mul_of_pos_left k' hk
  rcases T_iter_of_reach hk' (k * k') hle with h1 | h1 <;> rw [hmul] at h1
  · exact Or.inl h1
  · exact Or.inr h1

/-- **Bařina ⇒ 非平凡循环的每个元素都 ≥ B。**
若循环上某个元素 x < B，则 x 到达 1，于是 x ∈ {1, 2}，整个循环就是平凡循环。 -/
theorem cycle_mem_ge_of_barina {B n k : ℕ} (hB : BarinaVerified B) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hper : T^[k] n = n) (hn1 : n ≠ 1) (hn2 : n ≠ 2) (t : ℕ) :
    B ≤ T^[t] n := by
  by_contra hlt
  rw [not_le] at hlt
  have hx := periodic_reach_one hk (T_iter_periodic hper t) (hB _ (T_iter_pos hn t) hlt)
  have hback : T^[k * t - t] (T^[t] n) = n := by
    have hper' : Function.IsPeriodicPt T k n := hper
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left t hk)]
    exact (hper'.mul_const t).eq
  rcases T_iter_mem_one_two hx (k * t - t) with h | h <;> rw [hback] at h
  · exact hn1 h
  · exact hn2 h

/-! ## 第 3 层：取上整 -/

/-- **0 < S − R·log₂3 < 1 ⇒ S = ⌈R·log₂3⌉。** 不需要 log₂3 是无理数：
R·log₂3 < S < R·log₂3 + 1 已经唯一确定了上整。 -/
theorem eq_ceil_of_cycleDefect {S R : ℕ} (h0 : 0 < cycleDefect S R)
    (h1 : cycleDefect S R < 1) : (S : ℤ) = ⌈(R : ℝ) * logb 2 3⌉ := by
  unfold cycleDefect at h0 h1
  rw [eq_comm, Int.ceil_eq_iff]
  push_cast
  constructor <;> linarith

/-- 以 ln 为单位的写法：S·ln2 − R·ln3 < ln 2 ⇔ S − R·log₂3 < 1。 -/
theorem cycleDefect_lt_one_iff {S R : ℕ} :
    cycleDefect S R < 1 ↔ (S : ℝ) * log 2 - R * log 3 < log 2 := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  rw [← cycleDefect_mul_log]
  constructor
  · intro h
    nlinarith
  · intro h
    by_contra hc
    rw [not_lt] at hc
    nlinarith

/-- **单个循环**：若 S·ln2 − R·ln3 < ln 2，则 S = ⌈R·log₂3⌉（R 为循环的奇数步数）。 -/
theorem cycle_S_eq_ceil {n S : ℕ} (hn : 1 ≤ n) (hS : 1 ≤ S) (hper : T^[S] n = n)
    (hgap : (S : ℝ) * log 2 - oddCount S n * log 3 < log 2) :
    (S : ℤ) = ⌈(oddCount S n : ℝ) * logb 2 3⌉ :=
  eq_ceil_of_cycleDefect (cycleDefect_pos hn hS hper) (cycleDefect_lt_one_iff.2 hgap)

/-! ## 第 2 层的部分结果：R < 3B·ln 2 时无需证书 -/

/-- **Bařina ⇒ 单个循环的差 ≤ R/(3B)。** -/
theorem cycle_gap_le_of_barina {B n S : ℕ} (hB : BarinaVerified B) (hB1 : 1 ≤ B)
    (hn : 1 ≤ n) (hS : 1 ≤ S) (hper : T^[S] n = n) (hn1 : n ≠ 1) (hn2 : n ≠ 2) :
    (S : ℝ) * log 2 - oddCount S n * log 3 ≤ (oddCount S n : ℝ) / (3 * B) :=
  cycle_log_bound hn hper (fun i _ => cycle_mem_ge_of_barina hB hn hS hper hn1 hn2 i) hB1

/-- **Bařina + R < 3B·ln 2 ⇒ S = ⌈R·log₂3⌉。**
取 B = 2⁷¹ 时，条件是 R < 3·2⁷¹·ln 2 ≈ 4.09 × 10²¹。 -/
theorem cycle_S_eq_ceil_of_barina {B n S : ℕ} (hB : BarinaVerified B) (hB1 : 1 ≤ B)
    (hn : 1 ≤ n) (hS : 1 ≤ S) (hper : T^[S] n = n) (hn1 : n ≠ 1) (hn2 : n ≠ 2)
    (hR : (oddCount S n : ℝ) < 3 * B * log 2) :
    (S : ℤ) = ⌈(oddCount S n : ℝ) * logb 2 3⌉ := by
  apply cycle_S_eq_ceil hn hS hper
  have h := cycle_gap_le_of_barina hB hB1 hn hS hper hn1 hn2
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB1
  have hdiv : (oddCount S n : ℝ) / (3 * B) < log 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

end Collatz
