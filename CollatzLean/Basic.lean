import Mathlib

/-!
# 第 0 节：记号与问题

对应《考拉兹猜想：证明框架》第 0 节。

* `C n`：考拉兹映射，偶数 n ↦ n/2，奇数 n ↦ 3n+1。
* `T n`：合并映射，偶数 n ↦ n/2，奇数 n ↦ (3n+1)/2。
* `f^[k]`：f 迭代 k 次（Mathlib 记号）。
-/

namespace Collatz

/-- 考拉兹映射 C。 -/
def C (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- 合并映射 T（奇数步后紧跟的除 2 合并进来）。 -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- n 的 C-轨道到达 1。 -/
def ReachesOne (n : ℕ) : Prop := ∃ k, C^[k] n = 1

/-- n 的 T-轨道到达 1。 -/
def TReachesOne (n : ℕ) : Prop := ∃ k, T^[k] n = 1

/-- 停止时间有限：σ(n) < ∞，即存在 k ≥ 1 使 Tᵏ(n) < n。 -/
def StopsBelow (n : ℕ) : Prop := ∃ k, 1 ≤ k ∧ T^[k] n < n

/-- 考拉兹猜想。 -/
def CollatzConjecture : Prop := ∀ n, 1 ≤ n → ReachesOne n

/-! ## 基本计算 -/

theorem C_of_even {n : ℕ} (h : n % 2 = 0) : C n = n / 2 := by simp [C, h]

theorem C_of_odd {n : ℕ} (h : n % 2 = 1) : C n = 3 * n + 1 := by simp [C, h]

theorem T_of_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by simp [T, h]

theorem T_of_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by simp [T, h]

/-- 2·T(n) = 3^e·n + e，其中 e = n mod 2。这是 k 步公式的单步版本。 -/
theorem two_mul_T (n : ℕ) : 2 * T n = 3 ^ (n % 2) * n + n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [T_of_even h, h]; simp only [pow_zero, one_mul, add_zero]; omega
  · rw [T_of_odd h, h]; simp only [pow_one]; omega

/-- T 用 C 表示：偶数时 T = C，奇数时 T = C ∘ C。 -/
theorem T_eq_C (n : ℕ) : T n = if n % 2 = 0 then C n else C (C n) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [h, T_of_even h, C_of_even h]
  · have h' : (3 * n + 1) % 2 = 0 := by omega
    simp [h, T_of_odd h, C_of_odd h, C_of_even h']

theorem T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [T_of_even h]; omega
  · rw [T_of_odd h]; omega

theorem T_iter_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ T^[k] n := by
  induction k with
  | zero => simpa
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos ih

@[simp] theorem T_one : T 1 = 2 := by decide
@[simp] theorem T_two : T 2 = 1 := by decide

/-- 1 的 T-轨道只有 1 和 2。 -/
theorem T_iter_one (k : ℕ) : T^[k] 1 = 1 ∨ T^[k] 1 = 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> simp

/-- T-轨道到达 1 以后永远停在 {1, 2}。 -/
theorem T_iter_of_reach {n k : ℕ} (h : T^[k] n = 1) (i : ℕ) (hi : k ≤ i) :
    T^[i] n = 1 ∨ T^[i] n = 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm, Function.iterate_add_apply, h]
  exact T_iter_one d

/-! ## C 与 T 的到达性等价 -/

/-- T 的每个轨道值都是 C 的某个轨道值。 -/
theorem T_iter_is_C_iter (n i : ℕ) : ∃ m, T^[i] n = C^[m] n := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨m, hm⟩ := ih
    rw [Function.iterate_succ_apply', T_eq_C, hm]
    split_ifs
    · exact ⟨m + 1, by rw [Function.iterate_succ_apply']⟩
    · exact ⟨m + 1 + 1, by rw [Function.iterate_succ_apply', Function.iterate_succ_apply']⟩

/-- C 的每个轨道值，要么是 T 的轨道值，要么是某个奇数 T 轨道值 x 的 3x+1。 -/
theorem C_iter_cases (n k : ℕ) :
    ∃ i, C^[k] n = T^[i] n ∨ (T^[i] n % 2 = 1 ∧ C^[k] n = 3 * T^[i] n + 1) := by
  induction k with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨i, hi | ⟨hodd, hi⟩⟩ := ih
    · rcases Nat.mod_two_eq_zero_or_one (T^[i] n) with h | h
      · refine ⟨i + 1, Or.inl ?_⟩
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hi,
          C_of_even h, T_of_even h]
      · refine ⟨i, Or.inr ⟨h, ?_⟩⟩
        rw [Function.iterate_succ_apply', hi, C_of_odd h]
    · refine ⟨i + 1, Or.inl ?_⟩
      have h' : (3 * T^[i] n + 1) % 2 = 0 := by omega
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hi,
        C_of_even h', T_of_odd hodd]

theorem reachesOne_iff_T (n : ℕ) : ReachesOne n ↔ TReachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, hi | ⟨hodd, hi⟩⟩ := C_iter_cases n k
    · exact ⟨i, by rw [← hi, hk]⟩
    · omega
  · rintro ⟨i, hi⟩
    obtain ⟨m, hm⟩ := T_iter_is_C_iter n i
    exact ⟨m, by rw [← hm, hi]⟩

end Collatz
