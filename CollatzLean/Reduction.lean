import CollatzLean.Basic

/-!
# 第 1 节：归约

* 引理 1.1（A 命题）：Cᵐ(2ᵐ·n) = n。
* 引理 1.2（归约到停止时间）：若每个 n ≥ 2 都有 σ(n) < ∞，则猜想成立；反过来也对。
-/

namespace Collatz

/-- 引理 1.1：2ᵐ·n 经过 m 次操作 A 回到 n。 -/
theorem lemma_1_1 (m n : ℕ) : C^[m] (2 ^ m * n) = n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h : 2 ^ (m + 1) * n = 2 * (2 ^ m * n) := by ring
    rw [h, C_of_even (by omega)]
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ih

/-- 引理 1.1 特例：2ᵐ 到达 1。 -/
theorem pow_two_reachesOne (m : ℕ) : ReachesOne (2 ^ m) :=
  ⟨m, by simpa using lemma_1_1 m 1⟩

/-- 引理 1.2：若每个 n ≥ 2 的停止时间有限，则每个正整数的 T-轨道到达 1。 -/
theorem lemma_1_2 (h : ∀ n, 2 ≤ n → StopsBelow n) : ∀ n, 1 ≤ n → TReachesOne n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · exact ⟨0, by simp; omega⟩
    · obtain ⟨k, -, hk⟩ := h n h2
      obtain ⟨k', hk'⟩ := ih _ hk (T_iter_pos hn k)
      exact ⟨k' + k, by rw [Function.iterate_add_apply, hk']⟩

/-- 引理 1.2 的逆：猜想成立时每个 n ≥ 2 的停止时间有限。 -/
theorem stopsBelow_of_reach {n : ℕ} (hn : 2 ≤ n) (h : TReachesOne n) : StopsBelow n := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_, by omega⟩
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp at hk; omega
  · exact h0

/-- 猜想 ⇔ 每个 n ≥ 2 都有 σ(n) < ∞（即待证 G1 等价于猜想）。 -/
theorem conjecture_iff_stopsBelow :
    CollatzConjecture ↔ ∀ n, 2 ≤ n → StopsBelow n := by
  constructor
  · intro h n hn
    exact stopsBelow_of_reach hn ((reachesOne_iff_T n).1 (h n (by omega)))
  · intro h n hn
    exact (reachesOne_iff_T n).2 (lemma_1_2 h n hn)

end Collatz
