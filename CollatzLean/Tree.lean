import CollatzLean.Basic

/-!
# 第 6 节：逆构造（反向树）

* 引理 6.1：m 的奇数前驱存在 ⇔ m ≡ 4 (mod 6)；3 的倍数没有奇数前驱。
* 反向树 `InTree`：从 1 出发，反复做「×2」和「(m−1)/3（当 m ≡ 4 mod 6）」。
* `inTree_iff`：n 在反向树中 ⇔ n 的 C-轨道到达 1。所以「反向树覆盖所有正整数」⇔ 猜想。
-/

namespace Collatz

/-- 引理 6.1（偶数前驱）：C(2m) = m。 -/
theorem C_two_mul (m : ℕ) : C (2 * m) = m := by
  rw [C_of_even (by omega)]; omega

/-- 引理 6.1（奇数前驱）：存在奇数 p 使 C(p) = m ⇔ m ≡ 4 (mod 6)，此时 p = (m − 1)/3。 -/
theorem lemma_6_1 (m : ℕ) : (∃ p, p % 2 = 1 ∧ C p = m) ↔ m % 6 = 4 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [C_of_odd hp]; omega
  · intro h
    refine ⟨(m - 1) / 3, by omega, ?_⟩
    rw [C_of_odd (by omega)]; omega

/-- 引理 6.1 推论：3 的倍数没有奇数前驱。 -/
theorem no_odd_pred_of_three_dvd {m : ℕ} (h : 3 ∣ m) : ¬ ∃ p, p % 2 = 1 ∧ C p = m := by
  rw [lemma_6_1]; omega

/-- 从 1 出发反向生成的树。 -/
inductive InTree : ℕ → Prop
  | one : InTree 1
  | double {m : ℕ} : InTree m → InTree (2 * m)
  | odd {m : ℕ} : InTree m → m % 6 = 4 → InTree ((m - 1) / 3)

/-- 树中的数都能到达 1。 -/
theorem reachesOne_of_inTree {n : ℕ} (h : InTree n) : ReachesOne n := by
  induction h with
  | one => exact ⟨0, rfl⟩
  | double _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, C_two_mul, hk]⟩
  | @odd m _ hm ih =>
    obtain ⟨k, hk⟩ := ih
    have hC : C ((m - 1) / 3) = m := by rw [C_of_odd (by omega)]; omega
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hC, hk]⟩

/-- 能到达 1 的数都在树中。 -/
theorem inTree_of_reachesOne {n : ℕ} (h : ReachesOne n) : InTree n := by
  obtain ⟨k, hk⟩ := h
  induction k generalizing n with
  | zero => simp at hk; subst hk; exact InTree.one
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hc := ih hk
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [C_of_even h] at hc
      have := InTree.double hc
      rwa [show 2 * (n / 2) = n by omega] at this
    · rw [C_of_odd h] at hc
      have := InTree.odd hc (by omega)
      rwa [show (3 * n + 1 - 1) / 3 = n by omega] at this

theorem inTree_iff (n : ℕ) : InTree n ↔ ReachesOne n :=
  ⟨reachesOne_of_inTree, inTree_of_reachesOne⟩

end Collatz
