import CollatzLean.Basic

/-!
# 第 3 节：最小反例（无限降下法）

假设 n₀ 是最小反例（T-轨道不到达 1 的最小正整数）。

* 命题 3.1：(i) 对所有 k ≥ 1，Tᵏ(n₀) ≥ n₀；(ii) 没有 m < n₀ 的轨道经过 n₀。
* 命题 3.2：n₀ ≡ 3 (mod 4)。
* 命题 3.3：n₀ mod 16 ∈ {7, 11, 15}。
* 命题 3.4：n₀ ≢ 2 (mod 3)。
-/

namespace Collatz

/-- n₀ 是最小反例。 -/
def IsMinCounterexample (n₀ : ℕ) : Prop :=
  1 ≤ n₀ ∧ ¬ TReachesOne n₀ ∧ ∀ m, 1 ≤ m → m < n₀ → TReachesOne m

variable {n₀ : ℕ}

theorem IsMinCounterexample.two_le (h : IsMinCounterexample n₀) : 2 ≤ n₀ := by
  obtain ⟨h1, h2, -⟩ := h
  by_contra hlt
  exact h2 ⟨0, by simp; omega⟩

/-- 命题 3.1 (i)：对所有 k ≥ 1，Tᵏ(n₀) ≥ n₀。 -/
theorem prop_3_1_i (h : IsMinCounterexample n₀) (k : ℕ) : n₀ ≤ T^[k] n₀ := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨k', hk'⟩ := h3 _ (T_iter_pos h1 k) hlt
  exact h2 ⟨k' + k, by rw [Function.iterate_add_apply, hk']⟩

/-- 命题 3.1 (ii)：没有 1 ≤ m < n₀ 的轨道经过 n₀。 -/
theorem prop_3_1_ii (h : IsMinCounterexample n₀) {m k : ℕ} (hm : 1 ≤ m) (hlt : m < n₀) :
    T^[k] m ≠ n₀ := by
  intro hk
  have hmin := h
  obtain ⟨-, h2, h3⟩ := h
  obtain ⟨k', hk'⟩ := h3 m hm hlt
  rcases le_total k k' with hle | hle
  · -- 先经过 n₀ 再到 1，则 n₀ 到达 1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact h2 ⟨d, by rw [← hk, ← Function.iterate_add_apply, add_comm]; exact hk'⟩
  · -- 先到 1 再经过 n₀，则 n₀ ∈ {1, 2}
    have := hmin.two_le
    rcases T_iter_of_reach hk' k hle with h1 | h1 <;> rw [hk] at h1
    · omega
    · subst h1; exact h2 ⟨1, by simp⟩

/-- 命题 3.2：n₀ 是奇数，且 n₀ ≡ 3 (mod 4)。 -/
theorem prop_3_2 (h : IsMinCounterexample n₀) : n₀ % 4 = 3 := by
  have h2 := h.two_le
  have hi := prop_3_1_i h
  -- 偶数：T(n₀) = n₀/2 < n₀
  have hodd : n₀ % 2 = 1 := by
    by_contra he
    have := hi 1
    simp only [Function.iterate_one] at this
    rw [T_of_even (by omega)] at this
    omega
  -- 4m+1（m ≥ 1）：T²(n₀) = 3m+1 < n₀
  by_contra h4
  have h41 : n₀ % 4 = 1 := by omega
  have e1 : T n₀ = 6 * (n₀ / 4) + 2 := by rw [T_of_odd hodd]; omega
  have e2 : T (T n₀) = 3 * (n₀ / 4) + 1 := by
    rw [e1, T_of_even (by omega)]; omega
  have := hi 2
  change n₀ ≤ T (T n₀) at this
  omega

/-- 命题 3.3：n₀ mod 16 ∈ {7, 11, 15}。 -/
theorem prop_3_3 (h : IsMinCounterexample n₀) :
    n₀ % 16 = 7 ∨ n₀ % 16 = 11 ∨ n₀ % 16 = 15 := by
  have h4 := prop_3_2 h
  have hi := prop_3_1_i h
  by_contra hne
  have h3 : n₀ % 16 = 3 := by omega
  -- 16m+3 → 24m+5 → 36m+8 → 18m+4 → 9m+2 < 16m+3
  set m := n₀ / 16 with hm
  have e1 : T n₀ = 24 * m + 5 := by rw [T_of_odd (by omega)]; omega
  have e2 : T (T n₀) = 36 * m + 8 := by rw [e1, T_of_odd (by omega)]; omega
  have e3 : T (T (T n₀)) = 18 * m + 4 := by rw [e2, T_of_even (by omega)]; omega
  have e4 : T (T (T (T n₀))) = 9 * m + 2 := by rw [e3, T_of_even (by omega)]; omega
  have := hi 4
  change n₀ ≤ T (T (T (T n₀))) at this
  omega

/-- 命题 3.4：n₀ ≢ 2 (mod 3)。若 n₀ ≡ 2 (mod 3)，则 m = (2n₀ − 1)/3 < n₀ 满足 T(m) = n₀。 -/
theorem prop_3_4 (h : IsMinCounterexample n₀) : n₀ % 3 ≠ 2 := by
  intro h3
  have h4 := prop_3_2 h
  have h2 := h.two_le
  set m := (2 * n₀ - 1) / 3 with hm
  have hmodd : m % 2 = 1 := by omega
  have hTm : T^[1] m = n₀ := by
    simp only [Function.iterate_one]
    rw [T_of_odd hmodd]; omega
  exact prop_3_1_ii h (by omega) (by omega) hTm

end Collatz
