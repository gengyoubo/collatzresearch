import CollatzLean.G2Height

/-!
# G2 的共同高度归约

* `G22'` 是待证的候选排除命题，阈值为 3。最低相位存在、高度界及
  候选唯一性已在 G2Height 中证明。
* `G2_iff_G22'_and_G24` 将 G2 精确分成大参数区和小参数区。
* `G22` 保留原配对定义，仅供反例引用。主归约不使用它。
-/

namespace Collatz

/-- 串 u 在长度 S 上本原：对每个 0 < q < S，旋转 q 位后的串与 u 在 [0, S) 上不全相同。 -/
def WordPrimitive (u : ℕ → Bool) (S : ℕ) : Prop :=
  ∀ q, 0 < q → q < S → ∃ t < S, u ((t + q) % S) ≠ u t

/-- **旧 G2.2(C)，已有反例**：R·δ ≥ C 的本原串满足 E(u) < D，即某个旋转余项之差去掉 2、3 因子后
非零且绝对值小于 D。 -/
def G22 (C : ℝ) : Prop :=
  ∀ (u : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive u S → 3 ^ wOdd u S < 2 ^ S →
    C ≤ (wOdd u S : ℝ) * ((S : ℝ) - (wOdd u S : ℝ) * Real.logb 2 3) →
    ∃ i j a b : ℕ, ∃ z : ℤ,
      (wRem (rotN u S i) S : ℤ) - wRem (rotN u S j) S = 2 ^ a * 3 ^ b * z ∧
      z ≠ 0 ∧ |z| < wD u S

/-- **G2.4(C)**（精确版）：R·δ < C 的本原串，若 D ∣ c，则 c/D ≤ 2（只有平凡循环）。 -/
def G24 (C : ℝ) : Prop :=
  ∀ (u : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive u S → 3 ^ wOdd u S < 2 ^ S →
    (wOdd u S : ℝ) * ((S : ℝ) - (wOdd u S : ℝ) * Real.logb 2 3) < C →
    (2 ^ S - 3 ^ wOdd u S) ∣ wRem u S → wRem u S / (2 ^ S - 3 ^ wOdd u S) ≤ 2

open G2Height

/-- G2.2′：从对数轮廓最低处起读的本原串，在 Rδ ≥ 3 区间内，
通过短前缀的唯一可能正整数高度不能满足整圈闭合方程。 -/
def G22' : Prop :=
  ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S → Anchor w S →
    3^wOdd w S < 2^S → Large S (wOdd w S) →
    ∀ n : ℕ, Candidate w S n → wRem w S ≠ (2^S - 3^wOdd w S) * n

theorem WordPrimitive.phase {w : ℕ → Bool} {S : ℕ}
    (hp : WordPrimitive w S) {i : ℕ} (hi : i < S) :
    WordPrimitive (G2Height.phase w S i) S := by
  intro q hq hqs
  obtain ⟨t, ht, hne⟩ := hp q hq hqs
  refine ⟨((S-i)+t)%S, Nat.mod_lt _ (by omega), ?_⟩
  unfold G2Height.phase
  have hback : (i + ((S-i)+t)%S)%S = t := by
    rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_sub_of_le hi.le,
      Nat.add_mod_left, Nat.mod_eq_of_lt ht]
  rw [Nat.add_mod_mod, ← Nat.add_assoc i _ q, ← Nat.mod_add_mod, hback]
  exact hne

private theorem traj_periodic {n S : ℕ} (hp : T^[S] n = n) :
    Function.Periodic (trajWord n) S := by
  intro t
  unfold trajWord
  rw [Function.iterate_add_apply, hp]

private theorem shifted_cycle {n S : ℕ} (hp : T^[S] n = n) (i : ℕ) :
    T^[S] (T^[i] n) = T^[i] n := by
  rw [← Function.iterate_add_apply, Nat.add_comm S i, Function.iterate_add_apply, hp]

private theorem primitive_minimal {n S : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ S)
    (hmin : Function.minimalPeriod T n = S) (hp : T^[S] n = n) :
    WordPrimitive (trajWord n) S := by
  intro q hq hqs
  by_contra! hall
  have he : ∀ t < S, trajWord (T^[q] n) t = trajWord n t := by
    intro t ht
    rw [← hall t ht, (traj_periodic hp).map_mod_nat]
    unfold trajWord
    rw [Function.iterate_add_apply]
  have hw := w_congr he
  have h1 := ((periodic_iff_word hn hs).mp hp).2.2
  have h2 := ((periodic_iff_word (T_iter_pos hn q) hs).mp (shifted_cycle hp q)).2.2
  rw [hw.1, hw.2, h1] at h2
  have := Function.IsPeriodicPt.minimalPeriod_le hq h2.symm
  omega

/-- 大参数区中，任何正整数周期点都能旋转成一个闭合的候选。 -/
theorem closed_candidate_of_large_cycle {n S : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ S)
    (hp : T^[S] n = n) (hl : Large S (wOdd (trajWord n) S)) :
    ∃ i < S, let w := phase (trajWord n) S i
             Anchor w S ∧ Candidate w S (T^[i] n) ∧
               wRem w S = (2^S - 3^wOdd w S) * T^[i] n := by
  obtain ⟨i, hi, ha⟩ := exists_anchor (trajWord n) hs
  have he : phase (trajWord n) S i = trajWord (T^[i] n) := by
    funext t
    unfold phase
    rw [(traj_periodic hp).map_mod_nat, Nat.add_comm i t]
    unfold trajWord
    rw [Function.iterate_add_apply]
  have hl' : Large S (wOdd (phase (trajWord n) S i) S) := by rwa [phase_count]
  refine ⟨i, hi, ?_⟩
  dsimp only
  rw [he] at ha hl' ⊢
  have hn' := T_iter_pos hn i
  obtain ⟨hd, hdvd, hq⟩ := (periodic_iff_word hn' hs).mp (shifted_cycle hp i)
  have hc := Nat.mul_div_cancel' hdvd
  rw [hq] at hc
  exact ⟨ha, candidate_of_closed ha hd hl' hn' hc.symm, hc.symm⟩

/-- 以最小周期分区。大参数区只调用新候选排除命题。 -/
theorem noNontrivialCycle_of_G22'_G24 (h2 : G22') (h4 : G24 3) :
    NoNontrivialCycle := by
  intro n k hn hk hper
  let S := Function.minimalPeriod T n
  have hs : 1 ≤ S := Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.mk_mem_periodicPts (by omega : 0 < k) hper)
  have hp : T^[S] n = n := Function.iterate_minimalPeriod
  have hw := primitive_minimal hn hs rfl hp
  obtain ⟨hd, hdvd, hq⟩ := (periodic_iff_word hn hs).mp hp
  by_cases hl : Large S (wOdd (trajWord n) S)
  · obtain ⟨i, hi, ha, hc, he⟩ := closed_candidate_of_large_cycle hn hs hp hl
    exact (h2 _ S hs (hw.phase hi) ha (by rwa [phase_count])
      (by rwa [phase_count]) _ hc he).elim
  · have h := h4 _ S hs hw hd (lt_of_not_ge hl) hdvd
    rw [hq] at h
    omega

theorem G2_of_G22'_G24 (h2 : G22') (h4 : G24 3) : G2 :=
  G2_iff_noNontrivialCycle.mpr (noNontrivialCycle_of_G22'_G24 h2 h4)

theorem G24_of_G2 (h : G2) (C : ℝ) : G24 C :=
  fun u S hS _ hlt _ hd => h u S hS hlt hd

/-- 反向验证新假设不会比 G2 更强。平凡周期与本原性、候选界不相容。 -/
theorem G22'_of_G2 (h : G2) : G22' := by
  intro w S hs hw _ hd _ n hn he
  have hdvd : 2^S - 3^wOdd w S ∣ wRem w S := ⟨n, he⟩
  have hq : wRem w S / (2^S - 3^wOdd w S) = n := by
    rw [he, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hd)]
  have hsmall := h _ _ hs hd hdvd
  rw [hq] at hsmall
  obtain ⟨hp, hb⟩ := boehm_sontacchi hd hdvd
  rw [hq] at hp hb
  have ht : T^[2] n = n := by
    rcases (show n = 1 ∨ n = 2 by have := hn.1; omega) with rfl | rfl <;> decide
  have hR : 2 ≤ wOdd w S := by
    by_contra! hlt
    have := hn.1
    have := hn.2.1
    nlinarith
  have hS : 2 < S := by
    have h9 : 3^2 ≤ 3^wOdd w S := Nat.pow_le_pow_right (by decide) hR
    by_contra! hle
    have h4 : 2^S ≤ 2^2 := Nat.pow_le_pow_right (by decide) hle
    omega
  obtain ⟨t, hts, hne⟩ := hw 2 (by decide) hS
  have hword (j : ℕ) (hj : j < S) : w j = trajWord n j :=
    bit_inj (by rw [bit_trajWord, hb j hj])
  apply hne
  rw [hword _ (Nat.mod_lt _ hs), hword _ hts, (traj_periodic hp).map_mod_nat]
  unfold trajWord
  rw [Function.iterate_add_apply, ht]

theorem G2_iff_G22'_and_G24 : G2 ↔ G22' ∧ G24 3 :=
  ⟨fun h => ⟨G22'_of_G2 h, G24_of_G2 h 3⟩, fun h => G2_of_G22'_G24 h.1 h.2⟩

theorem G2_iff_G24_of_G22' (h2 : G22') : G2 ↔ G24 3 :=
  ⟨fun h => G24_of_G2 h 3, G2_of_G22'_G24 h2⟩

end Collatz
