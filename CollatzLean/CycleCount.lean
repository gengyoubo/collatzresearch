import CollatzLean.BarinaGap

/-!
# 第 2c 层（一）：循环点的壳层计数

`GapSumCertificate` 要估计循环上奇数点的 Σ 1/(3x)。这里按二进壳层 [2ᵗ, 2ᵗ⁺¹) 计数
「所有元素都 ≥ B 的循环」上的点（记作 `OnCycleAbove B`），核心是 `cycShell_card_le`：

  #(壳层 t 中的循环点) ≤ binTail t J + #(2ˢ 以下的循环点)，只要 2·(3B+1)ᴶ ≤ Bᴶ·2ˢ。

证明分两类点：
* 前 t 步奇数步 > J 的点：壳层长 2ᵗ，奇偶串决定 x mod 2ᵗ（Terras），所以至多
  Σ_{j>J} C(t, j) = `binTail t J` 个（`shell_oddCount_gt_card_le`）。
* 奇数步 ≤ J 的点：`orbit_bound` 给出 Tᵗ(x) < 2ˢ，而 Tᵗ 在循环点上是单射
  （`OnCycleAbove.iterate_inj`），所以至多有 2ˢ 以下循环点那么多。

另外给出二项式尾和的 Chernoff 型整数上界 `binTail_chernoff`：
3^{J+1}·2^{t−J−1}·binTail t J ≤ 5ᵗ，供无限尾部的归纳使用。
-/

namespace Collatz

open Finset

/-! ## 循环点的基本性质 -/

/-- `OnCycleAbove` 在 T 的迭代下保持。 -/
theorem OnCycleAbove.iterate {B x : ℕ} (h : OnCycleAbove B x) (i : ℕ) :
    OnCycleAbove B (T^[i] x) := by
  obtain ⟨hx, ⟨k, hk, hper⟩, hge⟩ := h
  refine ⟨T_iter_pos hx i, ⟨k, hk, T_iter_periodic hper i⟩, fun t => ?_⟩
  rw [← Function.iterate_add_apply]
  exact hge (t + i)

/-- 两个周期点在 Tᵗ 下的像相同，则它们相同。 -/
theorem periodic_iterate_inj {x y k₁ k₂ t : ℕ} (hk₁ : 1 ≤ k₁) (hx : T^[k₁] x = x)
    (hk₂ : 1 ≤ k₂) (hy : T^[k₂] y = y) (h : T^[t] x = T^[t] y) : x = y := by
  have hx' : Function.IsPeriodicPt T k₁ x := hx
  have hy' : Function.IsPeriodicPt T k₂ y := hy
  have hKx : T^[k₁ * k₂ * (t + 1)] x = x := by
    have := (hx'.mul_const (k₂ * (t + 1))).eq
    rwa [← mul_assoc] at this
  have hKy : T^[k₁ * k₂ * (t + 1)] y = y := by
    have := (hy'.mul_const (k₁ * (t + 1))).eq
    rwa [← mul_assoc, mul_comm k₂ k₁] at this
  have hKt : t ≤ k₁ * k₂ * (t + 1) := by
    have h1 := Nat.le_mul_of_pos_left (t + 1) (Nat.mul_pos hk₁ hk₂)
    omega
  have ex : T^[k₁ * k₂ * (t + 1) - t] (T^[t] x) = x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hKt, hKx]
  have ey : T^[k₁ * k₂ * (t + 1) - t] (T^[t] y) = y := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hKt, hKy]
  calc x = T^[k₁ * k₂ * (t + 1) - t] (T^[t] x) := ex.symm
    _ = T^[k₁ * k₂ * (t + 1) - t] (T^[t] y) := by rw [h]
    _ = y := ey

/-- **Tᵗ 在循环点上是单射。** -/
theorem OnCycleAbove.iterate_inj {B x y t : ℕ} (hx : OnCycleAbove B x)
    (hy : OnCycleAbove B y) (h : T^[t] x = T^[t] y) : x = y := by
  obtain ⟨-, ⟨k₁, hk₁, hper₁⟩, -⟩ := hx
  obtain ⟨-, ⟨k₂, hk₂, hper₂⟩, -⟩ := hy
  exact periodic_iterate_inj hk₁ hper₁ hk₂ hper₂ h

/-! ## 奇偶串计数 -/

/-- 前 t 步的奇数步数 = 奇数位置集合的大小。 -/
theorem oddCount_eq_card (t x : ℕ) :
    oddCount t x = ((range t).filter (fun i => T^[i] x % 2 = 1)).card := by
  rw [oddCount_eq_sum, Finset.card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rcases Nat.mod_two_eq_zero_or_one (T^[i] x) with h | h <;> simp [h]

/-- 壳层 [2ᵗ, 2ᵗ⁺¹) 中，前 t 步恰有 j 个奇数步的数至多 C(t, j) 个。
（奇偶位置集合决定 x mod 2ᵗ，而壳层恰好是模 2ᵗ 的一组完全剩余系。） -/
theorem shell_oddCount_card_le (t j : ℕ) :
    ((Ico (2 ^ t) (2 ^ (t + 1))).filter (fun x => oddCount t x = j)).card ≤ t.choose j := by
  have hc : (powersetCard j (range t)).card = t.choose j := by
    rw [card_powersetCard, card_range]
  rw [← hc]
  apply Finset.card_le_card_of_injOn (fun x => (range t).filter (fun i => T^[i] x % 2 = 1))
  · intro x hx
    have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    exact Finset.mem_coe.2 (Finset.mem_powersetCard.2
      ⟨Finset.filter_subset _ _, (oddCount_eq_card t x).symm.trans hx'.2⟩)
  · intro x hx y hy hxy
    have hx' := Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
    have hy' := Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1
    have h2 : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t
    have hpar : ∀ i < t, T^[i] (x - 2 ^ t) % 2 = T^[i] (y - 2 ^ t) % 2 := by
      intro i hi
      have hxi : T^[i] x % 2 = T^[i] (x - 2 ^ t) % 2 := by
        have := terras_parity (x - 2 ^ t) 1 t i hi
        rwa [mul_one, Nat.sub_add_cancel hx'.1] at this
      have hyi : T^[i] y % 2 = T^[i] (y - 2 ^ t) % 2 := by
        have := terras_parity (y - 2 ^ t) 1 t i hi
        rwa [mul_one, Nat.sub_add_cancel hy'.1] at this
      have hmem := Finset.ext_iff.1 hxy i
      simp only [Finset.mem_filter, Finset.mem_range] at hmem
      have hx2 := Nat.mod_two_eq_zero_or_one (T^[i] x)
      have hy2 := Nat.mod_two_eq_zero_or_one (T^[i] y)
      by_cases h1 : T^[i] x % 2 = 1
      · have h1' : T^[i] y % 2 = 1 := (hmem.1 ⟨hi, h1⟩).2
        omega
      · have h1' : ¬ T^[i] y % 2 = 1 := fun h => h1 (hmem.2 ⟨hi, h⟩).2
        omega
    have := terras_injective (by omega) (by omega) hpar
    omega

/-- 二项式尾和 C(t, t) + C(t, t−1) + … + C(t, J+1)，即 Σ_{J<j≤t} C(t, j)。 -/
def binTail (t J : ℕ) : ℕ := ∑ i ∈ range (t - J), t.choose (t - i)

/-- 壳层 [2ᵗ, 2ᵗ⁺¹) 中，前 t 步奇数步多于 J 的数至多 `binTail t J` 个。 -/
theorem shell_oddCount_gt_card_le (t J : ℕ) :
    ((Ico (2 ^ t) (2 ^ (t + 1))).filter (fun x => J < oddCount t x)).card ≤ binTail t J := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => t - oddCount t x) (t := range (t - J))]
  · unfold binTail
    apply Finset.sum_le_sum
    intro i _
    refine le_trans (Finset.card_le_card ?_) (shell_oddCount_card_le t (t - i))
    intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    have := oddCount_le x t
    exact ⟨hx.1.1, by omega⟩
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range] at hx ⊢
    have := oddCount_le x t
    omega

/-- **二项式尾和的 Chernoff 型整数上界**：3^{J+1}·2^{t−J−1}·binTail t J ≤ 5ᵗ。
（对 j > J 有 3^{J+1}·2^{t−J−1} ≤ 3ʲ·2^{t−j}，再用 (3+2)ᵗ 的二项展开。） -/
theorem binTail_chernoff {t J : ℕ} (hJ : J < t) :
    3 ^ (J + 1) * 2 ^ (t - J - 1) * binTail t J ≤ 5 ^ t := by
  unfold binTail
  rw [Finset.mul_sum]
  calc ∑ i ∈ range (t - J), 3 ^ (J + 1) * 2 ^ (t - J - 1) * t.choose (t - i)
      ≤ ∑ i ∈ range (t - J), 3 ^ (t - i) * 2 ^ i * t.choose (t - i) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.1 hi
        apply Nat.mul_le_mul_right
        obtain ⟨d, hd1, hd2⟩ : ∃ d, t - i = J + 1 + d ∧ t - J - 1 = i + d :=
          ⟨t - J - 1 - i, by omega, by omega⟩
        rw [hd1, hd2, pow_add 2 i d, pow_add 3 (J + 1) d]
        have h23 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
        calc 3 ^ (J + 1) * (2 ^ i * 2 ^ d) = 3 ^ (J + 1) * 2 ^ i * 2 ^ d := by ring
          _ ≤ 3 ^ (J + 1) * 2 ^ i * 3 ^ d := Nat.mul_le_mul_left _ h23
          _ = 3 ^ (J + 1) * 3 ^ d * 2 ^ i := by ring
    _ ≤ ∑ i ∈ range (t + 1), 3 ^ (t - i) * 2 ^ i * t.choose (t - i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          (fun _ _ _ => Nat.zero_le _)
    _ = ∑ m ∈ range (t + 1), 3 ^ m * 2 ^ (t - m) * t.choose m := by
        rw [← Finset.sum_range_reflect (fun m => 3 ^ m * 2 ^ (t - m) * t.choose m) (t + 1)]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi' := Finset.mem_range.1 hi
        have h1 : t + 1 - 1 - i = t - i := by omega
        have h2 : t - (t - i) = i := by omega
        simp only [h1, h2]
    _ = 5 ^ t := by
        rw [show (5 : ℕ) ^ t = (3 + 2) ^ t by norm_num, add_pow]
        simp only [Nat.cast_id]

/-! ## 壳层计数 -/

/-- 2ⁿ 以下（更一般地 N 以下）、在「所有元素都 ≥ B」的循环上的点。 -/
noncomputable def cycBelow (B N : ℕ) : Finset ℕ := by
  classical exact (range N).filter (OnCycleAbove B)

/-- 壳层 [2ᵗ, 2ᵗ⁺¹) 中、在「所有元素都 ≥ B」的循环上的点。 -/
noncomputable def cycShell (B t : ℕ) : Finset ℕ := by
  classical exact (Ico (2 ^ t) (2 ^ (t + 1))).filter (OnCycleAbove B)

theorem mem_cycBelow {B N x : ℕ} : x ∈ cycBelow B N ↔ x < N ∧ OnCycleAbove B x := by
  unfold cycBelow
  simp only [Finset.mem_filter, Finset.mem_range]

theorem mem_cycShell {B t x : ℕ} :
    x ∈ cycShell B t ↔ 2 ^ t ≤ x ∧ x < 2 ^ (t + 1) ∧ OnCycleAbove B x := by
  unfold cycShell
  simp only [Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- **壳层引理**：若 2·(3B+1)ᴶ ≤ Bᴶ·2ˢ，则
#(壳层 t 中的循环点) ≤ binTail t J + #(2ˢ 以下的循环点)。 -/
theorem cycShell_card_le {B t J s : ℕ} (hB : 1 ≤ B)
    (hs : 2 * (3 * B + 1) ^ J ≤ B ^ J * 2 ^ s) :
    (cycShell B t).card ≤ binTail t J + (cycBelow B (2 ^ s)).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := cycShell B t)
    (fun x => J < oddCount t x)
  rw [← hsplit]
  apply Nat.add_le_add
  · -- 奇数步多于 J 的点：由奇偶串计数
    refine le_trans (Finset.card_le_card ?_) (shell_oddCount_gt_card_le t J)
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    have h := mem_cycShell.1 hx.1
    exact ⟨Finset.mem_Ico.2 ⟨h.1, h.2.1⟩, hx.2⟩
  · -- 奇数步至多 J 的点：Tᵗ 把它们单射到 2ˢ 以下的循环点
    apply Finset.card_le_card_of_injOn (fun x => T^[t] x)
    · intro x hx
      have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      have hxs := mem_cycShell.1 hx'.1
      have hjJ : oddCount t x ≤ J := not_lt.1 hx'.2
      show T^[t] x ∈ (cycBelow B (2 ^ s) : Set ℕ)
      rw [Finset.mem_coe, mem_cycBelow]
      refine ⟨?_, hxs.2.2.iterate t⟩
      obtain ⟨-, -, hge⟩ := hxs.2.2
      have hob := orbit_bound x B t (fun i _ => hge i)
      have h1 : 2 ^ t * B ^ J * T^[t] x ≤ (3 * B + 1) ^ J * x := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjJ
        rw [hd, pow_add B (oddCount t x) d, pow_add (3 * B + 1) (oddCount t x) d]
        have hBd : B ^ d ≤ (3 * B + 1) ^ d := Nat.pow_le_pow_left (by omega) d
        calc 2 ^ t * (B ^ oddCount t x * B ^ d) * T^[t] x
            = B ^ d * (2 ^ t * B ^ oddCount t x * T^[t] x) := by ring
          _ ≤ (3 * B + 1) ^ d * ((3 * B + 1) ^ oddCount t x * x) := Nat.mul_le_mul hBd hob
          _ = (3 * B + 1) ^ oddCount t x * (3 * B + 1) ^ d * x := by ring
      have h2 : (3 * B + 1) ^ J * x < (3 * B + 1) ^ J * 2 ^ (t + 1) :=
        mul_lt_mul_of_pos_left hxs.2.1 (by positivity)
      have h3 : (3 * B + 1) ^ J * 2 ^ (t + 1) ≤ 2 ^ t * (B ^ J * 2 ^ s) := by
        calc (3 * B + 1) ^ J * 2 ^ (t + 1) = 2 ^ t * (2 * (3 * B + 1) ^ J) := by ring
          _ ≤ 2 ^ t * (B ^ J * 2 ^ s) := Nat.mul_le_mul_left _ hs
      have h4 : 2 ^ t * B ^ J * T^[t] x < 2 ^ t * B ^ J * 2 ^ s := by
        calc 2 ^ t * B ^ J * T^[t] x ≤ (3 * B + 1) ^ J * x := h1
          _ < (3 * B + 1) ^ J * 2 ^ (t + 1) := h2
          _ ≤ 2 ^ t * (B ^ J * 2 ^ s) := h3
          _ = 2 ^ t * B ^ J * 2 ^ s := by ring
      exact lt_of_mul_lt_mul_left h4 (Nat.zero_le _)
    · intro x hx y hy hxy
      have hx' := mem_cycShell.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
      have hy' := mem_cycShell.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1
      exact OnCycleAbove.iterate_inj hx'.2.2 hy'.2.2 hxy

/-- 2ᵗ⁺¹ 以下的循环点 ⊆ 2ᵗ 以下的循环点 ∪ 壳层 t 的循环点。 -/
theorem cycBelow_card_succ_le (B t : ℕ) :
    (cycBelow B (2 ^ (t + 1))).card ≤ (cycBelow B (2 ^ t)).card + (cycShell B t).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x hx
  rw [mem_cycBelow] at hx
  rw [Finset.mem_union, mem_cycBelow, mem_cycShell]
  by_cases h : x < 2 ^ t
  · exact Or.inl ⟨h, hx.2⟩
  · exact Or.inr ⟨not_lt.1 h, hx.1, hx.2⟩

/-- 循环点都 ≥ B，所以 N ≤ B 时 N 以下没有循环点。 -/
theorem cycBelow_card_eq_zero {B N : ℕ} (hN : N ≤ B) : (cycBelow B N).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  rw [mem_cycBelow] at hx
  have h0 := hx.2.2.2 0
  rw [Function.iterate_zero_apply] at h0
  omega

/-- N 以下循环点的个数关于 N 单调。 -/
theorem cycBelow_card_mono (B : ℕ) {N N' : ℕ} (h : N ≤ N') :
    (cycBelow B N).card ≤ (cycBelow B N').card := by
  apply Finset.card_le_card
  intro x hx
  rw [mem_cycBelow] at hx ⊢
  exact ⟨lt_of_lt_of_le hx.1 h, hx.2⟩

/-- 壳层 t 的循环点都在 2ᵗ⁺¹ 以下。 -/
theorem cycShell_subset_cycBelow (B t : ℕ) : cycShell B t ⊆ cycBelow B (2 ^ (t + 1)) := by
  intro x hx
  rw [mem_cycShell] at hx
  rw [mem_cycBelow]
  exact ⟨hx.2.1, hx.2.2⟩

end Collatz
