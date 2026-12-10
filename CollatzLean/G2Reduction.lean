import CollatzLean.GcdBound

/-!
# G2.2 ∧ G2.4 ⇒ G2（条件归约）

记长度 S 的串 u 中 1 的个数为 R = `wOdd u S`，D = 2^S − 3^R，δ = S − R·log₂3，
cᵢ = 串旋转 i 次后的常数项（`wRem (rotN u S i) S`）。

* `WordPrimitive u S`：u 在长度 S 上本原，即没有非平凡的旋转对称
  （不是更短串的幂次）。
* `G22 C`（G2.2）：本原串、D > 0、R·δ ≥ C ⇒ 存在两个旋转余项之差 cᵢ − cⱼ = 2ᵃ3ᵇz，
  0 < |z| < D（即 E(u) < D）。**必须限定本原串**：(10)ᵐ 有 E = D，而 R·δ ≈ 0.415·m²。
* `G24 C`（G2.4，精确版）：本原串、D > 0、R·δ < C、D ∣ c ⇒ c/D ≤ 2。
  这里不区分「结构化 / 随机型」：G2.3 剩下的 (S, R) 处所有本原串都要覆盖。
* `noNontrivialCycle_of_G22_G24`、`G2_of_G22_G24`：**G2.2(C) ∧ G2.4(C) ⇒ 无非平凡循环、G2**。
  证明：取循环的最小周期 S 和奇偶串 u = `trajWord n`；u 本原（否则 n 的周期更小）；
  R·δ ≥ C 时 G2.2 给出 E(u) < D，与 D ∣ c 矛盾（`not_cycle_of_pair`）；
  R·δ < C 时 G2.4 给出 n = c/D ≤ 2。
* `G24_of_G2`、`G2_iff_G24_of_G22`：反过来 G2 ⇒ G2.4，所以在 G2.2 之下 G2 ⇔ G2.4：
  G2.2 把问题完全集中到 R·δ < C 的 (S, R) 上。

G2.3（R·δ < C 的 (S, R) 是渐近分数或有界系数的中间分数）只是描述这部分 (S, R)，
在逻辑上用不到；若把 G2.4 写在 G2.3 的（更大的）集合上，假设更强，结论不变。
-/

namespace Collatz

/-- 串 u 在长度 S 上本原：对每个 0 < q < S，旋转 q 位后的串与 u 在 [0, S) 上不全相同。 -/
def WordPrimitive (u : ℕ → Bool) (S : ℕ) : Prop :=
  ∀ q, 0 < q → q < S → ∃ t < S, u ((t + q) % S) ≠ u t

/-- **G2.2(C)**：R·δ ≥ C 的本原串满足 E(u) < D，即某个旋转余项之差去掉 2、3 因子后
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

private theorem wRem_eq_zero_of_wOdd_eq_zero' (w : ℕ → Bool) :
    ∀ k, wOdd w k = 0 → wRem w k = 0
  | 0, _ => rfl
  | k + 1, h => by
    have h1 : wOdd w k = 0 := by simp only [wOdd] at h; omega
    have h2 : bit (w k) = 0 := by simp only [wOdd] at h; omega
    simp only [wRem, h2, pow_zero, one_mul, zero_mul, add_zero]
    exact wRem_eq_zero_of_wOdd_eq_zero' w k h1

/-- **G2.2(C) ∧ G2.4(C) ⇒ 没有非平凡循环**。 -/
theorem noNontrivialCycle_of_G22_G24 {C : ℝ} (h2 : G22 C) (h4 : G24 C) : NoNontrivialCycle := by
  intro n k hn hk hper
  have hmem : n ∈ Function.periodicPts T := Function.mk_mem_periodicPts (by omega) hper
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hmem
  obtain ⟨N, hN⟩ : ∃ N, Function.minimalPeriod T n = N + 1 :=
    ⟨Function.minimalPeriod T n - 1, by omega⟩
  have hperS : T^[N + 1] n = n := by
    have h := Function.iterate_minimalPeriod (f := T) (x := n)
    rwa [hN] at h
  -- 循环方程：c = D·n
  have hlt := cycle_pow_lt hn (by omega : 1 ≤ N + 1) hperS
  have e := k_step n (N + 1)
  rw [hperS] at e
  have hc : rem (N + 1) n = (2 ^ (N + 1) - 3 ^ oddCount (N + 1) n) * n := by
    rw [Nat.sub_mul]; omega
  have hD : 0 < 2 ^ (N + 1) - 3 ^ oddCount (N + 1) n := by omega
  have hltu : 3 ^ wOdd (trajWord n) (N + 1) < 2 ^ (N + 1) := by
    rw [wOdd_trajWord]; exact hlt
  have hdvd : (2 ^ (N + 1) - 3 ^ wOdd (trajWord n) (N + 1)) ∣ wRem (trajWord n) (N + 1) := by
    rw [wOdd_trajWord, wRem_trajWord, hc]; exact dvd_mul_right _ _
  have hquot : wRem (trajWord n) (N + 1) / (2 ^ (N + 1) - 3 ^ wOdd (trajWord n) (N + 1)) = n := by
    rw [wOdd_trajWord, wRem_trajWord, hc, Nat.mul_div_cancel_left _ hD]
  -- 最小周期的奇偶串是本原的
  have hprim : WordPrimitive (trajWord n) (N + 1) := by
    intro q hq0 hqS
    by_contra hall
    push Not at hall
    have hrot : ∀ t < N + 1, trajWord (T^[q] n) t = trajWord n t := by
      intro t ht
      rw [← hall t ht]
      unfold trajWord
      rw [← Function.iterate_add_apply, ← hN, Function.iterate_mod_minimalPeriod_eq]
    have hw := w_congr hrot
    rw [wOdd_trajWord, wOdd_trajWord, wRem_trajWord, wRem_trajWord] at hw
    have hper' : T^[N + 1] (T^[q] n) = T^[q] n := by
      rw [← Function.iterate_add_apply, Nat.add_comm (N + 1) q, Function.iterate_add_apply,
        hperS]
    have e' := k_step (T^[q] n) (N + 1)
    rw [hper', hw.1, hw.2] at e'
    have heq : T^[q] n = n := by
      have h1 : (2 ^ (N + 1) - 3 ^ oddCount (N + 1) n) * T^[q] n = rem (N + 1) n := by
        rw [Nat.sub_mul]; omega
      rw [hc] at h1
      exact Nat.eq_of_mul_eq_mul_left hD h1
    have hle := Function.IsPeriodicPt.minimalPeriod_le hq0 heq
    omega
  by_cases hC : C ≤ (wOdd (trajWord n) (N + 1) : ℝ) *
      (((N + 1 : ℕ) : ℝ) - (wOdd (trajWord n) (N + 1) : ℝ) * Real.logb 2 3)
  · -- R·δ ≥ C：G2.2 给出 E(u) < D，与 D ∣ c 矛盾
    exfalso
    obtain ⟨i, j, a, b, z, hz, hz0, hzD⟩ := h2 (trajWord n) (N + 1) (by omega) hprim hltu hC
    have hj : 1 ≤ wOdd (trajWord n) (N + 1) := by
      rcases Nat.eq_zero_or_pos (wOdd (trajWord n) (N + 1)) with h0 | h0
      · exfalso
        have hr := wRem_eq_zero_of_wOdd_eq_zero' _ _ h0
        rw [wRem_trajWord, hc] at hr
        have hp : 0 < (2 ^ (N + 1) - 3 ^ oddCount (N + 1) n) * n := Nat.mul_pos hD (by omega)
        omega
      · exact h0
    apply not_cycle_of_pair (trajWord n) N hj i j a b z hz hz0 hzD
    have h := Int.natCast_dvd_natCast.mpr hdvd
    unfold wD
    push_cast [Nat.cast_sub hltu.le] at h
    exact h
  · -- R·δ < C：G2.4 给出 n = c/D ≤ 2
    have h := h4 (trajWord n) (N + 1) (by omega) hprim hltu (not_le.mp hC) hdvd
    rw [hquot] at h
    omega

/-- **G2.2(C) ∧ G2.4(C) ⇒ G2**。 -/
theorem G2_of_G22_G24 {C : ℝ} (h2 : G22 C) (h4 : G24 C) : G2 :=
  G2_iff_noNontrivialCycle.mpr (noNontrivialCycle_of_G22_G24 h2 h4)

/-- G2 ⇒ G2.4(C)（对每个 C）：G2.4 只是 G2 限制在本原串、R·δ < C 上。 -/
theorem G24_of_G2 (h6 : G2) (C : ℝ) : G24 C :=
  fun u S hS _ hlt _ hd => h6 u S hS hlt hd

/-- 在 G2.2(C) 之下，G2 ⇔ G2.4(C)：全部难度都集中在 R·δ < C 的 (S, R) 上。 -/
theorem G2_iff_G24_of_G22 {C : ℝ} (h2 : G22 C) : G2 ↔ G24 C :=
  ⟨fun h6 => G24_of_G2 h6 C, G2_of_G22_G24 h2⟩

end Collatz
