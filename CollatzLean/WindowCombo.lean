import CollatzLean.DoubleSwapFinal

/-!
# G2.E″：整数组合判据的无条件闭合与「窗口」排除

`GcdBound.lean` 的组合判据要求 0 < |z| < D。`DoubleSwapFinal.lean` 的数值主命题
（`main_ineq`：除 (5,3)、(8,5)、(16,10) 外 3^k < D²）把这个条件换成**只依赖 k 的**条件：

* `not_dvd_of_G_sq`：G ≤ |z|、|z|² < 3^k、k ≥ 5、D > 0（(16,10) 时另需 |z| < 6487）⇒ D ∤ c。
* `not_cycle_of_pair_sq` / `not_cycle_of_combo_sq`：E 判据与组合判据的对应版本，
  不需要知道 D 的大小。

应用：**窗口定理**。把串写成 w = pre·A·suf（|pre| = m，|A| = L，|suf| = n，k = m + L + n）。

* `wRem_add_two_pow_le`：长度 L 的串 c + 2^L ≤ 3^L，所以两个窗口的常数项之差 < 3^L。
* `no_cycle_window_rot`：若 w 的某个旋转是 pre·B·suf（只在长为 L 的窗口内与 w 不同，且 A ≠ B），
  2L ≤ k，k ≥ 5，D > 0，则 w 不是整数循环。
  （`DoubleSwapFinal` 的两次交换是 L = l + 4 的特例，但那里的条件 2l + 4 ≤ k 更宽。）
* `no_cycle_window_combo`：若旋转 r₀, r₁, … 都只在同一个窗口内与 w 不同（是 pre·Bᵢ·suf），
  整数系数满足 Σλᵢ = 0，则 Σλᵢcᵢ = 2^m·3^{j(suf)}·z，z = Σλᵢ·c(Bᵢ)；
  只要 z ≠ 0、|z|² < 3^k，w 就不是整数循环。窗口之外的部分全部抵消。
-/

namespace Collatz

/-! ## 小工具 -/

/-- 长度 L 的串：c + 2^L ≤ 3^L（全 1 时取等号）。 -/
theorem wRem_add_two_pow_le (w : ℕ → Bool) : ∀ L, wRem w L + 2 ^ L ≤ 3 ^ L
  | 0 => by simp [wRem]
  | L + 1 => by
    have ih := wRem_add_two_pow_le w L
    have h23 : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by norm_num) L
    simp only [wRem]
    rw [pow_succ 2 L, pow_succ 3 L]
    cases h : w L <;> simp [bit] <;> omega

/-- 没有奇数步的串，常数项为 0。 -/
theorem wRem_eq_zero_of_wOdd_eq_zero (w : ℕ → Bool) : ∀ L, wOdd w L = 0 → wRem w L = 0
  | 0 => fun _ => rfl
  | L + 1 => fun h => by
    simp only [wOdd] at h
    have h1 : wOdd w L = 0 := by omega
    have h2 : bit (w L) = 0 := by omega
    simp only [wRem]
    rw [h2, wRem_eq_zero_of_wOdd_eq_zero w L h1]
    simp

/-- L ≤ 8 时 3^L − 2^L ≤ 3⁸ − 2⁸ = 6305。 -/
theorem three_pow_sub_two_pow_le {L : ℕ} (hL : L ≤ 8) : (3 : ℤ) ^ L - 2 ^ L ≤ 6305 := by
  interval_cases L <;> norm_num

theorem wOdd_rotN' (w : ℕ → Bool) (k i : ℕ) (hk : 0 < k) :
    wOdd (rotN w k i) k = wOdd w k := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  exact wOdd_rotN w K i

/-- `G_le_of_pair`，长度写成一般的 k。 -/
theorem G_le_of_pair' (w : ℕ → Bool) (k : ℕ) (hk : 0 < k) (hj : 1 ≤ wOdd w k) (i j a b : ℕ)
    (z : ℤ) (hz : (wRem (rotN w k i) k : ℤ) - wRem (rotN w k j) k = 2 ^ a * 3 ^ b * z)
    (hz0 : z ≠ 0) : (wG w k : ℤ) ≤ |z| := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  exact G_le_of_pair w K hj i j a b z hz hz0

/-- `G_le_of_combo`，长度写成一般的 k。 -/
theorem G_le_of_combo' (w : ℕ → Bool) (k : ℕ) (hk : 0 < k) (hj : 1 ≤ wOdd w k)
    (lam : ℕ → ℤ) (N a b : ℕ) (z : ℤ)
    (hz : ∑ i ∈ Finset.range N, lam i * (wRem (rotN w k i) k : ℤ) = 2 ^ a * 3 ^ b * z)
    (hz0 : z ≠ 0) : (wG w k : ℤ) ≤ |z| := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  exact G_le_of_combo w K hj lam N a b z hz hz0

/-! ## 组合判据的无条件闭合 -/

/-- **闭合引理**：G ≤ |z|、|z|² < 3^k、k ≥ 5、D > 0 ⇒ D ∤ c。
(k, R) = (16, 10) 时 3^k > D²，需要另给 |z| < 6487 = D。 -/
theorem not_dvd_of_G_sq (w : ℕ → Bool) (k : ℕ) (z : ℤ)
    (hG : (wG w k : ℤ) ≤ |z|) (hsq : |z| * |z| < 3 ^ k)
    (h16 : k = 16 → wOdd w k = 10 → |z| < 6487)
    (h5 : 5 ≤ k) (hD : 0 < wD w k) :
    ¬ wD w k ∣ (wRem w k : ℤ) := by
  have hDdef : wD w k = 2 ^ k - 3 ^ wOdd w k := rfl
  have hD' : (0 : ℤ) < 2 ^ k - 3 ^ wOdd w k := by rw [← hDdef]; exact hD
  have hlt : 3 ^ wOdd w k < 2 ^ k := by
    have : (3 : ℤ) ^ wOdd w k < 2 ^ k := by linarith
    exact_mod_cast this
  by_cases hex : (k = 5 ∧ wOdd w k = 3) ∨ (k = 8 ∧ wOdd w k = 5)
  · exact exc_small w k hex
  apply not_dvd_of_G_lt hG
  rw [hDdef]
  by_cases h16' : k = 16 ∧ wOdd w k = 10
  · obtain ⟨hk, hR⟩ := h16'
    have hz := h16 hk hR
    rw [hR, hk]
    have eD : (2 : ℤ) ^ 16 - 3 ^ 10 = 6487 := by norm_num
    rw [eD]
    exact hz
  · have hex' : ¬((k = 5 ∧ wOdd w k = 3) ∨ (k = 8 ∧ wOdd w k = 5) ∨
        (k = 16 ∧ wOdd w k = 10)) := by
      rintro (h | h | h)
      · exact hex (Or.inl h)
      · exact hex (Or.inr h)
      · exact h16' h
    have hmain := main_ineq hlt h5 hex'
    have hmainZ : (3 : ℤ) ^ k < (2 ^ k - 3 ^ wOdd w k) * (2 ^ k - 3 ^ wOdd w k) := by
      have h := (Nat.cast_lt (α := ℤ)).2 hmain
      push_cast [Nat.cast_sub hlt.le] at h
      rw [sq] at h
      exact h
    by_contra hcon
    push_neg at hcon
    have h1 : ((2 : ℤ) ^ k - 3 ^ wOdd w k) * (2 ^ k - 3 ^ wOdd w k) ≤ |z| * |z| :=
      mul_le_mul hcon hcon hD'.le (abs_nonneg z)
    linarith

/-- **E 判据（无条件闭合版）**：cᵢ − cⱼ = 2ᵃ3ᵇz，z ≠ 0，|z|² < 3^k ⇒ D ∤ c。 -/
theorem not_cycle_of_pair_sq (w : ℕ → Bool) (k : ℕ) (hj : 1 ≤ wOdd w k) (i j a b : ℕ) (z : ℤ)
    (hz : (wRem (rotN w k i) k : ℤ) - wRem (rotN w k j) k = 2 ^ a * 3 ^ b * z)
    (hz0 : z ≠ 0) (hsq : |z| * |z| < 3 ^ k)
    (h16 : k = 16 → wOdd w k = 10 → |z| < 6487)
    (h5 : 5 ≤ k) (hD : 0 < wD w k) :
    ¬ wD w k ∣ (wRem w k : ℤ) :=
  not_dvd_of_G_sq w k z (G_le_of_pair' w k (by omega) hj i j a b z hz hz0) hsq h16 h5 hD

/-- **组合判据（无条件闭合版）**：Σλᵢcᵢ = 2ᵃ3ᵇz，z ≠ 0，|z|² < 3^k ⇒ D ∤ c。 -/
theorem not_cycle_of_combo_sq (w : ℕ → Bool) (k : ℕ) (hj : 1 ≤ wOdd w k) (lam : ℕ → ℤ)
    (N a b : ℕ) (z : ℤ)
    (hz : ∑ i ∈ Finset.range N, lam i * (wRem (rotN w k i) k : ℤ) = 2 ^ a * 3 ^ b * z)
    (hz0 : z ≠ 0) (hsq : |z| * |z| < 3 ^ k)
    (h16 : k = 16 → wOdd w k = 10 → |z| < 6487)
    (h5 : 5 ≤ k) (hD : 0 < wD w k) :
    ¬ wD w k ∣ (wRem w k : ℤ) :=
  not_dvd_of_G_sq w k z (G_le_of_combo' w k (by omega) hj lam N a b z hz hz0) hsq h16 h5 hD

/-! ## 窗口分解 -/

/-- c(pre·X·suf) = 3^{j(suf)}·(3^{j(X)}·c(pre) + 2^m·c(X)) + 2^{m+L}·c(suf)。 -/
theorem wRem_window (pre X suf : ℕ → Bool) (m L n : ℕ) :
    (wRem (appendW (m + L) (appendW m pre X) suf) (m + L + n) : ℤ) =
      3 ^ wOdd suf n * (3 ^ wOdd X L * wRem pre m + 2 ^ m * wRem X L) +
        2 ^ (m + L) * wRem suf n := by
  rw [wRem_append, wRem_append]
  push_cast
  ring

theorem wOdd_window (pre X suf : ℕ → Bool) (m L n : ℕ) :
    wOdd (appendW (m + L) (appendW m pre X) suf) (m + L + n) =
      wOdd pre m + wOdd X L + wOdd suf n := by
  rw [wOdd_append, wOdd_append]

/-! ## 窗口定理 -/

/-- **窗口定理**：w = pre·A·suf 的某个旋转是 pre·B·suf（A ≠ B，只在长为 L 的窗口内不同），
2L ≤ k = m + L + n，k ≥ 5，D > 0 ⇒ w 不是整数循环。 -/
theorem no_cycle_window_rot (pre A B suf : ℕ → Bool) (m L n i : ℕ)
    (hrot : ∀ j < m + L + n,
      rotN (appendW (m + L) (appendW m pre A) suf) (m + L + n) i j =
        appendW (m + L) (appendW m pre B) suf j)
    (hAB : ∃ t < L, A t ≠ B t)
    (hL : 2 * L ≤ m + L + n) (h5 : 5 ≤ m + L + n)
    (hD : 0 < wD (appendW (m + L) (appendW m pre A) suf) (m + L + n)) :
    ¬ wD (appendW (m + L) (appendW m pre A) suf) (m + L + n) ∣
      (wRem (appendW (m + L) (appendW m pre A) suf) (m + L + n) : ℤ) := by
  have hk0 : 0 < m + L + n := by omega
  have hcv := w_congr hrot
  -- 两个窗口的奇数步数相同
  have hOdd : wOdd A L = wOdd B L := by
    have h1 := hcv.1
    rw [wOdd_rotN' _ _ i hk0, wOdd_window, wOdd_window] at h1
    omega
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = (wRem B L : ℤ) - wRem A L := ⟨_, rfl⟩
  have hz0 : z ≠ 0 := by
    intro h0
    have hr' : (wRem A L : ℤ) = wRem B L := by linarith
    have hr : wRem A L = wRem B L := by exact_mod_cast hr'
    obtain ⟨t, ht, hne⟩ := hAB
    exact hne (word_determined L A B hOdd hr t ht)
  have hj : 1 ≤ wOdd (appendW (m + L) (appendW m pre A) suf) (m + L + n) := by
    rw [wOdd_window]
    by_contra h
    push_neg at h
    have hA0 : wOdd A L = 0 := by omega
    apply hz0
    rw [hz, wRem_eq_zero_of_wOdd_eq_zero A L hA0,
      wRem_eq_zero_of_wOdd_eq_zero B L (by omega)]
    simp
  have hdiff : (wRem (rotN (appendW (m + L) (appendW m pre A) suf) (m + L + n) i) (m + L + n) : ℤ) -
      wRem (rotN (appendW (m + L) (appendW m pre A) suf) (m + L + n) 0) (m + L + n) =
      2 ^ m * 3 ^ wOdd suf n * z := by
    rw [hcv.2]
    simp only [rotN]
    rw [wRem_window, wRem_window, hOdd, hz]
    ring
  have hG := G_le_of_pair' _ _ hk0 hj i 0 m (wOdd suf n) z hdiff hz0
  -- |z| ≤ 3^L − 2^L
  have hA := wRem_add_two_pow_le A L
  have hB := wRem_add_two_pow_le B L
  have hAZ : (wRem A L : ℤ) + 2 ^ L ≤ 3 ^ L := by exact_mod_cast hA
  have hBZ : (wRem B L : ℤ) + 2 ^ L ≤ 3 ^ L := by exact_mod_cast hB
  have hA0 : (0 : ℤ) ≤ wRem A L := Nat.cast_nonneg _
  have hB0 : (0 : ℤ) ≤ wRem B L := Nat.cast_nonneg _
  have hzb : |z| ≤ 3 ^ L - 2 ^ L := by
    rw [hz, abs_sub_le_iff]
    constructor <;> linarith
  have h2L : (0 : ℤ) < 2 ^ L := by positivity
  have hzl : |z| < 3 ^ L := by linarith
  refine not_dvd_of_G_sq _ _ z hG ?_ ?_ h5 hD
  · calc |z| * |z| < 3 ^ L * 3 ^ L := mul_self_lt_mul_self (abs_nonneg z) hzl
      _ = 3 ^ (L + L) := (pow_add 3 L L).symm
      _ ≤ 3 ^ (m + L + n) := pow_le_pow_right₀ (by norm_num) (by omega)
  · intro hk _
    have hL8 : L ≤ 8 := by omega
    have := three_pow_sub_two_pow_le hL8
    linarith

/-- **窗口组合定理**：设旋转 rᵢ（λᵢ ≠ 0）都是 pre·Bᵢ·suf，w = pre·A·suf，Σλᵢ = 0。
则 Σλᵢcᵢ = 2^m·3^{j(suf)}·z，z = Σλᵢ·c(Bᵢ)（窗口外的部分全部抵消）。
若 z ≠ 0、|z|² < 3^k、k ≥ 5、D > 0（(16,10) 时 |z| < 6487），则 w 不是整数循环。 -/
theorem no_cycle_window_combo (pre A suf : ℕ → Bool) (B : ℕ → ℕ → Bool) (m L n : ℕ)
    (lam : ℕ → ℤ) (N : ℕ)
    (hrot : ∀ i < N, lam i ≠ 0 → ∀ j < m + L + n,
      rotN (appendW (m + L) (appendW m pre A) suf) (m + L + n) i j =
        appendW (m + L) (appendW m pre (B i)) suf j)
    (hsum : ∑ i ∈ Finset.range N, lam i = 0)
    (z : ℤ) (hz : z = ∑ i ∈ Finset.range N, lam i * (wRem (B i) L : ℤ))
    (hz0 : z ≠ 0) (hsq : |z| * |z| < 3 ^ (m + L + n))
    (h16 : m + L + n = 16 →
      wOdd (appendW (m + L) (appendW m pre A) suf) (m + L + n) = 10 → |z| < 6487)
    (h5 : 5 ≤ m + L + n)
    (hD : 0 < wD (appendW (m + L) (appendW m pre A) suf) (m + L + n)) :
    ¬ wD (appendW (m + L) (appendW m pre A) suf) (m + L + n) ∣
      (wRem (appendW (m + L) (appendW m pre A) suf) (m + L + n) : ℤ) := by
  have hk0 : 0 < m + L + n := by omega
  -- 每个用到的窗口与 A 的奇数步数相同
  have hOdd : ∀ i < N, lam i ≠ 0 → wOdd (B i) L = wOdd A L := by
    intro i hi hl
    have h1 := (w_congr (hrot i hi hl)).1
    rw [wOdd_rotN' _ _ i hk0, wOdd_window, wOdd_window] at h1
    omega
  have hj : 1 ≤ wOdd (appendW (m + L) (appendW m pre A) suf) (m + L + n) := by
    rw [wOdd_window]
    by_contra h
    push_neg at h
    have hA0 : wOdd A L = 0 := by omega
    apply hz0
    rw [hz]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hl : lam i = 0
    · simp [hl]
    · have h' := hOdd i (Finset.mem_range.mp hi) hl
      rw [wRem_eq_zero_of_wOdd_eq_zero (B i) L (by omega)]
      simp
  have key : ∑ i ∈ Finset.range N,
      lam i * (wRem (rotN (appendW (m + L) (appendW m pre A) suf) (m + L + n) i) (m + L + n) : ℤ) =
      2 ^ m * 3 ^ wOdd suf n * z := by
    have hterm : ∀ i ∈ Finset.range N,
        lam i * (wRem (rotN (appendW (m + L) (appendW m pre A) suf) (m + L + n) i)
          (m + L + n) : ℤ) =
        lam i * (3 ^ wOdd suf n * 3 ^ wOdd A L * wRem pre m + 2 ^ (m + L) * wRem suf n) +
          2 ^ m * 3 ^ wOdd suf n * (lam i * wRem (B i) L) := by
      intro i hi
      by_cases hl : lam i = 0
      · simp [hl]
      · rw [(w_congr (hrot i (Finset.mem_range.mp hi) hl)).2, wRem_window,
          hOdd i (Finset.mem_range.mp hi) hl]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, zero_mul,
      zero_add, ← Finset.mul_sum, hz]
  exact not_cycle_of_combo_sq _ _ hj lam N m (wOdd suf n) z key hz0 hsq h16 h5 hD

end Collatz
