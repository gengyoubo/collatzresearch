import CollatzLean.GcdBound

/-!
# G2 的固定比例形式

分母 D 为正时，排除整除等价于 5 gcd(c,D) ≤ D。
只对 3D ≤ c 的串要求这个界，恰好得到原始 G2。这里没有假设任何 gcd 猜想。
-/

namespace Collatz

/-- 非整除时约分分母不可能是 2、3 或 4。 -/
theorem five_gcd_iff_not_dvd {D c : ℕ} (hD : 0 < D) (hc : D.Coprime 6) :
    5 * Nat.gcd c D ≤ D ↔ ¬D ∣ c := by
  constructor
  · intro h hd
    rw [Nat.gcd_eq_right hd] at h
    omega
  · intro hn
    obtain ⟨q, hq⟩ := Nat.gcd_dvd_right c D
    have hq6 : q.Coprime 6 := hc.of_dvd_left (show q ∣ D from ⟨_, hq.trans (Nat.mul_comm _ _)⟩)
    have hq5 : 5 ≤ q := by
      by_contra! h
      interval_cases q
      · contradiction
      · apply hn
        rw [Nat.mul_one] at hq
        exact hq ▸ Nat.gcd_dvd_left c D
      all_goals revert hq6; decide
    exact (Nat.mul_le_mul_right _ hq5).trans_eq ((Nat.mul_comm _ _).trans hq.symm)

theorem powGap_coprime_six {S R : ℕ} (hs : 1 ≤ S) (hr : 1 ≤ R)
    (hd : 3 ^ R < 2 ^ S) : Nat.Coprime (2 ^ S - 3 ^ R) 6 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
  have h : IsCoprime ((2 : ℤ) ^ (s+1) - 3 ^ (r+1)) 6 :=
    (D_coprime_two s (r+1)).mul_right (D_coprime_three (s+1) r)
  have h' : IsCoprime (((2 ^ (s+1) - 3 ^ (r+1) : ℕ) : ℤ)) 6 := by
    rw [Nat.cast_sub hd.le]
    push_cast
    exact h
  exact_mod_cast Int.isCoprime_iff_gcd_eq_one.mp h'

private theorem rem_zero_of_no_ones (w : ℕ → Bool) (S : ℕ)
    (h : wOdd w S = 0) : wRem w S = 0 := by
  induction S with
  | zero => rfl
  | succ s ih =>
    rw [wOdd] at h
    simp [wRem, ih (by omega), show bit (w s) = 0 by omega]

/-- G2 的全称量词不变。不必先选最小周期，也不会误排平凡循环的幂。 -/
theorem G2_iff_five_gcd : G2 ↔
    ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → 3 ^ wOdd w S < 2 ^ S →
      3 * (2 ^ S - 3 ^ wOdd w S) ≤ wRem w S →
      5 * Nat.gcd (wRem w S) (2 ^ S - 3 ^ wOdd w S) ≤ 2 ^ S - 3 ^ wOdd w S := by
  constructor
  · intro h w S hs hd hlarge
    have hD := Nat.sub_pos_of_lt hd
    have hr : 1 ≤ wOdd w S := by
      by_contra! h0
      have := rem_zero_of_no_ones w S (by omega)
      omega
    apply (five_gcd_iff_not_dvd hD (powGap_coprime_six hs hr hd)).mpr
    intro hdiv
    have := h w S hs hd hdiv
    have := (Nat.le_div_iff_mul_le hD).mpr hlarge
    omega
  · intro h w S hs hd hdiv
    have hD := Nat.sub_pos_of_lt hd
    by_contra! hbad
    have hlarge := (Nat.le_div_iff_mul_le hD).mp (show 3 ≤ _ from hbad)
    have hsmall := h w S hs hd hlarge
    rw [Nat.gcd_eq_right hdiv] at hsmall
    omega

/-- 11100 已在 3D ≤ c 的范围内达到比例 1/5。 -/
theorem five_gcd_sharp :
    let w := fun i : ℕ => decide (i < 3)
    let D := 2 ^ 5 - 3 ^ wOdd w 5
    let c := wRem w 5
    0 < D ∧ 3 * D ≤ c ∧ 5 * Nat.gcd c D = D := by decide

/-- 若第一个样本要求的最小 K 已达到第二个样本的严格门槛，
就不能在这两个样本间共用 K 来排除第二个。Fᵢ 表示 A* |a|^ε。 -/
theorem shared_K_obstruction {G₁ D₂ F₁ F₂ K : ℝ}
    (h₁ : 0 < F₁) (h₂ : 0 ≤ F₂) (hcross : D₂ * F₁ ≤ G₁ * F₂)
    (hbound : G₁ ≤ K * F₁) : D₂ ≤ K * F₂ := by
  apply le_of_mul_le_mul_right _ h₁
  exact hcross.trans ((mul_le_mul_of_nonneg_right hbound h₂).trans_eq (mul_right_comm K F₁ F₂))

/-- 分块中，显式约去 J 后，gcd 至多剩 δ。 -/
theorem block_gcd_bound {J T M δ B : ℕ} (hM : M = δ * B)
    (hT : T.Coprime B) (hd : 0 < δ) :
    Nat.gcd (J * T) (J * M) ≤ J * δ := by
  rw [Nat.gcd_mul_left, hM]
  apply Nat.mul_le_mul_left
  apply Nat.le_of_dvd hd
  have hc : (Nat.gcd T (δ * B)).Coprime B := hT.of_dvd_left (Nat.gcd_dvd_left _ _)
  exact hc.dvd_of_dvd_mul_right (Nat.gcd_dvd_right _ _)

/-- ε = 1/(k+1) 的整数形式。D = JM 时，G^(k+1) < J^k D
正好给出原变量上 K = 1、A* = J^(1-ε) 的严格估计。 -/
theorem block_K_one {J T M δ B k : ℕ} (hJ : 0 < J)
    (hM : M = δ * B) (hT : T.Coprime B) (hd : 0 < δ) (hs : δ ^ (k+1) < M) :
    Nat.gcd (J * T) (J * M) ^ (k+1) < J ^ k * (J * M) := by
  calc
    _ ≤ (J * δ) ^ (k+1) := Nat.pow_le_pow_left (block_gcd_bound hM hT hd) _
    _ = J ^ (k+1) * δ ^ (k+1) := mul_pow _ _ _
    _ < J ^ (k+1) * M := Nat.mul_lt_mul_of_pos_left hs (pow_pos hJ _)
    _ = _ := by rw [pow_succ, mul_assoc]

end Collatz
