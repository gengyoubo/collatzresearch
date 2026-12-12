import CollatzLean.MechanicalWord

/-!
# Farey 中项拼接：Christoffel(中项) = Christoffel(hi)·Christoffel(lo)

设 R₁/S₁ < R₂/S₂ 是 Farey 相邻分数（R₂S₁ = R₁S₂ + 1，0 ≤ R₁ < S₁，R₂ < S₂），
中项 R/S = (R₁+R₂)/(S₁+S₂)。截距 0 的机械词（下 Christoffel 词）满足

  `mechanicalWord S R 0` 的前 S 位 = `mechanicalWord S₁ R₁ 0` 的前 S₁ 位，接上 `mechanicalWord S₂ R₂ 0` 的前 S₂ 位
  （`mechanical_mediant_append`）。

这里 (S₁, R₁) 是斜率较小的一侧（S/R 较大），在 log₂3 的 Stern–Brocot 路径上就是 hi，(S₂, R₂) 是 lo。

**证明。** 机械词第 i 位 = ⌊(i+1)R/S⌋ − ⌊iR/S⌋（`mechanicalWord_zero_bit`），所以只要证两条取整恒等式：
* i ≤ S₁ 时 ⌊iR/S⌋ = ⌊iR₁/S₁⌋（`mediant_floor_left`）；
* j ≤ S₂ 时 ⌊(S₁+j)R/S⌋ = R₁ + ⌊jR₂/S₂⌋（`mediant_floor_right`）。
记 iR₁ = S₁q + r（0 ≤ r < S₁），则恒等式 S₁·iR = S₁·qS + i + rS 由 R₂S₁ = R₁S₂ + 1 直接验证。
由 0 ≤ i + rS < S + rS ≤ S₁S 得 qS ≤ iR < (q+1)S。右半段同理：
S₂·(S₁+j)R + j = S₂·(R₁+q)S + S₂ + rS（jR₂ = S₂q + r）。

**推论**（`mechanical_mediant_wRem`）：由 `wRem_append`，
  c(中项) = 3^{R₂}·c(hi) + 2^{S₁}·c(lo)。
于是沿 Farey 树，Christoffel 词的常数项满足递推，与 D(中项) = 2^{S₁+S₂} − 3^{R₁+R₂} 一起逐层计算。
-/

namespace Collatz

/-- 截距 0 的机械词：⌊ir/s⌋ + 第 i 位 = ⌊(i+1)r/s⌋。 -/
theorem mechanicalWord_zero_bit {s r : ℕ} (hr : r < s) (i : ℕ) :
    (i * r) / s + bit (mechanicalWord s r 0 i) = ((i + 1) * r) / s := by
  have P0 := mechanical_word_prefix_count hr 0 i
  have P1 := mechanical_word_prefix_count hr 0 (i + 1)
  have hstep : wOdd (mechanicalWord s r 0) (i + 1) =
      wOdd (mechanicalWord s r 0) i + bit (mechanicalWord s r 0 i) := rfl
  simp only [Nat.zero_div, add_zero] at P0 P1
  omega

private theorem mediant_floor_left_aux {S₁ R₁ S₂ R₂ S R i q r : ℕ} (hS₁ : 0 < S₁)
    (hS₂ : 0 < S₂) (hdet : R₂ * S₁ = R₁ * S₂ + 1) (hS : S = S₁ + S₂) (hR : R = R₁ + R₂)
    (hi : i ≤ S₁) (hdm : S₁ * q + r = i * R₁) (hr : r < S₁) : (i * R) / S = q := by
  -- 恒等式 S₁·iR = S₁·qS + i + rS
  have key : S₁ * (i * R) = S₁ * (q * S) + i + r * S := by
    have e : ((S₁ * (i * R) : ℕ) : ℤ) = ((S₁ * (q * S) + i + r * S : ℕ) : ℤ) := by
      have e1 := congrArg (Nat.cast : ℕ → ℤ) hdm
      have e2 := congrArg (Nat.cast : ℕ → ℤ) hdet
      subst hS hR
      push_cast at e1 e2 ⊢
      linear_combination (i : ℤ) * e2 - ((S₁ : ℤ) + S₂) * e1
    exact Nat.cast_injective e
  have hiS : i < S := by omega
  have hrS : r * S + S ≤ S₁ * S := by
    have h := Nat.mul_le_mul_right S (show r + 1 ≤ S₁ by omega)
    rwa [add_one_mul] at h
  apply Nat.div_eq_of_lt_le
  · exact Nat.le_of_mul_le_mul_left (by omega) hS₁
  · refine Nat.lt_of_mul_lt_mul_left (a := S₁) ?_
    rw [add_one_mul, mul_add]
    omega

private theorem mediant_floor_right_aux {S₁ R₁ S₂ R₂ S R j q r : ℕ} (hS₁ : 0 < S₁)
    (hS₂ : 0 < S₂) (hdet : R₂ * S₁ = R₁ * S₂ + 1) (hS : S = S₁ + S₂) (hR : R = R₁ + R₂)
    (hj : j ≤ S₂) (hdm : S₂ * q + r = j * R₂) (hr : r < S₂) :
    ((S₁ + j) * R) / S = R₁ + q := by
  -- 恒等式 S₂·(S₁+j)R + j = S₂·(R₁+q)S + S₂ + rS
  have key : S₂ * ((S₁ + j) * R) + j = S₂ * ((R₁ + q) * S) + S₂ + r * S := by
    have e : ((S₂ * ((S₁ + j) * R) + j : ℕ) : ℤ) =
        ((S₂ * ((R₁ + q) * S) + S₂ + r * S : ℕ) : ℤ) := by
      have e1 := congrArg (Nat.cast : ℕ → ℤ) hdm
      have e2 := congrArg (Nat.cast : ℕ → ℤ) hdet
      subst hS hR
      push_cast at e1 e2 ⊢
      linear_combination ((S₂ : ℤ) - j) * e2 - ((S₁ : ℤ) + S₂) * e1
    exact Nat.cast_injective e
  have hS₂S : S₂ < S := by omega
  have hrS : r * S + S ≤ S₂ * S := by
    have h := Nat.mul_le_mul_right S (show r + 1 ≤ S₂ by omega)
    rwa [add_one_mul] at h
  apply Nat.div_eq_of_lt_le
  · exact Nat.le_of_mul_le_mul_left (by omega) hS₂
  · refine Nat.lt_of_mul_lt_mul_left (a := S₂) ?_
    rw [add_one_mul, mul_add]
    omega

/-- 左半段：i ≤ S₁ 时 ⌊iR/S⌋ = ⌊iR₁/S₁⌋。 -/
theorem mediant_floor_left {S₁ R₁ S₂ R₂ S R : ℕ} (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    (hdet : R₂ * S₁ = R₁ * S₂ + 1) (hS : S = S₁ + S₂) (hR : R = R₁ + R₂) {i : ℕ}
    (hi : i ≤ S₁) : (i * R) / S = (i * R₁) / S₁ :=
  mediant_floor_left_aux hS₁ hS₂ hdet hS hR hi (Nat.div_add_mod (i * R₁) S₁)
    (Nat.mod_lt _ hS₁)

/-- 右半段：j ≤ S₂ 时 ⌊(S₁+j)R/S⌋ = R₁ + ⌊jR₂/S₂⌋。 -/
theorem mediant_floor_right {S₁ R₁ S₂ R₂ S R : ℕ} (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    (hdet : R₂ * S₁ = R₁ * S₂ + 1) (hS : S = S₁ + S₂) (hR : R = R₁ + R₂) {j : ℕ}
    (hj : j ≤ S₂) : ((S₁ + j) * R) / S = R₁ + (j * R₂) / S₂ :=
  mediant_floor_right_aux hS₁ hS₂ hdet hS hR hj (Nat.div_add_mod (j * R₂) S₂)
    (Nat.mod_lt _ hS₂)

/-- **Farey 中项拼接**：R₂S₁ = R₁S₂ + 1 时，中项的 Christoffel 词是两侧 Christoffel 词的拼接
（斜率小的一侧在前）。 -/
theorem mechanical_mediant_append {S₁ R₁ S₂ R₂ : ℕ} (h₁ : R₁ < S₁) (h₂ : R₂ < S₂)
    (hdet : R₂ * S₁ = R₁ * S₂ + 1) :
    ∀ i < S₁ + S₂, mechanicalWord (S₁ + S₂) (R₁ + R₂) 0 i =
      appendW S₁ (mechanicalWord S₁ R₁ 0) (mechanicalWord S₂ R₂ 0) i := by
  intro i hi
  have hS₁ : 0 < S₁ := by omega
  have hS₂ : 0 < S₂ := by omega
  have hM := mechanicalWord_zero_bit (show R₁ + R₂ < S₁ + S₂ by omega) i
  apply bit_inj
  by_cases hiS : i < S₁
  · rw [appendW_lt hiS]
    have hw := mechanicalWord_zero_bit h₁ i
    have hA0 := mediant_floor_left hS₁ hS₂ hdet rfl rfl (show i ≤ S₁ by omega)
    have hA1 := mediant_floor_left hS₁ hS₂ hdet rfl rfl (show i + 1 ≤ S₁ by omega)
    omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hiS)
    rw [appendW_add]
    have hw := mechanicalWord_zero_bit h₂ j
    have hB0 := mediant_floor_right hS₁ hS₂ hdet rfl rfl (show j ≤ S₂ by omega)
    have hB1 := mediant_floor_right hS₁ hS₂ hdet rfl rfl (show j + 1 ≤ S₂ by omega)
    rw [show S₁ + j + 1 = S₁ + (j + 1) by omega] at hM
    omega

/-- **常数项的 Farey 递推**：c(中项) = 3^{R₂}·c(hi) + 2^{S₁}·c(lo)。 -/
theorem mechanical_mediant_wRem {S₁ R₁ S₂ R₂ : ℕ} (h₁ : R₁ < S₁) (h₂ : R₂ < S₂)
    (hdet : R₂ * S₁ = R₁ * S₂ + 1) :
    wRem (mechanicalWord (S₁ + S₂) (R₁ + R₂) 0) (S₁ + S₂) =
      3 ^ R₂ * wRem (mechanicalWord S₁ R₁ 0) S₁ + 2 ^ S₁ * wRem (mechanicalWord S₂ R₂ 0) S₂ := by
  rw [(w_congr (mechanical_mediant_append h₁ h₂ hdet)).2, wRem_append,
    mechanical_word_wOdd h₂ 0]

/-- 例：2/1 与 3/2 在 Farey 意义下相邻（R₂S₁ = 2·2 = 1·3 + 1），中项 5/3。 -/
example : wRem (mechanicalWord 5 3 0) 5 =
    3 ^ 2 * wRem (mechanicalWord 2 1 0) 2 + 2 ^ 2 * wRem (mechanicalWord 3 2 0) 3 :=
  mechanical_mediant_wRem (S₁ := 2) (R₁ := 1) (S₂ := 3) (R₂ := 2)
    (by norm_num) (by norm_num) (by norm_num)

end Collatz
