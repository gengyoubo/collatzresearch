import CollatzLean.G3_1

/-!
# 循环长度下界（Farey 夹逼）

G3.1 的数值实验（`g3_1/README.md`）显示，非平凡循环只可能出现在 S/R 非常接近 log₂3 的窄带里。
这里把这一点做成定理：

1. `cycle_ge_of_verified`：若所有 n < B 都会到 1（`VerifiedBelow B`），则非平凡循环的所有元素 ≥ B。
2. 于是 3^R < 2^S 且 2^S·B^R ≤ (3B+1)^R（`cycle_pow_lt`、`cycle_min_bound`），
   即 S/R ∈ (log₂3, log₂(3 + 1/B)]。
3. `farey_lower`：若 p₂q₁ − p₁q₂ = 1，p₁/q₁ < S/R < p₂/q₂，则 R ≥ q₁ + q₂（Farey 邻居之间的分数，
   分母至少是两者之和）。
4. `cycle_R_ge`：给出整数形式的夹逼条件 2^{p₁} < 3^{q₁}、(3B+1)^{q₂} < 2^{p₂}·B^{q₂}，
   就得到 R ≥ q₁ + q₂ 且 S ≥ p₁ + p₂。全部是整数不等式，不涉及实数或连分数。

夹逼分数由 `g3_1/cycle_length.py`（Stern–Brocot 下降，高精度）算出，例如：

| 验证界 B | p₁/q₁ | p₂/q₂ | R ≥ | S ≥ |
|---|---|---|---|---|
| 2^20 | 1054/665 | 3647/2301 | 2 966 | 4 701 |
| 2^40 | 16785921/10590737 | 301994/190537 | 10 781 274 | 17 087 915 |
| 2^68 | 103768467013/65470613321 | 10439860591/6586818670 | 72 057 431 991 | 114 208 327 604 |

B = 2^40 的 17 087 915 与 Eliahou（1993）的结果相同；B = 2^68 时 S + R = 186 265 759 595，
与文献中常引用的数值一致。

Lean 里只对 B = 2^20 做了具体实例（`cycle_length_ge_2pow20`），三个整数条件由 `decide` 检查。
B = 2^40 以上的实例，指数有 10^7 到 10^11，Lean 内核算不了这么大的幂，只有数值验证。
验证界本身（所有 n < B 都到 1）是计算结果，这里作为假设 `VerifiedBelow B`。

这不是 G3：它说的是"非平凡循环很长"，不是"非平凡循环的奇数步数有界"。
-/

namespace Collatz.CycleLength

open Collatz.G3_1 (iterate_one_two)

/-- 所有 1 ≤ n < B 都会到 1（计算验证的结果，这里作为假设）。 -/
def VerifiedBelow (B : ℕ) : Prop := ∀ n, 1 ≤ n → n < B → TReachesOne n

/-- 若所有 n < B 都会到 1，则非平凡循环的所有元素 ≥ B。 -/
theorem cycle_ge_of_verified {B n k : ℕ} (hB : VerifiedBelow B) (hn : 1 ≤ n) (h1 : n ≠ 1)
    (h2 : n ≠ 2) (hk : 1 ≤ k) (hper : T^[k] n = n) : ∀ i < k, B ≤ T^[i] n := by
  intro i _
  by_contra hlt
  obtain ⟨j, hj⟩ := hB _ (T_iter_pos hn i) (not_le.mp hlt)
  have hji : T^[j + i] n = 1 := by rw [Function.iterate_add_apply]; exact hj
  have hper' : Function.IsPeriodicPt T k n := hper
  have hmul : T^[k * (j + i)] n = n := (hper'.mul_const (j + i)).eq
  have hle : j + i ≤ k * (j + i) := Nat.le_mul_of_pos_left _ hk
  have e : T^[k * (j + i)] n = T^[k * (j + i) - (j + i)] (T^[j + i] n) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [hmul, hji] at e
  rcases iterate_one_two (k * (j + i) - (j + i)) (Or.inl rfl) with h | h
  · exact h1 (e.trans h)
  · exact h2 (e.trans h)

/-- **Farey**：若 p₂q₁ = p₁q₂ + 1，p₁/q₁ < S/R < p₂/q₂（写成 p₁R < Sq₁、Sq₂ < p₂R），则 R ≥ q₁ + q₂。 -/
theorem farey_lower {S R p₁ q₁ p₂ q₂ : ℕ} (hdet : p₂ * q₁ = p₁ * q₂ + 1)
    (hlo : p₁ * R < S * q₁) (hhi : S * q₂ < p₂ * R) : q₁ + q₂ ≤ R := by
  have hdet' : (p₂ : ℤ) * q₁ = p₁ * q₂ + 1 := by exact_mod_cast hdet
  have ha : (1 : ℤ) ≤ S * q₁ - p₁ * R := by
    have : ((p₁ * R : ℕ) : ℤ) < ((S * q₁ : ℕ) : ℤ) := by exact_mod_cast hlo
    push_cast at this; linarith
  have hb : (1 : ℤ) ≤ p₂ * R - S * q₂ := by
    have : ((S * q₂ : ℕ) : ℤ) < ((p₂ * R : ℕ) : ℤ) := by exact_mod_cast hhi
    push_cast at this; linarith
  -- R = R·(p₂q₁ − p₁q₂) = q₁·(p₂R − Sq₂) + q₂·(Sq₁ − p₁R)
  have key : (R : ℤ) = q₁ * (p₂ * R - S * q₂) + q₂ * (S * q₁ - p₁ * R) := by
    linear_combination (-(R : ℤ)) * hdet'
  have h1 : (q₁ : ℤ) * 1 ≤ q₁ * (p₂ * R - S * q₂) := mul_le_mul_of_nonneg_left hb (by positivity)
  have h2 : (q₂ : ℤ) * 1 ≤ q₂ * (S * q₁ - p₁ * R) := mul_le_mul_of_nonneg_left ha (by positivity)
  have : ((q₁ + q₂ : ℕ) : ℤ) ≤ (R : ℤ) := by push_cast; linarith
  exact_mod_cast this

/-- 左端：2^{p₁} < 3^{q₁}（即 p₁/q₁ < log₂3）且 3^R < 2^S ⇒ p₁R < Sq₁。 -/
theorem lo_of {S R p₁ q₁ : ℕ} (hq : 2 ^ p₁ < 3 ^ q₁) (hc : 3 ^ R < 2 ^ S) (hR : 1 ≤ R) :
    p₁ * R < S * q₁ := by
  have h1 : (2 ^ p₁) ^ R < (3 ^ q₁) ^ R := Nat.pow_lt_pow_left hq (by omega)
  have h2 : (3 ^ R) ^ q₁ ≤ (2 ^ S) ^ q₁ := Nat.pow_le_pow_left hc.le q₁
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h1
  rw [← Nat.pow_mul, ← Nat.pow_mul] at h2
  by_contra hge
  have h4 : 2 ^ (S * q₁) ≤ 2 ^ (p₁ * R) := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
  have : 2 ^ (p₁ * R) < 2 ^ (p₁ * R) :=
    calc 2 ^ (p₁ * R) < 3 ^ (q₁ * R) := h1
      _ = 3 ^ (R * q₁) := by rw [Nat.mul_comm q₁ R]
      _ ≤ 2 ^ (S * q₁) := h2
      _ ≤ 2 ^ (p₁ * R) := h4
  exact lt_irrefl _ this

/-- 右端：(3B+1)^{q₂} < 2^{p₂}·B^{q₂}（即 p₂/q₂ > log₂(3 + 1/B)）且 2^S·B^R ≤ (3B+1)^R ⇒ Sq₂ < p₂R。 -/
theorem hi_of {S R p₂ q₂ B : ℕ} (hB : 1 ≤ B) (hq : (3 * B + 1) ^ q₂ < 2 ^ p₂ * B ^ q₂)
    (hc : 2 ^ S * B ^ R ≤ (3 * B + 1) ^ R) (hR : 1 ≤ R) : S * q₂ < p₂ * R := by
  have h1 : (2 ^ S * B ^ R) ^ q₂ ≤ ((3 * B + 1) ^ R) ^ q₂ := Nat.pow_le_pow_left hc q₂
  have h2 : ((3 * B + 1) ^ q₂) ^ R < (2 ^ p₂ * B ^ q₂) ^ R := Nat.pow_lt_pow_left hq (by omega)
  have e1 : (2 ^ S * B ^ R) ^ q₂ = 2 ^ (S * q₂) * B ^ (R * q₂) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  have e2 : ((3 * B + 1) ^ R) ^ q₂ = ((3 * B + 1) ^ q₂) ^ R := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm R q₂]
  have e3 : (2 ^ p₂ * B ^ q₂) ^ R = 2 ^ (p₂ * R) * B ^ (R * q₂) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm q₂ R]
  by_contra hge
  have h4 : 2 ^ (p₂ * R) ≤ 2 ^ (S * q₂) := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
  have h5 : 2 ^ (p₂ * R) * B ^ (R * q₂) ≤ 2 ^ (S * q₂) * B ^ (R * q₂) := Nat.mul_le_mul_right _ h4
  have : 2 ^ (S * q₂) * B ^ (R * q₂) < 2 ^ (S * q₂) * B ^ (R * q₂) :=
    calc 2 ^ (S * q₂) * B ^ (R * q₂) = (2 ^ S * B ^ R) ^ q₂ := e1.symm
      _ ≤ ((3 * B + 1) ^ R) ^ q₂ := h1
      _ = ((3 * B + 1) ^ q₂) ^ R := e2
      _ < (2 ^ p₂ * B ^ q₂) ^ R := h2
      _ = 2 ^ (p₂ * R) * B ^ (R * q₂) := e3
      _ ≤ 2 ^ (S * q₂) * B ^ (R * q₂) := h5
  exact lt_irrefl _ this

/-- **循环长度下界（整数形式）**：循环所有元素 ≥ B，且有 Farey 夹逼
2^{p₁} < 3^{q₁}、(3B+1)^{q₂} < 2^{p₂}·B^{q₂}、p₂q₁ = p₁q₂ + 1，则 R ≥ q₁ + q₂、S ≥ p₁ + p₂。 -/
theorem cycle_R_ge {B n k p₁ q₁ p₂ q₂ : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hper : T^[k] n = n)
    (hmin : ∀ i < k, B ≤ T^[i] n) (hB : 1 ≤ B)
    (hdet : p₂ * q₁ = p₁ * q₂ + 1) (hlo : 2 ^ p₁ < 3 ^ q₁)
    (hhi : (3 * B + 1) ^ q₂ < 2 ^ p₂ * B ^ q₂) :
    q₁ + q₂ ≤ oddCount k n ∧ p₁ + p₂ ≤ k := by
  have hc2 := cycle_min_bound hn hper hmin
  have hR : 1 ≤ oddCount k n := by
    by_contra h0
    have h00 : oddCount k n = 0 := by omega
    have h := hc2
    rw [h00] at h
    simp only [pow_zero, mul_one] at h
    have : 2 ≤ 2 ^ k :=
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hc1 := cycle_pow_lt hn hk hper
  have hl := lo_of hlo hc1 hR
  have hh := hi_of hB hhi hc2 hR
  have hRq := farey_lower hdet hl hh
  refine ⟨hRq, ?_⟩
  have hq1 : 0 < q₁ := by
    rcases Nat.eq_zero_or_pos q₁ with h | h
    · rw [h, pow_zero] at hlo
      have := pow_pos (by norm_num : (0 : ℕ) < 2) p₁
      omega
    · exact h
  -- p₁(q₁ + q₂) ≤ p₁R < kq₁，且 (p₁ + p₂)q₁ = p₁(q₁ + q₂) + 1
  have h3 : p₁ * (q₁ + q₂) ≤ p₁ * oddCount k n := Nat.mul_le_mul_left p₁ hRq
  have h4 : (p₁ + p₂) * q₁ ≤ k * q₁ := by nlinarith [hdet, h3, hl]
  exact Nat.le_of_mul_le_mul_right h4 hq1

/-- 由验证界直接得到：所有 n < B 都到 1 ⇒ 非平凡循环 R ≥ q₁ + q₂、S ≥ p₁ + p₂。 -/
theorem cycle_R_ge_of_verified {B n k p₁ q₁ p₂ q₂ : ℕ} (hV : VerifiedBelow B) (hB : 1 ≤ B)
    (hn : 1 ≤ n) (h1 : n ≠ 1) (h2 : n ≠ 2) (hk : 1 ≤ k) (hper : T^[k] n = n)
    (hdet : p₂ * q₁ = p₁ * q₂ + 1) (hlo : 2 ^ p₁ < 3 ^ q₁)
    (hhi : (3 * B + 1) ^ q₂ < 2 ^ p₂ * B ^ q₂) :
    q₁ + q₂ ≤ oddCount k n ∧ p₁ + p₂ ≤ k :=
  cycle_R_ge hn hk hper (cycle_ge_of_verified hV hn h1 h2 hk hper) hB hdet hlo hhi

-- `decide` 要在元层面算出 2^3647 这样的幂，默认的 exponentiation.threshold = 256 不够。
set_option exponentiation.threshold 5000 in
/-- **实例 B = 2^20**：若所有 n < 2^20 都到 1，则非平凡循环至少 2966 个奇数步、4701 步。
夹逼 1054/665 < log₂3 < log₂(3 + 2^{−20}) < 3647/2301 的三个整数条件由 `decide` 检查。 -/
theorem cycle_length_ge_2pow20 (hV : VerifiedBelow (2 ^ 20)) {n k : ℕ} (hn : 1 ≤ n)
    (h1 : n ≠ 1) (h2 : n ≠ 2) (hk : 1 ≤ k) (hper : T^[k] n = n) :
    2966 ≤ oddCount k n ∧ 4701 ≤ k := by
  have hdet : (3647 : ℕ) * 665 = 1054 * 2301 + 1 := by norm_num
  have hlo : (2 : ℕ) ^ 1054 < 3 ^ 665 := by first | decide | norm_num
  have hhi : (3 * 2 ^ 20 + 1 : ℕ) ^ 2301 < 2 ^ 3647 * (2 ^ 20) ^ 2301 := by
    first | decide | norm_num
  obtain ⟨hR, hS⟩ := cycle_R_ge_of_verified hV (by norm_num) hn h1 h2 hk hper hdet hlo hhi
  exact ⟨by omega, by omega⟩

end Collatz.CycleLength
