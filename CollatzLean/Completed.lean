import CollatzLean.SignedSum

/-!
# 以 −1 为基点的循环点、变形映射族与完备化函数

## 以 −1 为基点（s = 1）
−1 是奇数步 x ↦ (3x+1)/2 的不动点。以它为基点：
* `cycle_point_eq_neg_one_add`：x = c/D = −1 + P/D。
* `hasSum_cycle_point_add_one`：x + 1 = Σᵢ (P/2ᵏ)(3ʲ/2ᵏ)ⁱ，即 x = −1 + 无限多个正项。

## 变形映射族（一般的 A、B；A = 2ˢ、B = 3ˢ 即复变量 s）
把 2、3 换成域 K 中任意的 A、B：奇数步 x ↦ (Bx+1)/A，偶数步 x ↦ x/A。令
N(A,B) = Σ_{奇数位 t} B^{aₜ}Aᵗ，P(A,B) = Σ_{偶数位 t} B^{aₜ}Aᵗ。
* `telescope_AB`：Aᵏ − Bʲ = (A − 1)·P + (A − B)·N（s = 1 时就是 D = P − N）。
* `gAB`：完备化函数 g_w = (A − B)·N/(Aᵏ − Bʲ)，即循环点 N/(Aᵏ − Bʲ) 除以奇数步的不动点 1/(A − B)。
* `gAB_reflect`（**函数方程**）：g_w(A⁻¹, B⁻¹) = g_{w*}(A, B)，w* 是倒过来读的串。
* `gAB_palindrome`：回文串满足 g_w(A⁻¹, B⁻¹) = g_w(A, B)。
* `gS_neg`：复变量形式 g_w(−s) = g_{w*}(s)，其中 A = 2ˢ、B = 3ˢ。
* `gAB_two_three`：A = 2、B = 3 时 g_w = −c/D，回到原来的循环点。
-/

namespace Collatz

/-! ## 以 −1 为基点 -/

/-- **x = −1 + P/D**（D ≠ 0）。 -/
theorem cycle_point_eq_neg_one_add (w : ℕ → Bool) (k : ℕ) (hD : wD w k ≠ 0) :
    ((wRem w k : ℚ) / (wD w k : ℚ)) = -1 + (evenSum w k : ℚ) / (wD w k : ℚ) := by
  have hD' : (wD w k : ℚ) ≠ 0 := by exact_mod_cast hD
  have e : (wD w k : ℚ) = (evenSum w k : ℚ) - oddSum w k := by exact_mod_cast wD_eq_sub w k
  rw [wRem_eq_oddSum]
  field_simp
  linarith

/-- **x + 1 = Σᵢ (P/2ᵏ)(3ʲ/2ᵏ)ⁱ**：循环点等于 −1 加上无限多个正项。 -/
theorem hasSum_cycle_point_add_one (w : ℕ → Bool) (k : ℕ) (hlt : 3 ^ wOdd w k < 2 ^ k) :
    HasSum (fun i : ℕ => ((evenSum w k : ℝ) / 2 ^ k) * ((3 : ℝ) ^ wOdd w k / 2 ^ k) ^ i)
      ((wRem w k : ℝ) / ((2 : ℝ) ^ k - 3 ^ wOdd w k) + 1) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hlt' : (3 : ℝ) ^ wOdd w k < 2 ^ k := by exact_mod_cast hlt
  have hr0 : (0 : ℝ) ≤ (3 : ℝ) ^ wOdd w k / 2 ^ k := by positivity
  have hr1 : (3 : ℝ) ^ wOdd w k / 2 ^ k < 1 := (div_lt_one h2).mpr hlt'
  have hs := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((evenSum w k : ℝ) / 2 ^ k)
  convert hs using 1
  have hD : (2 : ℝ) ^ k - 3 ^ wOdd w k ≠ 0 := by linarith
  have e := evenSum_add w k
  have e' : ((evenSum w k + 3 ^ wOdd w k : ℕ) : ℝ) = ((2 ^ k + oddSum w k : ℕ) : ℝ) := by rw [e]
  push_cast at e'
  rw [wRem_eq_oddSum]
  field_simp
  linarith

/-! ## 变形映射族 -/

variable {K : Type*} [Field K]

/-- N(A,B) = Σ_{奇数位 t} B^{aₜ}·Aᵗ。 -/
def NAB (w : ℕ → Bool) (S : ℕ) (A B : K) : K :=
  ∑ t ∈ Finset.range S, (bit (w t) : K) * B ^ oddAfter w t S * A ^ t

/-- P(A,B) = Σ_{偶数位 t} B^{aₜ}·Aᵗ。 -/
def PAB (w : ℕ → Bool) (S : ℕ) (A B : K) : K :=
  ∑ t ∈ Finset.range S, (bit (!w t) : K) * B ^ oddAfter w t S * A ^ t

theorem weightedAB_succ (w : ℕ → Bool) (f : Bool → ℕ) (k : ℕ) (A B : K) :
    ∑ t ∈ Finset.range (k + 1), (f (w t) : K) * B ^ oddAfter w t (k + 1) * A ^ t =
      B ^ bit (w k) * ∑ t ∈ Finset.range k, (f (w t) : K) * B ^ oddAfter w t k * A ^ t +
        (f (w k) : K) * A ^ k := by
  rw [Finset.sum_range_succ, oddAfter_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [oddAfter_succ w (Finset.mem_range.mp ht), pow_add]; ring

/-- **伸缩恒等式（一般形式）**：Aᵏ − Bʲ = (A − 1)·P(A,B) + (A − B)·N(A,B)。 -/
theorem telescope_AB (w : ℕ → Bool) (k : ℕ) (A B : K) :
    A ^ k - B ^ wOdd w k = (A - 1) * PAB w k A B + (A - B) * NAB w k A B := by
  induction k with
  | zero => simp [PAB, NAB, wOdd]
  | succ k ih =>
    unfold PAB NAB at *
    rw [weightedAB_succ w (fun b => bit (!b)) k A B, weightedAB_succ w bit k A B, wOdd, pow_add]
    cases h : w k
    · simp only [bit, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, Nat.cast_one,
        Nat.cast_zero, pow_zero, one_mul, zero_mul, add_zero] at *
      linear_combination ih
    · simp only [bit, Bool.not_true, ite_true, Bool.false_eq_true, ite_false, Nat.cast_one,
        Nat.cast_zero, pow_one, one_mul, zero_mul, add_zero] at *
      linear_combination B * ih

/-- 完备化函数 g_w(A,B) = (A − B)·N(A,B)/(Aᵏ − Bʲ)。 -/
def gAB (w : ℕ → Bool) (S : ℕ) (A B : K) : K :=
  (A - B) * NAB w S A B / (A ^ S - B ^ wOdd w S)

/-! ## 倒读的串 -/

/-- 长度 S 的串倒过来读。 -/
def revW (w : ℕ → Bool) (S : ℕ) : ℕ → Bool := fun i => w (S - 1 - i)

theorem wOdd_eq_sum (w : ℕ → Bool) (S : ℕ) : wOdd w S = ∑ i ∈ Finset.range S, bit (w i) := by
  induction S with
  | zero => simp [wOdd]
  | succ S ih => rw [wOdd, ih, Finset.sum_range_succ]

theorem wOdd_revW (w : ℕ → Bool) (S : ℕ) : wOdd (revW w S) S = wOdd w S := by
  rw [wOdd_eq_sum, wOdd_eq_sum]
  exact Finset.sum_range_reflect (fun i => bit (w i)) S

/-- 倒读后第 S−1−t 位之后的奇数步 = 原串第 t 位之前的奇数步。 -/
theorem oddAfter_revW (w : ℕ → Bool) {S t : ℕ} (ht : t < S) :
    oddAfter (revW w S) (S - 1 - t) S = ∑ i ∈ Finset.range t, bit (w i) := by
  unfold oddAfter revW
  rw [show S - 1 - t + 1 = S - t by omega]
  have h := Finset.sum_Ico_reflect (fun j => bit (w j)) (S - t) (m := S) (n := S - 1) (by omega)
  rw [h, show S - 1 + 1 - S = 0 by omega, show S - 1 + 1 - (S - t) = t by omega,
    Finset.range_eq_Ico]

/-- 奇数位 t：前面的奇数步 + 后面的奇数步 + 1 = 总奇数步数。 -/
theorem oddAfter_revW_add (w : ℕ → Bool) {S t : ℕ} (ht : t < S) (hw : w t = true) :
    oddAfter (revW w S) (S - 1 - t) S + oddAfter w t S + 1 = wOdd w S := by
  rw [oddAfter_revW w ht, wOdd_eq_sum, ← Finset.sum_range_add_sum_Ico _ (show t + 1 ≤ S by omega),
    Finset.sum_range_succ, hw]
  unfold oddAfter
  simp only [bit, ite_true]
  omega

/-- **倒读关系**：A·B·N_{w*}(A,B) = Aᵏ·Bʲ·N_w(A⁻¹,B⁻¹)。 -/
theorem NAB_revW (w : ℕ → Bool) (S : ℕ) {A B : K} (hA : A ≠ 0) (hB : B ≠ 0) :
    A * B * NAB (revW w S) S A B = A ^ S * B ^ wOdd w S * NAB w S A⁻¹ B⁻¹ := by
  unfold NAB
  rw [← Finset.sum_range_reflect, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  have hrev : revW w S (S - 1 - t) = w t := by
    unfold revW; congr 1; omega
  rw [hrev]
  cases h : w t
  · simp [bit]
  · have key := oddAfter_revW_add w ht' h
    simp only [bit, ite_true, Nat.cast_one, one_mul]
    have e1 : A * A ^ (S - 1 - t) = A ^ (S - t) := by
      rw [← pow_succ']; congr 1; omega
    have e2 : B * B ^ oddAfter (revW w S) (S - 1 - t) S = B ^ (wOdd w S - oddAfter w t S) := by
      rw [← pow_succ']; congr 1; omega
    have e3 : A ^ S * (A⁻¹) ^ t = A ^ (S - t) := by
      rw [inv_pow, ← pow_sub₀ A hA (show t ≤ S by omega)]
    have e4 : B ^ wOdd w S * (B⁻¹) ^ oddAfter w t S = B ^ (wOdd w S - oddAfter w t S) := by
      rw [inv_pow, ← pow_sub₀ B hB (show oddAfter w t S ≤ wOdd w S by omega)]
    calc A * B * (B ^ oddAfter (revW w S) (S - 1 - t) S * A ^ (S - 1 - t))
        = (A * A ^ (S - 1 - t)) * (B * B ^ oddAfter (revW w S) (S - 1 - t) S) := by ring
      _ = (A ^ S * (A⁻¹) ^ t) * (B ^ wOdd w S * (B⁻¹) ^ oddAfter w t S) := by
          rw [e1, e2, e3, e4]
      _ = A ^ S * B ^ wOdd w S * ((B⁻¹) ^ oddAfter w t S * (A⁻¹) ^ t) := by ring

/-- **函数方程**：g_w(A⁻¹, B⁻¹) = g_{w*}(A, B)。 -/
theorem gAB_reflect (w : ℕ → Bool) (S : ℕ) {A B : K} (hA : A ≠ 0) (hB : B ≠ 0) :
    gAB w S A⁻¹ B⁻¹ = gAB (revW w S) S A B := by
  unfold gAB
  rw [wOdd_revW]
  have key := NAB_revW w S hA hB
  by_cases hD : A ^ S - B ^ wOdd w S = 0
  · have hD' : (A⁻¹) ^ S - (B⁻¹) ^ wOdd w S = 0 := by
      rw [inv_pow, inv_pow, sub_eq_zero.mp hD, sub_self]
    rw [hD, hD', div_zero, div_zero]
  · have hAS : A ^ S ≠ 0 := pow_ne_zero _ hA
    have hBR : B ^ wOdd w S ≠ 0 := pow_ne_zero _ hB
    have hD2 : B ^ wOdd w S - A ^ S ≠ 0 := fun h => hD (by linear_combination -h)
    have hN : NAB w S A⁻¹ B⁻¹ = A * B * NAB (revW w S) S A B / (A ^ S * B ^ wOdd w S) := by
      rw [key]; field_simp
    rw [hN, inv_pow, inv_pow]
    field_simp
    ring

/-- 前 S 位相同的串，g 相同。 -/
theorem gAB_congr {v w : ℕ → Bool} {S : ℕ} (h : ∀ i < S, v i = w i) (A B : K) :
    gAB v S A B = gAB w S A B := by
  have hodd : ∀ t, oddAfter v t S = oddAfter w t S := by
    intro t
    unfold oddAfter
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i (Finset.mem_Ico.mp hi).2]
  have hN : NAB v S A B = NAB w S A B := by
    unfold NAB
    apply Finset.sum_congr rfl
    intro t ht
    rw [h t (Finset.mem_range.mp ht), hodd]
  unfold gAB
  rw [hN, (w_congr h).1]

/-- **回文串**：g_w(A⁻¹, B⁻¹) = g_w(A, B)。 -/
theorem gAB_palindrome (w : ℕ → Bool) (S : ℕ) (hpal : ∀ i < S, w (S - 1 - i) = w i)
    {A B : K} (hA : A ≠ 0) (hB : B ≠ 0) : gAB w S A⁻¹ B⁻¹ = gAB w S A B := by
  rw [gAB_reflect w S hA hB]
  exact gAB_congr (fun i hi => hpal i hi) A B

/-! ## 复变量 s：A = 2ˢ、B = 3ˢ -/

/-- 复变量形式的完备化函数 g_w(s)。 -/
noncomputable def gS (w : ℕ → Bool) (S : ℕ) (s : ℂ) : ℂ := gAB w S ((2 : ℂ) ^ s) ((3 : ℂ) ^ s)

theorem cpow_ne_zero_of_ne {x : ℂ} (hx : x ≠ 0) (s : ℂ) : x ^ s ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hx]; exact Complex.exp_ne_zero _

/-- **函数方程（复变量）**：g_w(−s) = g_{w*}(s)。 -/
theorem gS_neg (w : ℕ → Bool) (S : ℕ) (s : ℂ) : gS w S (-s) = gS (revW w S) S s := by
  unfold gS
  rw [Complex.cpow_neg, Complex.cpow_neg]
  exact gAB_reflect w S (cpow_ne_zero_of_ne (by norm_num) s) (cpow_ne_zero_of_ne (by norm_num) s)

/-- A = 2、B = 3 时 N(A,B) 就是 c。 -/
theorem NAB_two_three (w : ℕ → Bool) (S : ℕ) : NAB w S (2 : K) 3 = (wRem w S : K) := by
  rw [wRem_eq_oddSum]
  unfold NAB oddSum uTerm
  push_cast
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- **s = 1 时回到原来的循环点**：g_w(2, 3) = −c/D。 -/
theorem gAB_two_three (w : ℕ → Bool) (S : ℕ) :
    gAB w S (2 : K) 3 = -((wRem w S : K) / ((2 : K) ^ S - 3 ^ wOdd w S)) := by
  unfold gAB
  rw [NAB_two_three]
  ring

theorem gS_one (w : ℕ → Bool) (S : ℕ) :
    gS w S 1 = -((wRem w S : ℂ) / ((2 : ℂ) ^ S - 3 ^ wOdd w S)) := by
  unfold gS
  rw [Complex.cpow_one, Complex.cpow_one]
  exact gAB_two_three w S

end Collatz
