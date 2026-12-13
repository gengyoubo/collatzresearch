import CollatzLean.G7Coprime

/-! # 商环中的稀疏表示。B X = A 的齐次化和圆周切口的有限恒等式。 -/

namespace Collatz.G7.Sparse
variable {K : Type*} [CommRing K]

theorem bezout_line {x : K} {R S u v : ℕ} (hr : x^R = 2) (hs : x^S = 3)
    (h : u*R = v*S + 1) : (3:K)^v * x = 2^u := by
  rw [← hs, ← hr, ← pow_mul, ← pow_mul, mul_comm S v, mul_comm R u, h, pow_succ]

theorem reverse_line {x : K} {R S u v : ℕ} (hr : x^R = 2) (hs : x^S = 3)
    (h : v*S = u*R + 1) : (2:K)^u * x = 3^v := by
  rw [← hs, ← hr, ← pow_mul, ← pow_mul, mul_comm S v, mul_comm R u, h, pow_succ]

/-- B^n + (A-B) ∑_{i<n, gap i} A^i B^(n-1-i). -/
def value (gap : ℕ → Bool) (A B : K) : ℕ → K
  | 0 => 1
  | n+1 => B * value gap A B n + if gap n then (A-B)*A^n else 0

theorem clear_den (gap : ℕ → Bool) {A B x : K} (h : B*x = A) (n : ℕ) :
    value gap A B n = B^n * value gap x 1 n := by
  subst A
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value, value, ih, pow_succ, mul_pow]
    cases gap n <;> simp <;> ring

theorem cast_value (gap : ℕ → Bool) (A B : ℤ) (n : ℕ) :
    ((value gap A B n : ℤ) : K) = value gap (A : K) (B : K) n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [value, value]
    cases gap n <;> simp [ih]

theorem between (gap : ℕ → Bool) {A B : ℤ} (ha : 0 < A) (hb : 0 < B) (n : ℕ) :
    min A B ^ n ≤ value gap A B n ∧ value gap A B n ≤ max A B ^ n := by
  rcases le_total A B with h | h
  · rw [min_eq_left h, max_eq_right h]
    induction n with
    | zero => simp [value]
    | succ n ih =>
      rw [value, pow_succ, pow_succ]
      have l := mul_le_mul_of_nonneg_left ih.1 hb.le
      have r := mul_le_mul_of_nonneg_left ih.2 hb.le
      have w := mul_le_mul_of_nonneg_right h (pow_pos ha n).le
      cases gap n <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
        constructor <;> linarith
  · rw [min_eq_right h, max_eq_left h]
    induction n with
    | zero => simp [value]
    | succ n ih =>
      rw [value, pow_succ, pow_succ]
      have l := mul_le_mul_of_nonneg_left ih.1 hb.le
      have r := mul_le_mul_of_nonneg_left ih.2 hb.le
      have w := mul_le_mul_of_nonneg_right h (pow_pos ha n).le
      cases gap n <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
        constructor <;> linarith

/-- 已知商环中的直线关系及严格大小界，排除 F 在模 D 下为零。 -/
theorem no_zero (gap : ℕ → Bool) {A B : ℤ} {D n : ℕ} {x : ZMod D}
    (ha : 0 < A) (hb : 0 < B) (h : (B : ZMod D)*x = A)
    (hlt : max A B ^ n < (D : ℤ)) : value gap x 1 n ≠ 0 := by
  intro hz
  have hv : ((value gap A B n : ℤ) : ZMod D) = 0 := by
    rw [cast_value, clear_den gap h, hz, mul_zero]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hv
  have ⟨hl,hu⟩ := between gap ha hb n
  have hp := lt_of_lt_of_le (pow_pos (lt_min ha hb) n) hl
  exact (not_lt_of_ge (Int.le_of_dvd hp hd)) (hu.trans_lt hlt)

open Finset in
theorem folded_sum {ι : Type*} (I : Finset ι) (a : ι → K) (u v e : ι → ℕ)
    {x : K} {R S c : ℕ} (hr : x^R = 2) (hs : x^S = 3)
    (h : ∀ i ∈ I, u i * R + v i * S = c + e i) :
    (∑ i ∈ I, a i * 2^(u i) * 3^(v i)) = x^c * ∑ i ∈ I, a i * x^(e i) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← hr, ← hs, ← pow_mul, ← pow_mul, mul_comm R (u i), mul_comm S (v i),
      mul_assoc, ← pow_add, h i hi, pow_add]
  ring

open Finset in
/-- 单步权重乘 2 或 2/3，用传入的奇步贡献 o 避免除法。 -/
theorem rotation_weight (p o : ℕ → K) (s : ℕ)
    (step : ∀ i < s, p (i+1) = 2*p i - 4*o i) :
    ∑ i ∈ range s, p i = p s - p 0 + 4 * ∑ i ∈ range s, o i := by
  rw [← sum_range_sub p, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [step i (mem_range.mp hi)]
  ring

/-- 两个已去掉单位因子的整数证书只需有一个小的非零差。 -/
theorem two_cuts {g D a b : ℤ} (hg : 0 < g) (ha : g ∣ a) (hb : g ∣ b)
    (h1 : a < b) (h2 : b < a + D) : g < D := by
  have h := Int.le_of_dvd (sub_pos.mpr h1) (dvd_sub hb ha)
  linarith

end Collatz.G7.Sparse
