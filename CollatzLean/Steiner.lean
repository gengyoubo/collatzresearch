import CollatzLean.AffineGcd

/-!
# G2.A：1-循环（Steiner 1977）

1-循环是形如 1ᵃ0ᵇ 的奇偶串：先连续 a 个奇数步，再连续 b 个偶数步。
对这种串 j = a，c = 3ᵃ − 2ᵃ，D = 2^{a+b} − 3ᵃ。

* `SteinerOneCycle`（G2.A）：若 D > 0 且 D ∣ 3ᵃ − 2ᵃ，则 a = b = 1（平凡循环 1 → 2 → 1）。
  Steiner 用 Baker 理论证明了它；这里**没有**证明它，只写成命题。
* `steiner_of_G2`：G2 ⇒ G2.A（所以 G2.A 确实是 G2 的子命题）。
* `steiner_iff`：G2.A ⇔ 约化形式 `SteinerReduced`：a ≥ 2 时 2^{a+b} − 3ᵃ ∤ 2ᵇ − 1。
* `steiner_small`：a < 100 时 G2.A 成立（由大小界 b < a 化为有限检验）。

3n−1 的对照：条件变成 (3ᵃ − 2^{a+b}) ∣ (3ᵃ − 2ᵃ)，有解 a = 2, b = 1，
就是 3n−1 的循环 5 → 7 → 10 → 5。所以任何证明都必须用到 D > 0。
-/

namespace Collatz

/-! ## 1-循环的串 -/

/-- 串 1ᵃ0ᵇ：前 a 位是奇数步，之后都是偶数步。 -/
def oneW (a : ℕ) : ℕ → Bool := fun i => decide (i < a)

theorem bit_oneW_lt {a i : ℕ} (h : i < a) : bit (oneW a i) = 1 := by simp [oneW, bit, h]

theorem bit_oneW_ge {a i : ℕ} (h : a ≤ i) : bit (oneW a i) = 0 := by
  simp [oneW, bit, Nat.not_lt.mpr h]

theorem oneW_prefix (a : ℕ) :
    ∀ i, i ≤ a → wOdd (oneW a) i = i ∧ wRem (oneW a) i + 2 ^ i = 3 ^ i := by
  intro i
  induction i with
  | zero => intro _; simp [wOdd, wRem]
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hb := bit_oneW_lt (a := a) (i := i) (by omega)
    refine ⟨by rw [wOdd, h1, hb], ?_⟩
    rw [wRem, hb, pow_one, one_mul, pow_succ, pow_succ]
    omega

/-- 1ᵃ0ᵇ：j = a，c + 2ᵃ = 3ᵃ（即 c = 3ᵃ − 2ᵃ）。 -/
theorem oneW_suffix (a : ℕ) :
    ∀ b, wOdd (oneW a) (a + b) = a ∧ wRem (oneW a) (a + b) + 2 ^ a = 3 ^ a := by
  intro b
  induction b with
  | zero => simpa using oneW_prefix a a le_rfl
  | succ b ih =>
    obtain ⟨h1, h2⟩ := ih
    have hb := bit_oneW_ge (a := a) (i := a + b) (by omega)
    rw [show a + (b + 1) = a + b + 1 by omega, wOdd, wRem, hb, h1]
    constructor
    · omega
    · simp only [pow_zero, one_mul, zero_mul, add_zero]
      exact h2

/-! ## G2.A 与约化形式 -/

/-- **G2.A（Steiner 1977）**：1-循环只有平凡的那个。 -/
def SteinerOneCycle : Prop :=
  ∀ a b : ℕ, 1 ≤ a → (3 : ℤ) ^ a < 2 ^ (a + b) →
    ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ (3 ^ a - 2 ^ a) → a = 1 ∧ b = 1

/-- **G2.A 的约化形式**：a ≥ 2 且 D > 0 时，D = 2^{a+b} − 3ᵃ 不整除 2ᵇ − 1。 -/
def SteinerReduced : Prop :=
  ∀ a b : ℕ, 2 ≤ a → (3 : ℤ) ^ a < 2 ^ (a + b) →
    ¬ ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ (2 ^ b - 1)

theorem D_coprime_two' (k j : ℕ) (hk : 1 ≤ k) : IsCoprime ((2 : ℤ) ^ k - 3 ^ j) 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact D_coprime_two n j

/-- 约化：D ∣ 3ᵃ − 2ᵃ ⇔ D ∣ 2ᵇ − 1。
因为 3ᵃ − 2ᵃ = 2ᵃ(2ᵇ − 1) − D，且 D 是奇数。 -/
theorem one_cycle_reduce (a b : ℕ) (hab : 1 ≤ a + b) :
    ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ (3 ^ a - 2 ^ a) ↔
      ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ (2 ^ b - 1) := by
  have e : (3 : ℤ) ^ a - 2 ^ a = 2 ^ a * (2 ^ b - 1) - ((2 : ℤ) ^ (a + b) - 3 ^ a) := by
    rw [pow_add]; ring
  have hcop : IsCoprime ((2 : ℤ) ^ (a + b) - 3 ^ a) (2 ^ a) :=
    (D_coprime_two' (a + b) a hab).pow_right
  rw [e]
  constructor
  · intro h
    have h' : ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ 2 ^ a * (2 ^ b - 1) := by
      have := dvd_add h (dvd_refl ((2 : ℤ) ^ (a + b) - 3 ^ a))
      rwa [sub_add_cancel] at this
    exact hcop.dvd_of_dvd_mul_left h'
  · intro h
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_refl _)

/-- D > 0 且 a ≥ 1 ⇒ b ≥ 1。 -/
theorem one_cycle_b_pos {a b : ℕ} (hlt : (3 : ℤ) ^ a < 2 ^ (a + b)) : 1 ≤ b := by
  rcases Nat.eq_zero_or_pos b with h | h
  · subst h
    rw [Nat.add_zero] at hlt
    have := pow_le_pow_left₀ (by norm_num : (0 : ℤ) ≤ 2) (by norm_num : (2 : ℤ) ≤ 3) a
    linarith
  · exact h

/-- 大小界：D ∣ 2ᵇ − 1 ⇒ D ≤ 2ᵇ − 1。 -/
theorem one_cycle_size {a b : ℕ} (_hlt : (3 : ℤ) ^ a < 2 ^ (a + b)) (hb : 1 ≤ b)
    (h : ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ (2 ^ b - 1)) :
    (2 : ℤ) ^ (a + b) - 3 ^ a ≤ 2 ^ b - 1 := by
  apply Int.le_of_dvd _ h
  have : (2 : ℤ) ^ 1 ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb
  linarith

/-- a ≥ 2 时 3ᵃ + 2ᵃ ≤ 4ᵃ。 -/
theorem three_two_le_four (a : ℕ) (ha : 2 ≤ a) : (3 : ℤ) ^ a + 2 ^ a ≤ 4 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    rw [pow_succ, pow_succ, pow_succ]
    have := pow_pos (by norm_num : (0 : ℤ) < 3) n
    have := pow_pos (by norm_num : (0 : ℤ) < 2) n
    linarith

/-- a ≥ 2 且 D ∣ 2ᵇ − 1 ⇒ b < a（于是对每个 a 只有有限个 b 要检验）。 -/
theorem one_cycle_b_lt {a b : ℕ} (ha : 2 ≤ a) (hlt : (3 : ℤ) ^ a < 2 ^ (a + b))
    (h : ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ (2 ^ b - 1)) : b < a := by
  have hs := one_cycle_size hlt (one_cycle_b_pos hlt) h
  by_contra hge
  rw [not_lt] at hge
  have h4 := three_two_le_four a ha
  have hF : (4 : ℤ) ^ a = 2 ^ a * 2 ^ a := by rw [← mul_pow]; norm_num
  have hXY : (2 : ℤ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hge
  have hX1 : (1 : ℤ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  rw [pow_add] at hs
  have hm := mul_le_mul_of_nonneg_right hXY (by linarith : (0 : ℤ) ≤ 2 ^ a - 1)
  nlinarith

/-- 有限检验（自然数形式）：2 ≤ a < 100、b < a 时 2^{a+b} − 3ᵃ ∤ 2ᵇ − 1。 -/
theorem steiner_reduced_small_nat :
    ∀ a < 100, ∀ b < a, 2 ≤ a → 3 ^ a < 2 ^ (a + b) →
      ¬ (2 ^ (a + b) - 3 ^ a) ∣ (2 ^ b - 1) := by
  decide +kernel

theorem steiner_reduced_small {a b : ℕ} (ha : 2 ≤ a) (ha' : a < 100)
    (hlt : (3 : ℤ) ^ a < 2 ^ (a + b)) : ¬ ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ (2 ^ b - 1) := by
  intro h
  have hb := one_cycle_b_lt ha hlt h
  have hlt' : 3 ^ a < 2 ^ (a + b) := by exact_mod_cast hlt
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have e1 : ((2 ^ (a + b) - 3 ^ a : ℕ) : ℤ) = 2 ^ (a + b) - 3 ^ a := by
    rw [Nat.cast_sub hlt'.le]; norm_num
  have e2 : ((2 ^ b - 1 : ℕ) : ℤ) = 2 ^ b - 1 := by
    rw [Nat.cast_sub h1]; norm_num
  rw [← e1, ← e2, Int.natCast_dvd_natCast] at h
  exact steiner_reduced_small_nat a ha' b hb ha hlt' h

/-- a = 1 的情形可以直接证：D ∣ 3 − 2 ⇒ b = 1。 -/
theorem one_cycle_a_one {b : ℕ} (hlt : (3 : ℤ) ^ 1 < 2 ^ (1 + b))
    (h : ((2 : ℤ) ^ (1 + b) - 3 ^ 1) ∣ (3 ^ 1 - 2 ^ 1)) : b = 1 := by
  have hb := one_cycle_b_pos hlt
  have hs := one_cycle_size hlt hb ((one_cycle_reduce 1 b (by omega)).1 h)
  simp only [pow_add, pow_one] at hs hlt
  clear h
  rcases b with _ | _ | b
  · omega
  · rfl
  · have e : (2 : ℤ) ^ (b + 1 + 1) = 2 ^ b * 4 := by ring
    rw [e] at hs
    have := pow_pos (by norm_num : (0 : ℤ) < 2) b
    omega

/-- **G2.A ⇔ 约化形式**。 -/
theorem steiner_iff : SteinerOneCycle ↔ SteinerReduced := by
  constructor
  · intro hS a b ha hlt h
    have := hS a b (by omega) hlt ((one_cycle_reduce a b (by omega)).2 h)
    omega
  · intro hR a b ha hlt h
    rcases Nat.lt_or_ge a 2 with h1 | h2
    · obtain rfl : a = 1 := by omega
      exact ⟨rfl, one_cycle_a_one hlt h⟩
    · exact absurd ((one_cycle_reduce a b (by omega)).1 h) (hR a b h2 hlt)

/-- **a < 100 时 G2.A 成立**（全部由 Lean 计算验证，不依赖 Baker 理论）。 -/
theorem steiner_small {a b : ℕ} (ha : 1 ≤ a) (ha' : a < 100)
    (hlt : (3 : ℤ) ^ a < 2 ^ (a + b))
    (h : ((2 : ℤ) ^ (a + b) - 3 ^ a) ∣ (3 ^ a - 2 ^ a)) : a = 1 ∧ b = 1 := by
  rcases Nat.lt_or_ge a 2 with h1 | h2
  · obtain rfl : a = 1 := by omega
    exact ⟨rfl, one_cycle_a_one hlt h⟩
  · exact absurd ((one_cycle_reduce a b (by omega)).1 h) (steiner_reduced_small h2 ha' hlt)

/-! ## G2 ⇒ G2.A -/

/-- 无非平凡循环 ⇒ G2.A：1-循环给出一个周期点 x，它只能是 1 或 2，再看奇偶串即得 a = b = 1。 -/
theorem steiner_of_noNontrivialCycle : NoNontrivialCycle → SteinerOneCycle := by
  intro h2 a b ha hlt hdvd
  have hb1 := one_cycle_b_pos hlt
  have hlt' : 3 ^ a < 2 ^ (a + b) := by exact_mod_cast hlt
  obtain ⟨hodd, hrem⟩ := oneW_suffix a b
  have h23 : 2 ^ a < 3 ^ a := Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hc : wRem (oneW a) (a + b) = 3 ^ a - 2 ^ a := by omega
  have hdvd' : (2 ^ (a + b) - 3 ^ wOdd (oneW a) (a + b)) ∣ wRem (oneW a) (a + b) := by
    rw [hodd, hc, ← Int.natCast_dvd_natCast, Nat.cast_sub hlt'.le, Nat.cast_sub h23.le]
    push_cast
    exact hdvd
  have hlt2 : 3 ^ wOdd (oneW a) (a + b) < 2 ^ (a + b) := by rw [hodd]; exact hlt'
  obtain ⟨hcyc, hpar⟩ := boehm_sontacchi hlt2 hdvd'
  have hD : 0 < 2 ^ (a + b) - 3 ^ wOdd (oneW a) (a + b) := by omega
  have hcpos : 0 < wRem (oneW a) (a + b) := by omega
  have hx1 : 1 ≤ wRem (oneW a) (a + b) / (2 ^ (a + b) - 3 ^ wOdd (oneW a) (a + b)) :=
    Nat.div_pos (Nat.le_of_dvd hcpos hdvd') hD
  set x := wRem (oneW a) (a + b) / (2 ^ (a + b) - 3 ^ wOdd (oneW a) (a + b)) with hx
  have hx12 := h2 x (a + b) hx1 (by omega) hcyc
  -- 第 0 步是奇数步，所以 x 是奇数，x = 1
  have p0 := hpar 0 (by omega)
  rw [bit_oneW_lt (a := a) (i := 0) (by omega)] at p0
  change x % 2 = 1 at p0
  have hxone : x = 1 := by omega
  have hT1 : T^[1] 1 = 2 := by decide
  have hT2 : T^[2] 1 = 1 := by decide
  -- a = 1：否则第 1 步应为奇数步，但 T(1) = 2
  have ha1 : a = 1 := by
    by_contra hne
    have p1 := hpar 1 (by omega)
    rw [bit_oneW_lt (a := a) (i := 1) (by omega), hxone, hT1] at p1
    omega
  -- b = 1：否则第 2 步应为偶数步，但 T²(1) = 1
  refine ⟨ha1, ?_⟩
  by_contra hne
  have p2 := hpar 2 (by omega)
  rw [bit_oneW_ge (a := a) (i := 2) (by omega), hxone, hT2] at p2
  omega

/-- **G2 ⇒ G2.A**。 -/
theorem steiner_of_G2 : G2 → SteinerOneCycle := fun h =>
  steiner_of_noNontrivialCycle (noNontrivialCycle_of_G2 h)

end Collatz
