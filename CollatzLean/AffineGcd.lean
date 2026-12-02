import CollatzLean.WordCycles

/-!
# 奇偶串 → 仿射半群 → 最大公约数不变量

对应路线图「奇偶串 ⟶ 仿射半群 ⟶ 最大公约数不变量 ⟶ 整数性矛盾」的前两个箭头。
（第三个箭头「整数性」在 `WordCycles.lean`：D ∣ c ⇔ 整数循环。）

## 仿射半群
* `affW w k`：串 w 前 k 位对应的仿射映射 x ↦ (3ʲx + c)/2ᵏ（在 ℚ 上）。
* `affW_append`：拼接串 ↦ 映射复合（半群同态）。
* `wRem_adjacent_swap`: 把相邻两位 10 换成 01，常数项增加 2^{前缀长度}·3^{后缀奇数步数}。
* `affW_injective`：不同的串给出不同的映射（自由半群）。

## 最大公约数不变量
* `rot_identity`：把串旋转一位（w₀w₁…w_{k−1} ↦ w₁…w_{k−1}w₀），常数项满足
  2c′ = 3^{b₀}·c + b₀·D，其中 D = 2ᵏ − 3ʲ。
* `G_rot`：G(w) = gcd(c, D) 在旋转下不变。
-/

namespace Collatz

/-! ## 串的基本操作 -/

/-- 去掉第一位：w₁w₂…。 -/
def shiftW (w : ℕ → Bool) : ℕ → Bool := fun i => w (i + 1)

/-- 长度 k 的串旋转一位：w₁…w_{k−1}w₀。 -/
def rotW (w : ℕ → Bool) (k : ℕ) : ℕ → Bool := fun i => if i + 1 < k then w (i + 1) else w 0

/-- 拼接：w 的前 m 位，接着 v。 -/
def appendW (m : ℕ) (w v : ℕ → Bool) : ℕ → Bool := fun i => if i < m then w i else v (i - m)

/-- 前 N 位相同的串，j 与 c 相同。 -/
theorem w_congr {w v : ℕ → Bool} {N : ℕ} (h : ∀ i < N, w i = v i) :
    wOdd w N = wOdd v N ∧ wRem w N = wRem v N := by
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ N ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (by omega))
    have hN := h N (by omega)
    simp [wOdd, wRem, h1, h2, hN]

theorem appendW_lt {m i : ℕ} {w v : ℕ → Bool} (hi : i < m) : appendW m w v i = w i := by
  unfold appendW; rw [ite_eq_left hi]

theorem appendW_add {m n : ℕ} {w v : ℕ → Bool} : appendW m w v (m + n) = v n := by
  unfold appendW; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem wOdd_one (w : ℕ → Bool) : wOdd w 1 = bit (w 0) := by simp [wOdd]

theorem wRem_one (w : ℕ → Bool) : wRem w 1 = bit (w 0) := by simp [wRem]

theorem bit_le_one (b : Bool) : bit b ≤ 1 := by cases b <;> simp [bit]

theorem bit_inj {a b : Bool} (h : bit a = bit b) : a = b := by
  cases a <;> cases b <;> simp_all [bit]

/-! ## 半群律：拼接 ↦ 复合 -/

theorem wOdd_append (m n : ℕ) (w v : ℕ → Bool) :
    wOdd (appendW m w v) (m + n) = wOdd w m + wOdd v n := by
  induction n with
  | zero => simp [wOdd, (w_congr (fun i hi => appendW_lt (v := v) hi)).1]
  | succ n ih =>
    rw [show m + (n + 1) = m + n + 1 by omega, wOdd, wOdd, appendW_add, ih]
    ring

/-- 半群律：c(w·v) = 3^{j(v)}·c(w) + 2^{|w|}·c(v)。 -/
theorem wRem_append (m n : ℕ) (w v : ℕ → Bool) :
    wRem (appendW m w v) (m + n) = 3 ^ wOdd v n * wRem w m + 2 ^ m * wRem v n := by
  induction n with
  | zero => simp [wOdd, wRem, (w_congr (fun i hi => appendW_lt (v := v) hi)).2]
  | succ n ih =>
    rw [show m + (n + 1) = m + n + 1 by omega, wRem, wRem, appendW_add, ih, wOdd,
      pow_add, pow_add]
    ring

/-- 把前缀之后的相邻两位 10 换成 01，常数项增加 2ᵐ·3ʲ，其中 j 是后缀中的奇数步数。 -/
theorem wRem_adjacent_swap (pre suf : ℕ → Bool) (m n : ℕ) :
    (wRem (appendW (m + 2) (appendW m pre (fun i => decide (i = 1))) suf) (m + 2 + n) : ℤ) -
      wRem (appendW (m + 2) (appendW m pre (fun i => decide (i = 0))) suf) (m + 2 + n) =
      2 ^ m * 3 ^ wOdd suf n := by
  simp only [wRem_append]
  norm_num [wOdd, wRem, bit]
  push_cast
  ring

/-- 串 w 前 k 位对应的仿射映射 x ↦ (3ʲx + c)/2ᵏ。 -/
noncomputable def affW (w : ℕ → Bool) (k : ℕ) : ℚ → ℚ :=
  fun x => (3 ^ wOdd w k * x + wRem w k) / 2 ^ k

/-- 半群同态：拼接串对应映射的复合（先走 w 再走 v）。 -/
theorem affW_append (m n : ℕ) (w v : ℕ → Bool) :
    affW (appendW m w v) (m + n) = affW v n ∘ affW w m := by
  funext x
  simp only [affW, Function.comp, wOdd_append, wRem_append]
  push_cast
  field_simp
  ring

/-! ## 拆出第一位、旋转 -/

/-- 拆出第一位：j = b₀ + j(w₁w₂…)，c = 3^{j(w₁…)}·b₀ + 2·c(w₁…)。 -/
theorem head_decomp (w : ℕ → Bool) (n : ℕ) :
    wOdd w (n + 1) = bit (w 0) + wOdd (shiftW w) n ∧
      wRem w (n + 1) = 3 ^ wOdd (shiftW w) n * bit (w 0) + 2 * wRem (shiftW w) n := by
  have agree : ∀ i < 1 + n, appendW 1 w (shiftW w) i = w i := by
    intro i _
    unfold appendW shiftW
    split_ifs with h
    · rfl
    · congr 1; omega
  obtain ⟨h1, h2⟩ := w_congr agree
  rw [show n + 1 = 1 + n by omega, ← h1, ← h2, wOdd_append, wRem_append, wOdd_one, wRem_one]
  exact ⟨rfl, by ring⟩

/-- 旋转后的串：j 不变，c′ = 3^{b₀}·c(w₁…) + 2ⁿ·b₀（k = n+1）。 -/
theorem rot_decomp (w : ℕ → Bool) (n : ℕ) :
    wOdd (rotW w (n + 1)) (n + 1) = wOdd (shiftW w) n + bit (w 0) ∧
      wRem (rotW w (n + 1)) (n + 1) = 3 ^ bit (w 0) * wRem (shiftW w) n + 2 ^ n * bit (w 0) := by
  have agree : ∀ i < n + 1, rotW w (n + 1) i = appendW n (shiftW w) w i := by
    intro i hi
    unfold rotW appendW shiftW
    by_cases h : i < n
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h, show i - n = 0 by omega]
  obtain ⟨h1, h2⟩ := w_congr agree
  rw [h1, h2, wOdd_append, wRem_append, wOdd_one, wRem_one]
  exact ⟨rfl, rfl⟩

theorem wOdd_rot (w : ℕ → Bool) (n : ℕ) :
    wOdd (rotW w (n + 1)) (n + 1) = wOdd w (n + 1) := by
  rw [(rot_decomp w n).1, (head_decomp w n).1]; ring

/-- **旋转恒等式**（自然数形式）：2c′ + b₀·3ʲ = 3^{b₀}·c + b₀·2ᵏ。 -/
theorem rot_identity (w : ℕ → Bool) (n : ℕ) :
    2 * wRem (rotW w (n + 1)) (n + 1) + bit (w 0) * 3 ^ wOdd w (n + 1) =
      3 ^ bit (w 0) * wRem w (n + 1) + bit (w 0) * 2 ^ (n + 1) := by
  rw [(rot_decomp w n).2, (head_decomp w n).1, (head_decomp w n).2, pow_succ, pow_add]
  ring

/-- 旋转恒等式（整数形式）：2c′ = 3^{b₀}·c + b₀·D，D = 2ᵏ − 3ʲ。 -/
theorem rot_identity_int (w : ℕ → Bool) (n : ℕ) :
    2 * (wRem (rotW w (n + 1)) (n + 1) : ℤ) =
      3 ^ bit (w 0) * (wRem w (n + 1) : ℤ) +
        (bit (w 0) : ℤ) * ((2 : ℤ) ^ (n + 1) - 3 ^ wOdd w (n + 1)) := by
  have h := rot_identity w n
  have h' : ((2 * wRem (rotW w (n + 1)) (n + 1) + bit (w 0) * 3 ^ wOdd w (n + 1) : ℕ) : ℤ) =
      ((3 ^ bit (w 0) * wRem w (n + 1) + bit (w 0) * 2 ^ (n + 1) : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  linear_combination h'

/-! ## 最大公约数不变量 -/

/-- D = 2ᵏ − 3ʲ（k ≥ 1）是奇数：与 2 互素。 -/
theorem D_coprime_two (n j : ℕ) : IsCoprime ((2 : ℤ) ^ (n + 1) - 3 ^ j) 2 := by
  have e : (2 : ℤ) ^ (n + 1) - 3 ^ j = -(3 ^ j) + 2 * 2 ^ n := by ring
  rw [e]
  apply IsCoprime.add_mul_left_left
  apply IsCoprime.neg_left
  apply IsCoprime.pow_left
  rw [Int.isCoprime_iff_gcd_eq_one]; rfl

/-- j ≥ 1 时 D = 2ᵏ − 3ʲ 与 3 互素。 -/
theorem D_coprime_three (k m : ℕ) : IsCoprime ((2 : ℤ) ^ k - 3 ^ (m + 1)) 3 := by
  have e : (2 : ℤ) ^ k - 3 ^ (m + 1) = 2 ^ k + 3 * (-(3 ^ m)) := by ring
  rw [e]
  apply IsCoprime.add_mul_left_left
  apply IsCoprime.pow_left
  rw [Int.isCoprime_iff_gcd_eq_one]; rfl

/-- 抽象引理：若 2a′ = 3ᵇa + bD（b ∈ {0,1}），D 与 2 互素，b = 1 时 D 与 3 互素，
则 gcd(a′, D) = gcd(a, D)。 -/
theorem gcd_eq_of_rot {a a' D : ℤ} {b : ℕ} (hb : b = 0 ∨ b = 1) (h2 : IsCoprime D 2)
    (h3 : b = 1 → IsCoprime D 3) (h : 2 * a' = 3 ^ b * a + b * D) :
    Int.gcd a' D = Int.gcd a D := by
  apply Nat.dvd_antisymm
  · -- gcd(a′, D) ∣ a：它整除 3ᵇa = 2a′ − bD，再用 3 ∤ D
    refine Int.dvd_gcd ?_ (Int.gcd_dvd_right _ _)
    have ha' := Int.gcd_dvd_left a' D
    have hD := Int.gcd_dvd_right a' D
    have h3a : (Int.gcd a' D : ℤ) ∣ 3 ^ b * a := by
      have e : 3 ^ b * a = 2 * a' - b * D := by linarith
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right ha' _) (dvd_mul_of_dvd_right hD _)
    rcases hb with rfl | rfl
    · simpa using h3a
    · exact (IsCoprime.of_isCoprime_of_dvd_left (h3 rfl) hD).dvd_of_dvd_mul_left
        (by simpa using h3a)
  · -- gcd(a, D) ∣ a′：它整除 2a′ = 3ᵇa + bD，再用 D 是奇数
    refine Int.dvd_gcd ?_ (Int.gcd_dvd_right _ _)
    have ha := Int.gcd_dvd_left a D
    have hD := Int.gcd_dvd_right a D
    have h2a : (Int.gcd a D : ℤ) ∣ 2 * a' := by
      rw [h]
      exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hD _)
    exact (IsCoprime.of_isCoprime_of_dvd_left h2 hD).dvd_of_dvd_mul_left h2a

/-- **G(w) 的旋转不变性**：gcd(c(旋转后的串), D) = gcd(c(w), D)，D = 2ᵏ − 3ʲ，k = n+1。
（旋转不改变 j，所以 D 也不变，见 `wOdd_rot`。） -/
theorem G_rot (w : ℕ → Bool) (n : ℕ) :
    Int.gcd (wRem (rotW w (n + 1)) (n + 1)) ((2 : ℤ) ^ (n + 1) - 3 ^ wOdd w (n + 1)) =
      Int.gcd (wRem w (n + 1)) ((2 : ℤ) ^ (n + 1) - 3 ^ wOdd w (n + 1)) := by
  have hb : bit (w 0) = 0 ∨ bit (w 0) = 1 := by have := bit_le_one (w 0); omega
  refine gcd_eq_of_rot hb (D_coprime_two n _) ?_ (rot_identity_int w n)
  intro hb1
  rw [(head_decomp w n).1, hb1, Nat.add_comm 1]
  exact D_coprime_three _ _

/-! ## 自由性：c 和 j 决定串 -/

/-- c 的奇偶就是第一位：c ≡ b₀ (mod 2)。 -/
theorem wRem_mod_two (w : ℕ → Bool) (n : ℕ) : wRem w (n + 1) % 2 = bit (w 0) := by
  rw [(head_decomp w n).2]
  have h3 : 3 ^ wOdd (shiftW w) n % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have hb : bit (w 0) = 0 ∨ bit (w 0) = 1 := by have := bit_le_one (w 0); omega
  rcases hb with h | h <;> rw [h]
  · simp
  · rw [mul_one]; omega

/-- 长度 k 的串由 (j, c) 唯一决定。 -/
theorem word_determined : ∀ (n : ℕ) (w w' : ℕ → Bool), wOdd w n = wOdd w' n →
    wRem w n = wRem w' n → ∀ i < n, w i = w' i := by
  intro n
  induction n with
  | zero => intro _ _ _ _ i hi; omega
  | succ n ih =>
    intro w w' ho hr i hi
    -- 第一位相同（看 c 的奇偶）
    have h0 : w 0 = w' 0 := by
      apply bit_inj
      rw [← wRem_mod_two w n, ← wRem_mod_two w' n, hr]
    have hb : bit (w 0) = bit (w' 0) := by rw [h0]
    obtain ⟨ho1, hr1⟩ := head_decomp w n
    obtain ⟨ho2, hr2⟩ := head_decomp w' n
    -- 去掉第一位后 j、c 也相同
    have ho' : wOdd (shiftW w) n = wOdd (shiftW w') n := by omega
    have hr' : wRem (shiftW w) n = wRem (shiftW w') n := by
      rw [hr1, hr2, ho', hb] at hr; omega
    rcases i with _ | i
    · exact h0
    · exact ih (shiftW w) (shiftW w') ho' hr' i (by omega)

/-- **自由半群**：不同的串（同长度）给出不同的仿射映射。 -/
theorem affW_injective {w w' : ℕ → Bool} {k : ℕ} (h : affW w k = affW w' k) :
    ∀ i < k, w i = w' i := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [affW, mul_zero, zero_add, mul_one] at h0 h1
  have hpos : (2 : ℚ) ^ k ≠ 0 := by positivity
  rw [div_left_inj₀ hpos] at h0 h1
  have hc : wRem w k = wRem w' k := by exact_mod_cast h0
  have hj3 : (3 : ℚ) ^ wOdd w k = 3 ^ wOdd w' k := by rw [h0] at h1; linarith
  have hj : wOdd w k = wOdd w' k := by
    have : (3 : ℕ) ^ wOdd w k = 3 ^ wOdd w' k := by exact_mod_cast hj3
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) this
  exact word_determined k w w' hj hc

end Collatz
