import CollatzLean.Cycles

/-!
# G6.1：间距定理（框架文档命题 9.2）的整数部分

两个整数的轨道若「共享未来」或「共享过去」，它们的差就被 2 或 3 的高次幂整除：

* `spacing_two`（2-adic，精确）：x、y 的前 L 步奇偶相同、第 L 步不同 ⇒ 2ᴸ ∥ (x − y)。
* `spacing_three`（3-adic）：u、v 的前 s 步奇偶相同（其中 P 个奇数步）⇒ 3ᴾ ∣ (Tˢu − Tˢv)。
* `spacing_bound`：两者合起来，x ≠ y ⇒ |x − y| ≥ 2ᴸ·3ᴾ。
* `cycle_spacing`（循环版）：整数循环中两个不同元素满足 2ᴸ·3ᴾ < max(x, y)。
* `periodic_of_shift_parity`：奇偶串若有更短的周期 d，则 Tᵈ(n) = n（重复的串只是更短循环绕了几圈）。

说明：框架文档的推论 9.3（「偏差小、重复多的串不是循环」）还需要命题 9.1（M/m 与偏差 W 的关系，
实分析）以及循环最小元素的上界（用到 Rhin 的对数线性型下界，文献结果）。这两部分**尚未形式化**；
这里完成的是其中全部的整数性部分。
-/

namespace Collatz

/-- 共享前 L 步奇偶 ⇒ 2ᴸ·(Tᴸx − Tᴸy) = 3ʲ·(x − y)。 -/
theorem same_prefix_identity {x y L : ℕ} (h : ∀ i < L, T^[i] x % 2 = T^[i] y % 2) :
    (2 : ℤ) ^ L * ((T^[L] x : ℤ) - T^[L] y) = 3 ^ oddCount L y * ((x : ℤ) - y) := by
  obtain ⟨hj, hc⟩ := oddCount_rem_congr h
  have ex := k_step x L
  have ey := k_step y L
  rw [hj, hc] at ex
  have ex' : ((2 ^ L * T^[L] x : ℕ) : ℤ) = ((3 ^ oddCount L y * x + rem L y : ℕ) : ℤ) := by
    rw [ex]
  have ey' : ((2 ^ L * T^[L] y : ℕ) : ℤ) = ((3 ^ oddCount L y * y + rem L y : ℕ) : ℤ) := by
    rw [ey]
  push_cast at ex' ey'
  linear_combination ex' - ey'

theorem isCoprime_two_three_pow (a b : ℕ) : IsCoprime ((2 : ℤ) ^ a) (3 ^ b) := by
  apply IsCoprime.pow
  rw [Int.isCoprime_iff_gcd_eq_one]; rfl

/-- 共享前 L 步奇偶 ⇒ 2ᴸ ∣ (x − y)。 -/
theorem two_pow_dvd_of_same {x y L : ℕ} (h : ∀ i < L, T^[i] x % 2 = T^[i] y % 2) :
    (2 : ℤ) ^ L ∣ ((x : ℤ) - y) :=
  (isCoprime_two_three_pow L (oddCount L y)).dvd_of_dvd_mul_left
    ⟨_, (same_prefix_identity h).symm⟩

/-- **间距定理（2-adic，精确）**：前 L 步奇偶相同、第 L 步不同 ⇒ 2ᴸ ∣ (x − y) 且 2^{L+1} ∤ (x − y)。 -/
theorem spacing_two {x y L : ℕ} (h : ∀ i < L, T^[i] x % 2 = T^[i] y % 2)
    (hd : T^[L] x % 2 ≠ T^[L] y % 2) :
    (2 : ℤ) ^ L ∣ ((x : ℤ) - y) ∧ ¬ (2 : ℤ) ^ (L + 1) ∣ ((x : ℤ) - y) := by
  refine ⟨two_pow_dvd_of_same h, ?_⟩
  rintro ⟨m, hm⟩
  have e := same_prefix_identity h
  rw [hm, pow_succ] at e
  have hpos : (2 : ℤ) ^ L ≠ 0 := by positivity
  have e2 : ((T^[L] x : ℤ) - T^[L] y) = 2 * (3 ^ oddCount L y * m) := by
    apply mul_left_cancel₀ hpos
    rw [e]; ring
  omega

/-- **间距定理（3-adic）**：u、v 前 s 步奇偶相同（P = 其中的奇数步数）⇒ 3ᴾ ∣ (Tˢu − Tˢv)。 -/
theorem spacing_three {u v s : ℕ} (h : ∀ i < s, T^[i] u % 2 = T^[i] v % 2) :
    (3 : ℤ) ^ oddCount s v ∣ ((T^[s] u : ℤ) - T^[s] v) :=
  (isCoprime_two_three_pow s (oddCount s v)).symm.dvd_of_dvd_mul_left
    ⟨_, same_prefix_identity h⟩

/-- 两者合起来：x ≠ y，2ᴸ ∣ x − y，3ᴾ ∣ x − y ⇒ 2ᴸ·3ᴾ ≤ |x − y|。 -/
theorem spacing_bound {x y L P : ℕ} (hne : x ≠ y) (h2 : (2 : ℤ) ^ L ∣ ((x : ℤ) - y))
    (h3 : (3 : ℤ) ^ P ∣ ((x : ℤ) - y)) : (2 : ℤ) ^ L * 3 ^ P ≤ |(x : ℤ) - y| := by
  have hd := (isCoprime_two_three_pow L P).mul_dvd h2 h3
  have hne' : (x : ℤ) - y ≠ 0 := by omega
  exact Int.le_of_dvd (abs_pos.mpr hne') ((dvd_abs _ _).mpr hd)

/-- 不同的数，奇偶序列一定在某一步第一次分开。 -/
theorem exists_first_diff {x y : ℕ} (hne : x ≠ y) :
    ∃ L, (∀ i < L, T^[i] x % 2 = T^[i] y % 2) ∧ T^[L] x % 2 ≠ T^[L] y % 2 := by
  by_contra hcon
  have step : ∀ L, (∀ i < L, T^[i] x % 2 = T^[i] y % 2) → T^[L] x % 2 = T^[L] y % 2 := by
    intro L hL
    by_contra hne'
    exact hcon ⟨L, hL, hne'⟩
  have hall : ∀ L, ∀ i < L, T^[i] x % 2 = T^[i] y % 2 := by
    intro L
    induction L with
    | zero => intro i hi; omega
    | succ L ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact ih i h
      · subst h; exact step i ih
  have hd := two_pow_dvd_of_same (hall (x + y))
  have h' : ((x + y : ℕ) : ℤ) < ((2 ^ (x + y) : ℕ) : ℤ) := by
    exact_mod_cast Nat.lt_two_pow_self
  push_cast at h'
  have hlt : |(x : ℤ) - y| < 2 ^ (x + y) := by
    rw [abs_lt]
    constructor <;> linarith [(Nat.cast_nonneg x : (0 : ℤ) ≤ x), (Nat.cast_nonneg y : (0 : ℤ) ≤ y)]
  have := Int.eq_zero_of_abs_lt_dvd hd hlt
  omega

/-- 奇偶序列完全相同的两个数相等。 -/
theorem eq_of_parity_eq {x y : ℕ} (h : ∀ i, T^[i] x % 2 = T^[i] y % 2) : x = y := by
  by_contra hne
  obtain ⟨L, -, hd⟩ := exists_first_diff hne
  exact hd (h L)

/-- **重复的串**：若 n 的奇偶序列以 d 为周期，则 Tᵈ(n) = n。
所以一个串如果是更短串的重复，它只是更短的循环绕了几圈。 -/
theorem periodic_of_shift_parity {n d : ℕ} (h : ∀ i, T^[i + d] n % 2 = T^[i] n % 2) :
    T^[d] n = n := by
  apply eq_of_parity_eq
  intro i
  rw [← Function.iterate_add_apply]
  exact h i

/-- 循环里可以往回走：周期 k 的点 n，Tⁱ(n) 是 s 步之前 T^{i+(k−1)s}(n) 的像。 -/
theorem cycle_back {n k : ℕ} (hk : 1 ≤ k) (hper : T^[k] n = n) (i s : ℕ) :
    T^[s] (T^[i + (k - 1) * s] n) = T^[i] n := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [← Function.iterate_add_apply, show k' + 1 - 1 = k' by omega,
    show s + (i + k' * s) = i + (k' + 1) * s by ring, Function.iterate_add_apply]
  have hp : Function.IsPeriodicPt T (k' + 1) n := hper
  rw [(hp.mul_const s).eq]

/-- **间距定理（循环版）**：整数循环（周期 k，n ≥ 1）中两个不同元素 x = Tⁱ(n)、y = Tʲ(n)，
若共享未来 L 步奇偶，并共享过去 s 步奇偶（其中 P 个奇数步），则 2ᴸ·3ᴾ < max(x, y)。 -/
theorem cycle_spacing {n k i j L s : ℕ} (hk : 1 ≤ k) (hper : T^[k] n = n) (hn : 1 ≤ n)
    (hne : T^[i] n ≠ T^[j] n)
    (hfut : ∀ t < L, T^[t] (T^[i] n) % 2 = T^[t] (T^[j] n) % 2)
    (hpast : ∀ t < s,
      T^[t] (T^[i + (k - 1) * s] n) % 2 = T^[t] (T^[j + (k - 1) * s] n) % 2) :
    (2 : ℤ) ^ L * 3 ^ oddCount s (T^[j + (k - 1) * s] n) <
      max (T^[i] n : ℤ) (T^[j] n) := by
  have h2 := two_pow_dvd_of_same hfut
  have h3 := spacing_three hpast
  rw [cycle_back hk hper i s, cycle_back hk hper j s] at h3
  have hb := spacing_bound hne h2 h3
  have hx : (1 : ℤ) ≤ T^[i] n := by exact_mod_cast T_iter_pos hn i
  have hy : (1 : ℤ) ≤ T^[j] n := by exact_mod_cast T_iter_pos hn j
  have hmax : |(T^[i] n : ℤ) - T^[j] n| < max (T^[i] n : ℤ) (T^[j] n) := by
    rw [abs_lt]
    constructor <;>
      linarith [le_max_left (T^[i] n : ℤ) (T^[j] n), le_max_right (T^[i] n : ℤ) (T^[j] n)]
  linarith

/-- 窗口下界（命题 9.1 的整数部分）：3ʲ·x ≤ 2ᵗ·Tᵗ(x)，j 为这 t 步中的奇数步数。 -/
theorem window_lower (x t : ℕ) : 3 ^ oddCount t x * x ≤ 2 ^ t * T^[t] x := by
  rw [k_step]; omega

end Collatz
