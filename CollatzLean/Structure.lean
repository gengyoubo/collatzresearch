import CollatzLean.Basic

/-!
# 第 2 节：基本结构

* 引理 2.1（k 步公式）：2ᵏ·Tᵏ(n) = 3ʲ·n + c。
* 引理 2.2（Terras）：前 k 步奇偶序列只依赖 n mod 2ᵏ，且模 2ᵏ 余数与长度 k 的奇偶序列一一对应。
* 推论 2.3：任何长度 k 的奇偶模式都能实现。
* 引理 2.4：Tᵏ(2ᵏt − 1) = 3ᵏt − 1。
* 引理 2.5：做过一次操作 B 之后不再出现 3 的倍数。
* 引理 2.6 (i)：奇数 n 的 3n+1 mod 9 由 n mod 3 决定。
-/

namespace Collatz

/-! ## 引理 2.1：k 步公式 -/

/-- jₖ：前 k 步（第 0 … k−1 步）中奇数步的个数。 -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => oddCount k n + T^[k] n % 2

/-- c：k 步公式里的常数项。递推与框架文档的证明一致：
第 k 步若为奇数步，c ↦ 3c + 2ᵏ；若为偶数步，c 不变。 -/
def rem : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => 3 ^ (T^[k] n % 2) * rem k n + T^[k] n % 2 * 2 ^ k

/-- 引理 2.1（k 步公式）：2ᵏ·Tᵏ(n) = 3^{jₖ}·n + c。 -/
theorem k_step (n k : ℕ) : 2 ^ k * T^[k] n = 3 ^ oddCount k n * n + rem k n := by
  induction k with
  | zero => simp [oddCount, rem]
  | succ k ih =>
    rw [Function.iterate_succ_apply', oddCount, rem, pow_succ, pow_add]
    have h := two_mul_T (T^[k] n)
    calc 2 ^ k * 2 * T (T^[k] n) = 2 ^ k * (2 * T (T^[k] n)) := by ring
      _ = 2 ^ k * (3 ^ (T^[k] n % 2) * T^[k] n + T^[k] n % 2) := by rw [h]
      _ = 3 ^ (T^[k] n % 2) * (2 ^ k * T^[k] n) + T^[k] n % 2 * 2 ^ k := by ring
      _ = _ := by rw [ih]; ring

/-- jₖ 就是前 k 步奇偶位之和。 -/
theorem oddCount_eq_sum (n k : ℕ) : oddCount k n = ∑ i ∈ Finset.range k, T^[i] n % 2 := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih => rw [oddCount, ih, Finset.sum_range_succ]

theorem oddCount_le (n k : ℕ) : oddCount k n ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih => rw [oddCount]; have := Nat.mod_lt (T^[k] n) (by norm_num : 2 > 0); omega

/-- 例：前两步都是奇数步时 T²(n) = (9n+5)/4（框架文档的例子）。 -/
example : 2 ^ 2 * T^[2] 7 = 3 ^ oddCount 2 7 * 7 + rem 2 7 ∧ oddCount 2 7 = 2 ∧ rem 2 7 = 5 := by
  decide

/-! ## 引理 2.2（Terras） -/

/-- 加上 2z 后 T 的变化：T(x + 2z) = T(x) + 3^{x mod 2}·z。 -/
theorem T_add_two_mul (x z : ℕ) : T (x + 2 * z) = T x + 3 ^ (x % 2) * z := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have h' : (x + 2 * z) % 2 = 0 := by omega
    rw [T_of_even h', T_of_even h, h]; simp only [pow_zero, one_mul]; omega
  · have h' : (x + 2 * z) % 2 = 1 := by omega
    rw [T_of_odd h', T_of_odd h, h]; simp only [pow_one]; omega

/-- n 加上 2^{i+r}·m 之后，第 i 步的值恰好加上 2ʳ·3^{jᵢ}·m。 -/
theorem T_iter_add (n m i r : ℕ) :
    T^[i] (n + 2 ^ (i + r) * m) = T^[i] n + 2 ^ r * 3 ^ oddCount i n * m := by
  induction i generalizing r with
  | zero => simp [oddCount]
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show i + 1 + r = i + (r + 1) by omega, ih (r + 1), oddCount]
    have h : 2 ^ (r + 1) * 3 ^ oddCount i n * m = 2 * (2 ^ r * 3 ^ oddCount i n * m) := by ring
    rw [h, T_add_two_mul, pow_add]
    ring

/-- 引理 2.2 (a)：若 n ≡ n′ (mod 2ᵏ)，则前 k 步奇偶相同。 -/
theorem terras_parity (n m k i : ℕ) (hi : i < k) :
    T^[i] (n + 2 ^ k * m) % 2 = T^[i] n % 2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hi
  rw [show i + r + 1 = i + (r + 1) by omega, T_iter_add,
    show 2 ^ (r + 1) * 3 ^ oddCount i n * m = 2 * (2 ^ r * 3 ^ oddCount i n * m) by ring]
  omega

/-- 前 k 步奇偶相同 ⇒ jₖ 与 c 相同。 -/
theorem oddCount_rem_congr {a b k : ℕ} (h : ∀ i < k, T^[i] a % 2 = T^[i] b % 2) :
    oddCount k a = oddCount k b ∧ rem k a = rem k b := by
  induction k with
  | zero => simp [oddCount, rem]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (by omega))
    have hk := h k (by omega)
    simp [oddCount, rem, h1, h2, hk]

/-- 引理 2.2 (b)：在 0 ≤ a, b < 2ᵏ 中，奇偶序列相同的只有 a = b。 -/
theorem terras_injective {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ i < k, T^[i] a % 2 = T^[i] b % 2) : a = b := by
  obtain ⟨hj, hc⟩ := oddCount_rem_congr h
  have ea := k_step a k
  have eb := k_step b k
  rw [hj, hc] at ea
  -- 2ᵏ·(Tᵏa − Tᵏb) = 3ʲ·(a − b)（在 ℤ 中）
  have key : (2 : ℤ) ^ k * ((T^[k] a : ℤ) - T^[k] b) = 3 ^ oddCount k b * ((a : ℤ) - b) := by
    have ea' : ((2 ^ k * T^[k] a : ℕ) : ℤ) = ((3 ^ oddCount k b * a + rem k b : ℕ) : ℤ) := by
      rw [ea]
    have eb' : ((2 ^ k * T^[k] b : ℕ) : ℤ) = ((3 ^ oddCount k b * b + rem k b : ℕ) : ℤ) := by
      rw [eb]
    push_cast at ea' eb'
    linarith
  have hdvd : (2 : ℤ) ^ k ∣ 3 ^ oddCount k b * ((a : ℤ) - b) := ⟨_, key.symm⟩
  have hcop : IsCoprime ((2 : ℤ) ^ k) (3 ^ oddCount k b) := by
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one]
    rfl
  have h2 : (2 : ℤ) ^ k ∣ (a : ℤ) - b := hcop.dvd_of_dvd_mul_left hdvd
  have ha' : (a : ℤ) < 2 ^ k := by exact_mod_cast ha
  have hb' : (b : ℤ) < 2 ^ k := by exact_mod_cast hb
  have habs : |(a : ℤ) - b| < 2 ^ k := by
    rw [abs_lt]
    constructor <;> linarith [(Nat.cast_nonneg a : (0 : ℤ) ≤ a), (Nat.cast_nonneg b : (0 : ℤ) ≤ b)]
  have := Int.eq_zero_of_abs_lt_dvd h2 habs
  omega

/-- 长度 k 的奇偶向量。 -/
def parityVec (k n : ℕ) : Fin k → Fin 2 := fun i => ⟨T^[i] n % 2, Nat.mod_lt _ (by norm_num)⟩

/-- 引理 2.2 (b) + 推论 2.3：{0, …, 2ᵏ−1} → {长度 k 的奇偶序列} 是双射。 -/
theorem terras_bijective (k : ℕ) :
    Function.Bijective (fun a : Fin (2 ^ k) => parityVec k a) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro a b hab
  apply Fin.ext
  apply terras_injective a.isLt b.isLt
  intro i hi
  have := congrArg Fin.val (congrFun hab ⟨i, hi⟩)
  simpa [parityVec] using this

/-- 推论 2.3：任给长度 k 的奇偶模式，都有 0 ≤ n < 2ᵏ 的前 k 步恰好按此模式走。 -/
theorem cor_2_3 (k : ℕ) (w : Fin k → Fin 2) : ∃ n < 2 ^ k, parityVec k n = w := by
  obtain ⟨a, ha⟩ := (terras_bijective k).2 w
  exact ⟨a, a.isLt, ha⟩

/-! ## 引理 2.4：2ᵏt − 1 族 -/

theorem T_two_mul_sub_one {z : ℕ} (hz : 1 ≤ z) : T (2 * z - 1) = 3 * z - 1 := by
  have h : (2 * z - 1) % 2 = 1 := by omega
  rw [T_of_odd h]; omega

/-- 引理 2.4：Tᵏ(2ᵏt − 1) = 3ᵏt − 1（t ≥ 1）。 -/
theorem lemma_2_4 (k t : ℕ) (ht : 1 ≤ t) : T^[k] (2 ^ k * t - 1) = 3 ^ k * t - 1 := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hz : 1 ≤ 2 ^ k * t := Nat.mul_pos (by positivity) ht
    rw [Function.iterate_succ_apply,
      show 2 ^ (k + 1) * t = 2 * (2 ^ k * t) by ring, T_two_mul_sub_one hz,
      show 3 * (2 ^ k * t) = 2 ^ k * (3 * t) by ring, ih (3 * t) (by omega)]
    congr 1
    ring

/-- 引理 2.4 特例（命题 5.2 的来源）：Tᵏ(2ᵏ − 1) = 3ᵏ − 1。 -/
theorem lemma_2_4_one (k : ℕ) : T^[k] (2 ^ k - 1) = 3 ^ k - 1 := by
  simpa using lemma_2_4 k 1 le_rfl

/-! ## 引理 2.5：3 的倍数 -/

/-- 操作 B 的结果不是 3 的倍数。 -/
theorem not_three_dvd_C_of_odd {n : ℕ} (h : n % 2 = 1) : ¬ 3 ∣ C n := by
  rw [C_of_odd h]; omega

/-- 操作 A、B 都保持「不是 3 的倍数」。 -/
theorem not_three_dvd_C {x : ℕ} (h : ¬ 3 ∣ x) : ¬ 3 ∣ C x := by
  rcases Nat.mod_two_eq_zero_or_one x with h2 | h2
  · rw [C_of_even h2]; omega
  · rw [C_of_odd h2]; omega

/-- 引理 2.5：若第 i 步是操作 B（Cⁱ(n) 为奇数），则之后的值都不是 3 的倍数。 -/
theorem lemma_2_5 (n i : ℕ) (h : C^[i] n % 2 = 1) (d : ℕ) : ¬ 3 ∣ C^[i + 1 + d] n := by
  induction d with
  | zero =>
    rw [Nat.add_zero, Function.iterate_succ_apply']
    exact not_three_dvd_C_of_odd h
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact not_three_dvd_C ih

/-! ## 引理 2.6 (i)、(ii)：9 的格 -/

/-- 引理 2.6 (i)：n 奇数时，3n+1 mod 9 = 1、4、7 分别对应 n ≡ 0、1、2 (mod 3)。 -/
theorem lemma_2_6_i (n : ℕ) :
    (3 * n + 1) % 9 = 1 + 3 * (n % 3) := by omega

/-- 引理 2.6 (ii)：若 3n+1 = 2ᵃ·n′，则 n′ ≡ (−1)ᵃ (mod 3)。 -/
theorem lemma_2_6_ii (n n' a : ℕ) (h : 3 * n + 1 = 2 ^ a * n') :
    (n' : ZMod 3) = (-1) ^ a := by
  have h3 : ((3 * n + 1 : ℕ) : ZMod 3) = ((2 ^ a * n' : ℕ) : ZMod 3) := by rw [h]
  rw [← ZMod.natCast_mod (3 * n + 1), show (3 * n + 1) % 3 = 1 by omega, Nat.cast_one] at h3
  push_cast at h3
  have h2 : (2 : ZMod 3) = -1 := by decide
  rw [h2] at h3
  have hu : ((-1 : ZMod 3) ^ a) * ((-1) ^ a) = 1 := by
    rw [← mul_pow]; norm_num
  calc (n' : ZMod 3) = ((-1) ^ a * (-1) ^ a) * n' := by rw [hu, one_mul]
    _ = (-1) ^ a * ((-1) ^ a * n') := by ring
    _ = (-1) ^ a := by rw [← h3, mul_one]

end Collatz
