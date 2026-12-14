import CollatzLean.Cycles

/-!
# G2.F：循环最小元素的上界，以及「Rhin + G2.F ⇒ 循环长度有界」

设 n ≥ 1 在周期 k 的循环上，j = 其中奇数步的个数，m 不超过循环上的每个元素（例如 m = 最小元素）。

* `cycle_min_bound`（整数形式，无条件）：2ᵏ·mʲ ≤ (3m+1)ʲ。
  来源：每个奇数步 2T(y) = 3y + 1 ≤ y·(3m+1)/m，每个偶数步 2T(y) = y，绕一圈乘起来。
* `cycle_len_le`：k ≤ 2j。
* `cycle_log_bound`：Λ = k·log 2 − j·log 3 ≤ j/(3m)，即 m ≤ j/(3Λ)。
* `RhinBound C μ`：把 Rhin 型的对数线性型下界 Λ ≥ C·k^(−μ) 写成**假设**（不在 Lean 中证明；
  Rhin 1987 的结果大约是 μ ≈ 13.3）。
* `cycle_min_rhin`：在 Rhin 假设下，3C·m ≤ j·k^μ，即最小元素至多是 j 的多项式。
* `G2F`：最小元素有超多项式下界（对每个 B，j 足够大时 m > j^B）。
* `bounded_j_of_rhin_G2F`：**Rhin + G2.F ⇒ 非平凡循环的奇数步数 j 有界**。
  于是「无非平凡循环」只剩有限个 (j, k)，每个只有有限个串要检查。
-/

namespace Collatz

open Real

/-- 单步：若 m ≤ y，则 2·m^{b}·T(y) ≤ (3m+1)^{b}·y，b = y mod 2。 -/
theorem step_bound {m y : ℕ} (hm : m ≤ y) :
    2 * m ^ (y % 2) * T y ≤ (3 * m + 1) ^ (y % 2) * y := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · rw [h, T_of_even h]; simp; omega
  · rw [h, T_of_odd h, pow_one, pow_one]
    have e : 2 * ((3 * y + 1) / 2) = 3 * y + 1 := by omega
    calc 2 * m * ((3 * y + 1) / 2) = m * (2 * ((3 * y + 1) / 2)) := by ring
      _ = m * (3 * y + 1) := by rw [e]
      _ ≤ (3 * m + 1) * y := by nlinarith

/-- 沿轨道累积：2ᵗ·m^{jₜ}·Tᵗ(n) ≤ (3m+1)^{jₜ}·n，只要前 t 步的元素都 ≥ m。 -/
theorem orbit_bound (n m t : ℕ) (hmin : ∀ i < t, m ≤ T^[i] n) :
    2 ^ t * m ^ oddCount t n * T^[t] n ≤ (3 * m + 1) ^ oddCount t n * n := by
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    have ih' := ih (fun i hi => hmin i (by omega))
    have hs := step_bound (hmin t (by omega))
    rw [Function.iterate_succ_apply', oddCount]
    have key : 2 ^ (t + 1) * m ^ (oddCount t n + T^[t] n % 2) * T (T^[t] n) =
        2 ^ t * m ^ oddCount t n * (2 * m ^ (T^[t] n % 2) * T (T^[t] n)) := by ring
    have key2 : (3 * m + 1) ^ (oddCount t n + T^[t] n % 2) * n =
        (3 * m + 1) ^ (T^[t] n % 2) * ((3 * m + 1) ^ oddCount t n * n) := by ring
    rw [key, key2]
    calc 2 ^ t * m ^ oddCount t n * (2 * m ^ (T^[t] n % 2) * T (T^[t] n))
        ≤ 2 ^ t * m ^ oddCount t n * ((3 * m + 1) ^ (T^[t] n % 2) * T^[t] n) :=
          Nat.mul_le_mul_left _ hs
      _ = (3 * m + 1) ^ (T^[t] n % 2) * (2 ^ t * m ^ oddCount t n * T^[t] n) := by ring
      _ ≤ (3 * m + 1) ^ (T^[t] n % 2) * ((3 * m + 1) ^ oddCount t n * n) :=
          Nat.mul_le_mul_left _ ih'

/-- **循环最小元素的上界（整数形式）**：2ᵏ·mʲ ≤ (3m+1)ʲ。 -/
theorem cycle_min_bound {n k m : ℕ} (hn : 1 ≤ n) (hper : T^[k] n = n)
    (hmin : ∀ i < k, m ≤ T^[i] n) :
    2 ^ k * m ^ oddCount k n ≤ (3 * m + 1) ^ oddCount k n := by
  have h := orbit_bound n m k hmin
  rw [hper] at h
  exact Nat.le_of_mul_le_mul_right h hn

/-- 循环长度 k ≤ 2j。 -/
theorem cycle_len_le {n k m : ℕ} (hn : 1 ≤ n) (hper : T^[k] n = n)
    (hmin : ∀ i < k, m ≤ T^[i] n) (hm : 1 ≤ m) : k ≤ 2 * oddCount k n := by
  have h := cycle_min_bound hn hper hmin
  have h4 : (3 * m + 1) ^ oddCount k n ≤ 4 ^ oddCount k n * m ^ oddCount k n := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have hmj : 0 < m ^ oddCount k n := by positivity
  have h2 : 2 ^ k ≤ 4 ^ oddCount k n := Nat.le_of_mul_le_mul_right (h.trans h4) hmj
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at h2
  by_contra hlt
  rw [not_le] at hlt
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hlt
  omega

/-- **对数形式**：Λ = k·log 2 − j·log 3 ≤ j/(3m)。 -/
theorem cycle_log_bound {n k m : ℕ} (hn : 1 ≤ n) (hper : T^[k] n = n)
    (hmin : ∀ i < k, m ≤ T^[i] n) (hm : 1 ≤ m) :
    (k : ℝ) * log 2 - (oddCount k n : ℝ) * log 3 ≤ (oddCount k n : ℝ) / (3 * m) := by
  have h := cycle_min_bound hn hper hmin
  have hR : (2 : ℝ) ^ k * (m : ℝ) ^ oddCount k n ≤ (3 * (m : ℝ) + 1) ^ oddCount k n := by
    exact_mod_cast h
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  have h1 : Real.log (3 * m + 1) ≤ Real.log 3 + Real.log m + 1 / (3 * m) := by
    have e : (3 * (m : ℝ) + 1) = 3 * m * (1 + 1 / (3 * m)) := by field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hm0.ne']
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * m) by positivity)
    linarith
  have hj0 : (0 : ℝ) ≤ oddCount k n := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hj0
  rw [mul_add, mul_add] at h2
  have e2 : (oddCount k n : ℝ) / (3 * m) = oddCount k n * (1 / (3 * m)) := by ring
  rw [e2]
  linarith

/-- **Rhin 型下界（假设）**：只要 3ʲ < 2ᵏ，就有 k·log 2 − j·log 3 ≥ C·k^(−μ)。
这是对数线性型理论（Baker–Rhin）的结果，这里只作为假设，不在 Lean 中证明。 -/
def RhinBound (C μ : ℝ) : Prop :=
  ∀ k j : ℕ, 1 ≤ k → 3 ^ j < 2 ^ k → C * (k : ℝ) ^ (-μ) ≤ (k : ℝ) * log 2 - j * log 3

/-- Rhin 型下界，只要求 k ≤ K。循环的推理只在自己的 (S, R) 处用到 Rhin，
所以周期 S ≤ K 的循环只需要这个弱化版（`NearMechanicalUncond.lean` 对 K = qBr′ 无条件证明了它）。 -/
def RhinBoundUpTo (C μ : ℝ) (K : ℕ) : Prop :=
  ∀ k j : ℕ, 1 ≤ k → k ≤ K → 3 ^ j < 2 ^ k → C * (k : ℝ) ^ (-μ) ≤ (k : ℝ) * log 2 - j * log 3

theorem RhinBound.upTo {C μ : ℝ} (h : RhinBound C μ) (K : ℕ) : RhinBoundUpTo C μ K :=
  fun k j hk _ hlt => h k j hk hlt

/-- **Rhin ⇒ 最小元素至多是多项式**：3C·m ≤ j·k^μ。 -/
theorem cycle_min_rhin_upTo {C μ : ℝ} {K : ℕ} (hR : RhinBoundUpTo C μ K) {n k m : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkK : k ≤ K) (hper : T^[k] n = n)
    (hmin : ∀ i < k, m ≤ T^[i] n) (hm : 1 ≤ m) :
    3 * C * m ≤ (oddCount k n : ℝ) * (k : ℝ) ^ μ := by
  have h3 : C * (k : ℝ) ^ (-μ) ≤ (oddCount k n : ℝ) / (3 * m) :=
    (hR k (oddCount k n) hk hkK (cycle_pow_lt hn hk hper)).trans (cycle_log_bound hn hper hmin hm)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkμ : (0 : ℝ) < (k : ℝ) ^ μ := Real.rpow_pos_of_pos hk0 μ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Real.rpow_neg hk0.le, le_div_iff₀ (by positivity)] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 hkμ.le
  have e : C * ((k : ℝ) ^ μ)⁻¹ * (3 * m) * (k : ℝ) ^ μ =
      3 * C * m * (((k : ℝ) ^ μ)⁻¹ * (k : ℝ) ^ μ) := by ring
  rw [e, inv_mul_cancel₀ hkμ.ne', mul_one] at h4
  exact h4
/-- 完整 Rhin 假设的版本（`cycle_min_rhin_upTo` 取 K = S）。 -/
theorem cycle_min_rhin {C μ : ℝ} (hR : RhinBound C μ) {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hper : T^[k] n = n) (hmin : ∀ i < k, m ≤ T^[i] n) (hm : 1 ≤ m) :
    3 * C * m ≤ (oddCount k n : ℝ) * (k : ℝ) ^ μ :=
  cycle_min_rhin_upTo (hR.upTo k) hn hk le_rfl hper hmin hm


/-- 循环最小元素的对数上界，将 Rhin 型估计中的奇步数放宽至周期长度。 -/
theorem cycle_log_min_le_of_rhin_upTo {C μ : ℝ} {K : ℕ} (hC : 0 < C)
    (hRhin : RhinBoundUpTo C μ K)
    {n S : ℕ} (hn : 1 ≤ n) (hS : 1 ≤ S) (hSK : S ≤ K) (hper : T^[S] n = n)
    (hmin : ∀ t < S, n ≤ T^[t] n) :
    Real.logb 2 n ≤ (μ + 1) * Real.logb 2 S - Real.logb 2 (3 * C) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hRle : (oddCount S n : ℝ) ≤ S := by exact_mod_cast oddCount_le n S
  have hpow : 3 * C * (n : ℝ) ≤ (S : ℝ) ^ (μ + 1) := by
    calc
      _ ≤ oddCount S n * (S : ℝ) ^ μ := cycle_min_rhin_upTo hRhin hn hS hSK hper hmin hn
      _ ≤ (S : ℝ) * (S : ℝ) ^ μ := mul_le_mul_of_nonneg_right hRle (by positivity)
      _ = _ := by rw [Real.rpow_add hSr, Real.rpow_one, mul_comm]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
  rw [Real.logb_mul (by positivity) hnr.ne', Real.logb_rpow_eq_mul_logb_of_pos hSr] at hlog
  linarith only [hlog]
/-- 完整 Rhin 假设的版本（`cycle_log_min_le_of_rhin_upTo` 取 K = S）。 -/
theorem cycle_log_min_le_of_rhin {C μ : ℝ} (hC : 0 < C) (hRhin : RhinBound C μ)
    {n S : ℕ} (hn : 1 ≤ n) (hS : 1 ≤ S) (hper : T^[S] n = n)
    (hmin : ∀ t < S, n ≤ T^[t] n) :
    Real.logb 2 n ≤ (μ + 1) * Real.logb 2 S - Real.logb 2 (3 * C) :=
  cycle_log_min_le_of_rhin_upTo hC (hRhin.upTo S) hn hS le_rfl hper hmin


/-- **G2.F**：非平凡循环的最小元素有超多项式下界。
对每个 B，存在 J₀，使得最小元素为 n ≠ 1、奇数步数 j ≥ J₀ 的循环都满足 j^B < n。
注意：这里 k 不要求是最小周期，绕循环多圈会使 j 无界，所以它实际上排除了一切非平凡循环
（`G10.lean` 的 `eq_one_of_G2F`）。最小周期版见 `G10`。 -/
def G2F : Prop :=
  ∀ B : ℝ, ∃ J₀ : ℕ, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → T^[k] n = n → (∀ i < k, n ≤ T^[i] n) →
    n ≠ 1 → J₀ ≤ oddCount k n → (oddCount k n : ℝ) ^ B < n

/-- **Rhin + G2.F ⇒ 非平凡循环的奇数步数有界**：存在 J，使每个非平凡循环
（以最小元素 n 表示）的奇数步数 j < J。 -/
theorem bounded_j_of_rhin_G2F {C μ : ℝ} (hC : 0 < C) (hμ : 0 ≤ μ) (hR : RhinBound C μ)
    (hF : G2F) :
    ∃ J : ℕ, ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → T^[k] n = n → (∀ i < k, n ≤ T^[i] n) → n ≠ 1 →
      oddCount k n < J := by
  obtain ⟨J₀, hJ₀⟩ := hF (μ + 2)
  refine ⟨max J₀ (⌈(2 : ℝ) ^ μ / (3 * C)⌉₊ + 1), ?_⟩
  intro n k hn hk hper hmin hn1
  by_contra hge
  rw [not_lt, max_le_iff] at hge
  obtain ⟨hgeJ₀, hgeC⟩ := hge
  set x : ℝ := (oddCount k n : ℝ) with hx
  have hlen := cycle_len_le hn hper hmin hn
  have hx1 : (1 : ℝ) ≤ x := by
    have : 1 ≤ oddCount k n := by omega
    rw [hx]; exact_mod_cast this
  have hx0 : (0 : ℝ) < x := by linarith
  have hk2 : (k : ℝ) ≤ 2 * x := by rw [hx]; exact_mod_cast hlen
  have hkμ : (k : ℝ) ^ μ ≤ (2 * x) ^ μ := Real.rpow_le_rpow (by positivity) hk2 hμ
  have e1 : (2 * x) ^ μ = (2 : ℝ) ^ μ * x ^ μ := Real.mul_rpow (by norm_num) hx0.le
  have e2 : x ^ (μ + 2) = x ^ μ * x ^ 2 := by rw [Real.rpow_add hx0, Real.rpow_two]
  have hy : (0 : ℝ) < x ^ μ := Real.rpow_pos_of_pos hx0 μ
  have hF' : x ^ (μ + 2) < n := hJ₀ n k hn hk hper hmin hn1 hgeJ₀
  have h3 : 3 * C * n ≤ x * (k : ℝ) ^ μ := cycle_min_rhin hR hn hk hper hmin hn
  have key : (3 * C * x) * (x * x ^ μ) < (2 : ℝ) ^ μ * (x * x ^ μ) := by
    calc (3 * C * x) * (x * x ^ μ) = 3 * C * x ^ (μ + 2) := by rw [e2]; ring
      _ < 3 * C * n := by have := mul_lt_mul_of_pos_left hF' (by positivity : (0:ℝ) < 3 * C); linarith
      _ ≤ x * (k : ℝ) ^ μ := h3
      _ ≤ x * ((2 : ℝ) ^ μ * x ^ μ) := mul_le_mul_of_nonneg_left (hkμ.trans_eq e1) hx0.le
      _ = (2 : ℝ) ^ μ * (x * x ^ μ) := by ring
  have hlt : 3 * C * x < (2 : ℝ) ^ μ := lt_of_mul_lt_mul_right key (by positivity)
  have hceil : (2 : ℝ) ^ μ / (3 * C) < x := by
    have h1 := Nat.le_ceil ((2 : ℝ) ^ μ / (3 * C))
    have h2 : ((⌈(2 : ℝ) ^ μ / (3 * C)⌉₊ + 1 : ℕ) : ℝ) ≤ x := by rw [hx]; exact_mod_cast hgeC
    push_cast at h2
    linarith
  rw [div_lt_iff₀ (by positivity)] at hceil
  linarith

end Collatz
