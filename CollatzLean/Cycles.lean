import CollatzLean.Structure

/-!
# 第 4、5 节：反例的两种形态、峰值

* 命题 4.1：轨道有界 ⇒ 最终进入循环（鸽笼原理）。由此「无非平凡循环 ∧ 无发散轨道 ⇔ 猜想」。
* 命题 4.2（循环方程）：若 Tᵏ(n) = n，则 (2ᵏ − 3ʲ)·n = c。
* 推论：任何循环都满足 3ʲ < 2ᵏ。
* 命题 5.1：2ⁱ·(Tⁱ(n) + 1) ≤ 3ⁱ·(n + 1)。
-/

namespace Collatz

/-- 「不存在非平凡循环」：T 的周期点只有 1、2。 -/
def NoNontrivialCycle : Prop :=
  ∀ n k, 1 ≤ n → 1 ≤ k → T^[k] n = n → n = 1 ∨ n = 2

/-- 「不存在发散轨道」：每个正整数的 T-轨道有界。 -/
def NoDivergentOrbit : Prop :=
  ∀ n, 1 ≤ n → ∃ B, ∀ k, T^[k] n ≤ B

/-- 命题 4.1（有界部分）：有界轨道必在某处重复，得到一个周期点。 -/
theorem bounded_has_periodic {n B : ℕ} (hB : ∀ k, T^[k] n ≤ B) :
    ∃ i p, 1 ≤ p ∧ T^[p] (T^[i] n) = T^[i] n := by
  have hc : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by simp
  obtain ⟨x, -, y, -, hxy, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc (f := fun i => T^[i] n)
      (fun i _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hB i)))
  have hf' : T^[x] n = T^[y] n := hf
  rcases Nat.lt_or_gt_of_ne hxy with h | h
  · refine ⟨x, y - x, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, ← hf']
  · refine ⟨y, x - y, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hf']

/-- 无非平凡循环 ∧ 无发散轨道 ⇔ 猜想（T 版本）。 -/
theorem noCycle_and_noDiv_iff :
    NoNontrivialCycle ∧ NoDivergentOrbit ↔ ∀ n, 1 ≤ n → TReachesOne n := by
  constructor
  · rintro ⟨hc, hd⟩ n hn
    obtain ⟨B, hB⟩ := hd n hn
    obtain ⟨i, p, hp, hper⟩ := bounded_has_periodic hB
    rcases hc _ p (T_iter_pos hn i) hp hper with h1 | h2
    · exact ⟨i, h1⟩
    · exact ⟨i + 1, by rw [Function.iterate_succ_apply', h2, T_two]⟩
  · intro h
    constructor
    · intro n k hn hk hper
      obtain ⟨k', hk'⟩ := h n hn
      have hper' : Function.IsPeriodicPt T k n := hper
      have hmul : T^[k * k'] n = n := (hper'.mul_const k').eq
      have hle : k' ≤ k * k' := Nat.le_mul_of_pos_left k' hk
      rcases T_iter_of_reach hk' (k * k') hle with h1 | h1 <;> rw [hmul] at h1
      · exact Or.inl h1
      · exact Or.inr h1
    · intro n hn
      obtain ⟨k', hk'⟩ := h n hn
      refine ⟨(Finset.range (k' + 1)).sup (fun i => T^[i] n) + 2, fun k => ?_⟩
      rcases le_or_gt k k' with hle | hgt
      · have : T^[k] n ≤ (Finset.range (k' + 1)).sup (fun i => T^[i] n) :=
          Finset.le_sup (f := fun i => T^[i] n) (Finset.mem_range.2 (by omega))
        omega
      · rcases T_iter_of_reach hk' k hgt.le with h1 | h1 <;> omega

/-- 无非平凡循环 ∧ 无发散轨道 ⇔ 考拉兹猜想。 -/
theorem noCycle_and_noDiv_iff_conjecture :
    NoNontrivialCycle ∧ NoDivergentOrbit ↔ CollatzConjecture := by
  rw [noCycle_and_noDiv_iff]
  exact forall_congr' fun n => imp_congr_right fun _ => (reachesOne_iff_T n).symm

/-- 命题 4.2（循环方程）：若 Tᵏ(n) = n，j = jₖ，则 (2ᵏ − 3ʲ)·n = c（在 ℤ 中）。 -/
theorem cycle_equation {n k : ℕ} (h : T^[k] n = n) :
    ((2 : ℤ) ^ k - 3 ^ oddCount k n) * n = rem k n := by
  have e := k_step n k
  rw [h] at e
  have e' : ((2 ^ k * n : ℕ) : ℤ) = ((3 ^ oddCount k n * n + rem k n : ℕ) : ℤ) := by rw [e]
  push_cast at e'
  linarith

/-- 循环方程的整除形式：D = 2ᵏ − 3ʲ 整除 c（Böhm–Sontacchi 方向之一）。 -/
theorem cycle_dvd {n k : ℕ} (h : T^[k] n = n) :
    ((2 : ℤ) ^ k - 3 ^ oddCount k n) ∣ rem k n :=
  ⟨n, (cycle_equation h).symm⟩

/-- 任何长度 k ≥ 1 的正整数循环都满足 3ʲ < 2ᵏ。 -/
theorem cycle_pow_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (h : T^[k] n = n) :
    3 ^ oddCount k n < 2 ^ k := by
  have e := k_step n k
  rw [h] at e
  by_contra hge
  rw [not_lt] at hge
  -- 2ᵏ·n = 3ʲ·n + c ≥ 2ᵏ·n + c，故 c = 0 且 3ʲ = 2ᵏ，不可能（k ≥ 1 时 2ᵏ 偶、3ʲ 奇）
  have h1 : 2 ^ k * n ≤ 3 ^ oddCount k n * n := Nat.mul_le_mul_right n hge
  have heq : 3 ^ oddCount k n = 2 ^ k := by
    have : 3 ^ oddCount k n * n ≤ 2 ^ k * n := by omega
    exact le_antisymm (Nat.le_of_mul_le_mul_right this hn) hge
  have h2 : 2 ∣ 3 ^ oddCount k n := by
    rw [heq]; exact dvd_pow_self 2 (by omega)
  have : ¬ 2 ∣ 3 ^ oddCount k n := by
    rw [Nat.two_dvd_ne_zero, Nat.pow_mod]; norm_num
  exact this h2

/-- 任何长度 k ≥ 1 的正整数循环都至少有一步从偶数出发，即 j < k。 -/
theorem cycle_oddCount_lt {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (h : T^[k] n = n) :
    oddCount k n < k := by
  have hpow := cycle_pow_lt hn hk h
  refine lt_of_le_of_ne (oddCount_le n k) ?_
  intro hcount
  rw [hcount] at hpow
  exact (not_lt_of_ge (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)) hpow

/-! ## 命题 5.1：有限步上界 -/

theorem two_mul_T_succ_le (x : ℕ) : 2 * (T x + 1) ≤ 3 * (x + 1) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [T_of_even h]; omega
  · rw [T_of_odd h]; omega

/-- 命题 5.1：Tⁱ(n) + 1 ≤ (3/2)ⁱ·(n + 1)，写成整数形式 2ⁱ·(Tⁱ(n)+1) ≤ 3ⁱ·(n+1)。 -/
theorem prop_5_1 (n i : ℕ) : 2 ^ i * (T^[i] n + 1) ≤ 3 ^ i * (n + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    calc 2 ^ i * 2 * (T (T^[i] n) + 1) = 2 ^ i * (2 * (T (T^[i] n) + 1)) := by ring
      _ ≤ 2 ^ i * (3 * (T^[i] n + 1)) := Nat.mul_le_mul_left _ (two_mul_T_succ_le _)
      _ = 3 * (2 ^ i * (T^[i] n + 1)) := by ring
      _ ≤ 3 * (3 ^ i * (n + 1)) := Nat.mul_le_mul_left _ ih
      _ = 3 ^ i * 3 * (n + 1) := by ring

end Collatz
