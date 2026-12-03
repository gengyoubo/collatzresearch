import CollatzLean.OpenGoals

/-!
# G3.E：偶数步的统一正下密度

命题 G3.E：存在 δ > 0，使每个正整数轨道中偶数步的下密度都至少是 δ：

  ∃ δ > 0, ∀ n ≥ 1, liminf_{k→∞} (k − jₖ(n)) / k ≥ δ，

其中 jₖ(n) = `oddCount k n` 是前 k 步中奇数步的个数。下密度 ≥ δ 写成
「对每个 ε > 0，最终有 (δ − ε)·k ≤ k − jₖ」（`EvenLowerDensity`）。

按轨道是否有界拆成两部分：

* **有界部分（已证）**：`G3E_bounded`。有界轨道最终进入长 p、含 K 个奇数步的循环，
  由 `cycle_pow_lt` 有 3^K < 2^p，所以偶数步比例最终是 (p − K)/p > 1 − log₃2 ≈ 0.369。
  定理 `evenCount_lower_of_bounded` 给出更强的线性下界：
  存在 δ > 1 − log₃2 和常数 C，使 δ·k − C ≤ k − jₖ 对所有 k 成立。
* **发散部分（未证）**：`G3E_divergent`。对发散轨道，它等价于发散轨道的增长率
  与最大值 3/2 拉开距离，目前是开放问题。

已证明的关系：`G3E_of_divergent : G3E_divergent → G3E`，`G3E_of_G3 : G3 → G3E`。
-/

namespace Collatz

open Filter

/-! ## 奇数步计数的可加性与周期性 -/

/-- jₐ₊ᵦ(n) = jₐ(n) + jᵦ(Tᵃ(n))。 -/
theorem oddCount_add (a b n : ℕ) : oddCount (a + b) n = oddCount a n + oddCount b (T^[a] n) := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← add_assoc, oddCount, ih, oddCount, add_assoc, ← Function.iterate_add_apply,
      add_comm b a]

/-- 周期点：j_{q·p}(m) = q·jₚ(m)。 -/
theorem oddCount_mul_of_periodic {m p : ℕ} (hper : T^[p] m = m) (q : ℕ) :
    oddCount (q * p) m = q * oddCount p m := by
  induction q with
  | zero => simp [oddCount]
  | succ q ih =>
    have hq : T^[q * p] m = m := by
      have h : Function.IsPeriodicPt T p m := hper
      simpa [mul_comm] using (h.mul_const q).eq
    rw [Nat.succ_mul, oddCount_add, ih, hq, Nat.succ_mul]

/-- 进入周期 p 的轨道：p·jₖ(n) ≤ K·k + p·(i + p)，K = jₚ(Tⁱ(n))。 -/
theorem oddCount_mul_le_of_eventually_periodic {n i p : ℕ} (hp : 1 ≤ p)
    (hper : T^[p] (T^[i] n) = T^[i] n) (k : ℕ) :
    p * oddCount k n ≤ oddCount p (T^[i] n) * k + p * (i + p) := by
  set m := T^[i] n
  set K := oddCount p m
  rcases lt_or_ge k i with hk | hk
  · have := oddCount_le n k
    nlinarith [Nat.zero_le (K * k)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hd : d = (d / p) * p + d % p := (Nat.div_add_mod' d p).symm
    have hr : d % p < p := Nat.mod_lt d (by omega)
    have hqp : T^[(d / p) * p] m = m := by
      have h : Function.IsPeriodicPt T p m := hper
      simpa [mul_comm] using (h.mul_const (d / p)).eq
    have hsplit : oddCount (i + d) n = oddCount i n + (d / p) * K + oddCount (d % p) m := by
      rw [oddCount_add]
      conv_lhs => rw [hd]
      rw [oddCount_add, oddCount_mul_of_periodic hper, hqp]
      ring
    have h1 := oddCount_le n i
    have h2 := oddCount_le m (d % p)
    have h3 : p * ((d / p) * K) ≤ K * (i + d) := by
      have : p * (d / p) ≤ d := Nat.mul_div_le d p
      nlinarith [Nat.zero_le K, Nat.zero_le i]
    rw [hsplit]
    nlinarith

/-! ## 有界轨道的偶数步下界 -/

theorem logb_three_two_lt_one : Real.logb 3 2 < 1 := by
  rw [← Real.logb_self_eq_one (b := 3) (by norm_num)]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- **有界轨道**：存在 δ > 1 − log₃2 和常数 C，使 δ·k − C ≤ k − jₖ(n) 对所有 k 成立。 -/
theorem evenCount_lower_of_bounded {n B : ℕ} (hn : 1 ≤ n) (hB : ∀ k, T^[k] n ≤ B) :
    ∃ δ : ℝ, 1 - Real.logb 3 2 < δ ∧ ∃ C : ℝ, ∀ k : ℕ,
      δ * k - C ≤ (k : ℝ) - oddCount k n := by
  obtain ⟨i, p, hp, hper⟩ := bounded_has_periodic hB
  set K := oddCount p (T^[i] n)
  have hlt : 3 ^ K < 2 ^ p := cycle_pow_lt (T_iter_pos hn i) hp hper
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  -- K·log 3 < p·log 2，即 K/p < log₃2
  have hKp : (K : ℝ) / p < Real.logb 3 2 := by
    have h : ((3 : ℝ) ^ K) < (2 : ℝ) ^ p := by exact_mod_cast hlt
    have hl := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at hl
    rw [Real.logb, div_lt_div_iff₀ hp' (Real.log_pos (by norm_num))]
    linarith
  refine ⟨1 - K / p, by linarith, (i + p : ℝ), fun k => ?_⟩
  have hb := oddCount_mul_le_of_eventually_periodic hp hper k
  have hb' : (p : ℝ) * oddCount k n ≤ K * k + p * (i + p) := by exact_mod_cast hb
  have : (oddCount k n : ℝ) ≤ K / p * k + (i + p) := by
    rw [div_mul_eq_mul_div, div_add' _ _ _ hp'.ne', le_div_iff₀ hp']
    linarith
  linarith

/-! ## G3.E 的陈述与拆分 -/

/-- 轨道 n 的偶数步下密度至少为 δ：对每个 ε > 0，最终 (δ − ε)·k ≤ k − jₖ(n)。 -/
def EvenLowerDensity (δ : ℝ) (n : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ k : ℕ in atTop, (δ - ε) * k ≤ (k : ℝ) - oddCount k n

theorem EvenLowerDensity.mono {δ δ' : ℝ} {n : ℕ} (h : EvenLowerDensity δ n) (hδ : δ' ≤ δ) :
    EvenLowerDensity δ' n := fun ε hε =>
  (h ε hε).mono fun k hk => le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) hk

/-- 线性下界 δ·k − C ≤ k − jₖ 推出下密度 ≥ δ。 -/
theorem evenLowerDensity_of_linear {δ C : ℝ} {n : ℕ}
    (h : ∀ k : ℕ, δ * k - C ≤ (k : ℝ) - oddCount k n) : EvenLowerDensity δ n := by
  intro ε hε
  filter_upwards [eventually_ge_atTop ⌈C / ε⌉₊] with k hk
  have hk' : C / ε ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have : C ≤ ε * k := by rwa [div_le_iff₀ hε, mul_comm] at hk'
  linarith [h k]

/-- 有界轨道的偶数步下密度 ≥ 1 − log₃2。 -/
theorem evenLowerDensity_of_bounded {n B : ℕ} (hn : 1 ≤ n) (hB : ∀ k, T^[k] n ≤ B) :
    EvenLowerDensity (1 - Real.logb 3 2) n := by
  obtain ⟨δ, hδ, C, hC⟩ := evenCount_lower_of_bounded hn hB
  exact (evenLowerDensity_of_linear hC).mono hδ.le

/-- **G3.E**：所有正整数轨道的偶数步有统一的正下密度。（未证） -/
def G3E : Prop := ∃ δ > 0, ∀ n, 1 ≤ n → EvenLowerDensity δ n

/-- G3.E 的有界部分。 -/
def G3E_bounded : Prop :=
  ∃ δ > 0, ∀ n, 1 ≤ n → (∃ B, ∀ k, T^[k] n ≤ B) → EvenLowerDensity δ n

/-- G3.E 的发散部分。（未证，开放问题） -/
def G3E_divergent : Prop :=
  ∃ δ > 0, ∀ n, 1 ≤ n → (¬ ∃ B, ∀ k, T^[k] n ≤ B) → EvenLowerDensity δ n

/-- **有界部分成立**，取 δ = 1 − log₃2。 -/
theorem g3E_bounded : G3E_bounded :=
  ⟨1 - Real.logb 3 2, by linarith [logb_three_two_lt_one],
    fun _ hn ⟨_, hB⟩ => evenLowerDensity_of_bounded hn hB⟩

/-- 发散部分 ⇒ G3.E：两部分取较小的 δ。 -/
theorem G3E_of_divergent : G3E_divergent → G3E := by
  rintro ⟨δ, hδ, h⟩
  refine ⟨min δ (1 - Real.logb 3 2), lt_min hδ (by linarith [logb_three_two_lt_one]),
    fun n hn => ?_⟩
  by_cases hb : ∃ B, ∀ k, T^[k] n ≤ B
  · obtain ⟨B, hB⟩ := hb
    exact (evenLowerDensity_of_bounded hn hB).mono (min_le_right _ _)
  · exact (h n hn hb).mono (min_le_left _ _)

/-- G3 ⇒ G3.E：没有发散轨道时，发散部分自动成立。 -/
theorem G3E_of_G3 : G3 → G3E := fun h3 =>
  G3E_of_divergent ⟨1, one_pos, fun n hn hb => absurd (h3 n hn) hb⟩

end Collatz
