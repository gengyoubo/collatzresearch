import CollatzLean.MultiPeak

/-!
# G2.B.3d.4e 以后：三进赋值转移的五个命题（前四个已证，第五个待证）

这里把多峰循环 `PeakCycle m` 上关于三进赋值的五个新目标写成 Lean 命题（`def … : Prop`）。
前四个已经证明（定理名见下表）；第五个 `HeightValuationCoupling` 只陈述、**没有被证明**。
文件里没有 `sorry`，也没有公理。

## 记号
* vᵢ = v₃(uᵢ)（`v3u`），uᵢ = (nᵢ + 1)/2^{aᵢ}；
* wᵢ = v₃(2^{bᵢ} − 1)（`v3w`）：bᵢ 奇时为 0，bᵢ 偶时为 1 + v₃(bᵢ)；
* kᵢ = aᵢ + vᵢ = v₃(3^{aᵢ}uᵢ)（`headVal`）。

已证（`MultiPeak.lean`）：v_{i+1} = v₃(3^{aᵢ}uᵢ + 2^{bᵢ} − 1) ≥ min(kᵢ, wᵢ)，且 kᵢ ≠ wᵢ 时取等。
所以只有**等值情形** kᵢ = wᵢ（`IsTie`）时 v_{i+1} 可能更大；更大的那种叫**深层抵消**（`IsDeep`）。
等值情形必须 bᵢ 为偶数（wᵢ ≥ kᵢ ≥ aᵢ ≥ 1）。

## 五个命题

| 定理名 | 命题 | 内容 | 状态 |
|---|---|---|---|
| `v3_cancellation_unit_iff` | `V3CancellationUnitIff` | 等值情形下，深层抵消 ⇔ unit(uᵢ) + bᵢ/(2·3^{v₃(bᵢ)}) ≡ 0 (mod 3) | 已证（用升幂引理下一项 `four_pow_three_pow_mul`） |
| `descent_exponent_modEq` | `DescentExponentModEq` | 3ᵏ ∣ u_{i+1} ⇔ 2^{bᵢ} + 3^{aᵢ}uᵢ ≡ 1 (mod 3ᵏ)；同一剩余类的峰，bᵢ 模 2·3^{k−1} 唯一 | 已证（2 模 3ᵏ 的阶，`modEq_of_two_pow_modEq`） |
| `cancellation_depth_count` | `CancellationDepthCount` | Σ_{深层 i}(aᵢ + 1) ≤ Σᵢ (vᵢ − v_{i+1})⁺ | 已证 |
| `valuation_transition_balance` | `ValuationTransitionBalance` | 赋值升降相抵；Σ v_{i+1} = Σ min(kᵢ, wᵢ) + Σ 超出量，超出只在等值情形 | 已证 |
| `height_valuation_coupling` | `HeightValuationCoupling` | 峰底的 {2,3}-光滑部分 2^{aᵢ}3^{vᵢ} 有随 R 增长的下界 | 未证（核心难题） |

前四个只用三进赋值演算。数值上（`g3_1/multipeak_valuation_check.py`，3000 个随机串的有理循环、
38 402 个峰，其中等值 2777 次、深层抵消 324 次）全部成立。注意：它们对**任何**串的有理循环都成立
（D 与 6 互素，见 `g3_1/README.md` 第 25 节），所以单独不能导出矛盾。

第五个是唯一可能导出矛盾的。经 `lam_lt_u_v3`（Λ < Σ 1/(2^{aᵢ}3^{vᵢ} − 1)）和 `Logs23` 的下界，
B(R) 足够大（例如 R < qBr′ 时 B(R) ≥ 2·10¹⁰¹·R）就排除所有循环，做法同 `no_peak_cycle_of_sum_le`。
但所有 bᵢ 为奇数时 vᵢ = 0（`three_dvd_u_iff`），它退化成"所有上升段 aᵢ ≥ log₂ B(R)"，
即 G2.B.2 的长上升段判据，所以这一类循环必须用三进以外的信息处理。
-/

namespace Collatz

/-! ## 辅助引理：升幂引理的下一项、2 模 3ᵏ 的阶 -/

/-- 4ᵗ = 1 + 3t + 9q。 -/
theorem four_pow_eq (t : ℕ) : ∃ q : ℤ, (4 : ℤ) ^ t = 1 + 3 * t + 9 * q := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨t + 4 * q, by rw [pow_succ, hq]; push_cast; ring⟩

/-- **升幂引理的下一项**：4^{3ˢt} = 1 + 3^{s+1}t + 3^{s+2}q。
特别地 (2^{2·3ˢt} − 1)/3^{s+1} ≡ t (mod 3)。 -/
theorem four_pow_three_pow_mul (s t : ℕ) :
    ∃ q : ℤ, (4 : ℤ) ^ (3 ^ s * t) = 1 + 3 ^ s * 3 * t + 3 ^ s * 9 * q := by
  induction s with
  | zero =>
    obtain ⟨q, hq⟩ := four_pow_eq t
    exact ⟨q, by rw [show 3 ^ 0 * t = t by simp, hq]; ring⟩
  | succ s ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q + 3 ^ s * (t + 3 * q) ^ 2 + (3 ^ s) ^ 2 * (t + 3 * q) ^ 3, ?_⟩
    rw [show 3 ^ (s + 1) * t = 3 ^ s * t * 3 by ring, pow_mul, hq]
    ring

/-- 2 模 3ᵏ 的阶是 2·3^{k−1}：x ≤ y 且 2ˣ ≡ 2ʸ (mod 3ᵏ) ⇒ x ≡ y (mod 2·3^{k−1})。 -/
theorem modEq_of_two_pow_modEq_of_le {x y k : ℕ} (hk : 1 ≤ k) (hxy : x ≤ y)
    (h : 2 ^ x ≡ 2 ^ y [MOD 3 ^ k]) : x ≡ y [MOD 2 * 3 ^ (k - 1)] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Nat.ModEq.refl x
  rw [pow_add] at h
  have h' : 1 ≡ 2 ^ d [MOD 3 ^ k] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow k x (by decide : Nat.Coprime 3 2))
      (by rwa [mul_one])
  have h3 : 3 ^ k ∣ 2 ^ d - 1 := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 h'
  obtain ⟨h2, h3'⟩ := (three_pow_dvd_two_pow_sub_one_iff hd.ne' hk).1 h3
  have hdvd : 2 * 3 ^ (k - 1) ∣ d :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)) h2 h3'
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right x d)).2 (by rwa [Nat.add_sub_cancel_left])

theorem modEq_of_two_pow_modEq {x y k : ℕ} (hk : 1 ≤ k) (h : 2 ^ x ≡ 2 ^ y [MOD 3 ^ k]) :
    x ≡ y [MOD 2 * 3 ^ (k - 1)] := by
  rcases Nat.le_total x y with hle | hle
  · exact modEq_of_two_pow_modEq_of_le hk hle h
  · exact (modEq_of_two_pow_modEq_of_le hk hle h.symm).symm

namespace PeakCycle

variable {m : ℕ} [NeZero m]

/-- vᵢ = v₃(uᵢ)。 -/
noncomputable def v3u (c : PeakCycle m) (i : Fin m) : ℕ := multiplicity 3 (c.u i)

/-- wᵢ = v₃(2^{bᵢ} − 1)。 -/
noncomputable def v3w (c : PeakCycle m) (i : Fin m) : ℕ := multiplicity 3 (2 ^ c.b i - 1)

/-- kᵢ = aᵢ + vᵢ，即 v₃(3^{aᵢ}uᵢ)（`v3_head`）。 -/
noncomputable def headVal (c : PeakCycle m) (i : Fin m) : ℕ := c.a i + c.v3u i

/-- 等值情形：kᵢ = wᵢ。 -/
def IsTie (c : PeakCycle m) (i : Fin m) : Prop := c.headVal i = c.v3w i

/-- 深层抵消：等值情形下 v_{i+1} > kᵢ。 -/
def IsDeep (c : PeakCycle m) (i : Fin m) : Prop :=
  c.headVal i = c.v3w i ∧ c.headVal i < c.v3u (i + 1)

/-- **命题 1**（计划定理 `v3_cancellation_unit_iff`）：等值情形下，深层抵消当且仅当
两个三进单位之和被 3 整除。uᵢ 的单位部分是 uᵢ/3^{vᵢ}；2^{bᵢ} − 1 的单位部分模 3 等于
bᵢ/(2·3^{v₃(bᵢ)})（升幂引理的下一项）。 -/
def V3CancellationUnitIff (c : PeakCycle m) : Prop :=
  ∀ i, c.IsTie i →
    (c.headVal i < c.v3u (i + 1) ↔
      3 ∣ c.u i / 3 ^ c.v3u i + c.b i / (2 * 3 ^ multiplicity 3 (c.b i)))

/-- **命题 2**（计划定理 `descent_exponent_modEq`）：u_{i+1} 的高三进赋值对应下降指数的剩余类。
(a) 3ᵏ ∣ u_{i+1} ⇔ 2^{bᵢ} + 3^{aᵢ}uᵢ ≡ 1 (mod 3ᵏ)（由耦合方程，2 是 3-进单位）；
(b) 2 是模 3ᵏ 的原根（阶 2·3^{k−1}），所以 3^{aᵢ}uᵢ 模 3ᵏ 相同、且 3ᵏ 都整除下一个 u 的两个峰，
其下降指数模 2·3^{k−1} 相同。aᵢ ≥ k 时 (a) 退化成 `three_pow_dvd_two_pow_sub_one_iff`。 -/
def DescentExponentModEq (c : PeakCycle m) : Prop :=
  (∀ (i : Fin m) (k : ℕ), 3 ^ k ∣ c.u (i + 1) ↔ 2 ^ c.b i + 3 ^ c.a i * c.u i ≡ 1 [MOD 3 ^ k]) ∧
  (∀ (i j : Fin m) (k : ℕ), 1 ≤ k → 3 ^ k ∣ c.u (i + 1) → 3 ^ k ∣ c.u (j + 1) →
    3 ^ c.a i * c.u i ≡ 3 ^ c.a j * c.u j [MOD 3 ^ k] → c.b i ≡ c.b j [MOD 2 * 3 ^ (k - 1)])

/-- **命题 3**（计划定理 `cancellation_depth_count`）：每次深层抵消让赋值至少升 aᵢ + 1，
而一圈下来升降相抵，所以深层抵消的总代价不超过赋值下降的总量。 -/
def CancellationDepthCount (c : PeakCycle m) : Prop :=
  ∑ i ∈ Finset.univ.filter (fun i => c.headVal i = c.v3w i ∧ c.headVal i < c.v3u (i + 1)),
      (c.a i + 1) ≤
    ∑ i, (c.v3u i - c.v3u (i + 1))

/-- **命题 4**（计划定理 `valuation_transition_balance`）：整个周期的赋值变化平衡。
(a) 上升总量 = 下降总量；
(b) Σ v_{i+1} = Σ min(kᵢ, wᵢ) + Σ (v_{i+1} − min(kᵢ, wᵢ))（减法是精确的，由 `v3_u_succ_ge_min`）；
(c) 超出量为正只在等值情形出现（由 `v3_u_succ_eq_min`）。 -/
def ValuationTransitionBalance (c : PeakCycle m) : Prop :=
  (∑ i, (c.v3u (i + 1) - c.v3u i) = ∑ i, (c.v3u i - c.v3u (i + 1))) ∧
  (∑ i, c.v3u (i + 1) =
    ∑ i, min (c.headVal i) (c.v3w i) + ∑ i, (c.v3u (i + 1) - min (c.headVal i) (c.v3w i))) ∧
  (∀ i, min (c.headVal i) (c.v3w i) < c.v3u (i + 1) → c.IsTie i)

/-! ## 命题 4 的证明 -/

/-- 一圈下来：赋值上升总量 = 下降总量。 -/
theorem sum_rise_eq_sum_drop (c : PeakCycle m) :
    ∑ i, (c.v3u (i + 1) - c.v3u i) = ∑ i, (c.v3u i - c.v3u (i + 1)) := by
  have hshift : ∑ i, c.v3u (i + 1) = ∑ i, c.v3u i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin m)) _ _ (fun _ => rfl)
  have h1 : ∑ i, (c.v3u (i + 1) - c.v3u i) + ∑ i, c.v3u i =
      ∑ i, (c.v3u i - c.v3u (i + 1)) + ∑ i, c.v3u (i + 1) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by omega
  rw [hshift] at h1
  omega

/-- **命题 4（已证）**：整个周期的赋值变化平衡。 -/
theorem valuation_transition_balance (c : PeakCycle m) : c.ValuationTransitionBalance := by
  refine And.intro c.sum_rise_eq_sum_drop (And.intro ?_ ?_)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : min (c.headVal i) (c.v3w i) ≤ c.v3u (i + 1) := c.v3_u_succ_ge_min i
    omega
  · intro i h
    by_contra hne
    exact h.ne' (c.v3_u_succ_eq_min i hne)

/-! ## 命题 3 的证明 -/

/-- **命题 3（已证）**：深层抵消的总代价不超过赋值下降总量。 -/
theorem cancellation_depth_count (c : PeakCycle m) : c.CancellationDepthCount := by
  show ∑ i ∈ Finset.univ.filter (fun i => c.headVal i = c.v3w i ∧ c.headVal i < c.v3u (i + 1)),
      (c.a i + 1) ≤ ∑ i, (c.v3u i - c.v3u (i + 1))
  rw [← c.sum_rise_eq_sum_drop]
  calc _ ≤ ∑ i ∈ Finset.univ.filter
          (fun i => c.headVal i = c.v3w i ∧ c.headVal i < c.v3u (i + 1)),
          (c.v3u (i + 1) - c.v3u i) := by
        apply Finset.sum_le_sum
        intro i hi
        have h : c.a i + c.v3u i < c.v3u (i + 1) := (Finset.mem_filter.1 hi).2.2
        omega
    _ ≤ ∑ i, (c.v3u (i + 1) - c.v3u i) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-! ## 命题 2 的证明 -/

/-- 3ᵏ ∣ u_{i+1} ⇔ 2^{bᵢ} + 3^{aᵢ}uᵢ ≡ 1 (mod 3ᵏ)。 -/
theorem three_pow_dvd_u_succ_iff (c : PeakCycle m) (i : Fin m) (k : ℕ) :
    3 ^ k ∣ c.u (i + 1) ↔ 2 ^ c.b i + 3 ^ c.a i * c.u i ≡ 1 [MOD 3 ^ k] := by
  have hc := c.coupled i
  have key : 2 ^ c.b i + 3 ^ c.a i * c.u i - 1 = 2 ^ (c.a (i + 1) + c.b i) * c.u (i + 1) := by
    generalize 2 ^ (c.a (i + 1) + c.b i) * c.u (i + 1) = Z at hc ⊢
    generalize 3 ^ c.a i * c.u i = X at hc ⊢
    generalize 2 ^ c.b i = Y at hc ⊢
    omega
  have h1 : 1 ≤ 2 ^ c.b i + 3 ^ c.a i * c.u i := by
    have := Nat.one_le_two_pow (n := c.b i)
    omega
  have hcop : Nat.Coprime (3 ^ k) (2 ^ (c.a (i + 1) + c.b i)) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h1, key, hcop.dvd_mul_left]

/-- **命题 2（已证）**：高赋值对应下降指数剩余类。 -/
theorem descent_exponent_modEq (c : PeakCycle m) : c.DescentExponentModEq := by
  refine And.intro (fun i k => c.three_pow_dvd_u_succ_iff i k) ?_
  intro i j k hk hi hj hX
  have h1 := (c.three_pow_dvd_u_succ_iff i k).1 hi
  have h2 := (c.three_pow_dvd_u_succ_iff j k).1 hj
  have h : 2 ^ c.b i ≡ 2 ^ c.b j [MOD 3 ^ k] :=
    Nat.ModEq.add_right_cancel' (3 ^ c.a j * c.u j)
      ((Nat.ModEq.add_left (2 ^ c.b i) hX.symm).trans (h1.trans h2.symm))
  exact modEq_of_two_pow_modEq hk h

/-! ## 命题 1 的证明 -/

/-- **命题 1（已证）**：等值情形下，深层抵消 ⇔ unit(uᵢ) + bᵢ/(2·3^{v₃(bᵢ)}) ≡ 0 (mod 3)。

证明：记 s = v₃(bᵢ)，bᵢ = 2·3ˢT，uᵢ = 3^{vᵢ}U。等值 aᵢ + vᵢ = wᵢ 迫使 bᵢ 为偶数，
wᵢ = s + 1；由升幂引理的下一项 2^{bᵢ} = 4^{3ˢT} = 1 + 3^{s+1}T + 3^{s+2}q，所以
2^{a_{i+1}+bᵢ}u_{i+1} = 3^{aᵢ}uᵢ + 2^{bᵢ} − 1 = 3^{s+1}(U + T + 3q)，
从而 v₃(u_{i+1}) > s + 1 ⇔ 3 ∣ U + T。 -/
theorem v3_cancellation_unit_iff (c : PeakCycle m) : c.V3CancellationUnitIff := by
  intro i htie
  have ha := c.ha i
  have hb := c.hb i
  have htie' : c.a i + multiplicity 3 (c.u i) = multiplicity 3 (2 ^ c.b i - 1) := htie
  -- bᵢ 是偶数
  have heven : 2 ∣ c.b i := by
    rcases Nat.mod_two_eq_zero_or_one (c.b i) with he | ho
    · exact Nat.dvd_of_mod_eq_zero he
    · rw [v3_two_pow_sub_one_odd ho] at htie'
      omega
  have hw := v3_two_pow_sub_one_even (by omega : c.b i ≠ 0) heven
  have hv : c.a i + c.v3u i = multiplicity 3 (c.b i) + 1 := by
    have h : c.a i + c.v3u i = multiplicity 3 (2 ^ c.b i - 1) := htie'
    omega
  -- uᵢ = 3^{vᵢ}·U，bᵢ = 2·3ˢ·T
  have hU : 3 ^ c.v3u i * (c.u i / 3 ^ c.v3u i) = c.u i :=
    Nat.mul_div_cancel' (pow_multiplicity_dvd 3 (c.u i))
  have hbT : 2 * 3 ^ multiplicity 3 (c.b i) * (c.b i / (2 * 3 ^ multiplicity 3 (c.b i))) =
      c.b i :=
    Nat.mul_div_cancel' (Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 2 3)) heven (pow_multiplicity_dvd 3 (c.b i)))
  -- 整数形式的耦合方程
  have hc : ((3 ^ c.a i * c.u i + 2 ^ c.b i : ℕ) : ℤ) =
      ((2 ^ (c.a (i + 1) + c.b i) * c.u (i + 1) + 1 : ℕ) : ℤ) := by rw [c.coupled i]
  push_cast at hc
  have hu' : c.u (i + 1) ≠ 0 := by have := c.u_pos (i + 1); omega
  have hhead : c.headVal i = multiplicity 3 (c.b i) + 1 := hv
  have hsucc : c.v3u (i + 1) = multiplicity 3 (c.u (i + 1)) := rfl
  rw [hhead, hsucc]
  generalize c.u i / 3 ^ c.v3u i = U at hU ⊢
  generalize c.b i / (2 * 3 ^ multiplicity 3 (c.b i)) = T at hbT ⊢
  generalize multiplicity 3 (c.b i) = s at hbT hv ⊢
  have hcop : Nat.Coprime (3 ^ (s + 1 + 1)) (2 ^ (c.a (i + 1) + c.b i)) :=
    Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)
  -- 2^{bᵢ} = 4^{3ˢT}
  have h2b : (2 : ℤ) ^ c.b i = 4 ^ (3 ^ s * T) := by
    rw [← hbT, mul_assoc, pow_mul (2 : ℤ) 2]
    norm_num
  have hUz : (3 : ℤ) ^ c.v3u i * U = c.u i := by exact_mod_cast hU
  have h3 : (3 : ℤ) ^ c.a i * 3 ^ c.v3u i = 3 ^ (s + 1) := by rw [← pow_add, hv]
  obtain ⟨q, hq⟩ := four_pow_three_pow_mul s T
  have hz : (2 : ℤ) ^ (c.a (i + 1) + c.b i) * c.u (i + 1) =
      3 ^ (s + 1) * ((U : ℤ) + T + 3 * q) := by
    linear_combination -hc - (3 : ℤ) ^ c.a i * hUz + (U : ℤ) * h3 + h2b + hq
  calc s + 1 < multiplicity 3 (c.u (i + 1))
      ↔ 3 ^ (s + 1 + 1) ∣ c.u (i + 1) := by
        rw [multiplicity_dvd_iff_le (p := 3) hu']
        constructor <;> intro h <;> omega
    _ ↔ 3 ^ (s + 1 + 1) ∣ 2 ^ (c.a (i + 1) + c.b i) * c.u (i + 1) := hcop.dvd_mul_left.symm
    _ ↔ (3 : ℤ) ^ (s + 1 + 1) ∣ (2 : ℤ) ^ (c.a (i + 1) + c.b i) * c.u (i + 1) := by norm_cast
    _ ↔ (3 : ℤ) ^ (s + 1) * 3 ∣ (3 : ℤ) ^ (s + 1) * ((U : ℤ) + T + 3 * q) := by
        rw [hz, pow_succ (3 : ℤ) (s + 1)]
    _ ↔ (3 : ℤ) ∣ (U : ℤ) + T + 3 * q := mul_dvd_mul_iff_left (pow_ne_zero _ (by norm_num))
    _ ↔ (3 : ℤ) ∣ (U : ℤ) + T := dvd_add_left (dvd_mul_right 3 q)
    _ ↔ 3 ∣ U + T := by norm_cast

end PeakCycle

/-- **命题 5（核心难题）**（计划定理 `height_valuation_coupling`）：实数高度与赋值的耦合。
对每个多峰循环的每个峰，峰底 nᵢ + 1 = 2^{aᵢ}·3^{vᵢ}·u′ᵢ 的 {2,3}-光滑部分至少是 B(R)。
取 B 足够大即可经 `lam_lt_u_v3` 排除所有循环；但所有 bᵢ 为奇数时它等价于长上升段判据，
见文件头的说明。 -/
def HeightValuationCoupling (B : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (c : PeakCycle m) (i : Fin m),
    B c.R ≤ (2 : ℝ) ^ c.a i * (3 : ℝ) ^ c.v3u i

end Collatz
