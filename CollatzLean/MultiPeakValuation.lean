import CollatzLean.MultiPeak

/-!
# G2.B.3d.4e 以后：三进赋值转移的命题（只设命题，尚未证明）

这里把多峰循环 `PeakCycle m` 上关于三进赋值的五个新目标写成 Lean 命题（`def … : Prop`）。
与 `OpenGoals.lean` 一样，**这些命题本身没有被证明**：文件里没有 `sorry`，也没有公理。
计划中的定理名在每个命题的说明里给出。

## 记号
* vᵢ = v₃(uᵢ)（`v3u`），uᵢ = (nᵢ + 1)/2^{aᵢ}；
* wᵢ = v₃(2^{bᵢ} − 1)（`v3w`）：bᵢ 奇时为 0，bᵢ 偶时为 1 + v₃(bᵢ)；
* kᵢ = aᵢ + vᵢ = v₃(3^{aᵢ}uᵢ)（`headVal`）。

已证（`MultiPeak.lean`）：v_{i+1} = v₃(3^{aᵢ}uᵢ + 2^{bᵢ} − 1) ≥ min(kᵢ, wᵢ)，且 kᵢ ≠ wᵢ 时取等。
所以只有**等值情形** kᵢ = wᵢ（`IsTie`）时 v_{i+1} 可能更大；更大的那种叫**深层抵消**（`IsDeep`）。
等值情形必须 bᵢ 为偶数（wᵢ ≥ kᵢ ≥ aᵢ ≥ 1）。

## 五个命题

| 计划定理名 | 命题 | 内容 | 预计难度 |
|---|---|---|---|
| `v3_cancellation_unit_iff` | `V3CancellationUnitIff` | 等值情形下，深层抵消 ⇔ unit(uᵢ) + bᵢ/(2·3^{v₃(bᵢ)}) ≡ 0 (mod 3) | 较低 |
| `descent_exponent_modEq` | `DescentExponentModEq` | 3ᵏ ∣ u_{i+1} ⇔ 2^{bᵢ} + 3^{aᵢ}uᵢ ≡ 1 (mod 3ᵏ)；同一剩余类的峰，bᵢ 模 2·3^{k−1} 唯一 | 中等 |
| `cancellation_depth_count` | `CancellationDepthCount` | Σ_{深层 i}(aᵢ + 1) ≤ Σᵢ (vᵢ − v_{i+1})⁺ | 较低 |
| `valuation_transition_balance` | `ValuationTransitionBalance` | 赋值升降相抵；Σ v_{i+1} = Σ min(kᵢ, wᵢ) + Σ 超出量，超出只在等值情形 | 较低 |
| `height_valuation_coupling` | `HeightValuationCoupling` | 峰底的 {2,3}-光滑部分 2^{aᵢ}3^{vᵢ} 有随 R 增长的下界 | 核心难题 |

前四个只用三进赋值演算。数值上（`g3_1/multipeak_valuation_check.py`，3000 个随机串的有理循环、
38 402 个峰，其中等值 2777 次、深层抵消 324 次）全部成立。注意：它们对**任何**串的有理循环都成立
（D 与 6 互素，见 `g3_1/README.md` 第 25 节），所以单独不能导出矛盾。

第五个是唯一可能导出矛盾的。经 `lam_lt_u_v3`（Λ < Σ 1/(2^{aᵢ}3^{vᵢ} − 1)）和 `Logs23` 的下界，
B(R) 足够大（例如 R < qBr′ 时 B(R) ≥ 2·10¹⁰¹·R）就排除所有循环，做法同 `no_peak_cycle_of_sum_le`。
但所有 bᵢ 为奇数时 vᵢ = 0（`three_dvd_u_iff`），它退化成"所有上升段 aᵢ ≥ log₂ B(R)"，
即 G2.B.2 的长上升段判据，所以这一类循环必须用三进以外的信息处理。
-/

namespace Collatz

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

end PeakCycle

/-- **命题 5（核心难题）**（计划定理 `height_valuation_coupling`）：实数高度与赋值的耦合。
对每个多峰循环的每个峰，峰底 nᵢ + 1 = 2^{aᵢ}·3^{vᵢ}·u′ᵢ 的 {2,3}-光滑部分至少是 B(R)。
取 B 足够大即可经 `lam_lt_u_v3` 排除所有循环；但所有 bᵢ 为奇数时它等价于长上升段判据，
见文件头的说明。 -/
def HeightValuationCoupling (B : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (c : PeakCycle m) (i : Fin m),
    B c.R ≤ (2 : ℝ) ^ c.a i * (3 : ℝ) ^ c.v3u i

end Collatz
