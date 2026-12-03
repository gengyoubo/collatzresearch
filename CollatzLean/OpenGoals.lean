import CollatzLean.Reduction
import CollatzLean.Cycles
import CollatzLean.Tree

/-!
# 第 7 节：待证清单

这里把框架文档的待证目标 G1–G6 写成 Lean 命题（`def … : Prop`）。
**这些命题本身没有被证明**：文件里没有 `sorry`，也没有把它们当作公理。
已经证明的只是它们之间、以及它们和猜想之间的关系：

| 目标 | Lean 名称 | 已证明的关系 |
|---|---|---|
| G1 | `G1` | `G1 ↔ CollatzConjecture` |
| G2 | `G2` | `G2 ∧ G3 ↔ CollatzConjecture` |
| G3 | `G3` | `G2 ∧ G3 ↔ CollatzConjecture`；`G4 → G3`（G3 较弱） |
| G4 | `G4` | `G4 → G3`（G4 较强） |
| G3.E | `G3E`（`EvenDensity.lean`） | `G3 → G3E`；有界部分 `g3E_bounded` 已证，发散部分 `G3E_divergent` 未证 |
| G5 | `G5` | `G5 ↔ CollatzConjecture` |
| G8, G9, G12–G15 | `G8` … `G15`（`Equivalents.lean`） | 都 `↔ CollatzConjecture` |
| G6 | `G6` | `G6 → G2`；反方向 `G6_of_G2` 与 `G6_iff_G2` 在 `WordCycles.lean` |

G7（生成函数路线）是一条证明策略，不是一个具体命题，这里不写成 Lean 命题。
-/

namespace Collatz

/-! ## G1–G5 -/

/-- G1：每个 n ≥ 2 都有 σ(n) < ∞。 -/
def G1 : Prop := ∀ n, 2 ≤ n → StopsBelow n

/-- G2：不存在非平凡循环。 -/
def G2 : Prop := NoNontrivialCycle

/-- G3：不存在发散轨道。 -/
def G3 : Prop := NoDivergentOrbit

/-- G4：峰值上界 M(x) ≤ K·x²（猜想 5.4）。 -/
def G4 : Prop := ∃ K, ∀ x, 1 ≤ x → ∀ k, C^[k] x ≤ K * x ^ 2

/-- G5：反向树覆盖所有正整数。 -/
def G5 : Prop := ∀ n, 1 ≤ n → InTree n

theorem G1_iff : G1 ↔ CollatzConjecture := conjecture_iff_stopsBelow.symm

theorem G2_and_G3_iff : G2 ∧ G3 ↔ CollatzConjecture := noCycle_and_noDiv_iff_conjecture

/-- G4 ⇒ G3：T-轨道的值都是 C-轨道的值，所以被 K·n² 控制。 -/
theorem G3_of_G4 : G4 → G3 := by
  rintro ⟨K, hK⟩ n hn
  refine ⟨K * n ^ 2, fun k => ?_⟩
  obtain ⟨m, hm⟩ := T_iter_is_C_iter n k
  rw [hm]
  exact hK n hn m

theorem G5_iff : G5 ↔ CollatzConjecture :=
  forall_congr' fun n => imp_congr_right fun _ => inTree_iff n

/-! ## G6：排列（奇偶串）形式的「无整数循环」

给定奇偶串 w（w i = true 表示第 i 步是奇数步）和长度 k，
j = w 中 true 的个数，c = 由 w 算出的常数项，D = 2ᵏ − 3ʲ。
框架文档第 8 节：整数循环 ⇔ D ∣ c，循环中的起点 x = c / D。

G6 的内容：凡 D ∣ c，起点只能是平凡的 0、1、2。
（框架文档中的 G6 专指连分数分母 R 处的「随机型串」，那是这个命题里尚未被已知方法覆盖的部分。）
-/

/-- 布尔值转 0/1。 -/
def bit (b : Bool) : ℕ := if b then 1 else 0

/-- 串 w 前 k 位中奇数步的个数。 -/
def wOdd (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => wOdd w k + bit (w k)

/-- 串 w 前 k 位的常数项 c（与 `rem` 同一递推）。 -/
def wRem (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 ^ bit (w k) * wRem w k + bit (w k) * 2 ^ k

/-- n 的轨道的奇偶串。 -/
def trajWord (n : ℕ) : ℕ → Bool := fun i => decide (T^[i] n % 2 = 1)

theorem bit_trajWord (n i : ℕ) : bit (trajWord n i) = T^[i] n % 2 := by
  unfold bit trajWord
  rcases Nat.mod_two_eq_zero_or_one (T^[i] n) with h | h <;> simp [h]

theorem wOdd_trajWord (n k : ℕ) : wOdd (trajWord n) k = oddCount k n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wOdd, oddCount, ih, bit_trajWord]

theorem wRem_trajWord (n k : ℕ) : wRem (trajWord n) k = rem k n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wRem, rem, ih, bit_trajWord]

/-- G6：对每个奇偶串，若 D = 2ᵏ − 3ʲ > 0 且 D ∣ c，则 c / D ∈ {0, 1, 2}。 -/
def G6 : Prop :=
  ∀ (w : ℕ → Bool) (k : ℕ), 1 ≤ k → 3 ^ wOdd w k < 2 ^ k →
    (2 ^ k - 3 ^ wOdd w k) ∣ wRem w k →
    wRem w k / (2 ^ k - 3 ^ wOdd w k) ≤ 2

/-- G6 ⇒ G2：把 n 的循环的奇偶串代入 G6。 -/
theorem G2_of_G6 : G6 → G2 := by
  intro h6 n k hn hk hper
  have hlt := cycle_pow_lt hn hk hper
  have e := k_step n k
  rw [hper] at e
  -- c = (2ᵏ − 3ʲ)·n
  have hc : rem k n = (2 ^ k - 3 ^ oddCount k n) * n := by
    rw [Nat.sub_mul]; omega
  have hD : 0 < 2 ^ k - 3 ^ oddCount k n := by omega
  have := h6 (trajWord n) k hk
  rw [wOdd_trajWord, wRem_trajWord, hc, Nat.mul_div_cancel_left _ hD] at this
  have h2 := this hlt (dvd_mul_right _ _)
  -- n ≤ 2 且 n ≥ 1；n = 2 时也是平凡循环
  omega

end Collatz
