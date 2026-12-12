import CollatzLean.Reduction
import CollatzLean.Cycles
import CollatzLean.Tree

/-!
# 第 7 节：待证清单

这里把待证目标 G1–G4 写成 Lean 命题（`def … : Prop`）。
**这些命题本身没有被证明**：文件里没有 `sorry`，也没有把它们当作公理。
已经证明的只是它们和「无发散轨道」「无非平凡循环」之间的关系：

| 目标 | Lean 名称 | 已证明的关系 |
|---|---|---|
| G1 | `G1` | `G1 → NoDivergentOrbit`（`noDivergentOrbit_of_G1`） |
| G2 | `G2` | `G2 → NoNontrivialCycle`；反方向 `G2_of_noNontrivialCycle` 与 `G2_iff_noNontrivialCycle` 在 `WordCycles.lean` |
| G3 | `G3` | `G2 → G3`（`G3_of_G2`，G3 较弱）；局部—整体框架下 G3 ⇔ 误差项小（`G3_1.lean` 的 `G3_iff_localGlobal`）；验证界 ⇒ 循环长度下界（`CycleLength.lean`） |
| G4 | `G4` | 无（ABC 猜想 ⇒ G4 见 `G4ABC.lean` 的 `G4_of_ABC`；Rhin 型下界下 G4 ⇔ 平方满部分 o(S)，`G4_iff_G4E`）；拆分 G4.A（Yu 型界 ⇒ 已证）、G4.B（未证）见 `G4Small.lean` |
| G7 | `G7`（`G7.lean`） | B(t) = ∏(1 + xᵢt)，J_p = (S − (t−1)·d/dt)^p B；J_p(3)/B(3) ≤ K·R^{p−δ}。**G7 ⇔ G3**（`G7_iff_G3`，无条件），因为 ((log₂3 − 1)R)^p ≤ J_p(3)/B(3) ≤ (2R)^p |

`NoNontrivialCycle ∧ NoDivergentOrbit ↔ CollatzConjecture` 见 `Cycles.lean`（`noCycle_and_noDiv_iff_conjecture`），
所以 G1 ∧ G2 ⇒ 猜想。
-/

namespace Collatz

/-! ## G1：峰值上界 -/

/-- G1：峰值上界 M(x) ≤ K·x²（猜想 5.4）。 -/
def G1 : Prop := ∃ K, ∀ x, 1 ≤ x → ∀ k, C^[k] x ≤ K * x ^ 2

/-- G1 ⇒ 无发散轨道：T-轨道的值都是 C-轨道的值，所以被 K·n² 控制。 -/
theorem noDivergentOrbit_of_G1 : G1 → NoDivergentOrbit := by
  rintro ⟨K, hK⟩ n hn
  refine ⟨K * n ^ 2, fun k => ?_⟩
  obtain ⟨m, hm⟩ := T_iter_is_C_iter n k
  rw [hm]
  exact hK n hn m

/-! ## G2：排列（奇偶串）形式的「无整数循环」

给定奇偶串 w（w i = true 表示第 i 步是奇数步）和长度 k，
j = w 中 true 的个数，c = 由 w 算出的常数项，D = 2ᵏ − 3ʲ。
框架文档第 8 节：整数循环 ⇔ D ∣ c，循环中的起点 x = c / D。

G2 的内容：凡 D ∣ c，起点只能是平凡的 0、1、2。
（框架文档中的这一目标专指连分数分母 R 处的「随机型串」，那是这个命题里尚未被已知方法覆盖的部分。）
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

/-- G2：对每个奇偶串，若 D = 2ᵏ − 3ʲ > 0 且 D ∣ c，则 c / D ∈ {0, 1, 2}。 -/
def G2 : Prop :=
  ∀ (w : ℕ → Bool) (k : ℕ), 1 ≤ k → 3 ^ wOdd w k < 2 ^ k →
    (2 ^ k - 3 ^ wOdd w k) ∣ wRem w k →
    wRem w k / (2 ^ k - 3 ^ wOdd w k) ≤ 2

/-- G2 ⇒ 无非平凡循环：把 n 的循环的奇偶串代入 G2。 -/
theorem noNontrivialCycle_of_G2 : G2 → NoNontrivialCycle := by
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

/-! ## G3：非平凡循环的奇数步数有整数上界

G3 等价于「非平凡循环只有有限个」（R·log₂3 < S ≤ 2R，R 有界则串只有有限种）；这个等价没有写进 Lean。
**必须用最小周期**：否则把一个非平凡循环绕 t 圈，奇数步数 t·R 无界，命题会退化成「无非平凡循环」。
G3 对分母为奇数的有理循环不成立（每个满足 3^R < 2^S 的奇偶串 w 都给出有理循环 c/D），
所以它的证明必须用到整数性 D ∣ c。
-/

/-- G3：存在整数 R₀，使每个非平凡循环（以最小周期 k 计）的奇数步数 R ≤ R₀。 -/
def G3 : Prop :=
  ∃ R₀ : ℕ, ∀ n k : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 2 → 1 ≤ k → T^[k] n = n →
    (∀ q, 0 < q → q < k → T^[q] n ≠ n) → oddCount k n ≤ R₀

/-- G2 ⇒ G3：没有非平凡循环时 R₀ = 0 即可（空洞成立）。 -/
theorem G3_of_G2 (h : G2) : G3 :=
  ⟨0, fun n k hn h1 h2 hk hper _ => by
    rcases noNontrivialCycle_of_G2 h n k hn hk hper with h' | h'
    · exact absurd h' h1
    · exact absurd h' h2⟩

/-! ## G4：ABC 猜想的 Collatz 特殊形式

取 a = 3^R、b = D = 2^S − 3^R、c = 2^S。R, S ≥ 1 时 D 是奇数且 3 ∤ D，所以
rad(abc) = 6·rad(D)，ABC 猜想直接给出 G4（`G4ABC.lean` 的 `G4_of_ABC`）。
-/

/-- G4：对任意 ε > 0，存在 K_ε > 0，使所有满足 3^R < 2^S ≤ (16/5)^R 的正整数 R、S 都有
2^S ≤ K_ε·(6·rad(2^S − 3^R))^(1+ε)。

rad 在 ℕ 中计算后再转成实数：写成 `((radical n : ℕ) : ℝ)`。若写成 `(radical n : ℝ)`，
Lean 会在 ℝ 中计算 radical（域中非零元的 radical 是 1），命题就变成 2^S ≤ K·6^{1+ε}，是假命题。 -/
def G4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ R S : ℕ, 1 ≤ R → 1 ≤ S → 3 ^ R < 2 ^ S →
    (2 : ℝ) ^ S ≤ (16 / 5 : ℝ) ^ R →
    (2 : ℝ) ^ S ≤
      K * (6 * ((UniqueFactorizationMonoid.radical (2 ^ S - 3 ^ R : ℕ) : ℕ) : ℝ)) ^ (1 + ε)

/-- G1 ∧ G2 ⇒ 考拉兹猜想。 -/
theorem conjecture_of_G1_G2 (h1 : G1) (h2 : G2) : CollatzConjecture :=
  noCycle_and_noDiv_iff_conjecture.mp ⟨noNontrivialCycle_of_G2 h2, noDivergentOrbit_of_G1 h1⟩

end Collatz
