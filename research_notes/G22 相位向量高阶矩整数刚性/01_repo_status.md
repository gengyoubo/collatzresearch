# G2.2 的仓库现状盘点（定义、反例、已证内容、已死路线）

> 本文件是对本仓库自身文件的核查记录，不是新结果。所有引用均为本机绝对路径 + 行号。
> 无本地 Lean 工具链，**未编译任何文件**；名称与签名一律按 grep/阅读源码核对。
> 标注 `[不一致]` 的地方是笔记（含 README、含助手记忆）与 Lean 代码不符之处。

---

## Q1. `G22` / `G22'` / `G24` / `WordPrimitive` / `Anchor` / `Large` / `Candidate` / `wAff` / `wRem` / `wOdd` / `wD` 的精确定义与类型

### Takeaway

全部底层量（`wOdd`、`wRem`、`wAff`、`Candidate` 中的 `n`）都在 **ℕ** 上，唯二的 ℤ/ℝ 出口是 `wD : ℤ`（只在旧 `G22` 里用）和阈值条件 `Large`/`G22 C`/`G24 C` 里的 `Real.logb 2 3`。闭合方程 `wRem w S = (2^S - 3^wOdd w S) * n` 整条写在 **ℕ 的截断减法**里，永远与前提 `3^wOdd w S < 2^S` 成对出现。

### Cited Findings

底层定义（都在 `C:\Users\gengy\Desktop\考拉兹猜想\CollatzLean\CollatzLean\OpenGoals.lean`）：

```lean
-- OpenGoals.lean:49
def bit (b : Bool) : ℕ := if b then 1 else 0
-- OpenGoals.lean:52
def wOdd (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => wOdd w k + bit (w k)
-- OpenGoals.lean:57
def wRem (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 ^ bit (w k) * wRem w k + bit (w k) * 2 ^ k
-- OpenGoals.lean:62
def trajWord (n : ℕ) : ℕ → Bool := fun i => decide (T^[i] n % 2 = 1)
-- OpenGoals.lean:79
def G2 : Prop :=
  ∀ (w : ℕ → Bool) (k : ℕ), 1 ≤ k → 3 ^ wOdd w k < 2 ^ k →
    (2 ^ k - 3 ^ wOdd w k) ∣ wRem w k →
    wRem w k / (2 ^ k - 3 ^ wOdd w k) ≤ 2
```

- `T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2`（合并映射）— `CollatzLean\CollatzLean\Basic.lean:19`
- `def wAff (w : ℕ → Bool) (x i : ℕ) : ℕ := 3 ^ wOdd w i * x + wRem w i` — `CollatzLean\CollatzLean\WordCycles.lean:24`。递推 `wAff_succ`：`wAff w x (i+1) = 3^bit (w i) * wAff w x i + bit (w i) * 2^i`（WordCycles.lean:33–35）
- `def wD (w : ℕ → Bool) (k : ℕ) : ℤ := 2 ^ k - 3 ^ wOdd w k` — `CollatzLean\CollatzLean\GcdBound.lean:22`。**这是全文唯一的 ℤ 版 D**；`def wG (w : ℕ → Bool) (k : ℕ) : ℕ := Int.gcd (wRem w k) (wD w k)`（GcdBound.lean:25），`rotN : (ℕ→Bool) → ℕ → ℕ → ℕ → Bool` 为 k 长串旋转 i 次（GcdBound.lean:28）

`G2Reduction.lean`（`C:\...\CollatzLean\CollatzLean\G2Reduction.lean`）：

```lean
-- :15  串 u 在长度 S 上本原
def WordPrimitive (u : ℕ → Bool) (S : ℕ) : Prop :=
  ∀ q, 0 < q → q < S → ∃ t < S, u ((t + q) % S) ≠ u t

-- :20  旧 G2.2(C)，已有反例
def G22 (C : ℝ) : Prop :=
  ∀ (u : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive u S → 3 ^ wOdd u S < 2 ^ S →
    C ≤ (wOdd u S : ℝ) * ((S : ℝ) - (wOdd u S : ℝ) * Real.logb 2 3) →
    ∃ i j a b : ℕ, ∃ z : ℤ,
      (wRem (rotN u S i) S : ℤ) - wRem (rotN u S j) S = 2 ^ a * 3 ^ b * z ∧
      z ≠ 0 ∧ |z| < wD u S

-- :28  G2.4(C)
def G24 (C : ℝ) : Prop :=
  ∀ (u : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive u S → 3 ^ wOdd u S < 2 ^ S →
    (wOdd u S : ℝ) * ((S : ℝ) - (wOdd u S : ℝ) * Real.logb 2 3) < C →
    (2 ^ S - 3 ^ wOdd u S) ∣ wRem u S → wRem u S / (2 ^ S - 3 ^ wOdd u S) ≤ 2

-- :37  G2.2′
def G22' : Prop :=
  ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S → Anchor w S →
    3^wOdd w S < 2^S → Large S (wOdd w S) →
    ∀ n : ℕ, Candidate w S n → wRem w S ≠ (2^S - 3^wOdd w S) * n
```

`G2Height.lean`（命名空间 `Collatz.G2Height`，`C:\...\CollatzLean\CollatzLean\G2Height.lean`）：

```lean
-- :13
def phase (w : ℕ → Bool) (S i : ℕ) : ℕ → Bool := fun j => w ((i+j)%S)
-- :16  前缀的中心化偏差均非负（"最低相位"）
def Anchor (w : ℕ → Bool) (S : ℕ) : Prop :=
  ∀ k ≤ S, k * wOdd w S ≤ S * wOdd w k
-- :57  Rδ ≥ 3
def Large (S R : ℕ) : Prop := 3 ≤ (R : ℝ) * (S - R * Real.logb 2 3)
-- :138  最短的 f 使 2^f ≥ R²
def window (R : ℕ) : ℕ := Nat.clog 2 (R^2)
-- :153
def Candidate (w : ℕ → Bool) (S n : ℕ) : Prop :=
  0 < n ∧ 2*n < (wOdd w S)^2 ∧
    2^window (wOdd w S) ∣ wAff w n (window (wOdd w S))
```

类型一览：

| 量 | 类型 | 备注 |
|---|---|---|
| `bit`, `wOdd`, `wRem`, `wAff`, `window` | ℕ | 全部自然数递推 |
| `Candidate w S n` 中的 `n` | ℕ | 候选高度本身是自然数，不是 c/D 的商 |
| `wD w k` | ℤ | 只被旧 `G22` 与 `GcdBound` 的 gcd 判据用 |
| `wG w k` | ℕ | `Int.gcd` 的返回类型 |
| `Large S R`、`G22 C`、`G24 C` 的阈值条件 | ℝ | 经 `Real.logb 2 3`；`C : ℝ` |
| 闭合方程 `wRem w S = (2^S - 3^wOdd w S) * n` | ℕ | **截断减法**，恒与 `3^wOdd w S < 2^S` 配对 |

- 闭合方程在仓库里出现于 `G22'`（G2Reduction.lean:40）、`closed_candidate_of_large_cycle`（:87）、`candidate_of_closed`（G2Height.lean:171）、`fits_of_closed`/`closed_of_fits`/`fits_iff_closed`（G2PhaseBand.lean:44/94/110）、`walk_of_closed`（G2PhaseBand.lean:148）、`closed_iff_exact`（G2Rounding.lean:118），形式完全一致。
- `G22` 的结论子句有三条：`cᵢ − cⱼ = 2^a·3^b·z`、`z ≠ 0`、`|z| < wD u S`。前提里的 `C ≤ R(S − R·log₂3)` 即 Rδ ≥ C。
- `G24` 的 `wRem u S / (2^S - 3^wOdd u S)` 是 ℕ 除法，因有 `∣` 前提而精确。

### Inferences

- `G22'` 与 `G22` 的量词形状不同：`G22` 要求“存在一对旋转差够小”（**存在型证书**），`G22'` 要求“对唯一候选 n，闭合方程不成立”（**全称型排除**）。所以 `G22` 的反例不自动是 `G22'` 的反例。
- `G22'` 比 `G22` 多两条前提：`Anchor w S`（已旋到对数轮廓最低处）和 `Large S (wOdd w S)`（Rδ ≥ 3，阈值写死为 3，不带参数 C）。

### Gaps

- `G22'` 中 `Anchor` 的"最低"是整数交叉相乘形式 `k·R ≤ S·wOdd w k`，不是实数 δ 形式；两者的等价性未在 Lean 中写出。

---

## Q2. 旧 `G22` 的已知反例

### Takeaway

形式化反例是一条 **长度 157、R = 99 的本原字**（`not_G22_of_le_eight : C ≤ 8 → ¬ G22 C`，故 `¬ G22 3`）；最小的可手算反例是 **长度 54、R = 34** 的字，`E/D = 1.007609`。被打破的是 `G22` 的**第三条子句 `|z| < wD u S`**：该字的任意两个不相等旋转余项之差，去掉 2、3 因子后都 ≥ D。笔记另给出**对任意固定 C 都成立的渐近反例族**（未形式化）。

### Cited Findings

`C:\Users\gengy\Desktop\考拉兹猜想\CollatzLean\research_notes\纯对数动力学\G22Counterexample.lean`：

- 反例字（157 位，第 9–10 行）：
  `1111111010001100101010101100100010110111110000110000011010100101011110111110101110110111111101101110011111110111101111010001111011101001010100111011111111010`
- `hr : wOdd word 157 = 99`（:61），`hD : wD word 157 = 10895197755692421096640227500994953222955727205`（:62–63），均 `native_decide`。
- 关键有限表（:16–20）：对 **全部 157×156 个有序相异相位对 (i,j)**，`factor (diff i j) = diff/gcd(diff, 6^200)` 与 2、3 互素，且 `10895197755692421096640227500994953222955727205 ≤ factor (diff i j)`，即 **去掉 2、3 因子后 ≥ D**。
- `prim : WordPrimitive word 157`（:44）、`log_bound : (8 : ℝ) ≤ 99 * (157 - 99 * Real.logb 2 3)`（:51，经 `3^9801 ≤ 2^15535`）。
- 结论：`theorem not_G22_of_le_eight {C : ℝ} (hC : C ≤ 8) : ¬ G22 C`（:59）与 `theorem not_G22_three : ¬ G22 3`（:87）。
- 反驳机制（:75–85）：由表得 `factor(diff) ∣ 2^a·3^b·|z|` 且 `factor` 与 2、3 互素 ⟹ `factor(diff) ≤ |z|`，与 `|z| < D` 矛盾。故**被打破的恰是 `|z| < wD u S` 这一条**，前两条（差能写成 `2^a3^b z`、`z ≠ 0`）恒可满足。

`C:\...\research_notes\纯对数动力学\verify_g22.py`（9 条字，`check()` 逐条断言 `E >= D and c[0] % D != 0`，:96）：

- 最小一条 `S = 54, R = 34`：`101101011101001010101101001101011111011111101011011001`
- `assert (D, E, i, j, a, b) == (1337216809815415, 1347392034448445, 26, 32, 2, 1)`（:101），即 `E = (c₃₂ − c₂₆)/(2²·3)`。
- `g22_common_height.md`（:38–50）给出同一条字的 `D = 1337216809815415`、`c₂₆ = 52925775568532285`、`c₃₂ = 69094479981913625`、`E = 1347392034448445 > D`、`gcd(c₀, D) = 5`。
- 九条字表（`g22_common_height.md` 表格）：(S,R) = (54,34), (73,46), (92,58), (111,70), (157,99), (176,111), (195,123), (214,135) 以及第九条，Rδ 从 3.68 到 8.78，E/D 从 1.003095 到 1.382147。

更强的两条结论（`g22_common_height.md` 开头"结论"段）：

- 存在 `gcd(S,R) = 1` 的字列使 `δ → 0⁺`、`Rδ → ∞`、`E(w)/D ≫ R^{1/3}/(ln R)^34 → ∞`，故 **任何固定实常数 C 都不能救 `G22`**；该族"引用两对数线性型下界，尚未形式化"。
- 分块实例（`verify_g22_blocks.py`）中"另有两条长字，其中一条否定所有 C ≤ 84"。
- README 第 129 行复述：“[第九篇] 给出 C = 84 的可复核反例及任意固定 C 的渐近反例证明，渐近部分尚未形式化。”

非本原的平凡反例（README:134）：`w = uᵐ` 时 `E(uᵐ)/D(uᵐ) = E(u)/D(u)` 不变而 Rδ 按 m² 增长；`(10)ᵐ` 对任何 C 都是反例（m = 3 时 S = 6, R = 3, D = E = 37, Rδ = 3.74）。这就是定义里必须写 `WordPrimitive` 的原因。

### Inferences

- Lean 的反例只覆盖 `C ≤ 8`；`C = 84` 的反例只有 Python 证书，渐近族只有纸笔证明。所以 **"`G22` 对一切 C 为假" 在 Lean 中尚未成立**，只有 `¬ G22 C (C ≤ 8)`。
- 反例机理是"两点相减丢失绝对位置"（`g22_common_height.md` 结论段原话），这正是 `G22'` 改用**绝对高度候选**而非配对差的动机。

### Gaps

- `G22Counterexample.lean` 用 `native_decide`，因此会引入 `Lean.ofReduceBool` 公理；该文件不在 `CollatzLean.lean` 的 import 列表里（只 import 了 `G2Reduction`、`G2PhaseBand`、`G2Rounding`，见 `CollatzLean.lean:13–15`），也不在 `Check.lean` 的 `#print axioms` 列表中，所以**仓库没有记录它的公理检查结果**。

---

## Q3. 朝向 G2.2 已经在 Lean 里证明了什么

### Takeaway

已证的是"归约 + 唯一性 + 高度界 + 最低相位存在 + 筛法等价"这一整套脚手架；**真正的候选排除（`G22'` 本身）与 `G24 3` 均未证明**。`Check.lean:90–112` 对其中 23 条做 `#print axioms`。

### Cited Findings

`G2Height.lean`（命名空间 `Collatz.G2Height`）：

```lean
-- :34  最低相位存在
theorem exists_anchor (w : ℕ → Bool) {S : ℕ} (hs : 1 ≤ S) :
    ∃ i < S, Anchor (phase w S i) S
-- :25
theorem phase_count (w : ℕ → Bool) (S i : ℕ) : wOdd (phase w S i) S = wOdd w S
-- :59
theorem large_pos {S R : ℕ} (h : Large S R) : 0 < R
-- :65  分母下界（log t ≤ t−1 转整数）
theorem denominator_bound {S R : ℕ} (h : Large S R) (hd : 3^R < 2^S) :
    2 * 2^S < 3 * R * (2^S - 3^R)
-- :112  最低点的分子界 3c ≤ R·2^S
theorem numerator_bound {w : ℕ → Bool} {S : ℕ} (ha : Anchor w S)
    (hd : 3^wOdd w S < 2^S) (hr : 0 < wOdd w S) :
    3 * wRem w S ≤ wOdd w S * 2^S
-- :130  高度界 2c < R²D  （即 H = c/D < R²/2）
theorem height_bound {w : ℕ → Bool} {S : ℕ} (ha : Anchor w S)
    (hd : 3^wOdd w S < 2^S) (h : Large S (wOdd w S)) :
    2 * wRem w S < (wOdd w S)^2 * (2^S - 3^wOdd w S)
-- :140
theorem window_le {S R : ℕ} (hd : 3^R < 2^S) : window R ≤ S
-- :157  候选唯一性
theorem candidate_unique {w : ℕ → Bool} {S n m : ℕ}
    (hn : Candidate w S n) (hm : Candidate w S m) : n = m
-- :169  每个正整数闭合解都通过短窗口
theorem candidate_of_closed {w : ℕ → Bool} {S n : ℕ} (ha : Anchor w S)
    (hd : 3^wOdd w S < 2^S) (h : Large S (wOdd w S)) (hn : 0 < n)
    (hc : wRem w S = (2^S - 3^wOdd w S)*n) : Candidate w S n
```

`candidate_unique` 的证法（:158–166）：令 `f = window (wOdd w S)`；两个候选都满足 `2^f ∣ wAff w · f`，由 `gcd(2^f, 3^{wOdd w f}) = 1` 消去 `3^{wOdd w f}` 得 `n ≡ m [MOD 2^f]`；再由 `(wOdd w S)^2 ≤ 2^f`（`Nat.le_pow_clog`）与两侧 `2n, 2m < R²` 得 `n = m`。**唯一性不需要 Anchor、不需要 Large、不需要闭合**，只需两个 `Candidate`。

`G2Reduction.lean`：

```lean
-- :42
theorem WordPrimitive.phase {w : ℕ → Bool} {S : ℕ}
    (hp : WordPrimitive w S) {i : ℕ} (hi : i < S) :
    WordPrimitive (G2Height.phase w S i) S
-- :83  大参数区的闭合候选存在性
theorem closed_candidate_of_large_cycle {n S : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ S)
    (hp : T^[S] n = n) (hl : Large S (wOdd (trajWord n) S)) :
    ∃ i < S, let w := phase (trajWord n) S i
             Anchor w S ∧ Candidate w S (T^[i] n) ∧
               wRem w S = (2^S - 3^wOdd w S) * T^[i] n
-- :106
theorem noNontrivialCycle_of_G22'_G24 (h2 : G22') (h4 : G24 3) : NoNontrivialCycle
-- :123
theorem G2_of_G22'_G24 (h2 : G22') (h4 : G24 3) : G2
-- :126
theorem G24_of_G2 (h : G2) (C : ℝ) : G24 C
-- :130
theorem G22'_of_G2 (h : G2) : G22'
-- :159
theorem G2_iff_G22'_and_G24 : G2 ↔ G22' ∧ G24 3
-- :162
theorem G2_iff_G24_of_G22' (h2 : G22') : G2 ↔ G24 3
```

`G2PhaseBand.lean`（相位带 / 模提升）：

```lean
-- :13   前缀校正的逐步向上取整半径
def radius (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => (3^bit (w i) * radius w i + bit (w i) + 1) / 2
-- :22
theorem rem_le_radius (w : ℕ → Bool) (i : ℕ) : wRem w i ≤ 2^i * radius w i
-- :33
def Band (w : ℕ → Bool) (n i y : ℕ) : Prop :=
  3^wOdd w i * n ≤ 2^i * y ∧ 2^i * y ≤ 3^wOdd w i * n + 2^i * radius w i
-- :38
def Fits (w : ℕ → Bool) (S n M : ℕ) : Prop :=
  ∃ x : ℕ → ℕ, x 0 = n ∧ x S = n ∧ (∀ i ≤ S, Band w n i (x i)) ∧
    ∀ i < S, 2*x (i+1) ≡ 3^bit (w i) * x i + bit (w i) [MOD M]
-- :43
theorem fits_of_closed {w : ℕ → Bool} {S n : ℕ} (M : ℕ)
    (hd : 3^wOdd w S < 2^S) (hc : wRem w S = (2^S - 3^wOdd w S)*n) : Fits w S n M
-- :73
theorem lift_edge {w : ℕ → Bool} {n i x y M : ℕ}
    (hx : Band w n i x) (hy : Band w n (i+1) y) (hm : 2 * radius w (i+1) < M)
    (he : 2*y ≡ 3^bit (w i) * x + bit (w i) [MOD M]) :
    2*y = 3^bit (w i) * x + bit (w i)
-- :92
theorem closed_of_fits {w : ℕ → Bool} {S n M : ℕ}
    (hm : ∀ i < S, 2 * radius w (i+1) < M) (hf : Fits w S n M) :
    wRem w S = (2^S - 3^wOdd w S)*n
-- :108
theorem fits_iff_closed {w : ℕ → Bool} {S n M : ℕ}
    (hd : 3^wOdd w S < 2^S) (hm : ∀ i < S, 2 * radius w (i+1) < M) :
    Fits w S n M ↔ wRem w S = (2^S - 3^wOdd w S)*n
-- :114
def PhaseExclusion : Prop :=
  ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S → Anchor w S →
    3^wOdd w S < 2^S → Large S (wOdd w S) →
    ∀ n : ℕ, Candidate w S n → ∃ f h : ℕ, 0 < f ∧ 0 < h ∧ ¬ Fits w S n (2^f * 3^h)
-- :119
theorem phaseExclusion_iff : PhaseExclusion ↔ G22'
-- :140
theorem G2_iff_phaseExclusion_and_G24 : G2 ↔ PhaseExclusion ∧ G24 3
```

`phaseExclusion_iff` 的两个方向（:120–138）：`→` 只用 `fits_of_closed`（任意模数下闭合必通过筛）；`←` 取 `j` 使 `2·radius w (j+1)` 最大，令 `k = 2·radius w (j+1) + 1`，取 `f = Nat.clog 2 k + 1`、`h = 1`，于是 `2^f·3^h ≥ 2k > 2·radius w (i+1)`，再用 `closed_of_fits`。**即：排除方向只需"某个 2^f3^h 模数下无可行相位"，不需要模数大于半径。**

`G2PhaseBand.lean` 的 Walk 工具（:144–190）：`Walk w S x := ∀ i < S, 2*x (i+1) = 3^bit (w i) * x i + bit (w i)`；`walk_of_closed`（:147）；`Walk.arc`（:163，`2^l * x (i+l) = 3^{wOdd(segment w i) l} * x i + wRem (segment w i) l`）；由此得三条单侧证书 `Walk.lower`（:175）、`Walk.past`（:181，模 `3^{wOdd}` 同余）、`Walk.future`（:188，`2^l ∣ wAff`）。

`G2Rounding.lean`（舍入代价，命名空间 `Collatz.G2Height.Rounding`）：`cost`（:12）、`Digits`（:16）、`binary_min`（:26）、`cost_zero`（:47）、`all_one`（:53，`cost w 1 S + 3^R = 2^S + 2c`）、`Path`（:62）、`Path.total`（:65）、`endpoint_min`（:84）、`Path.budget`（:94）、`overshoot_gap`（:103）、`closed_iff_exact`（:115）。

公理检查记录（`C:\Users\gengy\Desktop\考拉兹猜想\CollatzLean\Check.lean:90–112`）包含：`G2Height.exists_anchor`、`height_bound`、`window_le`、`candidate_unique`、`candidate_of_closed`、`noNontrivialCycle_of_G22'_G24`、`G2_of_G22'_G24`、`G22'_of_G2`、`G2_iff_G22'_and_G24`、`G2_iff_G24_of_G22'`、`Walk.lower/past/future`、`fits_iff_closed`、`phaseExclusion_iff`、`G2_iff_phaseExclusion_and_G24`、`Rounding.binary_min/all_one/endpoint_min/Path.budget/overshoot_gap/closed_iff_exact`。

两条有限证书（研究笔记目录，不在主 import 链）：

- `research_notes\纯对数动力学\G22TwoCuts.lean`：54 位字 `111110101101111111011110010111111100010100011001010010`，`count : wOdd = 34`、`primitive`、`anchor`、`large`、`candidate word 54 31`（`window 34 = 11`），`exclude : wRem word 54 ≠ (2^54 − 3^34)*31` **只用第 44、49 两个切口**的 `Walk.lower/past/future`（推出 `371 ≤ x 44` 与 `x 49 ≤ 103` 矛盾），再由 `candidate_unique` 得 `exclude_all`。
- `research_notes\纯对数动力学\G22Rounding.lean`：另一条 54 位字，`Path word 54 6 x digit` 下 `cost = 2^33·3^9 ≠ 0`，由 `closed_iff_exact` 得 `not_closed`。

### Inferences

- 形式化的"G2.2 一侧"目前是一条完整的**等价链**：`G2 ↔ G22' ∧ G24 3 ↔ PhaseExclusion ∧ G24 3`。新工作如果针对 `PhaseExclusion` 做，和针对 `G22'` 做在逻辑上完全等价。
- `candidate_unique` + `closed_candidate_of_large_cycle` 把大参数区的 G2 变成**逐字一个整数的排除问题**：对每条（旋到 Anchor 的）本原字，只有一个 n 需要被否掉。两条有限证书说明单字排除在实践上只需 2 个切口或 1 个舍入位。

### Gaps

- `closed_candidate_of_large_cycle` **不在** `Check.lean` 的 `#print axioms` 列表里（但依赖它的 `noNontrivialCycle_of_G22'_G24` 在）。
- 仓库无本地编译，README 中多处标注“待 CI 编译确认”；本盘点无法确认任一条实际编译通过。

---

## Q4. README 对 G2.1–G2.4 的自述（证明 vs 开放）

### Takeaway

README 自己的结论是：G2.1 的整数部分已证、极端情形（Christoffel）有同行评审证明；**G2.2 原猜想已被本项目否定**；G2.2′ 的候选唯一性已证、排除未证；G2.3 只是参数分类（无 Lean）；**G2.4(3) 完全未证，且被标为"核心、最难"**。

### Cited Findings

来自 `C:\Users\gengy\Desktop\考拉兹猜想\CollatzLean\README.md`：

| 小命题 | README 的内容摘要 | README 的状态栏原话（节选） |
|---|---|---|
| G2.1 | 结构化的串（偏差 W 小、重复多）不是循环 | "命题 9.1 与间距定理已在 Lean 中合成最小元素下界。循环最小元素的上界仍依赖 Rhin 型假设。最平衡的 Christoffel 串已由 Knight 2026 证明不是循环"（:133） |
| G2.2 | Rδ ≥ C 的本原串满足 E(w) < D；整数形式 Rδ ≥ C ⇔ 2^{RS} ≥ 2^C·3^{R²} | "**原猜想已否定**"；"反例与证明见第九篇"（:134） |
| G2.2′ | Rδ ≥ 3 时旋到最低处，f = ⌈log₂(R²)⌉，满足 0 < 2n < R² 且 2^f ∣ wAff w n f 的 n 至多一个，要求它不能满足 c = Dn | "**唯一性已证，排除未证**。若存在正整数循环，`closed_candidate_of_large_cycle` 给出其闭合候选。"（:135） |
| G2.3 | 0 < Rδ < C 的参数分类：\|p_nR − q_nS\| < C+1，(S,R) = a(p_n,q_n) + b(p_{n+1},q_{n+1})，\|b\| ≤ ⌈C⌉ | Lean 栏为 "—"；"**不能**归约到'R 是渐近分数的分母'"，(27,17) 是反例（:136） |
| G2.4 | `G24 3` 覆盖 Rδ < 3 且 D > 0 的所有本原字，要求 D ∣ c ⇒ c/D ≤ 2 | "**未证**。`G24_of_G2` 对任意实阈值成立。新归约只在阈值 3 使用大参数区的高度界，无需 G2.3。"（:137） |
| G2.E | G = gcd(c,D) 的上界 | "完整版等价于 G2，未证"；已证 G ≤ E 及组合判据（:166） |

其他 README 自述：

- ":125" 顶部提示："**主归约已改用共同高度。** …… G2.2′ 的候选排除和 G2.4(3) 均未证明。"
- ":127"："G2.2′ 的多相位筛选已用整数运算验证 S ≤ 256 的大参数区……该有限扫描独立于 Lean 的一般条件归约。"
- ":25"（文件表）："已证明 `G2Height.phaseExclusion_iff` 和 `G2Height.fits_iff_closed`，并附两切口 Lean 证书。**一般候选排除仍未证明。**"
- 关系图（:253–256）："├── 结构化的串：G2.1（整数部分 ✓）／├── R·δ ≥ 3 的区间，G2.2′ 待排除唯一可能的共同高度候选／└── R·δ < 3 的区间，G2.4 仍开放"
- 文献核查（:327–330）："G2.2 / G2.3（E(w) < D）｜没有找到｜—｜用的是本框架自己的记号，可能是新问题"；"G2.4（…随机型串）｜开放（就是 G2 的核心）"
- 总评（:338）："还开放、值得投入的是 **G2.1 的一般情形、G2.2′ 的候选排除、G2.E 的弱化版和 G2.F**（G2.4 是核心，最难）。"

### Inferences

- README 的 G2.2′ 行与 Lean 一致（唯一性 = `candidate_unique`，存在性 = `closed_candidate_of_large_cycle`）。README 写 `f = ⌈log₂(R²)⌉` 对应 Lean 的 `window R = Nat.clog 2 (R^2)`，一致。
- `[不一致 / 需注意]` README 的 G2.2 行把 `G22` 的 E 描述为"旋转余项两两之差去掉 2、3 因子后的**最小值**"，而 Lean 的 `G22` 只要求**存在**一对 (i,j) 使 `|z| < D`。两者在"是否成立"上等价（最小值 < D ⟺ 存在一对 < D），但在作为证书时方向相反，使用时需注意。

### Gaps

- README 未声明哪些 G2.2′ 相关定理已经过 CI 编译；项目规则是以 GitHub CI 为准，本盘点未查 CI 状态。

---

## Q5. 约 25 篇 `G2-*.md` 笔记逐篇：想法 + 结论

### Takeaway

绝大多数笔记的自述结论是"**对具体串/具体族有效，对一般串无统一估计**"；其中 6 篇明确给出**反例**（G2-GCD、G2-K、G2-Levin、G2-cut-test、G2-ellipse-lift、G2-height-time），2 篇是**纯负面的元检验**（G2-relativize、G-integrality），只有 G2-stage2 / G2-stage4 / G2-lambda6 有无条件（或仅依赖外部计算验证）的正面定理。全部笔记都在 `C:\Users\gengy\Desktop\考拉兹猜想\CollatzLean\` 下。

### Cited Findings

| 笔记 | 一句话想法 | 结论（引原话，方括号为我的判定） |
|---|---|---|
| `G2-GCD.md` | 把 GCD 不等式猜想 U 写清：`G ≤ K_ε·A*·N_τ·D^ε`，K_ε 与 R 无关 | "A* 的四个候选定义里，前三个各被一类反例推翻，其中 Aurifeuillean 串族推翻了全部按分圆值构造的定义"；"本文的陈述与反例均未形式化。一般 G2 仍未证明。" [候选定义 3/4 被证伪；猜想本身未决] |
| `G2-K.md` | 定可变常数 `gcd(a,b) ≤ K_{ε,R}·A*·\|a\|^ε`；换元把 G2 写成固定比例 `5G ≤ D` | "若 A* 取原始多项式公因子在 2 处的绝对值，两条串不能共用一个既满足 (1) 又能逐串排除整除的 K，即使允许 K 再依赖 S"；"对一般串，尚未找到保证 (5) 或能取代它的结构定理……**一般 G2 仍未证明。**" [该 A* 定义被证伪；`5G ≤ D` 等价式已证并在 `G2Constant.lean` 中形式化] |
| `G2-Levin.md` | 取整数块分子 `C_i`，用 `gcd_{ℚ[Z]}(C, Z^g−1)` 齐次代入定义 A*，并按类型计数 | "**结论。** 第 1 问在下述定义下有反例。即使计数因子取全部 C(S,R)，即使只要求本原串且 S = ⌈R log₂3⌉，ε = 1/200 时也没有统一常数"；"**只控制计数还不足以推出相应的 gcd 上界**" [假] |
| `G2-fixed-divisor.md` | 把 Lagarias / Brent / konan108 三篇放进同一组变量，查固定分母、固定模数、大公因数例外 | "**按 v3 写出的量词，该节的熵猜想有反例。**"；正面三项（保留因子、例外计数上界、模数误差渐近）"没有证明一般 G2，也没有否定 gcd(S,R)=1 时的一致估计" [外部猜想被证伪；局部正面结果] |
| `G2-coprime-prefix.md` | gcd(S,R)=1 时规范最小点唯一，读 t 位前缀即得分母判据 | "**有限全覆盖。** 对临界长度 2 ≤ R ≤ 220 的全部 134 对互素参数……每个串都满足 G ≤ N，并排除了 q=1"；但"仍会有 B^{0.949955527…+o(1)} 个前缀通过下述三类初筛"；"一般互素情形的统一 K 和整数环排除均未得到" [有限已证，一般停滞] |
| `G2-height-time.md` | 前缀筛后的候选能否在 S 步以前就让高度 `H_t = S j_t − R t` 非正 | "**对前缀筛选留下的候选，统一断言 T(y,q) < S 为假。**"（给三个反例）；正面的"终点定理"：候选要么 `U ≤ S−4`，要么已唯一确定一个真正规范的闭合有理环；"它没有证明这种候选为空" [统一断言假；终点定理已证且界可取到，(27,17,71,1) 取等] |
| `G2-suffix.md` | 后缀分子集合 `C_{ℓ,n}` + 反向模 3^k 检验 | "精确可达性在所有合法切口同时成立或同时失败"（Lean 已验证）；"只要剩余的 0 足够多，每个与 3 互素的余数都可达"；"尚未证明所有互素参数下，满足这两项的非平凡候选都不存在" [等价性已证；判别力不足，停滞] |
| `G2-lambda6.md` | 分层 + 按终点计数，给本原串统一界 `ΛG < 6D` | "$\boxed{\Lambda G/D<1/2+(16+1/10)/3=88/15<6}$"；"这只限制了 q=1 时的对数差，**不能单独排除非平凡整数循环**" [已证，但不足] |
| `G2-triple-dot.md` | 任意切三块 ⟹ `QX_{i+1} − PX_i = U_i`，两个正交投影 M、L，`G = gcd(d,M)·gcd(H,L)` | "`5G ≤ D ⟺ d ∤ M 或 H ∤ L`"；"例如只要存在切法使 `0 < \|L\| < H` 即成功。**尚未证明每个本原串必有这样的切法。**" [恒等式已证（`G2TripleDot.lean`），存在性未证] |
| `G2-cut-test.md` | 能否靠"选切口"把三块内积 \|L\| 压到 < H | "结论是否定的。对于下一节和第 3 节指定的两个本原串，每次循环移位、每次切成三个非空块都有 \|L\| > H"；大反例 S=342624982812 给出 `\|L\|/H > 2^{42150895613−40}/48` [全称选切口命题假] |
| `G2-ellipse-lift.md` | H ∣ L 后用椭圆格点参数化 a=Qj+Pk, b=−Pj+(P+Q)k，剩余整除条件 | "这个串的约分分母是 6487，非整数循环。它**否定了仅凭加一递推和整数格点就能得到矛盾的推论**"（S=48 实例） [该推论假] |
| `G2-mirror-gcd.md` | 两个方向 `h₊ = gcd(H, Pa+Qb)`、`h₋ = gcd(H, Qa+Pb)`，乘积公式 | "$h_+h_-=\gcd(H^2,Ha,Hb,E)=t^2\gcd(H/t,E/t^2)$"；"未解决的情况恰是 A=d、h₋=t、B=H/t 同时成立，即原始整除反设。**乘积公式并未排除这三项同时取等。**" [恒等式已证，判据不足] |
| `G2-norm-dot.md` | 约分后的椭圆内积 `x²−xy+y² = q²tk`，离散间隙 3 / 7 | "q=1 时，tk<7 只能是 tk=3，且 J=2F、F=2J、J+F=0 中至少一式成立"；"长度 48 的格点实例给出 t=1，k=63，q=1。仍需总和同余。**这些条件没有排除所有第四阶段候选。**" [部分判据，不足] |
| `G2-join.md` | 把加一项分到两个三块投影，`M′=3M+d, L′=3L−H` | "这也说明**选切口不能改变两个 gcd，只能改变估计它们的方式**"；"两条递推恰是欧几里得变换，因此还需要额外的串结构来排除两个同时取满的情形" [恒等式已证；方法本身被证明无增益] |
| `G2-join-closure.md` | 三刀闭合 ⟺ `d ∣ M` 且 `H ∣ L`；用能量 `E(u,v,w) < 7H`（等长时 < 28H）排除 | "因此若能找到上述切口使 E(u,v,w) < 7H（等长时 < 28H），则 q>1……**尚未证明一般本原串存在这样的切口。**" [判据已证，存在性未证] |
| `G2-plus-one.md` | 把加一项放进相邻奇步：`G = gcd(A,B) = gcd(X+D, Y−D)/4` | "q=1 ⟺ V=3n+1……**这只是局部必要结构**，例如 n=1 给出 11→17→13，完全相容。仍需排除整圈闭合。" [局部结构已证，无排除力] |
| `G2-tail-factor.md` | 110 切口的后缀 gcd：`K = gcd(V,X)`，`B < KD ⟹ 5G ≤ D` | "对 K=1 且 B ≥ D 的切口，**单独使用下界无法排除**"（41158 个切口中 1465 个满足 D ≤ B < KD） [部分判据] |
| `G2-prefix-lcm.md` | 固定 110 切口，`K = lcm_i K_i = gcd(V, lcm_i X_i)`，`B < DK ⟹ 排除` | "单用模 24 排除 20441 个，lcm 加模 24 排除 21817 个（共 23747 个串）。**未证明第四阶段全覆盖。**" [部分判据] |
| `G2-prefix-multiplicity.md` | 前缀之间素数幂重数：`ρ_j = gcd(h_j, lcm_{i<j} h_i)`，`P/H = ∏ρ_j` | "若能统一控制右侧分母，可用来估计 H"；"**尚未得到一般第四阶段结论。**" [恒等式已证，估计未得] |
| `G2-interval-bound.md` | 中间子串加权乘积 `W_L = ∏ f_ij^{max(0,L−(j−i))}`，`Ω^L ∣ H^s W_L` | "此改进不改变阶数。**没有给出 P 的统一下界，在 P=1 时本方法不能自动排除。**" [不等式已证，不足] |
| `G2-stage2.md` | 按 δ 分段证 `5G ≤ D`：壳层有限证书 + 无限尾部 | `stage2_verified`：外部输入 1 ≤ n < 2^55 全部到达 1 ⟹ δ ≥ 7/8 ⇒ 5G ≤ D；`stage3_verified`：2^71 ⟹ δ ≥ 1/2 ⇒ 5G ≤ D；"**第四阶段 Rδ ≥ 3 仍未解决。**" [已证（带外部计算前提），公理只有 propext/Classical.choice/Quot.sound] |
| `G2-stage4.md` | 在 Bařina 2^71 下把 Rδ ≥ 3 的参数压到有限 | "R < 216172295973, Rδ ≥ 3 ⟹ 5G ≤ D"；四组幸存参数全部 Rδ < 3（落入 G2.4）；`unbounded_survivors`："**提高固定验证界不能仅凭这些不等式完成第四阶段**"；充分条件 `R Σ 1/x < 9 ln 2` "**尚未证明**" [有限区间已证；方法被证明不可外推] |
| `G2F-transfer.md` | 把整圈排序下界经动力学传给最小元 m | "**能否传递：能。** …… **能否得到 G2.F：不能。** 传给最小元的至多是 R^{1.053} 量级"（G2.F 需约 R^{16.3}） [路线被定量排除；已改设为 G10] |
| `G2-relativize.md` | 相对化检验：任何只用"对一切 q 成立的性质"的论证都证不了 G2 | "只用到对一切 q 都成立的性质的论证，会把 3x+5、3x+7、3x+13 的真实循环一起'排除'，所以证不了 G2。**这是检验新思路的第一道关卡**"；"从结构构造的元素在循环上都等于 D 乘非零整数，不可能小于 D；小于 D 的余数，非零性又无从证明" [元检验，负面] |
| `G-integrality.md` | 汇总整数性（只有 `D ∣ c` 一句话）的六类用法 | 缺口表最后一行："**块多且不平衡的串｜无机制覆盖**"；"填补它必须同时用到 D>0、分子恰为 c、并且只在 R 很大时生效" [综述，定位缺口] |

### Inferences

- "切口/分块"一族（triple-dot, join, join-closure, mirror-gcd, norm-dot, ellipse-lift, cut-test）的集体结论可概括为：**恒等式都对，判据都差一个"存在好切口"的存在性定理，而 cut-test 已证明"全称选切口"版本为假**。因此再找新切口公式是低收益的。
- "前缀/后缀"一族（coprime-prefix, height-time, suffix, prefix-lcm, prefix-multiplicity, tail-factor, interval-bound）的集体结论是：**逐串、逐参数有效，统一失效步数 / 统一下界从未得到**，且 `(27,17)` 反复充当边界例子。

### Gaps

- 任务给出的清单里有 `G2-prefix-lcm`、`G2-prefix-multiplicity` 等 24 个 `G2-*.md` 文件，加上 `G2F-transfer.md` 与 `G-integrality.md` 共 26 篇，全部核到。清单中未列但目录里也没有的文件：无。
- 多篇笔记引用的 `G9-*.md`、`G11.md`、`G10.md` 等在 `CollatzLean\` 目录中**未出现于本次 glob 结果**（本次只 glob 了 `G2*.md`），其存在与否未核。

---

## Q6. 任何新判据必须先过的"反向检验"

### Takeaway

仓库 README 里有一张三行的"任何证明都必须通过的检验"表（3n−1、3n+q with q=D、2-adic/有理数）；更细的 T1–T5、负循环 (−5,−17)、缩放障碍、七方法二分法**只存在于助手的记忆笔记中，它们引用的 `CollatzLean/research_notes/算术动力张量/report.md`、`reports/负状态子图与负段长度上界.md` 等文件在当前仓库中已不存在**。这一点必须明确标注。

### Cited Findings

**仓库自身的检验表**（`README.md:259–267`）：

| 检验 | 结构 | 结果 |
|---|---|---|
| 3n−1（等价于 3n+1 在负整数上） | 与 3n+1 相同，只是 D 的符号相反 | 有循环（5 → 7 → 10 → 5 等）；G2.A 的对应条件有解 a = 2, b = 1 |
| 3n+q，q = D | 前三个箭头完全相同，不动点变为 q·c/D | 每个串都给出整数循环 |
| 2-adic 整数 / 有理数 | 同上 | 每个串都有循环点 |

README 的结论句（:267）："所以第四步（整数性矛盾）必须用到：**D > 0、分子恰好是 c（不是 q·c）、并且只在 R 很大时生效**。"

**T1–T4**（来源：助手记忆 `C:\Users\gengy\.claude\projects\C--Users-gengy-Desktop------\memory\adt-local-global-collapse.md`，该文引用 `CollatzLean/research_notes/算术动力张量/report.md`，**该路径当前不存在**）：

- **T1 有理循环检验**：判据必须对有理循环点 `P_w = (c(σⁱw)/D)` 失效。理由：对固定 w，张量系统 `V_S` 线性、`det M(w) = ±D`、唯一点就是 `P_w`，它满足一切多项式恒等式、2-adic 奇偶、`p ∤ D` 的 p-整性，以及 `D > 0` 时的正性。于是**一切代数 / 实 / `p ∤ D` 局部不变量都坍塌**，只剩 `p ∣ D` 的整性 = `D ∣ c`。
- **T2 缩放检验（3x+D）**：把 d 换成 `Q_1(w)²` 后判据必须失效（见下"缩放障碍"）。
- **T3 3x−1 检验**：在 ℤ 上 `x ↦ −x` 把 3x+1 与 3x−1 共轭，所以忽略符号的判据同时"排除"3x−1 的真循环。
- **T4 局部性检验**：判据不得只是循环点集 X 的函数——凡是 X 的函数，其整数内容只能经 `D ∣ c`（`p ∣ D`）与 2-adic 距离律 `v₂(x_i − x_j) = LCP`（后者由 w 局部决定）进入。耦合张量 `B_ij = w_iw_j(x_i−x_j)`、`C_ijk`、`I_l = Σ w_i w_{i+l}(x_i − x_{i+l})²` 均已验证会坍塌。
- **T5**（记忆 `forcing-single-problem.md`，引用 `research_notes/算术动力张量/forcing_single.md`，**路径当前不存在**）：候选统计量**不得可由"秩置换不变"的数据导出**（S、R、D、N、位置重集、run/block 统计、格 {2^a3^b}）。理由：秩置换模型 `W[k][j] = 3^{π(k)}2^j` 与 Collatz 共享全部这些数据却**有循环**（速率恰为 N/D）。通过：旋转律及其上的一切（`A(w)`、`𝒫_L`、dwell 引理、块恒等式）。不通过：`|Z(t)|` 分布法、纯组合计数、sum-product 估计。

**负循环障碍 (−5, −17)**（记忆 `negative-cycle-obstruction.md`，引用 `reports/负状态子图与负段长度上界.md` 等，**路径当前不存在**）：

- 自动机 (A,I)、多尺度 `Δ²_p` 恒等式、双尺度零点等式 `B_pC_q = B_qC_p` 全部是词层面/独立轨道之商，因而**被 −5 与 −17 的负整数循环满足**（也被 3x+D 有理循环满足）。
- 具体数据：−17 循环在窗口 (5,3) 有一段长度 10 的负段；在 x = −61 处有真正的双零点（尺度 (3,2) 与 (5,3)）。
- 附加检验：正的 5x+1 循环 `{1,3,8,4,2}` 也有 partner-window 零点，满足一切尺度不变的假设；因此任何证明必须用绝对大小（`μS/T < 1`、`x_min ≥ 2^71`）或 3-特有的算术。
- Φ_1-盲性定理：任何被"循环平均"强制变号的线性形式都有 `Φ_1 = P ∣ M_L`（分母律 `denom(L) = b_w / gcd(b_w, M_L)`）。应用法：算 `M_L`，若 `Φ_1 ∣ M_L` 则直接否决。

**缩放障碍**（记忆 `scaling-obstruction-joint-inequality.md`，引用 `reports/考拉兹跨层联合不等式.md`，**路径当前不存在**）：

- 由 Lagarias 有理循环双射，**每个非平凡 3x+1 奇偶字 w 都是 3x+d 的正整数循环，其中 `d = Q_1(w)²`（≡ 1 mod 6，与 d=1 同一局部类）**。
- 故任何只依赖 (字, 局部 mod-6 类, x/d) 的判据都挑不出 3x+1。要分离 `(m, q_s) = (3, +1)` 必须用不随 d 缩放的东西：**`x ≥ X_0`，或某个 `p ∣ D` 使 `v_p(C) < v_p(D)`**。
- 还必须用 `D > 0`（否则 −1/−5/−17 通过）、`m = 3`（否则 5x+1 通过）、看得见 `Φ_1/P`（否则 3x+13 的 131-循环通过）。
- 结论上限：这类判据**至多只能推出 `Q_1 ≠ 1`**，因为 `Q_1` 确实取到 5、13、17、23。
- 循环性警告：`𝓗 ≥ 2`、`R_2 ≠ R_3`、`𝓔 ≠ 0` **全部等价于 `G < D`**，用它们是循环论证。
- 应用法："把 d 换成 `Q_1²` 先测一遍。"

**七方法二分法**（记忆 `seven-methods-dichotomy.md`，引用 `CollatzLean/research_notes/七种方法排除循环的可行性/report.md`，**路径当前不存在**）：

- 二分：一个方法**要么 (1) 对 c 或对符号是盲的，要么 (2) 逐字等价于 `D ∣ C`**。
- 情形 (1) 被缩放障碍或符号障碍击败（ℤ 上 `x ↦ −x` 共轭 3x+1 与 3x−1；ℤ₂ 上每个 `T_{a,c}` 都共轭于同一移位）。
- 可用判据必须**同时**用到格 `ℤ ⊂ ℚ`、ℤ 上的序、以及 `a = 3`。
- 真实的部分结果：固定 K 的有限性；K=2 无循环；`K ∣ S` 时无循环；`a = 2^m − j` 族上的 Levin 结构；S ≤ 22 时逐字见证素数存在但无典范选法。

### Inferences

- README 的三行表与记忆里的 T1–T3 / 缩放障碍 / 符号障碍是**同一件事的粗细两种写法**：README 的"必须用 D>0、分子恰为 c、只在 R 很大时生效"正好对应"必须用 `x ≥ X_0`（大小）、`p ∣ D` 的 `v_p(C) < v_p(D)`（整性）、`D > 0`（符号）"。
- 对本目录（`G22 相位向量高阶矩整数刚性`）要研究的"高阶矩"类统计量，**T4 与 T5 是最致命的两关**：若该统计量只是循环点集 X 的函数（矩就是典型例子），T1/T4 说它会坍塌到 `D ∣ c`；若它只依赖秩置换不变数据，T5 说秩置换模型有循环。`G22'`/`PhaseExclusion` 之所以不被这些障碍杀死，是因为 `Candidate` 里写死了**绝对界 `2n < R²`**（大小，非尺度不变）与**短窗口 `2^f ∣ wAff w n f`**（2-adic 整性），两者都是障碍清单点名要求的成分。

### Gaps

- `[不一致]` 助手记忆多处称"研究笔记现放在 `CollatzLean/research_notes/<title>/report.md`"，并点名 `算术动力张量/`、`七种方法排除循环的可行性/`。实际 `CollatzLean\research_notes\` 下**只有两个目录**：`G22 相位向量高阶矩整数刚性`、`纯对数动力学`。`C:\Users\gengy\Desktop\考拉兹猜想\reports\` 下只有三个文件：`3n加1动力学内生约束.md`、`二次型JA统一框架.md`、`动力学对数层约束.md`，**不含**记忆点名的 `负状态子图与负段长度上界.md`、`多尺度二阶差全局不等式.md`、`双尺度零点算术等式.md`、`考拉兹跨层联合不等式.md`、`零点刚性与多窗口排除.md` 等。因此 **T1–T5、负循环障碍、缩放障碍、二分法的原始推导在当前仓库中无法复核**，上文只能转述记忆笔记的摘要。
- 仓库文件中搜索 `T1`/`T2`/`T3`/`T4` 与 `−17` 均无命中（`−17` 只在 `G2-height-time.md` 与 `README.md` 中作为数字 17 的相关串出现，与负循环无关）。
- 记忆 `g2-partial-results.md` 等所述"Hercher: m ≤ 91"、"c 恰有 2m 个单项式"、"abc 不适用 (Rozier)" 等外部文献结论，本次未在仓库内核对。
