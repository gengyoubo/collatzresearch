# CollatzLean：《考拉兹猜想：证明框架》的 Lean 4 形式化

Lean 4.37.0-rc1 + Mathlib。框架文档中标为［已证］的第 0–6 节结论都已形式化并编译通过，
没有 `sorry`，也没有自加公理（见 `Check.lean`）。待证目标 G1–G6 写成命题，**未证明**。

## 文件

| 文件 | 内容（对应框架文档） |
|---|---|
| `CollatzLean/Test.lean` | 测试：√2 是无理数（Mathlib 版 + 自己用无限降下法证明的版本） |
| `CollatzLean/Basic.lean` | 第 0 节：C、T、到达 1、停止时间；C 与 T 的到达性等价 |
| `CollatzLean/Reduction.lean` | 第 1 节：引理 1.1、1.2，猜想 ⇔ 每个 n ≥ 2 停止时间有限 |
| `CollatzLean/Structure.lean` | 第 2 节：k 步公式 2.1、Terras 2.2（双射）、推论 2.3、引理 2.4、2.5、2.6 |
| `CollatzLean/MinimalCounterexample.lean` | 第 3 节：命题 3.1–3.4 |
| `CollatzLean/Cycles.lean` | 第 4、5 节：有界 ⇒ 循环、G2∧G3 ⇔ 猜想、循环方程 4.2、3ʲ < 2ᵏ、命题 5.1 |
| `CollatzLean/Tree.lean` | 第 6 节：引理 6.1、反向树 ⇔ 到达 1 |
| `CollatzLean/OpenGoals.lean` | 第 7 节：G1–G6 命题及其已证明的关系 |
| `CollatzLean/WordCycles.lean` | 第 8 节：Böhm–Sontacchi 逆方向（D ∣ c ⇒ c/D 是整数循环，奇偶序列就是 w）、G6 ⇔ G2 |
| `Check.lean` | 打印每个主要定理用到的公理 |

## 待证目标的状态

| 目标 | 已证明的关系 | 目标本身 |
|---|---|---|
| G1 每个 n ≥ 2 停止时间有限 | `G1 ↔ 猜想` | 未证 |
| G2 无非平凡循环 / G3 无发散轨道 | `G2 ∧ G3 ↔ 猜想` | 未证 |
| G4 M(x) ≤ K·x² | `G4 → G3` | 未证 |
| G5 反向树覆盖所有正整数 | `G5 ↔ 猜想` | 未证 |
| G6 奇偶串形式：D ∣ c ⇒ c/D ≤ 2 | `G6 ↔ G2` | 未证 |

G7（生成函数路线）是证明策略而不是具体命题，没有写成 Lean 命题。

## 使用

```
lake build                 # 编译全部
lake env lean Check.lean   # 检查公理
```

注意：第一次编译时多个文件并行加载 Mathlib 可能内存不足（"failed to allocate"）；
此时逐个编译即可，例如 `lake build CollatzLean.Structure`。
用 VS Code 安装 "Lean 4" 扩展后打开本文件夹，可以交互查看每一步证明的目标状态。
