# IUTj2Lean：j² 争议的玩具形式化

用 Lean 4 + Mathlib 把 Scholze–Stix 与望月关于 IUT III 推论 3.12 中 j² 因子的争议，
拆成可以机器检查的小命题。

**这不是 IUT 的形式化。** Hodge 剧场、Frobenioid、log-shell、多径表示都没有被形式化。
这里做的是：把争议双方的论证骨架写成精确的数学命题，看清楚哪些部分是平凡成立的，
哪些部分是整个证明真正押注的假设。

## 文件与对应关系

| 文件 | 内容 | 对应原文 |
|---|---|---|
| `SumSquares.lean` | Σ j² 公式；平均 j² = ℓ(ℓ+1)/12；ℓ=5 时为 5/2 | SS (1.5) 的计算 |
| `ScholzeStix.lean` | 保留 j² 得到非平凡界；去掉 j² 不等式对任意 Q 成立 | SS (1.4)–(1.6) |
| `Link.lean` | 保持赋值的映射不能把 q^(j²) 送到 q；ℕ 生成元对应唯一；只依赖链接数据的度数函数看不见 j²；SS 交换图 | 望月 Rpt2018 (LbΘ)；SS §2.1.6–2.2；望月 (C11)(C12)(C14) |
| `Multiradial.lean` | 望月 (Smm) 模型；争议归结为一个系数 c；共有数据迫使 c = 1；望月主张写成假设；LVEx | 望月 Rpt2018 (Smm)、§12 (LVEx)；(C17)(C18) |

## 主要结论

1. **`ScholzeStix.cor312_iff`**：推论 3.12 等价于 (W − 1)·Q ≤ (ℓ+1)/4·d。
   起作用的只是 W − 1。
2. **`ScholzeStix.without_j2_no_bound`**：W = 1 时推不出 Q 的任何上界（SS 的 “0 ≤ d(P)”）。
3. **`Link.no_valuation_preserving_link`**：Θ-link 不能是环同构，所以只能传更少的信息。
4. **`Link.link_forgets_j2`**：只依赖链接所传数据的函数，不可能在两边都等于真实算术度，
   除非 W = 1。
5. **`Multiradial.general_bound`**：在链接 −W·B = −A 下，“定理 3.11” −W·B ≤ −c·A + ε
   **等价于** (c − 1)·A ≤ ε。整个证明押在 c = W（望月）还是 c = 1（SS）上。
6. **`Multiradial.smm_thm_iff`**：在望月自己的玩具模型里，“定理 3.11” 与最终结论等价。
   玩具模型本身不提供任何独立证据，全部分量在定理 3.11。
7. **`Multiradial.shared_forces_c_eq_one`**：若定理 3.11 的右端只依赖两边共有的数据，
   则 c = 1。
8. **`Multiradial.MochizukiClaim`**：望月的主张（额外数据经 Kummer 理论给出 c = W）
   被写成一个**未证明的假设**。`bound_from_claim` 说明：接受它，就得到非平凡的界。

## 没有做到的

`MochizukiClaim` 是否对 IUT 的实际构造成立，需要形式化定理 3.11 的多径表示和三种不确定性
Ind1–Ind3。这需要远阿贝尔几何、tempered 基本群、Frobenioid 等，目前 Mathlib 里没有。

## 编译

和 CollatzLean 一样，用 GitHub Actions（`.github/workflows/lean_action_ci.yml`）编译，
Mathlib 版本 `v4.37.0-rc1`。本地没有编译，以 CI 结果为准。
