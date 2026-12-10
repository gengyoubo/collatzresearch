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
| `LocalModel.lean` | 单个坏素数上的“层级模型”：log-shell、张量包、Θ-pilot / q-pilot 区域；Ind1（重排因子）、Ind2（乘单位）、Ind3（上半相容）；定理 3.11 的局部版本；推论 3.12 所需包含 | IUT III 定理 3.11、推论 3.12 Step (xi)；SS §2.2 |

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

9. **`LocalModel.thm311_local`**：局部层级模型里定理 3.11 成立：Θ-pilot 的多径表示在
   Ind1、Ind2 下层级不变，对数体积为 −(j²Q + j·s)。
10. **`LocalModel.needed_iff_bound`**：推论 3.12 需要“经 Θ-link 送来的对象落在多径表示的
    全纯包里”，这恰好等价于 (j² − 1)·Q ≤ j·(−s)，即高度上界本身。
11. **`LocalModel.needed_fails`**：对任意 log-shell 层级，都有一列满足定理 3.11 的全部结构，
    但所需包含不成立。**在这个模型里，定理 3.11 加 Ind1–Ind3 推不出推论 3.12。**
12. **`LocalModel.ind3OnLink_iff`**：把 Ind3 也用到经 Θ-link 送来的对象上（望月的读法），
    这条公理恰好等价于高度上界，不是独立的原理。

## 没有做到的

`LocalModel` 是层级模型，不是 IUT 的真正形式化：没有 étale theta 函数的重建、
Kummer 理论、log-link 的竖直方向、Frobenioid、全局部分和阿基米德位。
望月会说模型把两列放到同一种层级上比较，等于混同了两边的环结构。
真正形式化定理 3.11 需要远阿贝尔几何、tempered 基本群、Frobenioid 等，目前 Mathlib 里没有。

## 与 lana-agents/iut 的对照

[lana-agents/iut](https://github.com/lana-agents/iut)（Lean 4.32，约 765 个文件，Apache-2.0）
从 Mathlib 搭出数域、位、Tate 参数、log-shell、hull、procession 等对象，比这里忠实得多，
但在推论 3.12 这一步上得到的是同一个结构性结论：

| 内容 | lana-agents/iut | 本文件夹 |
|---|---|---|
| 推论 3.12 | `Corollary312Variant`：`lhs ≤ rhs`（−abs(log q) ≤ Θ-pilot hull 的 log-volume） | `Cor312` / `NeededContainment` |
| j² 因子 | `qroot ^ (i+1)^2`，平均值 `sFactor = Σj²/n` | `thetaRegion`（j²·Q），`avg_sq` |
| SS 不等式 | `SSIneq`：`(sFactor − 1)·abs(log q) ≤ logVol(hull(vcI))` | `needed_iff_bound`：`(j²−1)·Q ≤ j·(−s)`；`cor312_iff` |
| step (xi) ⇔ SS 不等式 | `xi_iff_ss`、`Thm311Package.xi_iff` | `ind3OnLink_iff` |
| 定理 3.11 成立而 step (xi) 不成立 | `exists_package_not_xi`（ℓ=7, log q=14, V=1） | `needed_fails`（Q = s²+1） |
| 推论 3.12 ⇒ 经典 abc | 已证（条件定理 `classicalABC_of_variant`） | 只到高度界形状（`with_j2_bound`） |

主要差别：
- 他们的 step (xi) 是"在不确定性轨道里存在一个选择 S，使 q-pilot 的体积被取到"（LANA 报告的 (9-1)），
  这里是直接包含关系；在 Ind3 能取遍所有体积的假设下两者等价。
- 他们区分"指定标签 j"（variant）和"所有标签"（literal）两种读法，这里没区分。
- 这里另有望月玩具模型（`smm`）、"只看共享数据 ⇒ c = 1"（`shared_forces_c_eq_one`）和 LVEx，他们没有对应部分。

两边都没有推翻 IUT：真实的 IUT 数据是否满足 SS 不等式（即 (9-1)）仍未解决。

## 编译

本文件夹已接入上层 CollatzLean 项目：根目录 `lakefile.toml` 里加了
`[[lean_lib]] name = "IUTj2Lean", srcDir = "IUTj2Lean"`，并加入 `defaultTargets`，
所以 CollatzLean 的 GitHub Actions 会一起编译。本文件夹里自带的 `lakefile.toml`、
`lake-manifest.json`、`.github/` 现在用不到。5 个文件已在 CI（run 48500732002）里全部编译通过。
