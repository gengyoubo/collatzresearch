# IUTLana

在 [lana-agents/iut](https://github.com/lana-agents/iut) 的框架上做实验的独立 Lake 项目。

- 版本：Lean 4.32.0、Mathlib v4.32.0，跟 lana-agents/iut 一致。根目录的 CollatzLean 用 4.37-rc1，
  一个 Lake 工作区只能有一套版本，所以这里是单独的项目，**不能 import CollatzLean / IUTj2Lean**。
- 依赖：`lakefile.toml` 钉在 lana-agents/iut 的提交 `a6f2bed`（2026-12-06）。`lake-manifest.json`
  照抄了它的依赖版本（mathlib 和十几个 lana-agents 包），这样 CI 能用上 Mathlib 缓存。
  要升级就改 `rev`，再在能联网的机器上跑一次 `lake update iut`。
- 编译：根目录 CI 里的 `iutlana` job。Mathlib 走缓存，但 lana-agents 的包要从源码编译，
  第一次会比较慢，之后走 GitHub 缓存。只 import 用到的模块，Lake 只编译它们的依赖锥。

`IUTLana/Basic.lean` 目前只做依赖检查：引用他们的 `Thm311Package.xi_iff`（step (xi) ⇔ SS 不等式）
和 `not_forall_xi`（定理 3.11 成立而 step (xi) 不成立），以及 `LogLink.xi_iff_ss`、`LogLink.variant_of_thm311`。
