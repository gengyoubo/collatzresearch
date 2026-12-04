import CollatzLean.SteinerBaker
import CollatzLean.Logs23.TwoLog

/-!
# G6.A（Steiner 定理）：无条件证明

`SteinerBaker.lean` 证明了 `LamLower → SteinerOneCycle`（`steiner_of_lam_lower`）。
`LamLower` 就是 `Logs23.lam_lower`，它在 `CollatzLean/Logs23/` 中无假设地证明
（`Logs23.lam_lower_thm`）。那部分移植自 E. Merle 的仓库 *one-obstruction-three-faces-lean*
（文件夹 `logs23/`，CC BY 4.0），分两段：

* 20000 < k < qBr′ ≈ 6.34·10¹⁰⁰：log₂3 两个相邻渐近分数构成 ℤ² 的幺模基，
  加上 log 2、log 3 的高精度有理区间（内核计算），给出 |Λ| ≥ 10⁻¹⁰¹（`Logs23/Pont.lean`）；
* k ≥ 2³³⁴：Laurent 型插值行列式，用正性论证（Cauchy–Binet、广义 Vandermonde、
  Descartes 符号法则）代替零点引理，得到 |b₁ log 2 − b₂ log 3| ≥ exp(−10¹² ν⁵)（`Logs23/TwoLog.lean`）。

于是：

* `lamLower_holds : LamLower`；
* `steiner_one_cycle : SteinerOneCycle`（G6.A）；
* `steiner_reduced : SteinerReduced`（约化形式：a ≥ 2 时 2^{a+b} − 3ᵃ ∤ 2ᵇ − 1）。
-/

namespace Collatz

/-- `LamLower` 成立（`Logs23.lam_lower_thm`，`Logs23.Lam` 展开后与 `LamLower` 逐字相同）。 -/
theorem lamLower_holds : LamLower := fun k l hk => Logs23.lam_lower_thm k l hk

/-- **G6.A（Steiner 定理）**：唯一的 1-循环是 1 → 2 → 1。 -/
theorem steiner_one_cycle : SteinerOneCycle := steiner_of_lam_lower lamLower_holds

/-- G6.A 的约化形式：a ≥ 2 且 3ᵃ < 2^{a+b} 时，2^{a+b} − 3ᵃ 不整除 2ᵇ − 1。 -/
theorem steiner_reduced : SteinerReduced := steiner_iff.1 steiner_one_cycle

end Collatz
