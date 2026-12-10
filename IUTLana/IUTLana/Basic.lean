/-
依赖检查：确认能从 lana-agents/iut 引用推论 3.12 那一步的关键定理。

只 import 用到的两个模块，Lake 只编译它们的依赖锥，不会编译 iut 的全部默认目标。
-/
import Iut.WallEquiv.NonDerivable
import Iut.LogLink.Thm311

namespace IUTLana

open Iut

/-- 抽象的"定理 3.11 包"里：step (xi) ⇔ SS 不等式 `(s − 1)·a ≤ V`。
对应 IUTj2Lean 的 `ind3OnLink_iff`。 -/
example (P : WallEquiv.NonDerivable.Thm311Package) : P.Xi ↔ P.SS :=
  P.xi_iff

/-- 存在满足定理 3.11 全部字段、但 step (xi) 不成立的包。
对应 IUTj2Lean 的 `needed_fails`。 -/
example : ¬ ∀ P : WallEquiv.NonDerivable.Thm311Package, P.Xi :=
  WallEquiv.NonDerivable.not_forall_xi

-- 具体模型里的同一个等价，以及"定理 3.11 + step (xi) ⇒ 推论 3.12（variant）"。
#check @LogLink.xi_iff_ss
#check @LogLink.variant_of_thm311

end IUTLana
