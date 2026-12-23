import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 两层转移表（signed_lower §3–4 的有限引理）

两层条件下，状态 `A = (A₀*, A₁*, A₂*)` 的每项属于 `{1, 3}`，且最小项为 1。
用 `Bool` 编码：`true ↦ 3`，`false ↦ 1`。列 `v = (v₀, v₁, v₂)` 是三个位置的奇偶位。

* `mᵢ = Aᵢ*·3^{1-vᵢ}`，`d = min mᵢ`，后继 `Aᵢ' = mᵢ/d`；
* 后继仍为两层 ⇔ 每个 `mᵢ ≤ 3d`（此时 `Aᵢ' = 1` 当 `mᵢ = d`，否则 `3`）；
* `J = A₀*v₀ − 2A₁*v₁ + A₂*v₂`，拆成 `Jpos = A₀*v₀ + A₂*v₂`、`Jneg = 2A₁*v₁`；
* `K = 1 + [v₀ = v₂]`；势函数 `V(A) = 39/24`（`ΣA = 7`）或 `25/24`（其他）。

`table_J`：`J < 3 + 2d`（上穿不可能的来源，§4）。
`table_V`：`K + (2d/3)V(A') − V(A) ≥ (5/24)ΣA`，两边乘 72 后写成自然数不等式（§3）。

两层到两层的转移共 38 种，其中 13 种在 `table_V` 中取等
（Python 复核见 `research_notes/非比例二阶差三条件/scripts_caseA/`）。
-/

namespace Collatz.TwoLayerTable

/-- 状态项：`true ↦ 3`，`false ↦ 1`。 -/
def ent (a : Bool) : ℕ := if a then 3 else 1
/-- `3^{1-v}`。 -/
def col (v : Bool) : ℕ := if v then 1 else 3
/-- 奇偶位。 -/
def bitN (v : Bool) : ℕ := if v then 1 else 0

def m (a v : Bool) : ℕ := ent a * col v

/-- `d = min(m₀, m₁, m₂)`。 -/
def dmin (a0 a1 a2 v0 v1 v2 : Bool) : ℕ :=
  min (m a0 v0) (min (m a1 v1) (m a2 v2))

/-- 后继仍为两层。 -/
def nextOK (a0 a1 a2 v0 v1 v2 : Bool) : Bool :=
  decide (m a0 v0 ≤ 3 * dmin a0 a1 a2 v0 v1 v2) &&
  decide (m a1 v1 ≤ 3 * dmin a0 a1 a2 v0 v1 v2) &&
  decide (m a2 v2 ≤ 3 * dmin a0 a1 a2 v0 v1 v2)

/-- 后继状态项 `mᵢ/d`（两层时取值 1 或 3）。 -/
def nextEnt (mi d : ℕ) : ℕ := if mi = d then 1 else 3

def sumA (a0 a1 a2 : Bool) : ℕ := ent a0 + ent a1 + ent a2

def sumNext (a0 a1 a2 v0 v1 v2 : Bool) : ℕ :=
  nextEnt (m a0 v0) (dmin a0 a1 a2 v0 v1 v2) +
  nextEnt (m a1 v1) (dmin a0 a1 a2 v0 v1 v2) +
  nextEnt (m a2 v2) (dmin a0 a1 a2 v0 v1 v2)

def Jpos (a0 a2 v0 v2 : Bool) : ℕ := ent a0 * bitN v0 + ent a2 * bitN v2
def Jneg (a1 v1 : Bool) : ℕ := 2 * ent a1 * bitN v1

def K (v0 v2 : Bool) : ℕ := if v0 = v2 then 2 else 1

/-- 势函数乘 24。 -/
def V24 (s : ℕ) : ℕ := if s = 7 then 39 else 25

/-- §4：`J < 3 + 2d`。 -/
theorem table_J (a0 a1 a2 v0 v1 v2 : Bool)
    (hmin : (a0 && a1 && a2) = false) (hnext : nextOK a0 a1 a2 v0 v1 v2 = true) :
    Jpos a0 a2 v0 v2 < 3 + 2 * dmin a0 a1 a2 v0 v1 v2 + Jneg a1 v1 := by
  revert hmin hnext
  cases a0 <;> cases a1 <;> cases a2 <;> cases v0 <;> cases v1 <;> cases v2 <;> decide

/-- §3：`72K + 2d·V24(A') ≥ 15ΣA + 3·V24(A)`。 -/
theorem table_V (a0 a1 a2 v0 v1 v2 : Bool)
    (hmin : (a0 && a1 && a2) = false) (hnext : nextOK a0 a1 a2 v0 v1 v2 = true) :
    15 * sumA a0 a1 a2 + 3 * V24 (sumA a0 a1 a2) ≤
      72 * K v0 v2 + 2 * dmin a0 a1 a2 v0 v1 v2 * V24 (sumNext a0 a1 a2 v0 v1 v2) := by
  revert hmin hnext
  cases a0 <;> cases a1 <;> cases a2 <;> cases v0 <;> cases v1 <;> cases v2 <;> decide

/-- `table_J` 的实数形式：`J = Jpos − Jneg < 3 + 2d`。 -/
theorem table_J_real (a0 a1 a2 v0 v1 v2 : Bool)
    (hmin : (a0 && a1 && a2) = false) (hnext : nextOK a0 a1 a2 v0 v1 v2 = true) :
    (Jpos a0 a2 v0 v2 : ℝ) - Jneg a1 v1 < 3 + 2 * (dmin a0 a1 a2 v0 v1 v2 : ℝ) := by
  have h := table_J a0 a1 a2 v0 v1 v2 hmin hnext
  have h' : (Jpos a0 a2 v0 v2 : ℝ) < 3 + 2 * (dmin a0 a1 a2 v0 v1 v2 : ℝ) + Jneg a1 v1 := by
    exact_mod_cast h
  linarith

/-- `d ≥ 1`。 -/
theorem dmin_pos (a0 a1 a2 v0 v1 v2 : Bool) : 1 ≤ dmin a0 a1 a2 v0 v1 v2 := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases v0 <;> cases v1 <;> cases v2 <;> decide

end Collatz.TwoLayerTable
