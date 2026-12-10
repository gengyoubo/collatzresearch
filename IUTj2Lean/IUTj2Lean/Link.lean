import Mathlib

/-!
# Θ-link：为什么只能传生成元，以及只传生成元为什么带不过 j²

1. `no_valuation_preserving_link`：保持赋值的映射不可能把 q^(j²) 送到 q（j ≥ 2）。
   这对应望月 Rpt2018 (LbΘ)：不存在拓扑域同构 α 使 α(q^(j²)) = q。
   所以 Θ-link 不能是环同构，只能传更少的信息。
2. `nat_gen_hom_unique`：ℕ 到 ℕ 的加法同态只要把 1 送到 1 就是恒等映射。
   值群部分作为抽象的 ℕ 加生成元，除了名字之外没有任何结构。
3. `link_forgets_j2`：只依赖链接所传数据的任何“度数”函数，
   不可能同时在两边都等于真实的算术度（除非 W = 1 或 Q = 0）。
   这对应 SS §2.1.6–2.1.8 和望月 (C11)(C12)(C14)：标准归一化对 q-pilot 是算术度，
   对 Θ-pilot 要再乘平均 j² 才是。
4. `loop_forces_W_eq_one` 和 `absorb_W_cancels`：SS §2.2 的交换图。
   若底边是恒等，回路交换就推出 W = 1；
   若把 W 吸收进底边的粘合，最终比较里 W 正好被约掉。
-/

namespace IUTj2

/-! ## 1. 环同构不存在 -/

/-- 设 `v` 是满足 v(xⁿ) = n · v(x) 的赋值，`α` 保持 `v`（p 进域的连续自同构都保持赋值）。
若 v(q) > 0（坏约化）且 j ≥ 2，则不可能有 α(q^(j²)) = q。 -/
theorem no_valuation_preserving_link {K : Type*} [Monoid K] (v : K → ℤ)
    (hv : ∀ (x : K) (n : ℕ), v (x ^ n) = (n : ℤ) * v x)
    (α : K → K) (hα : ∀ x, v (α x) = v x)
    (q : K) (hq : 0 < v q) (j : ℕ) (hj : 2 ≤ j)
    (hlink : α (q ^ (j ^ 2)) = q) : False := by
  have h1 : v q = ((j ^ 2 : ℕ) : ℤ) * v q := by
    calc v q = v (α (q ^ (j ^ 2))) := by rw [hlink]
      _ = v (q ^ (j ^ 2)) := hα _
      _ = ((j ^ 2 : ℕ) : ℤ) * v q := hv q (j ^ 2)
  have hj2n : 4 ≤ j ^ 2 := by nlinarith
  have hj2 : (4 : ℤ) ≤ ((j ^ 2 : ℕ) : ℤ) := by exact_mod_cast hj2n
  have h2 := mul_le_mul_of_nonneg_right hj2 hq.le
  linarith

/-! ## 2. 值群部分没有额外结构 -/

/-- 从 ℕ 到 ℕ 的加法同态，只要把生成元 1 送到 1，就是恒等映射。
所以“把 Θ 侧的生成元对到 q 侧的生成元”这个对应是唯一的，不含任何数值信息。 -/
theorem nat_gen_hom_unique (φ : ℕ →+ ℕ) (h : φ 1 = 1) : φ = AddMonoidHom.id ℕ :=
  AddMonoidHom.ext_nat (by simp [h])

/-! ## 3. 链接传过去的数据看不见 j² -/

/-- 链接传递的数据（F^{×μ}-prime strip 的简化版）：
单位群部分 `units`（两边同构），加上一个抽象的 ℕ 生成元。
抽象的 ℕ 生成元不携带任何信息（见 `nat_gen_hom_unique`），所以不设字段。 -/
structure Strip (U : Type*) where
  units : U

/-- 具体对象：链接所传的数据，加上在自己环结构里算出的算术度。 -/
structure Concrete (U : Type*) where
  strip : Strip U
  arithDeg : ℝ

/-- 若 Θ 侧和 q 侧传过链接的数据相同（SS §2.1.9：两边本来就是同一种数据，
只是生成元的名字不同），那么任何只依赖这些数据的函数 `f`，
都不可能同时在 Θ 侧等于 W·Q、在 q 侧等于 Q，除非 W = 1 或 Q = 0。 -/
theorem link_forgets_j2 {U : Type*} (f : Strip U → ℝ) (θ q : Concrete U)
    (hlink : θ.strip = q.strip) (W Q : ℝ)
    (hθ : θ.arithDeg = W * Q) (hq : q.arithDeg = Q)
    (hfθ : f θ.strip = θ.arithDeg) (hfq : f q.strip = q.arithDeg) :
    W = 1 ∨ Q = 0 := by
  have h : W * Q = Q := by
    rw [← hθ, ← hq, ← hfθ, ← hfq, hlink]
  have h2 : (W - 1) * Q = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; linarith
  · right; exact h3

/-! ## 4. Scholze–Stix 的交换图 -/

/-- SS §2.2 的图化简成两条路径：从 Θ 侧抽象 pilot 所在的 ℝ 到 q 侧的标准 ℝ。
* 路径一：先走 Θ-link（缩放 `a`），再用 q 侧的归一化（缩放 `b`）；
* 路径二：先用 Θ 侧的归一化（缩放 `s`），再走底边的等同 RΘ = Rq（缩放 `c`）。
图交换就是 b·a = c·s。
按 SS 和望月 (C12)(C14) 都认可的取法：a = 1（链接把 γ_can 对到 γ_can），
b = 1（q 侧标准归一化就是算术度），s = W（Θ 侧要乘平均 j² 才是算术度），
c = 1（要在同一个 ℝ 里比较两边的数）。那么交换推出 W = 1。 -/
theorem loop_forces_W_eq_one (a b c s W : ℝ)
    (ha : a = 1) (hb : b = 1) (hc : c = 1) (hs : s = W)
    (hcomm : b * a = c * s) : W = 1 := by
  subst ha hb hc hs
  linarith

/-- 反过来，如果让底边的粘合吸收掉 W（c = W⁻¹），图确实可以交换；
但这时 Θ 侧任何形如 W·y 的量换到 q 侧都变成 y，最终比较里 W 被约掉。 -/
theorem absorb_W_cancels (W y : ℝ) (hW : W ≠ 0) : W⁻¹ * (W * y) = y := by
  rw [← mul_assoc, inv_mul_cancel₀ hW, one_mul]

end IUTj2
