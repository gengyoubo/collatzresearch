import CollatzLean.CosProduct
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries

/-!
# ln cos 的 ζ(2k) 级数

  ln cos u = − Σ_{k≥1} (2^{2k} − 1)·ζ(2k) / (k·π^{2k}) · u^{2k}，  |u| < π/2。

步骤：

1. 奇数项的和：Σ_n 1/(2n+1)^s = (1 − 2^{−s})·ζ(s)（`hasSum_odd_zetaNat`）。
2. 由余弦乘积 `tendsto_euler_cos_prod` 取对数：ln cos u = Σ_n ln(1 − tₙ)，
   tₙ = 4u²/((2n+1)²π²)（`hasSum_log_one_sub_cosTerm`）。
3. 每个 −ln(1 − tₙ) = Σ_k tₙ^{k+1}/(k+1)，所有项非负，交换两重求和（`hasSum_log_cos`）。
4. 实的 ζ 与 Mathlib 的 `riemannZeta` 一致（`zetaNat_eq_riemannZeta`），得到复数形式
   `hasSum_log_cos_zeta`。

下标 `k` 对应公式里的 `k + 1`。这是 ln F_x(z) 的 ζ(2k) 展开的准备工作。
-/

namespace Collatz

open Filter Real
open scoped Topology

/-! ## 实的 ζ(s) 与奇数项的和 -/

/-- 实的 ζ(s) = Σ_{n≥0} 1/(n+1)^s（自然数指数）。 -/
noncomputable def zetaNat (s : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s

theorem summable_zetaNat {s : ℕ} (hs : 2 ≤ s) :
    Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s := by
  have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ s) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by omega))
  simpa only [Nat.cast_add, Nat.cast_one] using this

/-- 奇数项：Σ_n 1/(2n+1)^s = (1 − 1/2^s)·ζ(s)。 -/
theorem hasSum_odd_zetaNat {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun n : ℕ => 1 / (2 * (n : ℝ) + 1) ^ s) ((1 - 1 / 2 ^ s) * zetaNat s) := by
  set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ s with hgdef
  have hgs : Summable g := summable_zetaNat hs
  have hg : HasSum g (zetaNat s) := hgs.hasSum
  have hodd : HasSum (fun k => g (2 * k + 1)) (1 / 2 ^ s * zetaNat s) := by
    convert hg.mul_left (1 / 2 ^ s) using 1
    ext k
    simp only [hgdef]
    push_cast
    rw [show (2 * (k : ℝ) + 1 + 1) = 2 * ((k : ℝ) + 1) by ring, mul_pow]
    field_simp
  have he : Summable (fun k => g (2 * k)) :=
    hgs.comp_injective (i := fun k : ℕ => 2 * k) (fun a b h => by simpa using h)
  have hsum := he.hasSum.even_add_odd hodd
  have hE : ∑' k, g (2 * k) = (1 - 1 / 2 ^ s) * zetaNat s := by
    have := hg.unique hsum
    linarith
  rw [← hE]
  convert he.hasSum using 1
  ext k
  simp only [hgdef]
  push_cast
  ring_nf

/-! ## ln cos u = Σ ln(1 − tₙ) -/

/-- 余弦乘积的第 n 个量 tₙ = 4u²/((2n+1)²π²)。 -/
noncomputable def cosTerm (u : ℝ) (n : ℕ) : ℝ := 4 * u ^ 2 / ((2 * (n : ℝ) + 1) ^ 2 * π ^ 2)

theorem cosTerm_nonneg (u : ℝ) (n : ℕ) : 0 ≤ cosTerm u n := by
  unfold cosTerm
  positivity

theorem cosTerm_lt_one {u : ℝ} (hu : |u| < π / 2) (n : ℕ) : cosTerm u n < 1 := by
  unfold cosTerm
  have hπ : 0 < π := Real.pi_pos
  have h1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hu2 : 4 * u ^ 2 < π ^ 2 := by
    have := abs_lt.mp hu
    nlinarith [sq_abs u, abs_nonneg u]
  rw [div_lt_one (by positivity)]
  nlinarith [sq_nonneg π]

/-- 由余弦乘积取对数：ln cos u = Σ_n ln(1 − tₙ)。 -/
theorem hasSum_log_one_sub_cosTerm {u : ℝ} (hu : |u| < π / 2) :
    HasSum (fun n => Real.log (1 - cosTerm u n)) (Real.log (Real.cos u)) := by
  have hcos : 0 < Real.cos u := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [abs_lt.mp hu]
  have hpos (n : ℕ) : 0 < 1 - cosTerm u n := by linarith [cosTerm_lt_one hu n]
  have hprod := tendsto_euler_cos_prod (show |u| < π by linarith [Real.pi_pos])
  have hlog := ((Real.continuousAt_log hcos.ne').tendsto).comp hprod
  -- 部分和 = 部分积的对数
  have hpartial : ∀ N, ∑ n ∈ Finset.range N, (-Real.log (1 - cosTerm u n)) =
      -Real.log (∏ j ∈ Finset.range N, (1 - 4 * u ^ 2 / ((2 * (j : ℝ) + 1) ^ 2 * π ^ 2))) := by
    intro N
    show _ = -Real.log (∏ j ∈ Finset.range N, (1 - cosTerm u j))
    rw [Real.log_prod (fun j _ => (hpos j).ne'), Finset.sum_neg_distrib]
  have hneg : HasSum (fun n => -Real.log (1 - cosTerm u n)) (-Real.log (Real.cos u)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · simp_rw [hpartial]
      exact hlog.neg
    · intro n
      have := Real.log_nonpos (hpos n).le (by linarith [cosTerm_nonneg u n])
      linarith
  simpa using hneg.neg

/-! ## 交换两重求和 -/

/-- **ln cos 的 ζ 级数（实形式）**：|u| < π/2 时
ln cos u = −Σ_{k≥0} (2^{2(k+1)} − 1)·ζ(2(k+1)) / ((k+1)·π^{2(k+1)}) · u^{2(k+1)}。 -/
theorem hasSum_log_cos {u : ℝ} (hu : |u| < π / 2) :
    HasSum (fun k : ℕ => -(((2 : ℝ) ^ (2 * (k + 1)) - 1) * zetaNat (2 * (k + 1)) /
        (((k : ℝ) + 1) * π ^ (2 * (k + 1)))) * u ^ (2 * (k + 1)))
      (Real.log (Real.cos u)) := by
  have hπ : 0 < π := Real.pi_pos
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ × ℕ → ℝ,
      f = fun p => cosTerm u p.1 ^ (p.2 + 1) / ((p.2 : ℝ) + 1) := ⟨_, rfl⟩
  have hf0 : 0 ≤ f := fun p => by
    simp only [hfdef, Pi.zero_apply]
    exact div_nonneg (pow_nonneg (cosTerm_nonneg u _) _) (by positivity)
  -- 每个 n：Σ_k f(n,k) = −ln(1 − tₙ)
  have hrow (n : ℕ) : HasSum (fun k => f (n, k)) (-Real.log (1 - cosTerm u n)) := by
    have hx : |cosTerm u n| < 1 := by
      rw [abs_of_nonneg (cosTerm_nonneg u n)]
      exact cosTerm_lt_one hu n
    have h := Real.hasSum_pow_div_log_of_abs_lt_one hx
    simp only [hfdef]
    exact h
  have hcol := (hasSum_log_one_sub_cosTerm hu).neg
  have hsf : Summable f := by
    rw [summable_prod_of_nonneg hf0]
    refine ⟨fun n => (hrow n).summable, ?_⟩
    simp_rw [fun n => (hrow n).tsum_eq]
    exact hcol.summable
  have htot : HasSum f (-Real.log (Real.cos u)) := by
    have h1 := hsf.hasSum.prod_fiberwise fun n => hrow n
    rw [hcol.unique h1]
    exact hsf.hasSum
  -- 交换：对每个 k，Σ_n f(n,k) = (4u²/π²)^{k+1}/(k+1)·(1 − 1/2^{2(k+1)})·ζ(2(k+1))
  have hswap : HasSum (fun p : ℕ × ℕ => f p.swap) (-Real.log (Real.cos u)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr htot
  have hcolk (k : ℕ) : HasSum (fun n => f (n, k))
      ((4 * u ^ 2 / π ^ 2) ^ (k + 1) / ((k : ℝ) + 1) *
        ((1 - 1 / 2 ^ (2 * (k + 1))) * zetaNat (2 * (k + 1)))) := by
    have h := (hasSum_odd_zetaNat (s := 2 * (k + 1)) (by omega)).mul_left
      ((4 * u ^ 2 / π ^ 2) ^ (k + 1) / ((k : ℝ) + 1))
    convert h using 1
    ext n
    simp only [hfdef, cosTerm]
    rw [div_pow, div_pow, mul_pow, pow_mul]
    have hn : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    rw [mul_pow ((2 * (n : ℝ) + 1) ^ 2)]
    ring
  have hk := hswap.prod_fiberwise fun k => hcolk k
  have hres := hk.neg
  rw [neg_neg] at hres
  convert hres using 1
  ext k
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul,
    show (4 : ℝ) ^ (k + 1) = 2 ^ (2 * (k + 1)) by rw [pow_mul]; norm_num]
  have h2 : (2 : ℝ) ^ (2 * (k + 1)) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hp : π ^ (2 * (k + 1)) ≠ 0 := by positivity
  field_simp

/-! ## 与 Mathlib 的 riemannZeta 对接 -/

theorem zetaNat_eq_riemannZeta {s : ℕ} (hs : 2 ≤ s) : (zetaNat s : ℂ) = riemannZeta s := by
  have hre : 1 < (s : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre, zetaNat, Complex.ofReal_tsum]
  congr 1
  ext n
  rw [Complex.cpow_natCast]
  push_cast
  rfl

/-- **ln cos 的 ζ(2k) 级数**（用 Mathlib 的 `riemannZeta`）：|u| < π/2 时
ln cos u = −Σ_{k≥1} (2^{2k} − 1)·ζ(2k) / (k·π^{2k}) · u^{2k}（下标 k 对应 k + 1）。 -/
theorem hasSum_log_cos_zeta {u : ℝ} (hu : |u| < π / 2) :
    HasSum (fun k : ℕ => -(((2 : ℂ) ^ (2 * (k + 1)) - 1) * riemannZeta ((2 * (k + 1) : ℕ) : ℂ) /
        (((k : ℂ) + 1) * (π : ℂ) ^ (2 * (k + 1)))) * (u : ℂ) ^ (2 * (k + 1)))
      (Real.log (Real.cos u) : ℂ) := by
  have h := Complex.hasSum_ofReal.mpr (hasSum_log_cos hu)
  convert h using 1
  ext k
  rw [← zetaNat_eq_riemannZeta (by omega)]
  push_cast
  ring

end Collatz
