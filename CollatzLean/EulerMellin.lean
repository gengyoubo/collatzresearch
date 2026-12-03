import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # 欧拉型乘积的对数、Mellin 变换与变指数 Dirichlet 级数 -/

namespace Collatz

open Set MeasureTheory
open scoped Topology

/-- `b n` represents the exponent of the factor indexed by `n + 1`. -/
noncomputable def eulerProductLog (b : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, b n * Real.log (1 - Real.exp (-((n + 1 : ℕ) : ℝ) * t))

/-- The Dirichlet series of the Euler-factor exponents. -/
noncomputable def eulerProductDirichlet (b : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (b n : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s

private def logPairFrequency (i : ℕ × ℕ) : ℕ := (i.1 + 1) * (i.2 + 1)

private noncomputable def logPairCoeff (b : ℕ → ℝ) (i : ℕ × ℕ) : ℝ :=
  -(b i.1) / ((i.2 + 1 : ℕ) : ℝ)

private theorem logPairFrequency_pos (i : ℕ × ℕ) : 0 < logPairFrequency i := by
  unfold logPairFrequency
  positivity

private theorem logPairCoeff_summable {b : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hb : Summable fun n : ℕ => |b n| / ((n + 1 : ℕ) : ℝ) ^ σ) :
    Summable fun i : ℕ × ℕ => |logPairCoeff b i| / (logPairFrequency i : ℝ) ^ σ := by
  have hp : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (σ + 1) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (σ + 1)) 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith))
  refine (hb.mul_of_nonneg hp (fun _ => by positivity) (fun _ => by positivity)).congr ?_
  intro i
  have hn : (0 : ℝ) < ((i.2 + 1 : ℕ) : ℝ) := by positivity
  simp only [logPairCoeff, logPairFrequency, Nat.cast_mul, abs_div, abs_neg,
    abs_of_pos hn, Real.mul_rpow (show (0 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) by positivity) hn.le,
    Real.rpow_add_one hn.ne']
  ring

private theorem hasSum_logPair_fiber (b : ℕ → ℝ) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun r : ℕ => logPairCoeff b (m, r) * Real.exp (-(logPairFrequency (m, r) : ℝ) * t))
      (b m * Real.log (1 - Real.exp (-((m + 1 : ℕ) : ℝ) * t))) := by
  let x : ℝ := Real.exp (-((m + 1 : ℕ) : ℝ) * t)
  have hx : |x| < 1 := by
    dsimp only [x]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff, neg_mul]
    exact neg_neg_of_pos (by positivity)
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hx).mul_left (-b m)
  convert h using 1
  · ext r
    dsimp only [x, logPairCoeff, logPairFrequency]
    rw [← Real.exp_natCast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring_nf
  · ring

private theorem hasSum_logPair {b : ℕ → ℝ} {σ t : ℝ} (ht : 0 < t)
    (ha : Summable fun i : ℕ × ℕ => |logPairCoeff b i| / (logPairFrequency i : ℝ) ^ σ) :
    HasSum (fun i : ℕ × ℕ => logPairCoeff b i * Real.exp (-(logPairFrequency i : ℝ) * t))
      (eulerProductLog b t) := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero σ t ht).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim' : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ σ * Real.exp (-(n : ℝ) * t))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_comm t] using hlim
  obtain ⟨C, hC⟩ := hlim'.bddAbove_range
  have hf : Summable (fun i : ℕ × ℕ =>
      ‖logPairCoeff b i * Real.exp (-(logPairFrequency i : ℝ) * t)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (ha.mul_left C)
    have hp : (0 : ℝ) < (logPairFrequency i : ℝ) := by exact_mod_cast logPairFrequency_pos i
    have hz := hC (Set.mem_range_self (logPairFrequency i))
    have he : Real.exp (-(logPairFrequency i : ℝ) * t) ≤ C / (logPairFrequency i : ℝ) ^ σ := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
      rw [mul_comm]
      exact hz
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ |logPairCoeff b i| * (C / (logPairFrequency i : ℝ) ^ σ) :=
        mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = _ := by ring
  have hs := hf.of_norm.hasSum
  have houter := hs.prod_fiberwise (fun m => hasSum_logPair_fiber b m ht)
  rw [eulerProductLog, houter.tsum_eq]
  exact hs

/-- Mellin transform of a log Euler product in a half-plane of absolute convergence. -/
theorem mellin_eulerProductLog {b : ℕ → ℝ} {s : ℂ} (hs : 0 < s.re)
    (hb : Summable fun n : ℕ => |b n| / ((n + 1 : ℕ) : ℝ) ^ s.re) :
    mellin (fun t => (eulerProductLog b t : ℂ)) s =
      -Complex.Gamma s * riemannZeta (s + 1) * eulerProductDirichlet b s := by
  have ha := logPairCoeff_summable hs hb
  have h := hasSum_mellin (ι := ℕ × ℕ)
    (a := fun i => (logPairCoeff b i : ℂ)) (p := fun i => (logPairFrequency i : ℝ))
    (fun i => Or.inr (by exact_mod_cast logPairFrequency_pos i)) hs
    (fun t ht => by
      simpa only [Complex.ofReal_mul] using Complex.hasSum_ofReal.mpr (hasSum_logPair ht ha))
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using ha)
  let u := fun n : ℕ => (b n : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s
  let v := fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ (s + 1)
  have hu : Summable (fun n => ‖u n‖) := by
    refine hb.congr fun n => ?_
    have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    simpa only [u, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_natCast] using
      congrArg (fun x : ℝ => |b n| / x)
        (Complex.norm_cpow_eq_rpow_re_of_pos hp s).symm
  have hs₁ : 1 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hv : Summable (fun n => ‖v n‖) :=
    ((summable_nat_add_iff (f := fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (s + 1)) 1).mpr
      (Complex.summable_one_div_nat_cpow.mpr hs₁)).norm
  have hterm (i : ℕ × ℕ) :
      Complex.Gamma s * (logPairCoeff b i : ℂ) / ((logPairFrequency i : ℝ) : ℂ) ^ s =
        -Complex.Gamma s * (u i.1 * v i.2) := by
    have h₁ : (0 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by positivity
    have h₂ : ((i.2 + 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero i.2
    simp only [u, v, logPairCoeff, logPairFrequency, Complex.ofReal_div, Complex.ofReal_neg,
      Nat.cast_mul, Complex.ofReal_mul]
    rw [Complex.ofReal_mul_cpow h₁]
    simp only [Complex.ofReal_natCast]
    rw [Complex.cpow_add s 1 h₂, Complex.cpow_one]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [← h.tsum_eq]
  simp_rw [hterm]
  rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hu hv]
  have hzeta : (∑' n, v n) = riemannZeta (s + 1) := by
    simpa only [v, Nat.cast_add, Nat.cast_one] using
      (zeta_eq_tsum_one_div_nat_add_one_cpow hs₁).symm
  rw [hzeta]
  unfold eulerProductDirichlet
  change -Complex.Gamma s * ((∑' n, u n) * riemannZeta (s + 1)) =
    -Complex.Gamma s * riemannZeta (s + 1) * ∑' n, u n
  ring

/-- Apply the logarithmic transform to a function given by its actual Euler product. -/
theorem mellin_log_of_eulerProduct {b : ℕ → ℝ} {G : ℝ → ℝ} {s : ℂ} (hs : 0 < s.re)
    (hb : Summable fun n : ℕ => |b n| / ((n + 1 : ℕ) : ℝ) ^ s.re)
    (hG : ∀ t > 0, HasProd
      (fun n : ℕ => (1 - Real.exp (-((n + 1 : ℕ) : ℝ) * t)) ^ b n) (G t)) :
    mellin (fun t => (Real.log (G t) : ℂ)) s =
      -Complex.Gamma s * riemannZeta (s + 1) * eulerProductDirichlet b s := by
  rw [← mellin_eulerProductLog hs hb]
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hf (n : ℕ) : 0 < 1 - Real.exp (-((n + 1 : ℕ) : ℝ) * t) := by
    rw [sub_pos, Real.exp_lt_one_iff, neg_mul]
    exact neg_neg_of_pos (by positivity)
  have hlogs := (hasSum_logPair ht' (logPairCoeff_summable hs hb)).prod_fiberwise
    (fun m => hasSum_logPair_fiber b m ht')
  have hlogs' : HasSum
      (fun n : ℕ => Real.log ((1 - Real.exp (-((n + 1 : ℕ) : ℝ) * t)) ^ b n))
      (eulerProductLog b t) := by
    convert hlogs using 1
    ext n
    rw [Real.log_rpow (hf n), mul_comm]
  have hprod := Real.hasProd_of_hasSum_log
    (fun n => Real.rpow_pos_of_pos (hf n) _) hlogs'
  change (t : ℂ) ^ (s - 1) • (Real.log (G t) : ℂ) =
    (t : ℂ) ^ (s - 1) • (eulerProductLog b t : ℂ)
  rw [← hprod.unique (hG t ht'), Real.log_exp]

/-- The variable-exponent alternating power series. `k n` represents the exponent of `n + 1`. -/
noncomputable def alternatingPowerSeries (k : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ k n * z ^ n

/-- The Mellin identity for `log(-F_k(e^{-t}))` under the Euler-product convergence hypotheses. -/
theorem mellin_log_neg_alternatingPowerSeries {k b : ℕ → ℝ} {s : ℂ} (hs : 0 < s.re)
    (hb : Summable fun n : ℕ => |b n| / ((n + 1 : ℕ) : ℝ) ^ s.re)
    (hprod : ∀ t > 0, HasProd
      (fun n : ℕ => (1 - Real.exp (-((n + 1 : ℕ) : ℝ) * t)) ^ b n)
      (-alternatingPowerSeries k (Real.exp (-t)))) :
    mellin (fun t => (Real.log (-alternatingPowerSeries k (Real.exp (-t))) : ℂ)) s =
      -Complex.Gamma s * riemannZeta (s + 1) * eulerProductDirichlet b s :=
  mellin_log_of_eulerProduct hs hb hprod

/-- The term of index `n + 1` of the alternating reciprocal-power Dirichlet series. -/
noncomputable def alternatingReciprocalTerm (k : ℕ → ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (s + (k n : ℂ))

/-- `H_k(s)`, interpreted as a sum whenever the terms are absolutely summable. -/
noncomputable def alternatingReciprocalSeries (k : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, alternatingReciprocalTerm k s n

/-- A uniform lower bound on the exponents gives an absolute convergence half-plane. -/
theorem summable_norm_alternatingReciprocalTerm {k : ℕ → ℝ} {s : ℂ} {a : ℝ}
    (hk : ∀ n, a ≤ k n) (hs : 1 < s.re + a) :
    Summable (fun n => ‖alternatingReciprocalTerm k s n‖) := by
  have hp : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (s.re + a)) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (s.re + a)) 1).mpr
      (Real.summable_one_div_nat_rpow.mpr hs)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hp
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos n
  have hn' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := zero_lt_one.trans_le hn
  rw [alternatingReciprocalTerm, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn', Complex.add_re,
    Complex.ofReal_re]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn' _) <|
    Real.rpow_le_rpow_of_exponent_le hn (by linarith [hk n])

/-- Positive integer exponents admit absolute convergence throughout `Re s > 0`. -/
theorem summable_norm_alternatingReciprocalTerm_of_pos {k : ℕ → ℕ} {s : ℂ}
    (hk : ∀ n, 0 < k n) (hs : 0 < s.re) :
    Summable (fun n => ‖alternatingReciprocalTerm (fun n => (k n : ℝ)) s n‖) := by
  apply summable_norm_alternatingReciprocalTerm (a := 1)
  · intro n
    exact_mod_cast hk n
  · linarith

/-- An exponent bound strictly above one gives the real reciprocal sum at `s = 0`. -/
theorem hasSum_alternatingReciprocalSeries_zero {k : ℕ → ℝ} {a : ℝ}
    (hk : ∀ n, a ≤ k n) (ha : 1 < a) :
    ∃ X : ℝ, HasSum (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ k n) X ∧
      alternatingReciprocalSeries k 0 = (X : ℂ) := by
  have h := (summable_norm_alternatingReciprocalTerm hk
    (s := 0) (by simpa using ha)).of_norm.hasSum
  have hc : HasSum
      (fun n : ℕ => (((-1 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) ^ k n : ℝ) : ℂ))
      (alternatingReciprocalSeries k 0) := by
    refine h.congr_fun fun n => ?_
    have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [alternatingReciprocalTerm, zero_add, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow hn, ← Complex.ofReal_neg, ← Complex.ofReal_one,
      ← Complex.ofReal_pow, ← Complex.ofReal_div]
  have hr := Complex.hasSum_re hc
  simp only [Complex.ofReal_re] at hr
  exact ⟨_, hr, hc.unique (Complex.hasSum_ofReal.mpr hr)⟩

/-! ## 交错 zeta 函数与 Fermi–Dirac 积分

`η(s) = Σ (-1)^{n-1}/n^s = (1 - 2^{1-s}) ζ(s)`，以及
`∫₀^∞ t^{s-1}/(1+e^t) dt = (1 - 2^{1-s}) Γ(s) ζ(s)`（Re s > 1），
`∫₀^∞ t^{s-1} log(1+e^{-t}) dt = (1 - 2^{-s}) Γ(s) ζ(s+1)`（Re s > 0）。 -/

/-- 交错 zeta 函数：`Σ (-1)^{n-1}/n^s = (1 - 2^{1-s}) ζ(s)`（Re s > 1）。下标 `n` 对应 `n + 1`。 -/
theorem hasSum_alternating_zeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ) ^ s)
      ((1 - 2 ^ (1 - s)) * riemannZeta s) := by
  set g : ℕ → ℂ := fun n => 1 / ((n + 1 : ℕ) : ℂ) ^ s with hg
  have hgs : Summable (fun n => ‖g n‖) :=
    ((summable_nat_add_iff (f := fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) 1).mpr
      (Complex.summable_one_div_nat_cpow.mpr hs)).norm
  have hζ : HasSum g (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simpa only [hg, Nat.cast_add, Nat.cast_one] using hgs.of_norm.hasSum
  have h2 : (2 : ℂ) ^ s ≠ 0 := by simp
  -- 奇数位：g (2k+1) = 2^{-s} g k
  have hodd_eq (k : ℕ) : g (2 * k + 1) = (2 : ℂ) ^ (-s) * g k := by
    have hk : ((2 * k + 1 + 1 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) := by
      push_cast; ring
    simp only [hg, hk, Complex.natCast_mul_cpow, Complex.cpow_neg]
    push_cast
    field_simp
  have hO : HasSum (fun k => g (2 * k + 1)) ((2 : ℂ) ^ (-s) * riemannZeta s) := by
    simpa only [hodd_eq] using hζ.mul_left ((2 : ℂ) ^ (-s))
  have hE : HasSum (fun k => g (2 * k)) (riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s) := by
    have he : Summable (fun k => g (2 * k)) :=
      hgs.of_norm.comp_injective (i := fun k : ℕ => 2 * k) (fun a b h => by simpa using h)
    have := he.hasSum.even_add_odd hO
    convert he.hasSum using 1
    linear_combination hζ.unique this
  have hval : riemannZeta s - (2 : ℂ) ^ (-s) * riemannZeta s +
      -((2 : ℂ) ^ (-s) * riemannZeta s) = (1 - 2 ^ (1 - s)) * riemannZeta s := by
    rw [Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one, Complex.cpow_neg]
    field_simp
    ring
  rw [← hval]
  refine HasSum.even_add_odd (f := fun n : ℕ => (-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ) ^ s) ?_ ?_
  · refine hE.congr_fun fun k => ?_
    simp [hg, pow_mul, div_eq_mul_inv]
  · refine hO.neg.congr_fun fun k => ?_
    simp [hg, pow_succ, pow_mul, div_eq_mul_inv]

/-- `∫₀^∞ t^{s-1}/(1+e^t) dt = (1 - 2^{1-s}) Γ(s) ζ(s)`（Re s > 1）。 -/
theorem mellin_inv_one_add_exp {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ => (((1 + Real.exp t)⁻¹ : ℝ) : ℂ)) s =
      (1 - 2 ^ (1 - s)) * Complex.Gamma s * riemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  have h := hasSum_mellin (ι := ℕ) (a := fun n => (-1 : ℂ) ^ n)
    (p := fun n => ((n + 1 : ℕ) : ℝ)) (F := fun t : ℝ => (((1 + Real.exp t)⁻¹ : ℝ) : ℂ))
    (fun n => Or.inr (by positivity)) hs0 ?_ ?_
  · refine h.unique ?_
    convert (hasSum_alternating_zeta hs).mul_left (Complex.Gamma s) using 1
    · ext n
      simp only [Complex.ofReal_natCast, mul_div_assoc]
    · ring
  · intro t ht
    have ht' : 0 < t := ht
    have hr : |-Real.exp (-t)| < 1 := by
      rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      linarith
    have hgeom := (hasSum_geometric_of_abs_lt_one hr).mul_left (Real.exp (-t))
    have hreal : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * Real.exp (-((n + 1 : ℕ) : ℝ) * t))
        ((1 + Real.exp t)⁻¹) := by
      convert hgeom using 1
      · ext n
        have he : Real.exp (-((n + 1 : ℕ) : ℝ) * t) = Real.exp (-t) * Real.exp (-t) ^ n := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [he, neg_pow]
        ring
      · have h1 : 1 + Real.exp t ≠ 0 := by positivity
        rw [Real.exp_neg]
        field_simp
        rw [sub_neg_eq_add, add_comm (Real.exp t), div_self h1]
    convert Complex.hasSum_ofReal.mpr hreal using 1
    ext n
    push_cast
    ring
  · refine ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ s.re) 1).mpr
      (Real.summable_one_div_nat_rpow.mpr hs)).congr fun n => ?_
    simp

/-- `∫₀^∞ t^{s-1} log(1+e^{-t}) dt = (1 - 2^{-s}) Γ(s) ζ(s+1)`（Re s > 0）。
这是 `P_S` 中因子 `log(1 + e^{-y})` 的 Mellin 变换。 -/
theorem mellin_log_one_add_exp_neg {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ => (Real.log (1 + Real.exp (-t)) : ℂ)) s =
      (1 - 2 ^ (-s)) * Complex.Gamma s * riemannZeta (s + 1) := by
  have hs₁ : 1 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have h := hasSum_mellin (ι := ℕ) (a := fun n => (-1 : ℂ) ^ n / ((n + 1 : ℕ) : ℂ))
    (p := fun n => ((n + 1 : ℕ) : ℝ))
    (F := fun t : ℝ => (Real.log (1 + Real.exp (-t)) : ℂ))
    (fun n => Or.inr (by positivity)) hs ?_ ?_
  · refine h.unique ?_
    have hη := (hasSum_alternating_zeta hs₁).mul_left (Complex.Gamma s)
    rw [show (1 : ℂ) - (s + 1) = -s by ring] at hη
    convert hη using 1
    · ext n
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      simp only [Complex.ofReal_natCast]
      rw [Complex.cpow_add _ _ hn, Complex.cpow_one]
      field_simp
    · ring
  · intro t ht
    have ht' : 0 < t := ht
    have hr : |-Real.exp (-t)| < 1 := by
      rw [abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      linarith
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hr).neg
    rw [sub_neg_eq_add, neg_neg] at hlog
    have hreal : HasSum
        (fun n : ℕ => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) * Real.exp (-((n + 1 : ℕ) : ℝ) * t))
        (Real.log (1 + Real.exp (-t))) := by
      convert hlog using 1
      ext n
      have he : Real.exp (-((n + 1 : ℕ) : ℝ) * t) = Real.exp (-t) ^ (n + 1) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        ring
      rw [he, neg_pow (Real.exp (-t)), pow_succ (-1 : ℝ)]
      push_cast
      ring
    convert Complex.hasSum_ofReal.mpr hreal using 1
    ext n
    push_cast
    ring
  · refine ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ (s.re + 1)) 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by linarith))).congr fun n => ?_
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_add_one hn.ne']
    simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    field_simp

end Collatz
