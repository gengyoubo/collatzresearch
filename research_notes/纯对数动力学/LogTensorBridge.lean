module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

public section

/-! Standalone mirror of the definitions in Basic, MultiPeak and MultiPeakValuation.
    The local namespace keeps this note independent of the umbrella Mathlib import. -/
namespace CollatzTensorNote

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3*n+1)/2

def PeakStep (a b x y : ℕ) : Prop :=
  (∀ j < a, T^[j] x % 2 = 1) ∧ (∀ j < b, T^[a+j] x % 2 = 0) ∧ T^[a+b] x = y

structure PeakCycle (m : ℕ) [NeZero m] where
  a : Fin m → ℕ
  b : Fin m → ℕ
  n : Fin m → ℕ
  ha : ∀ i, 1 ≤ a i
  hb : ∀ i, 1 ≤ b i
  step : ∀ i, PeakStep (a i) (b i) (n i) (n (i+1))

namespace PeakCycle
variable {m : ℕ} [NeZero m]

def R (c : PeakCycle m) : ℕ := ∑ i, c.a i

def u (c : PeakCycle m) (i : Fin m) : ℕ := (c.n i + 1) / 2 ^ c.a i

noncomputable def v3u (c : PeakCycle m) (i : Fin m) : ℕ := multiplicity 3 (c.u i)

theorem R_pos (c : PeakCycle m) : 0 < c.R := by
  unfold R
  exact lt_of_lt_of_le (c.ha 0) (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ _))

end PeakCycle

def HeightValuationCoupling (B : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (c : PeakCycle m) (i : Fin m),
    B c.R ≤ (2 : ℝ) ^ c.a i * (3 : ℝ) ^ c.v3u i

def repeatedOne (m : ℕ) [NeZero m] : PeakCycle m where
  a := fun _ => 1
  b := fun _ => 1
  n := fun _ => 1
  ha := by intro; exact le_rfl
  hb := by intro; exact le_rfl
  step := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have : j = 0 := by omega
      subst j
      decide
    · intro j hj
      have : j = 0 := by omega
      subst j
      decide
    · decide

theorem coupling_iff (B : ℕ → ℝ) :
    HeightValuationCoupling B ↔ ∀ r : ℕ, 0 < r → B r ≤ 2 := by
  constructor
  · intro h r hr
    let _ : NeZero r := ⟨hr.ne'⟩
    have hR : (repeatedOne r).R = r := by simp [PeakCycle.R, repeatedOne]
    have hv : (repeatedOne r).v3u 0 = 0 := by
      have hu : (repeatedOne r).u 0 = 1 := by
        change (1+1 : ℕ) / 2^1 = 1
        decide
      rw [PeakCycle.v3u, hu]
      exact multiplicity_one_right
    have h0 := h r (repeatedOne r) 0
    rw [hR, hv] at h0
    simpa [repeatedOne] using h0
  · intro h m _ c i
    apply le_trans (h _ c.R_pos)
    have ha : (2 : ℝ) ^ 1 ≤ 2 ^ c.a i :=
      pow_le_pow_right₀ (by norm_num) (c.ha i)
    have hv : (1 : ℝ) ≤ 3 ^ c.v3u i := one_le_pow₀ (by norm_num)
    simpa using mul_le_mul ha hv (by norm_num) (by positivity)

/-- Least strictly positive lift of a directed difference, including residue zero. -/
theorem directed_gap (n m r M : ℕ) (hlt : n < m) (_hM : 0 < M)
    (hc : (m - n - 1) % M = r) : r + 1 ≤ m - n := by
  subst r
  have h := Nat.mod_le (m - n - 1) M
  omega

noncomputable def corr (x : ℝ) := Real.log (1 + 1 / (3*x))

theorem exp_corr (x : ℝ) (hx : 0 < x) :
    Real.exp (corr x) - 1 = 1 / (3*x) := by
  unfold corr
  rw [Real.exp_log (by positivity)]
  ring

theorem exterior_identity (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.exp (corr x) - Real.exp (corr y) =
      3 * (y-x) * (Real.exp (corr x) - 1) * (Real.exp (corr y) - 1) := by
  have h := exp_corr x hx
  have k := exp_corr y hy
  rw [show Real.exp (corr x) - Real.exp (corr y) =
      (Real.exp (corr x) - 1) - (Real.exp (corr y) - 1) by ring, h, k]
  field_simp

theorem exterior_bound (x y g : ℝ) (hx : 0 < x) (hy : 0 < y) (hg : g ≤ y-x) :
    3 * g * (Real.exp (corr x) - 1) * (Real.exp (corr y) - 1) ≤
    Real.exp (corr x) - Real.exp (corr y) := by
  rw [exterior_identity x y hx hy, exp_corr x hx, exp_corr y hy]
  gcongr

theorem directed_exterior_bound (n m r M : ℕ) (hn : 0 < n) (hlt : n < m)
    (hM : 0 < M) (hc : (m - n - 1) % M = r) :
    3 * ((r : ℝ)+1) * (Real.exp (corr n) - 1) * (Real.exp (corr m) - 1) ≤
      Real.exp (corr n) - Real.exp (corr m) := by
  have hm : 0 < m := lt_trans hn hlt
  apply exterior_bound _ _ _ (by positivity) (by positivity)
  have h := directed_gap n m r M hlt hM hc
  rw [le_sub_iff_add_le]
  have he : r + 1 + n ≤ m := by omega
  exact_mod_cast he

end CollatzTensorNote
