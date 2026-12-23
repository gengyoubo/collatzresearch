import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # G2：利用对数逼近控制归一化二阶差的周期和 -/
namespace Collatz.G2LogE2
open Real Finset
noncomputable section

/-- Real cycles include the rational cycles c/D as well as integer ones. -/
structure Orbit (S : ℕ) where
  x : ℕ → ℝ
  w : ℕ → ℝ
  pos : ∀ t, 0 < x t
  bit : ∀ t, w t = 0 ∨ w t = 1
  periodic : ∀ t, x (t+S) = x t
  repeatBit : ∀ t, w (t+S) = w t
  step : ∀ t, 2*x (t+1) = (1+2*w t)*x t + w t

variable {S : ℕ}

theorem rotate (f : ℕ → ℝ) (hf : ∀ i, f (i+S) = f i) (p : ℕ) :
    ∑ i ∈ range S, f (i+p) = ∑ i ∈ range S, f i := by
  have h := sum_range_add f p S
  rw [Nat.add_comm p S, sum_range_add] at h
  simp only [show ∀ i, f (S+i) = f i from fun i => by rw [Nat.add_comm, hf],
    show ∀ i, p+i = i+p from Nat.add_comm p] at h
  linarith

theorem cancel (a : ℕ → ℝ) (ha : ∀ i, a (i+S) = a i) (p : ℕ) :
    ∑ i ∈ range S, (1-2*a i+a i*a (i+p)) =
      ∑ i ∈ range S, (a i-1)*(a (i+p)-1) := by
  have h := rotate a ha p
  have e (i : ℕ) : 1-2*a i+a i*a (i+p) =
      (a i-1)*(a (i+p)-1) + (a (i+p)-a i) := by ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, h, sub_self, add_zero]

namespace Orbit
variable (o : Orbit S)

def u (t : ℕ) := log (1+o.w t/(3*o.x t))
def count (t p : ℕ) := ∑ i ∈ range p, o.w (t+i)
def gap := (S : ℝ)*log 2 - o.count 0 S*log 3
def shift (p q : ℕ) := (q : ℝ)*log 3 - (p : ℝ)*log 2
def r (p q t : ℕ) := (3 : ℝ)^q / exp (log 3 * o.count t p)
def ratio (p q t : ℕ) := o.r p q t * o.x (t+p) / o.x t
def z (p q t : ℕ) := o.x t - 2*o.r p q t*o.x (t+p) +
    o.r p q t * o.r p q (t+p)*o.x (t+p+p)

theorem u_nonneg (t : ℕ) : 0 ≤ o.u t := by
  have hx := o.pos t
  have hw : 0 ≤ o.w t := by rcases o.bit t with h|h <;> simp [h]
  exact log_nonneg (le_add_of_nonneg_right (by positivity))

theorem log_step (t : ℕ) : log (o.x (t+1)) - log (o.x t) =
    o.w t*log 3 - log 2 + o.u t := by
  have hx := o.pos t
  have h := o.step t
  unfold u
  rcases o.bit t with hw|hw <;> rw [hw] at h ⊢
  · rw [show o.x (t+1) = o.x t/2 by linarith, log_div hx.ne' (by norm_num)]
    simp
  · have e : o.x (t+1) = 3*o.x t*(1+1/(3*o.x t))/2 := by
      field_simp
      nlinarith
    rw [e, log_div (by positivity) (by norm_num), log_mul (by positivity) (by positivity),
      log_mul (by norm_num) hx.ne']
    ring

theorem log_window (t p : ℕ) :
    log (o.x (t+p)) - log (o.x t) =
      o.count t p * log 3 - (p : ℝ)*log 2 + ∑ i ∈ range p, o.u (t+i) := by
  induction p with
  | zero => simp [count]
  | succ p ih =>
    unfold count at *
    rw [sum_range_succ, sum_range_succ, ← Nat.add_assoc, Nat.cast_succ]
    linarith [o.log_step (t+p)]

theorem full (t : ℕ) : ∑ i ∈ range S, o.u (t+i) = o.gap := by
  have e := o.log_window 0 S
  rw [o.periodic] at e
  simp only [Nat.zero_add] at e
  simp_rw [Nat.add_comm t]
  rw [rotate o.u (by intro i; simp [u, o.periodic, o.repeatBit])]
  unfold gap
  linarith

theorem ratio_eq (p q t : ℕ) : o.ratio p q t =
    exp (shift p q + ∑ i ∈ range p, o.u (t+i)) := by
  have e : shift p q + ∑ i ∈ range p, o.u (t+i) =
      (q : ℝ)*log 3 - log 3 * o.count t p + log (o.x (t+p)) - log (o.x t) := by
    unfold shift
    linarith [o.log_window t p]
  unfold ratio r
  rw [e, exp_sub, exp_add, exp_sub, exp_natCast_mul, exp_log (by norm_num : (0:ℝ)<3),
    exp_log (o.pos _), exp_log (o.pos _)]

theorem normalized (p q t : ℕ) : o.z p q t / o.x t =
    1-2*o.ratio p q t+o.ratio p q t*o.ratio p q (t+p) := by
  have h := o.pos t
  have k := o.pos (t+p)
  unfold z ratio
  field_simp

theorem sum_identity (p q : ℕ) :
    ∑ t ∈ range S, o.z p q t / o.x t =
    ∑ t ∈ range S, (o.ratio p q t-1)*(o.ratio p q (t+p)-1) := by
  simp_rw [o.normalized]
  apply cancel
  intro i
  simp only [o.ratio_eq, Nat.add_right_comm i S, u, o.periodic, o.repeatBit]

theorem ratio_bound {p q : ℕ} {U : ℝ} (hp : p ≤ S)
    (hl : -U ≤ shift p q) (hu : shift p q + o.gap ≤ U) (t : ℕ) :
    |o.ratio p q t - 1| ≤ exp U - 1 := by
  rw [o.ratio_eq]
  have h₁ : 0 ≤ ∑ i ∈ range p, o.u (t+i) := sum_nonneg fun i _ => o.u_nonneg _
  have h₂ : ∑ i ∈ range p, o.u (t+i) ≤ o.gap := by
    rw [← o.full t]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hp) (fun i _ _ => o.u_nonneg _)
  apply abs_le.mpr
  constructor
  · linarith [add_one_le_exp U, add_one_le_exp (shift p q + ∑ i ∈ range p, o.u (t+i))]
  · gcongr; linarith

theorem sum_upper {p q : ℕ} {U : ℝ} (hp : p ≤ S)
    (hl : -U ≤ shift p q) (hu : shift p q + o.gap ≤ U) :
    |∑ t ∈ range S, o.z p q t / o.x t| ≤ (S : ℝ)*(exp U-1)^2 := by
  rw [o.sum_identity]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ range S, (exp U-1)^2 := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, sq]
      have b := o.ratio_bound hp hl hu i
      exact mul_le_mul b (o.ratio_bound hp hl hu _) (abs_nonneg _) ((abs_nonneg _).trans b)
    _ = _ := by simp

theorem reciprocal_step (t : ℕ) :
    4*o.u t ≤ 2/o.x t - 1/o.x (t+1) := by
  have hx := o.pos t
  have h := o.step t
  unfold u
  rcases o.bit t with hw|hw <;> rw [hw] at h ⊢
  · rw [show o.x (t+1) = o.x t/2 by linarith]
    simp
  · rw [show o.x (t+1) = (3*o.x t+1)/2 by linarith]
    calc
      _ ≤ 4*(1/(3*o.x t)) := by
        linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+1/(3*o.x t))]
      _ ≤ _ := by field_simp; linarith

theorem reciprocal : 4*o.gap ≤ ∑ i ∈ range S, 1/o.x i := by
  have h := sum_le_sum (s := range S) fun i _ => o.reciprocal_step i
  have u := o.full 0
  simp only [Nat.zero_add] at u
  have e := rotate (S := S) (fun i => 1/o.x i) (by intro i; rw [o.periodic]) 1
  simp only [← mul_sum, u, sum_sub_distrib, e, show ∀ i, 2/o.x i = 2*(1/o.x i) by
    intro i; ring] at h
  linarith


/-- A nonempty violating interval whenever every signed block would have to
carry at least C times its share of the reciprocal mass. -/
def mass (p t : ℕ) : ℝ := (1/o.x t + 1/o.x (t+p) + 1/o.x (t+p+p))*(1/3)

theorem mass_sum (p : ℕ) : ∑ i ∈ range S, o.mass p i = ∑ i ∈ range S, 1/o.x i := by
  have h := rotate (S := S) (fun i => 1/o.x i) (by intro i; rw [o.periodic])
  unfold mass
  simp only [Nat.add_assoc, ← sum_mul, sum_add_distrib, h]
  ring

def block (f : ℕ → ℝ) (t m : ℕ) := ∑ j ∈ range m, f (t+j)

theorem exclude {p q : ℕ} {U C σ : ℝ} (hp : p ≤ S)
    (hl : -U ≤ shift p q) (hu : shift p q + o.gap ≤ U)
    (hc : 0 ≤ C) (hs : σ = 1 ∨ σ = -1)
    (small : (S : ℝ)*(exp U-1)^2 < C*(4*o.gap))
    {ι : Type} (I : Finset ι) (start len : ι → ℕ)
    (cover : ∀ f : ℕ → ℝ, ∑ i ∈ I, block f (start i) (len i) = ∑ t ∈ range S, f t)
    (localBound : ∀ i ∈ I, C * block (o.mass p) (start i) (len i) ≤
      σ * block (fun t => o.z p q t / o.x t) (start i) (len i)) : False := by
  have h := sum_le_sum localBound
  rw [← mul_sum, ← mul_sum, cover, cover, o.mass_sum] at h
  have lo := (mul_le_mul_of_nonneg_left o.reciprocal hc).trans h
  have hi := abs_le.mp (o.sum_upper hp hl hu)
  rcases hs with rfl|rfl <;> linarith

end Orbit
end
end Collatz.G2LogE2
