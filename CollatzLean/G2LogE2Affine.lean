import CollatzLean.G2LogE2Chain

/-! # G2：临界点之后的仿射坐标 -/
namespace Collatz.G2LogE2.Orbit
open Finset Real
noncomputable section
variable {S : ℕ} (o : Orbit S) {p q t m : ℕ}

def D (t j : ℕ) := exp ((j:ℝ)*log 2 - log 3*o.count t j)
def B (t j : ℕ) := o.D t j * o.x (t+j) - o.x t
def diff (f : ℕ → ℕ → ℝ) (p t j : ℕ) := f t j - 2*f (t+p) j + f (t+p+p) j
def avg (f : ℕ → ℕ → ℝ) (p t j : ℕ) := (f t j + f (t+p) j + f (t+p+p) j)/3

theorem dpos (t j : ℕ) : 0 < o.D t j := exp_pos _

theorem affine (t j : ℕ) :
    o.D t j * o.x (t+j) = o.x t * exp (∑ i ∈ range j, o.u (t+i)) := by
  have h : (j:ℝ)*log 2 - log 3*o.count t j + log (o.x (t+j)) =
      log (o.x t) + ∑ i ∈ range j, o.u (t+i) := by linarith [o.log_window t j]
  apply_fun exp at h
  rwa [exp_add, exp_add, exp_log (o.pos _), exp_log (o.pos _)] at h

theorem affine_bounds (t : ℕ) {j : ℕ} (hj : j ≤ S) :
    o.x t ≤ o.D t j * o.x (t+j) ∧ o.D t j * o.x (t+j) ≤ o.x t * exp o.gap := by
  rw [o.affine]
  have h := o.pos t
  constructor
  · exact le_mul_of_one_le_right h.le (one_le_exp (by exact sum_nonneg fun _ _ => o.u_nonneg _))
  · apply mul_le_mul_of_nonneg_left _ h.le
    apply exp_le_exp.mpr
    rw [← o.full t]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun i _ _ => o.u_nonneg _)

theorem count_slide (t p j : ℕ) :
    o.count (t+j) p = o.count t p + o.count (t+p) j - o.count t j := by
  have h := o.count_add t j
  have h' := o.count_add (t+j) p
  rw [Nat.add_right_comm t j p] at h'
  linarith [o.count_add t p, o.count_add (t+p) j]

theorem r_slide (h : o.count t p = q) (j : ℕ) :
    o.D t j * o.r p q (t+j) = o.D (t+p) j := by
  unfold D r
  have hq : (3:ℝ)^q = exp ((q:ℝ)*log 3) := by rw [exp_natCast_mul, exp_log (by norm_num)]
  rw [o.count_slide, h, hq, ← exp_sub, ← exp_add]
  congr 1
  ring

theorem r_one (h : o.count t p = q) : o.r p q t = 1 := by
  unfold r
  rw [h,mul_comm,exp_natCast_mul,exp_log (by norm_num)]
  exact div_self (by positivity)

theorem crit_z (h : o.critical p q t) :
    o.z p q t = o.x t - 2*o.x (t+p) + o.x (t+p+p) := by
  simp [z, o.r_one h.1, o.r_one h.2]

theorem z_slide (h : o.critical p q t) (j : ℕ) :
    o.D t j * o.z p q (t+j) = o.z p q t + diff o.B p t j := by
  rw [o.crit_z h]
  unfold z diff B
  rw [Nat.add_right_comm t j p, Nat.add_right_comm (t+p) j p]
  have a := o.r_slide h.1 j
  have b := o.r_slide h.2 j
  rw [← b, ← a]
  ring

theorem step_DB (t j : ℕ) :
    o.D t (j+1) = 2*o.D t j/(1+2*o.w (t+j)) ∧
    o.B t (j+1) = o.B t j + o.D t j*o.w (t+j)/3 := by
  have d : o.D t (j+1) = 2*o.D t j/(1+2*o.w (t+j)) := by
    unfold D count
    rw [sum_range_succ, Nat.cast_succ, show ∀ a b : ℝ, ((j:ℝ)+1)*log 2-log 3*(a+b) =
      log 2 + ((j:ℝ)*log 2-log 3*a) - log 3*b by intros; ring, exp_sub, exp_add,
      exp_log (by norm_num)]
    rcases o.bit (t+j) with hw|hw <;> norm_num [hw, exp_log (by norm_num : (0:ℝ)<3)]
  refine ⟨d,?_⟩
  unfold B
  rw [d, ← Nat.add_assoc]
  have e := o.step (t+j)
  rcases o.bit (t+j) with hw|hw <;> rw [hw] at e ⊢ <;>
    linarith only [congrArg (fun y => o.D t j * y) e]

@[simp] theorem d_zero (t : ℕ) : o.D t 0 = 1 := by simp [D,count]
@[simp] theorem b_zero (t : ℕ) : o.B t 0 = 0 := by simp [B]

theorem mass_bound (h : o.critical p q t) {j : ℕ} (hj : j ≤ S) :
    o.mass p (t+j) * (o.x t * exp (-2*|shift p q|)) ≤ avg o.D p t j := by
  have lower (i : ℕ) (hi : o.count i p = q) :
      o.x i * exp (-|shift p q|) ≤ o.x (i+p) := by
    have r := o.ratio_eq p q i
    unfold ratio at r
    rw [o.r_one hi, one_mul, div_eq_iff (o.pos i).ne'] at r
    rw [r, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (o.pos i).le
    apply exp_le_exp.mpr
    exact (neg_abs_le _).trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => o.u_nonneg _))
  let y := o.x t * exp (-2*|shift p q|)
  have a : y ≤ o.x (t+p) := by
    refine le_trans ?_ (lower t h.1)
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [abs_nonneg (shift p q)])) (o.pos t).le
  have b : y ≤ o.x (t+p+p) := by
    refine le_trans ?_ (lower (t+p) h.2)
    unfold y
    rw [show -2*|shift p q| = -|shift p q| + -|shift p q| by ring, exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lower t h.1) (exp_pos _).le
  have c : y ≤ o.x t := mul_le_of_le_one_right (o.pos t).le
    (exp_le_one_iff.mpr (by linarith [abs_nonneg (shift p q)]))
  have aux (i : ℕ) (hi : y ≤ o.x i) : 1/o.x (i+j)*y ≤ o.D i j := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (o.pos _)]
    exact hi.trans (o.affine_bounds i hj).1
  unfold mass avg
  rw [Nat.add_right_comm t j p, Nat.add_right_comm (t+p) j p]
  change _ * y ≤ _
  linarith only [aux t c, aux (t+p) a, aux (t+p+p) b]

theorem cost_bound (h : o.critical p q t) {j : ℕ} (hj : j ≤ S)
    {σ C : ℝ} (hC : C ≤ 15/23 * exp (-o.gap-2*|shift p q|))
    (hz : 0 ≤ σ * (o.z p q t + diff o.B p t j)) :
    σ * (o.z p q t + diff o.B p t j) - 15/23 * avg o.D p t j ≤
      o.x t * exp o.gap * o.cost p q σ C (t+j) := by
  have e := o.z_slide h j
  have zz : 0 ≤ σ * o.z p q (t+j) := by
    rw [← e, mul_left_comm σ] at hz
    exact nonneg_of_mul_nonneg_right hz (o.dpos _ _)
  have r := mul_le_mul_of_nonneg_right (o.affine_bounds t hj).2
    (div_nonneg zz (o.pos (t+j)).le)
  rw [mul_assoc (o.D t j), mul_div_cancel₀ _ (o.pos _).ne'] at r
  have mass0 : 0 ≤ o.mass p (t+j) := by
    unfold mass
    have := o.pos (t+j)
    have := o.pos (t+j+p)
    have := o.pos (t+j+p+p)
    positivity
  have b := mul_le_mul_of_nonneg_right hC
    (mul_nonneg (mul_nonneg (o.pos t).le (exp_pos o.gap).le) mass0)
  have eq : exp (-o.gap-2*|shift p q|) * exp o.gap = exp (-2*|shift p q|) := by
    rw [← exp_add]; congr 1; ring
  have m := o.mass_bound h hj
  rw [← eq] at m
  unfold cost
  rw [← mul_div_assoc]
  rw [← e]
  linarith only [r, b, m]

def Table (p q t m : ℕ) (σ : ℝ) : Prop :=
  (∀ j < m, 0 ≤ σ * (o.z p q t + diff o.B p t j)) ∧
  0 ≤ ∑ j ∈ range m, (σ * (o.z p q t + diff o.B p t j) - 15/23 * avg o.D p t j)

theorem table_cost (g : o.GapAt p q t m) (hS : 3 ≤ S)
    {σ C : ℝ} (hC : C ≤ 15/23 * exp (-o.gap-2*|shift p q|))
    (tab : o.Table p q t m σ) : 0 ≤ block (o.cost p q σ C) t m := by
  have h := tab.2.trans (sum_le_sum (fun j hj => o.cost_bound g.left
    ((mem_range.mp hj).le.trans (g.short.trans hS)) hC (tab.1 j (mem_range.mp hj))))
  rw [← mul_sum] at h
  exact nonneg_of_mul_nonneg_right h (mul_pos (o.pos _) (exp_pos _))

end
end Collatz.G2LogE2.Orbit
