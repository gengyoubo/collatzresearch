import CollatzLean.G2LogE2Narrow

/-! # G2：从临界点到 E₂ < D 和整数循环排除 -/
namespace Collatz.G2LogE2.Orbit
open Finset Real
noncomputable section
variable {S : ℕ} (o : Orbit S) {p q t m : ℕ}

/-- d is a positive common denominator. No minimality assumption is needed. -/
def Denom (d : ℕ) : Prop := 0 < d ∧ ¬3 ∣ d ∧ ∀ i, ∃ n : ℤ, (d:ℝ)*o.x i = n

/-- A stronger witness than a minimum bound. Every divisor prime to 6
of this nonzero |Z₂| is below d, in particular its 6-free part. -/
def Hit (p q d : ℕ) : Prop :=
  ∃ t, o.critical p q t ∧ ∃ z : ℤ, (d:ℝ)*o.z p q t = z ∧ z ≠ 0 ∧
    ∀ n : ℕ, n.Coprime 6 → n ∣ z.natAbs → n < d

variable {d : ℕ}

theorem scaled (hd : o.Denom d) (h : o.critical p q t) :
    ∃ z : ℤ, (d:ℝ)*o.z p q t = z ∧ (o.w t = o.w (t+p+p) → 2 ∣ z) := by
  obtain ⟨a,ha⟩ := hd.2.2 t
  obtain ⟨b,hb⟩ := hd.2.2 (t+p)
  obtain ⟨c,hc⟩ := hd.2.2 (t+p+p)
  obtain ⟨a',ha'⟩ := hd.2.2 (t+1)
  obtain ⟨c',hc'⟩ := hd.2.2 (t+p+p+1)
  refine ⟨a-2*b+c,?_,?_⟩
  · rw [o.crit_z h]
    push_cast
    linarith only [ha,hb,hc]
  · intro same
    have aux : (2:ℝ)*(a'-c') = (1+2*o.w t)*(a-c : ℝ) := by
      have h₁ := o.step t
      have h₂ := o.step (t+p+p)
      rw [← same] at h₂
      rw [← ha',← hc',← ha,← hc]
      linarith only [congrArg (fun x => (d:ℝ)*x) h₁,congrArg (fun x => (d:ℝ)*x) h₂]
    rcases o.bit t with hw|hw
    · rw [hw] at aux
      have e : 2*(a'-c') = a-c := by
        exact_mod_cast (show (2:ℝ)*(a'-c') = a-c by linarith)
      omega
    · rw [hw] at aux
      have e : 2*(a'-c') = 3*(a-c) := by
        exact_mod_cast (show (2:ℝ)*(a'-c') = 3*(a-c) by linarith)
      omega

theorem hit_of_not_separated (hd : o.Denom d) (hn : ¬o.Separated p q) : o.Hit p q d := by
  by_contra hh
  apply hn
  intro i hi ne
  obtain ⟨z,hz,even⟩ := o.scaled hd hi
  have dp : (0:ℝ) < d := by exact_mod_cast hd.1
  have nz : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hz
    exact mul_ne_zero dp.ne' ne hz
  have ae : (d:ℝ) * |o.z p q i| = z.natAbs := by
    have ha : (z.natAbs : ℝ) = |(z:ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [ha, ← hz, abs_mul, abs_of_pos dp]
  have bound (k : ℕ) (hk : k = 1 ∨ k = 2) (dv : k ∣ z.natAbs) :
      (k:ℝ) ≤ |o.z p q i| := by
    by_contra! lt
    have sm : z.natAbs < d*k := by
      have l := mul_lt_mul_of_pos_left lt dp
      rw [ae] at l
      exact_mod_cast l
    apply hh
    refine ⟨i,hi,z,hz,nz,?_⟩
    intro n co dvt
    obtain ⟨r,hr⟩ := dv
    rw [hr] at sm dvt
    have cop : n.Coprime k := co.of_dvd_right (by rcases hk with rfl|rfl <;> decide)
    have nr := Nat.le_of_dvd (show 0 < r by
      by_contra! he
      have h : z.natAbs = 0 := by rw [hr,show r = 0 by omega,mul_zero]
      exact nz (Int.natAbs_eq_zero.mp h)) (cop.dvd_of_dvd_mul_left dvt)
    rcases hk with rfl|rfl <;> omega
  constructor
  · unfold floorZ
    split
    next h =>
      have dv : 2 ∣ z.natAbs := by
        obtain ⟨r,hr⟩ := even h
        rw [hr,Int.natAbs_mul]
        exact dvd_mul_right 2 _
      simpa using bound 2 (.inr rfl) dv
    next => simpa using bound 1 (.inl rfl) (one_dvd _)
  · intro h
    rw [h] at ae
    have e : 10*d = 9*z.natAbs := by
      exact_mod_cast (show (10:ℝ)*d = 9*z.natAbs by linarith)
    have := hd.2.1
    omega

theorem hit_excludes_integer (hit : o.Hit p q 1) : False := by
  obtain ⟨_,_,_,_,_,h⟩ := hit
  exact (lt_irrefl 1) (h 1 (by decide) (one_dvd _))

def slope : ℝ := 72057431991 / 114208327604
def widthLimit : ℝ := 1 + (72057431991-2) / 114208327604

/-- The determinant is -1, so repeating the short window is impossible
even if the ambient period is not minimal. -/
theorem short_mismatch (hs : S = period) (hr : o.count 0 S = ones) :
    ∃ i, o.w i ≠ o.w (i+shortP) := by
  by_contra hn
  have h (i : ℕ) : o.w (i+shortP) = o.w i := by
    by_contra h
    exact hn ⟨i,Ne.symm h⟩
  have e : (S:ℝ)*o.count 0 shortP = (shortP:ℝ)*o.count 0 S := by
    have aux (n m : ℕ) (a : ∀ i, o.w (i+m) = o.w i) :
        ∑ i ∈ range n, ∑ j ∈ range m, o.w (i+j) = (n:ℝ)*o.count 0 m := by
      have b (i : ℕ) : ∑ j ∈ range m, o.w (i+j) = o.count 0 m := by
        simp_rw [Nat.add_comm i]
        rw [rotate _ a i]
        simp [count]
      simp only [b, sum_const, card_range, nsmul_eq_mul]
    rw [← aux S shortP h, ← aux shortP S o.repeatBit, sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [Nat.add_comm]))
  obtain ⟨k,hk⟩ := o.count_int 0 shortP
  rw [hk,hr,hs] at e
  have v : (342624982812:ℤ)*k = 10439860591*216172295973 := by
    norm_num [period,ones,shortP] at e
    norm_num
    exact_mod_cast e
  omega

theorem short_hit (hs : S = period) (hr : o.count 0 S = ones)
    {L W : ℝ} (band : ∀ t, L ≤ o.height slope t ∧ o.height slope t ≤ L+W)
    (width : W < widthLimit) (hd : o.Denom d) : o.Hit shortP shortQ d := by
  have hw : o.narrow slope shortP shortQ := by
    refine ⟨L,W,?_,band⟩
    norm_num [slope, shortP, shortQ, widthLimit] at width ⊢
    linarith
  exact o.hit_of_not_separated hd (o.short_capture hw (by norm_num [slope]) hs hr (o.short_mismatch hs hr))

theorem short_not_integer (hs : S = period) (hr : o.count 0 S = ones)
    {L W : ℝ} (band : ∀ t, L ≤ o.height slope t ∧ o.height slope t ≤ L+W)
    (width : W < widthLimit) : ¬∀ i, ∃ n : ℤ, o.x i = n := by
  intro h
  have hd : o.Denom 1 := ⟨by decide, by decide, by simpa using h⟩
  exact o.hit_excludes_integer (o.short_hit hs hr band width hd)

end
end Collatz.G2LogE2.Orbit
