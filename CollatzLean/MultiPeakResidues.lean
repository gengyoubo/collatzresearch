import CollatzLean.MultiPeakFactors

/-!
# 峰串的模单位传递

把每峰的模乘子和位移分开，再把某个单位因子出现的峰定位到一条
由峰串决定的模轨迹上。模 5 的局部乘子为 1 时，给出精确出现次数。
-/

namespace Collatz.PeakCycle

open Fin.NatCast

variable {m : ℕ} [NeZero m]

/-- 峰方程中左边的系数，以 `3 ^ a` 归一化。 -/
noncomputable def residueSlope (c : PeakCycle m) (q : ℕ) (i : Fin m) : ZMod q :=
  (3 : ZMod q)⁻¹ ^ c.a i * (2 : ZMod q) ^ (c.a i + c.b i)

/-- 峰底方程除掉 `3 ^ a` 后的位移。 -/
noncomputable def residueStep (c : PeakCycle m) (q : ℕ) (i : Fin m) : ZMod q :=
  1 - ((2 : ZMod q) * (3 : ZMod q)⁻¹) ^ c.a i

theorem residueSlope_n (c : PeakCycle m) {q : ℕ} (hq : q.Coprime 6) (i : Fin m) :
    c.residueSlope q i * (c.n (i + 1) : ZMod q) = (c.n i : ZMod q) + c.residueStep q i := by
  have hc : (3 : ℕ).Coprime q := (hq.of_dvd_right (by decide : 3 ∣ 6)).symm
  have hx : (3 : ZMod q) * (3 : ZMod q)⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one (n := q) 3 hc
  have hy : (3 : ZMod q) * (2 * (3 : ZMod q)⁻¹) = 2 := by
    rw [mul_left_comm, hx, mul_one]
  have he : (3 : ZMod q) ^ c.a i * ((c.n i : ZMod q) + 1) =
      2 ^ c.a i * (2 ^ c.b i * (c.n (i + 1) : ZMod q) + 1) := by
    have ht := congrArg (fun n : ℕ => (n : ZMod q)) (peak_relation (c.step i))
    push_cast at ht
    exact ht
  have hg : IsUnit (3 : ZMod q) := IsUnit.of_mul_eq_one _ hx
  apply (hg.pow (c.a i)).mul_left_cancel
  unfold residueSlope residueStep
  calc _ = (2 : ZMod q) ^ (c.a i + c.b i) * (c.n (i + 1) : ZMod q) := by
        rw [← mul_assoc, ← mul_assoc, ← mul_pow, hx, one_pow, one_mul]
    _ = 3 ^ c.a i * ((c.n i : ZMod q) + 1) - 2 ^ c.a i := by
        rw [he, pow_add]; ring
    _ = _ := by
      conv_rhs => rw [mul_add, mul_sub, ← mul_pow, hy]
      ring

theorem residueSlope_isUnit (c : PeakCycle m) {q : ℕ} (hq : q.Coprime 6) (i : Fin m) :
    IsUnit (c.residueSlope q i) := by
  have h2 : IsUnit (2 : ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime 2 q).2 (hq.of_dvd_right (by decide : 2 ∣ 6)).symm
  have h3 : (3 : ZMod q) * (3 : ZMod q)⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one (n := q) 3 (hq.of_dvd_right (by decide : 3 ∣ 6)).symm
  have h3' : IsUnit ((3 : ZMod q)⁻¹) := IsUnit.of_mul_eq_one_right 3 h3
  exact (h3'.pow _).mul (h2.pow _)

/-- 累积的模乘子。 -/
noncomputable def residuePhase (c : PeakCycle m) (q : ℕ) (i : Fin m) : ℕ → ZMod q
  | 0 => 1
  | k + 1 => c.residuePhase q i k * c.residueSlope q (i + (k : Fin m))

/-- 对每段位移按前缀乘子加权。 -/
noncomputable def residueDrift (c : PeakCycle m) (q : ℕ) (i : Fin m) : ℕ → ZMod q
  | 0 => 0
  | k + 1 => c.residueDrift q i k + c.residuePhase q i k * c.residueStep q (i + (k : Fin m))

theorem residuePhase_n (c : PeakCycle m) {q : ℕ} (hq : q.Coprime 6) (i : Fin m) (k : ℕ) :
    c.residuePhase q i k * (c.n (i + (k : Fin m)) : ZMod q) =
      (c.n i : ZMod q) + c.residueDrift q i k := by
  induction k with
  | zero => simp [residuePhase, residueDrift]
  | succ k ih =>
    rw [residuePhase, residueDrift, Nat.cast_succ, ← add_assoc, mul_assoc,
      c.residueSlope_n hq, mul_add, ih, add_assoc]

theorem residuePhase_isUnit (c : PeakCycle m) {q : ℕ} (hq : q.Coprime 6) (i : Fin m) (k : ℕ) :
    IsUnit (c.residuePhase q i k) := by
  induction k with
  | zero => exact isUnit_one
  | succ k ih => exact ih.mul (c.residueSlope_isUnit hq _)

theorem dvd_n_add_one_iff_dvd_z (c : PeakCycle m) (i : Fin m) {q : ℕ} (hq : q.Coprime 6) :
    q ∣ c.n i + 1 ↔ q ∣ c.z i := by
  rw [c.n_add_one_eq, ((hq.of_dvd_right (by decide : 2 ∣ 6)).pow_right _).dvd_mul_left]
  exact c.dvd_u_iff_dvd_z i hq

/-- 单位因子 `q` 的出现位置，是一条由峰串决定的模轨迹的同一纤维。 -/
theorem dvd_z_iff_residue_drift (c : PeakCycle m) {q : ℕ} (hq : q.Coprime 6) (i : Fin m) (k : ℕ) :
    q ∣ c.z (i + (k : Fin m)) ↔
      c.residueDrift q i k + c.residuePhase q i k = -(c.n i : ZMod q) := by
  rw [← c.dvd_n_add_one_iff_dvd_z _ hq, ← ZMod.natCast_eq_zero_iff]
  push_cast
  have ht := c.residuePhase_n hq i k
  have he : c.residuePhase q i k * ((c.n (i + (k : Fin m)) : ZMod q) + 1) =
      (c.n i : ZMod q) + (c.residueDrift q i k + c.residuePhase q i k) := by
    rw [mul_add, ht, mul_one, add_assoc]
  constructor
  · intro hz
    rw [hz, mul_zero] at he
    exact eq_neg_of_add_eq_zero_right he.symm
  · intro hr
    rw [hr, add_neg_cancel] at he
    apply (c.residuePhase_isUnit hq i k).mul_left_cancel
    simpa using he

theorem residueDrift_full_eq_zero (c : PeakCycle m) {q : ℕ} (hq : q.Coprime 6) (i : Fin m)
    (h : c.residuePhase q i m = 1) : c.residueDrift q i m = 0 := by
  have ht := c.residuePhase_n hq i m
  have hi : (c.n i : ZMod q) = (c.n i : ZMod q) + c.residueDrift q i m := by
    simpa [h] using ht
  apply add_left_cancel (a := (c.n i : ZMod q))
  simpa using hi.symm

private theorem residuePhase_eq_prod (c : PeakCycle m) (q : ℕ) (i : Fin m) (k : ℕ) :
    c.residuePhase q i k = ∏ j ∈ Finset.range k, c.residueSlope q (i + (j : Fin m)) := by
  induction k with
  | zero => simp [residuePhase]
  | succ k ih => rw [residuePhase, Finset.prod_range_succ, ih]

theorem residuePhase_full_mul (c : PeakCycle m) {q : ℕ} (hq : q.Coprime 6) (i : Fin m) :
    (3 : ZMod q) ^ c.R * c.residuePhase q i m = 2 ^ c.S := by
  have hp : c.residuePhase q i m = ∏ j : Fin m, c.residueSlope q j := by
    calc _ = ∏ j : Fin m, c.residueSlope q (i + j) := by
          rw [residuePhase_eq_prod]
          simpa using (Fin.prod_univ_eq_prod_range
            (fun j : ℕ => c.residueSlope q (i + (j : Fin m))) m).symm
      _ = _ := Fintype.prod_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
  have h3 : (3 : ZMod q) * (3 : ZMod q)⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one (n := q) 3 (hq.of_dvd_right (by decide : 3 ∣ 6)).symm
  rw [hp]
  calc _ = ∏ j : Fin m, (3 ^ c.a j * c.residueSlope q j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, R]
    _ = ∏ j : Fin m, (2 : ZMod q) ^ (c.a j + c.b j) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [residueSlope, ← mul_assoc, ← mul_pow, h3, one_pow, one_mul]
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, S]

/-- 分母的每个模因子都要求整圈归一化位移为零。 -/
theorem residueDrift_full_eq_zero_of_dvd (c : PeakCycle m) {q : ℕ} (hq : q.Coprime 6) (i : Fin m)
    (hd : q ∣ 2 ^ c.S - 3 ^ c.R) : c.residueDrift q i m = 0 := by
  have hpos := c.carry_pos i (Nat.pos_of_ne_zero (NeZero.ne m))
  have hle : 3 ^ c.R ≤ 2 ^ c.S := by
    by_contra hn
    have hz : 2 ^ c.S - 3 ^ c.R = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [c.carry_full, hz] at hpos
  have hcast := (ZMod.natCast_eq_natCast_iff (2 ^ c.S) (3 ^ c.R) q).mpr
    ((Nat.modEq_iff_dvd' hle).2 hd).symm
  have hpow : (2 : ZMod q) ^ c.S = 3 ^ c.R := by simpa using hcast
  have h3 : IsUnit (3 : ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime 3 q).2 (hq.of_dvd_right (by decide : 3 ∣ 6)).symm
  apply c.residueDrift_full_eq_zero hq i
  apply (h3.pow c.R).mul_left_cancel
  rw [c.residuePhase_full_mul hq, mul_one, hpow]

private theorem pow_mod_of_pow_eq_one {α : Type*} [Monoid α] (x : α) (n k : ℕ) (hx : x ^ k = 1) :
    x ^ n = x ^ (n % k) := by
  conv_lhs => rw [← Nat.mod_add_div n k]
  rw [pow_add, pow_mul, hx, one_pow, mul_one]

private theorem inv_three_five : (3 : ZMod 5)⁻¹ * 3 = 1 := by
  simpa [mul_comm] using ZMod.coe_mul_inv_eq_one (n := 5) 3 (by decide)

theorem residueSlope_five_eq_one (c : PeakCycle m) (i : Fin m) (hb : c.b i % 4 = (2 * c.a i) % 4) :
    c.residueSlope 5 i = 1 := by
  have he : (c.a i + c.b i) % 4 = (3 * c.a i) % 4 := by omega
  have hpow : (2 : ZMod 5) ^ (c.a i + c.b i) = (3 : ZMod 5) ^ c.a i := by
    calc _ = (2 : ZMod 5) ^ ((c.a i + c.b i) % 4) := pow_mod_of_pow_eq_one _ _ _ (by decide)
      _ = (2 : ZMod 5) ^ ((3 * c.a i) % 4) := by rw [he]
      _ = (2 : ZMod 5) ^ (3 * c.a i) := (pow_mod_of_pow_eq_one _ _ _ (by decide)).symm
      _ = _ := by rw [pow_mul, show (2 : ZMod 5) ^ 3 = 3 by decide]
  rw [residueSlope, hpow, ← mul_pow, inv_three_five, one_pow]

theorem residueStep_five (c : PeakCycle m) (i : Fin m) :
    c.residueStep 5 i = if c.a i % 2 = 1 then 2 else 0 := by
  have h : (2 : ZMod 5) * (3 : ZMod 5)⁻¹ = -1 := by
    apply (IsUnit.of_mul_eq_one_right _ inv_three_five).mul_right_cancel
    rw [mul_assoc, inv_three_five, mul_one]
    decide
  unfold residueStep
  rw [h, pow_mod_of_pow_eq_one (-1 : ZMod 5) (c.a i) 2 (by decide)]
  rcases Nat.mod_two_eq_zero_or_one (c.a i) with h | h
  · simp [h]
  · simp [h]; decide

theorem peak_bottom_mod_five (c : PeakCycle m) (i : Fin m) (hb : c.b i % 4 = (2 * c.a i) % 4) :
    (c.n (i + 1) : ZMod 5) = (c.n i : ZMod 5) + if c.a i % 2 = 1 then 2 else 0 := by
  have h := c.residueSlope_n (by decide : Nat.Coprime 5 6) i
  rwa [c.residueSlope_five_eq_one i hb, one_mul, c.residueStep_five] at h

/-- 在指定模 5 余数上出发的奇上升峰数。 -/
def oddAscentResidueCount (c : PeakCycle m) (r : ZMod 5) : ℕ :=
  ∑ i : Fin m, if c.a i % 2 = 1 ∧ (c.n i : ZMod 5) = r then 1 else 0

theorem oddAscentResidueCount_sub_two (c : PeakCycle m)
    (h : ∀ i, c.b i % 4 = (2 * c.a i) % 4) (r : ZMod 5) :
    c.oddAscentResidueCount r = c.oddAscentResidueCount (r - 2) := by
  let atResidue (i : Fin m) : ℕ := if (c.n i : ZMod 5) = r then 1 else 0
  let atOdd (s : ZMod 5) (i : Fin m) : ℕ := if c.a i % 2 = 1 ∧ (c.n i : ZMod 5) = s then 1 else 0
  have he (i : Fin m) : atResidue (i + 1) + atOdd r i = atResidue i + atOdd (r - 2) i := by
    rcases Nat.mod_two_eq_zero_or_one (c.a i) with h0 | h1
    · have ht := c.peak_bottom_mod_five i (h i)
      simp [atResidue, atOdd, ht, h0]
    · have ht := c.peak_bottom_mod_five i (h i)
      simp [h1] at ht
      have hiff : (c.n i : ZMod 5) + 2 = r ↔ (c.n i : ZMod 5) = r - 2 := (eq_sub_iff_add_eq).symm
      simp [atResidue, atOdd, ht, h1, hiff]
      omega
  have hs : (∑ i : Fin m, (atResidue (i + 1) + atOdd r i)) =
      ∑ i : Fin m, (atResidue i + atOdd (r - 2) i) := Finset.sum_congr rfl (fun i _ => he i)
  have hrotate : ∑ i : Fin m, atResidue (i + 1) = ∑ i : Fin m, atResidue i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin m)) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrotate] at hs
  exact Nat.add_left_cancel hs

theorem oddAscentResidueCount_eq (c : PeakCycle m)
    (h : ∀ i, c.b i % 4 = (2 * c.a i) % 4) (r s : ZMod 5) :
    c.oddAscentResidueCount r = c.oddAscentResidueCount s := by
  have hiter (k : ℕ) : c.oddAscentResidueCount r = c.oddAscentResidueCount (r - (k : ZMod 5) * 2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih] at ⊢
      convert c.oddAscentResidueCount_sub_two h (r - (k : ZMod 5) * 2) using 2
      push_cast
      ring
  have he : r - (((r - s) * 3).val : ZMod 5) * 2 = s := by
    rw [ZMod.natCast_zmod_val]
    calc _ = r - (r - s) * (3 * 2) := by ring
      _ = _ := by rw [show (3 * 2 : ZMod 5) = 1 by decide, mul_one]; abel
  simpa only [he] using hiter (((r - s) * 3).val)

/-- 奇上升峰中，恰有五分之一的单位部分含因子 5。 -/
theorem five_mul_oddAscent_dvd_z_count (c : PeakCycle m)
    (h : ∀ i, c.b i % 4 = (2 * c.a i) % 4) :
    5 * (∑ i : Fin m, if c.a i % 2 = 1 ∧ 5 ∣ c.z i then 1 else 0) =
      ∑ i : Fin m, if c.a i % 2 = 1 then 1 else 0 := by
  have he (i : Fin m) : ((c.n i : ZMod 5) = -1) ↔ 5 ∣ c.z i := by
    rw [← c.dvd_n_add_one_iff_dvd_z i (by decide), ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
    exact ⟨fun hi => by simp [hi], fun hi => eq_neg_of_add_eq_zero_left hi⟩
  have hsum : (∑ r : ZMod 5, c.oddAscentResidueCount r) =
      ∑ i : Fin m, if c.a i % 2 = 1 then 1 else 0 := by
    unfold oddAscentResidueCount
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : c.a i % 2 = 1 <;> simp [hi, eq_comm]
  rw [← hsum]
  calc _ = 5 * c.oddAscentResidueCount (-1) := by simp [oddAscentResidueCount, he]
    _ = _ := by simp [c.oddAscentResidueCount_eq h _ (-1)]

theorem five_dvd_oddAscent_count (c : PeakCycle m)
    (h : ∀ i, c.b i % 4 = (2 * c.a i) % 4) :
    5 ∣ ∑ i : Fin m, if c.a i % 2 = 1 then 1 else 0 :=
  ⟨_, (c.five_mul_oddAscent_dvd_z_count h).symm⟩

private theorem residue_one_step_val {q : ℕ} [NeZero q] (hq : 1 < q) (x : ZMod q) :
    ((x + 1).val : ℤ) - x.val = 1 - (q : ℤ) * (if x = -1 then 1 else 0) := by
  let : Fact (1 < q) := ⟨hq⟩
  have hlast : (-1 : ZMod q).val = q - 1 := by
    cases q with
    | zero => omega
    | succ n => simp [ZMod.val_neg_one]
  by_cases hx : x = -1
  · rw [ite_eq_left hx, hx, neg_add_cancel, ZMod.val_zero, hlast]
    omega
  · have hne : x.val ≠ q - 1 := fun h => hx (ZMod.val_injective q (h.trans hlast.symm))
    have hlt := ZMod.val_lt x
    have hstep : x.val + (1 : ZMod q).val < q := by rw [ZMod.val_one]; omega
    rw [ite_eq_right hx, ZMod.val_add_of_lt hstep, ZMod.val_one]
    push_cast
    ring

/-- 位移为 `0` 或 `1` 的循环有精确的跨界计数，例外边只通过整数位移和进入公式。 -/
theorem residue_wrap_balance {q : ℕ} [NeZero q] (hq : 1 < q)
    (x : Fin m → ZMod q) (active exceptions : Finset (Fin m)) (hdisj : Disjoint active exceptions)
    (hstep : ∀ i, i ∉ exceptions → x (i + 1) = x i + if i ∈ active then 1 else 0) :
    (q : ℤ) * ((active.filter fun i => x i = -1).card : ℤ) = (active.card : ℤ) +
      ∑ i ∈ exceptions, (((x (i + 1)).val : ℤ) - (x i).val) := by
  let gap (i : Fin m) : ℤ := ((x (i + 1)).val : ℤ) - (x i).val
  have he (i : Fin m) : gap i =
      (if i ∈ active then 1 else 0) - (q : ℤ) * (if i ∈ active ∧ x i = -1 then 1 else 0) +
        (if i ∈ exceptions then gap i else 0) := by
    by_cases hi : i ∈ exceptions
    · have hn : i ∉ active := fun ha => Finset.disjoint_left.mp hdisj ha hi
      simp [hi, hn]
    · by_cases ha : i ∈ active
      · have ht : x (i + 1) = x i + 1 := by simpa [ha] using hstep i hi
        simpa [gap, hi, ha, ht] using residue_one_step_val hq (x i)
      · have ht : x (i + 1) = x i := by simpa [ha] using hstep i hi
        simp [gap, hi, ha, ht]
  have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin m))) rfl (fun i _ => he i)
  have hrotate : ∑ i : Fin m, ((x (i + 1)).val : ℤ) = ∑ i : Fin m, ((x i).val : ℤ) :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin m)) _ _ (fun _ => rfl)
  have hgap : ∑ i : Fin m, gap i = 0 := by dsimp [gap]; rw [Finset.sum_sub_distrib, hrotate, sub_self]
  have ha : (∑ i : Fin m, if i ∈ active then (1 : ℤ) else 0) = active.card := by
    rw [← Finset.sum_filter]
    simp
  have hc : (∑ i : Fin m, if i ∈ active ∧ x i = -1 then (1 : ℤ) else 0) =
      (active.filter fun i => x i = -1).card := by
    have hfilter : (Finset.univ.filter fun i => i ∈ active ∧ x i = -1) =
        active.filter (fun i => x i = -1) := by ext i; simp
    rw [← Finset.sum_filter, hfilter]
    simp
  have hb : (∑ i : Fin m, if i ∈ exceptions then gap i else 0) = ∑ i ∈ exceptions, gap i := by
    rw [← Finset.sum_filter]
    simp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hgap, ha, hc, hb] at hs
  change _ = _ + ∑ i ∈ exceptions, gap i
  omega

/-- 模 5 的例外峰。 -/
def fiveExceptionalPeaks (c : PeakCycle m) : Finset (Fin m) :=
  Finset.univ.filter fun i => c.b i % 4 ≠ (2 * c.a i) % 4

/-- 模 5 中一步加 2 的合格奇上升峰。 -/
def fiveGoodOddPeaks (c : PeakCycle m) : Finset (Fin m) :=
  Finset.univ.filter fun i => c.b i % 4 = (2 * c.a i) % 4 ∧ c.a i % 2 = 1

/-- 将峰底加 2 改写为坐标加 1，且跨界点等价于 `5 ∣ z i`。 -/
def fiveCoordinate (c : PeakCycle m) (i : Fin m) : ZMod 5 := 3 * (c.n i : ZMod 5) + 2

theorem fiveCoordinate_eq_neg_one_iff (c : PeakCycle m) (i : Fin m) :
    c.fiveCoordinate i = -1 ↔ 5 ∣ c.z i := by
  rw [← c.dvd_n_add_one_iff_dvd_z i (by decide), ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
  have hunit : IsUnit (3 : ZMod 5) := IsUnit.of_mul_eq_one_right _ inv_three_five
  unfold fiveCoordinate
  constructor
  · intro h
    apply hunit.mul_left_cancel
    have he : (3 : ZMod 5) * ((c.n i : ZMod 5) + 1) = 3 * (c.n i : ZMod 5) + 2 + 1 := by ring
    rw [he, h]
    simp
  · intro h
    have he : (3 : ZMod 5) * (c.n i : ZMod 5) + 2 = 3 * ((c.n i : ZMod 5) + 1) - 1 := by ring
    rw [he, h]
    simp

theorem five_wrap_balance (c : PeakCycle m) :
    5 * ((c.fiveGoodOddPeaks.filter fun i => 5 ∣ c.z i).card : ℤ) =
      (c.fiveGoodOddPeaks.card : ℤ) + ∑ i ∈ c.fiveExceptionalPeaks,
        (((c.fiveCoordinate (i + 1)).val : ℤ) - (c.fiveCoordinate i).val) := by
  have hd : Disjoint c.fiveGoodOddPeaks c.fiveExceptionalPeaks := by
    rw [Finset.disjoint_left]
    simp only [fiveGoodOddPeaks, fiveExceptionalPeaks, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun _ hgood hbad => hbad hgood.1
  have ht (i : Fin m) (hi : i ∉ c.fiveExceptionalPeaks) :
      c.fiveCoordinate (i + 1) = c.fiveCoordinate i + if i ∈ c.fiveGoodOddPeaks then 1 else 0 := by
    have hb : c.b i % 4 = (2 * c.a i) % 4 := by simpa [fiveExceptionalPeaks] using hi
    have hx := c.peak_bottom_mod_five i hb
    unfold fiveCoordinate
    rw [hx]
    by_cases hodd : c.a i % 2 = 1
    · simp [fiveGoodOddPeaks, hb, hodd]
      calc _ = 3 * (c.n i : ZMod 5) + 2 + 3 * 2 := by ring
        _ = _ := by rw [show (3 * 2 : ZMod 5) = 1 by decide]
    · simp [fiveGoodOddPeaks, hb, hodd]
  simpa only [fiveCoordinate_eq_neg_one_iff, Nat.cast_ofNat] using
    residue_wrap_balance (by decide : 1 < 5) c.fiveCoordinate c.fiveGoodOddPeaks c.fiveExceptionalPeaks hd ht

/-- 模 5 代表元在一次峰变换中最多下降的格数，按乘子及上升长度奇偶取值。 -/
def fiveDrop (s : ZMod 5) (odd : Bool) : ℕ :=
  if s = 1 then (if odd then 4 else 0)
  else if s = 2 then 3
  else if s = 3 then (if odd then 2 else 3)
  else if s = 4 then (if odd then 3 else 4)
  else 4

private theorem fiveDrop_val_le : ∀ (s x y : ZMod 5) (odd : Bool),
    s * (y - 2) = x - 2 + (if odd then 1 else 0) → x.val ≤ y.val + fiveDrop s odd := by
  decide

private theorem residueSlope_five_pow (c : PeakCycle m) (i : Fin m) :
    c.residueSlope 5 i = (2 : ZMod 5) ^ ((2 * c.a i + c.b i) % 4) := by
  have h : (3 : ZMod 5)⁻¹ = 2 := by
    apply (IsUnit.of_mul_eq_one_right _ inv_three_five).mul_right_cancel
    rw [inv_three_five]
    decide
  rw [residueSlope, h, ← pow_add, show c.a i + (c.a i + c.b i) = 2 * c.a i + c.b i by omega]
  exact pow_mod_of_pow_eq_one _ _ _ (by decide)

/-- 给定峰指数即可计算的模 5 下降预算。 -/
def fiveExceptionDropBudget (c : PeakCycle m) : ℕ :=
  ∑ i ∈ c.fiveExceptionalPeaks, fiveDrop ((2 : ZMod 5) ^ ((2 * c.a i + c.b i) % 4))
    (decide (c.a i % 2 = 1))

theorem five_goodOdd_count_le (c : PeakCycle m) :
    c.fiveGoodOddPeaks.card ≤ 5 * (c.fiveGoodOddPeaks.filter fun i => 5 ∣ c.z i).card +
      c.fiveExceptionDropBudget := by
  have he (i : Fin m) : c.residueSlope 5 i * (c.fiveCoordinate (i + 1) - 2) =
      c.fiveCoordinate i - 2 + (if decide (c.a i % 2 = 1) then 1 else 0) := by
    have hn := c.residueSlope_n (by decide : Nat.Coprime 5 6) i
    rw [c.residueStep_five] at hn
    unfold fiveCoordinate
    have hadd (x : ZMod 5) : 3 * x + 2 - 2 = 3 * x := by ring
    simp only [hadd, decide_eq_true_eq]
    rw [mul_left_comm, hn, mul_add]
    by_cases hodd : c.a i % 2 = 1
    · simp [hodd]
      rw [show (3 * 2 : ZMod 5) = 1 by decide]
    · simp [hodd]
  have hb (i : Fin m) : -((fiveDrop ((2 : ZMod 5) ^ ((2 * c.a i + c.b i) % 4))
      (decide (c.a i % 2 = 1)) : ℕ) : ℤ) ≤
        ((c.fiveCoordinate (i + 1)).val : ℤ) - (c.fiveCoordinate i).val := by
    have h := fiveDrop_val_le _ _ _ _ (he i)
    rw [c.residueSlope_five_pow] at h
    omega
  have hs := Finset.sum_le_sum (s := c.fiveExceptionalPeaks) (fun i _ => hb i)
  rw [Finset.sum_neg_distrib] at hs
  have ht := c.five_wrap_balance
  have hcast : (c.fiveExceptionDropBudget : ℤ) = ∑ i ∈ c.fiveExceptionalPeaks,
      (fiveDrop ((2 : ZMod 5) ^ ((2 * c.a i + c.b i) % 4)) (decide (c.a i % 2 = 1)) : ℤ) := by
    simp [fiveExceptionDropBudget]
  have h : (c.fiveGoodOddPeaks.card : ℤ) ≤
      5 * ((c.fiveGoodOddPeaks.filter fun i => 5 ∣ c.z i).card : ℤ) + (c.fiveExceptionDropBudget : ℤ) := by
    rw [hcast]
    omega
  exact_mod_cast h

/-- 当合格奇上升峰数超过加权预算时，至少一个此类峰的单位部分含 5。 -/
theorem five_dvd_some_goodOdd_of_budget_lt (c : PeakCycle m)
    (h : c.fiveExceptionDropBudget < c.fiveGoodOddPeaks.card) :
    ∃ i ∈ c.fiveGoodOddPeaks, 5 ∣ c.z i := by
  have hc := c.five_goodOdd_count_le
  have hp : 0 < (c.fiveGoodOddPeaks.filter fun i => 5 ∣ c.z i).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hp
  exact ⟨i, (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩

/-- 当单位因子含 5 时，用 5 计入峰底下界。 -/
theorem lam_lt_five_factor_bound (c : PeakCycle m) :
    c.Lam < ∑ i : Fin m, 1 / ((2 : ℝ) ^ c.a i * (if 5 ∣ c.z i then 5 else 1) - 1) := by
  refine c.lam_lt_u.trans_le (Finset.sum_le_sum fun i _ => ?_)
  have hu : c.z i ≤ c.u i := by
    rw [c.u_eq_pow_mul_z i]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hnat : (if 5 ∣ c.z i then 5 else 1) ≤ c.u i := by
    by_cases h : 5 ∣ c.z i
    · simpa [h] using (Nat.le_of_dvd (c.z_pos i) h).trans hu
    · simpa [h] using c.u_pos i
  have hreal : (if 5 ∣ c.z i then (5 : ℝ) else 1) ≤ c.u i := by exact_mod_cast hnat
  have h2 : (2 : ℝ) ≤ 2 ^ c.a i := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (c.ha i)
  have hf : (1 : ℝ) ≤ if 5 ∣ c.z i then 5 else 1 := by split_ifs <;> norm_num
  have hpos : 0 < (2 : ℝ) ^ c.a i * (if 5 ∣ c.z i then 5 else 1) - 1 := by nlinarith
  apply one_div_le_one_div_of_le hpos
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hreal (by positivity)) 1

private theorem five_reciprocal_saving_antitone {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    1 / (y - 1) - 1 / (5 * y - 1) ≤ 1 / (x - 1) - 1 / (5 * x - 1) := by
  have hy : 1 < y := hx.trans_le hxy
  have rewrite_saving (z : ℝ) (hz : 1 < z) :
      1 / (z - 1) - 1 / (5 * z - 1) = 4 * z / ((z - 1) * (5 * z - 1)) := by
    rw [div_sub_div _ _ (show z - 1 ≠ 0 by linarith) (show 5 * z - 1 ≠ 0 by linarith)]
    congr 1
    ring
  rw [rewrite_saving y hy, rewrite_saving x hx, div_le_div_iff₀
    (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
  have hh : 0 ≤ 5 * x * y - 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hy.le)]
  nlinarith only [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.mpr hxy)) hh]

/-- 用强制因子计数直接扣减原先只用上升长度的倒数和。 -/
theorem lam_add_five_budget_lt (c : PeakCycle m) (A : ℕ) (hA : 1 ≤ A)
    (hupper : ∀ i ∈ c.fiveGoodOddPeaks, c.a i ≤ A) :
    c.Lam + (((c.fiveGoodOddPeaks.card : ℝ) - c.fiveExceptionDropBudget) / 5) *
        (1 / ((2 : ℝ) ^ A - 1) - 1 / (5 * 2 ^ A - 1)) <
      ∑ i : Fin m, 1 / ((2 : ℝ) ^ c.a i - 1) := by
  let F := c.fiveGoodOddPeaks.filter fun i => 5 ∣ c.z i
  let saving := 1 / ((2 : ℝ) ^ A - 1) - 1 / (5 * 2 ^ A - 1)
  have hY : (2 : ℝ) ≤ 2 ^ A := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hA
  have hnonneg : 0 ≤ saving := sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hlocal (i : Fin m) : 1 / ((2 : ℝ) ^ c.a i * (if 5 ∣ c.z i then 5 else 1) - 1) +
      (if i ∈ F then saving else 0) ≤ 1 / ((2 : ℝ) ^ c.a i - 1) := by
    have hX : (2 : ℝ) ≤ 2 ^ c.a i := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (c.ha i)
    by_cases hi : i ∈ F
    · have hf : i ∈ c.fiveGoodOddPeaks ∧ 5 ∣ c.z i := Finset.mem_filter.mp hi
      have hxy : (2 : ℝ) ^ c.a i ≤ 2 ^ A := pow_le_pow_right₀ (by norm_num) (hupper i hf.1)
      have hsave := five_reciprocal_saving_antitone (by linarith) hxy
      rw [ite_eq_left hi, ite_eq_left hf.2, mul_comm ((2 : ℝ) ^ c.a i)]
      exact (le_sub_iff_add_le'.mp hsave)
    · rw [ite_eq_right hi, add_zero]
      by_cases hf : 5 ∣ c.z i
      · rw [ite_eq_left hf]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      · rw [ite_eq_right hf, mul_one]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hlocal i)
  have hsum : (∑ i : Fin m, if i ∈ F then saving else 0) = (F.card : ℝ) * saving := by
    rw [← Finset.sum_filter]
    simp
  rw [Finset.sum_add_distrib, hsum] at hs
  have hcnt : (c.fiveGoodOddPeaks.card : ℝ) ≤ 5 * (F.card : ℝ) + c.fiveExceptionDropBudget :=
    by exact_mod_cast c.five_goodOdd_count_le
  have hfactor : ((c.fiveGoodOddPeaks.card : ℝ) - c.fiveExceptionDropBudget) / 5 ≤ F.card := by
    linarith
  exact (add_lt_add_of_lt_of_le c.lam_lt_five_factor_bound
    (mul_le_mul_of_nonneg_right hfactor hnonneg)).trans_le hs

/-- 固定单位位移的峰，在所有余数上等量分布。 -/
theorem factor_count_of_bottom_shift (c : PeakCycle m) {q : ℕ} [NeZero q] (hq : q.Coprime 6)
    (hgt : 1 < q) (active : Finset (Fin m)) (step scale : ZMod q) (hunit : scale * step = 1)
    (h : ∀ i, (c.n (i + 1) : ZMod q) = (c.n i : ZMod q) + if i ∈ active then step else 0) :
    q * (active.filter fun i => q ∣ c.z i).card = active.card := by
  let x (i : Fin m) := scale * ((c.n i : ZMod q) + 1) - 1
  have hcoord (i : Fin m) : x i = -1 ↔ q ∣ c.z i := by
    rw [← c.dvd_n_add_one_iff_dvd_z i hq, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one]
    dsimp [x]
    rw [sub_eq_iff_eq_add, neg_add_cancel]
    constructor
    · intro hi
      apply (IsUnit.of_mul_eq_one _ hunit).mul_left_cancel
      simpa using hi
    · intro hi
      rw [hi, mul_zero]
  have hstep (i : Fin m) (_ : i ∉ (∅ : Finset (Fin m))) :
      x (i + 1) = x i + if i ∈ active then 1 else 0 := by
    have hn := h i
    unfold x
    by_cases ha : i ∈ active
    · rw [hn, ite_eq_left ha, ite_eq_left ha]
      calc _ = (scale * ((c.n i : ZMod q) + 1) - 1) + scale * step := by ring
        _ = _ := by rw [hunit]
    · simp [hn, ha]
  have hbal := residue_wrap_balance hgt x active ∅ (Finset.disjoint_empty_right _) hstep
  simp only [hcoord, Finset.sum_empty, add_zero] at hbal
  exact_mod_cast hbal

theorem factor_count_of_unit_shift (c : PeakCycle m) {q : ℕ} [NeZero q] (hq : q.Coprime 6)
    (hgt : 1 < q) (active : Finset (Fin m)) (step scale : ZMod q) (hunit : scale * step = 1)
    (h : ∀ i, c.residueSlope q i = 1 ∧ c.residueStep q i = if i ∈ active then step else 0) :
    q * (active.filter fun i => q ∣ c.z i).card = active.card := by
  apply c.factor_count_of_bottom_shift hq hgt active step scale hunit
  intro i
  have hn := c.residueSlope_n hq i
  rwa [(h i).1, one_mul, (h i).2] at hn

/-- 两个互素模数上的活动峰相同，则共同因子的频率由乘积模数给出。 -/
theorem factor_count_of_coprime_bottom_shifts (c : PeakCycle m) {q r : ℕ}
    (hcop : q.Coprime r) (hq : q.Coprime 6) (hr : r.Coprime 6) (hqgt : 1 < q) (hrgt : 1 < r)
    (active : Finset (Fin m)) (stepQ scaleQ : ZMod q) (stepR scaleR : ZMod r)
    (hunitQ : scaleQ * stepQ = 1) (hunitR : scaleR * stepR = 1)
    (hQ : ∀ i, (c.n (i + 1) : ZMod q) = (c.n i : ZMod q) + if i ∈ active then stepQ else 0)
    (hR : ∀ i, (c.n (i + 1) : ZMod r) = (c.n i : ZMod r) + if i ∈ active then stepR else 0) :
    (q * r) * (active.filter fun i => q ∣ c.z i ∧ r ∣ c.z i).card = active.card := by
  have hgt : 1 < q * r := by nlinarith
  let : NeZero (q * r) := ⟨by omega⟩
  let e := ZMod.chineseRemainder hcop
  let t := e.symm (stepQ, stepR)
  let u := e.symm (scaleQ, scaleR)
  have hut : u * t = 1 := by
    apply e.injective
    simp only [map_mul, map_one, t, u, e.apply_symm_apply]
    exact Prod.ext hunitQ hunitR
  have hstep (i : Fin m) : (c.n (i + 1) : ZMod (q * r)) =
      (c.n i : ZMod (q * r)) + if i ∈ active then t else 0 := by
    apply e.injective
    rw [map_add]
    by_cases hi : i ∈ active
    · simp only [hi, ↓reduceIte, t, e.apply_symm_apply, map_natCast]
      exact Prod.ext (by simpa [hi] using hQ i) (by simpa [hi] using hR i)
    · simp only [hi, ↓reduceIte, map_zero, add_zero, map_natCast]
      exact Prod.ext (by simpa [hi] using hQ i) (by simpa [hi] using hR i)
  have hd (i : Fin m) : q * r ∣ c.z i ↔ q ∣ c.z i ∧ r ∣ c.z i :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simpa only [hd] using c.factor_count_of_bottom_shift (hq.mul_left hr) hgt active t u hut hstep

/-- 模 25 的零位移或单位位移类。 -/
theorem twentyfive_mul_active_dvd_z_count (c : PeakCycle m)
    (hb : ∀ i, c.b i % 20 = (6 * c.a i) % 20) (ha : ∀ i, c.a i % 10 = 0 ∨ c.a i % 10 = 5) :
    25 * ((Finset.univ.filter fun i => c.a i % 10 = 5 ∧ 25 ∣ c.z i).card) =
      (Finset.univ.filter fun i => c.a i % 10 = 5).card := by
  let active := Finset.univ.filter fun i => c.a i % 10 = 5
  have hinv : (3 : ZMod 25) * (3 : ZMod 25)⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one (n := 25) 3 (by decide)
  have h3 : (3 : ZMod 25)⁻¹ = (2 : ZMod 25) ^ 13 := by
    apply (IsUnit.of_mul_eq_one _ hinv).mul_left_cancel
    rw [hinv]
    decide
  have h (i : Fin m) : c.residueSlope 25 i = 1 ∧ c.residueStep 25 i = if i ∈ active then 2 else 0 := by
    constructor
    · have hl : (13 * c.a i + (c.a i + c.b i)) % 20 = 0 := by have hbi := hb i; omega
      rw [residueSlope, h3, ← pow_mul, ← pow_add, pow_mod_of_pow_eq_one (2 : ZMod 25) _ 20 (by decide),
        hl, pow_zero]
    · rw [residueStep, h3, show (2 : ZMod 25) * 2 ^ 13 = 9 by decide,
        pow_mod_of_pow_eq_one (9 : ZMod 25) _ 10 (by decide)]
      rcases ha i with h0 | h5
      · simp [active, h0]
      · simp [active, h5]; decide
  simpa [active, Finset.filter_filter] using
    c.factor_count_of_unit_shift (by decide : Nat.Coprime 25 6) (by decide) active 2 13 (by decide) h

/-- 在同一活动峰集上，同时强制因子 5 与 19。 -/
theorem ninetyfive_mul_active_dvd_z_count (c : PeakCycle m)
    (hb : ∀ i, c.b i % 36 = (30 * c.a i) % 36) (ha : ∀ i, c.a i % 6 = 0 ∨ c.a i % 6 = 1) :
    95 * ((Finset.univ.filter fun i => c.a i % 6 = 1 ∧ 5 ∣ c.z i ∧ 19 ∣ c.z i).card) =
      (Finset.univ.filter fun i => c.a i % 6 = 1).card := by
  let active := Finset.univ.filter fun i => c.a i % 6 = 1
  have hinv : (3 : ZMod 95) * (3 : ZMod 95)⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one (n := 95) 3 (by decide)
  have h3 : (3 : ZMod 95)⁻¹ = (2 : ZMod 95) ^ 5 := by
    apply (IsUnit.of_mul_eq_one _ hinv).mul_left_cancel
    rw [hinv]
    decide
  have h (i : Fin m) : c.residueSlope 95 i = 1 ∧ c.residueStep 95 i = if i ∈ active then 32 else 0 := by
    constructor
    · have hl : (5 * c.a i + (c.a i + c.b i)) % 36 = 0 := by have hbi := hb i; omega
      rw [residueSlope, h3, ← pow_mul, ← pow_add, pow_mod_of_pow_eq_one (2 : ZMod 95) _ 36 (by decide),
        hl, pow_zero]
    · rw [residueStep, h3, show (2 : ZMod 95) * 2 ^ 5 = 64 by decide,
        pow_mod_of_pow_eq_one (64 : ZMod 95) _ 6 (by decide)]
      rcases ha i with h0 | h1
      · simp [active, h0]
      · simp [active, h1]; decide
  have hd (i : Fin m) : 95 ∣ c.z i ↔ 5 ∣ c.z i ∧ 19 ∣ c.z i := by
    change 5 * 19 ∣ c.z i ↔ _
    exact ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => (by decide : Nat.Coprime 5 19).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simpa [active, Finset.filter_filter, hd] using
    c.factor_count_of_unit_shift (by decide : Nat.Coprime 95 6) (by decide) active 32 3 (by decide) h

private theorem gcd_with_mod (q k : ℕ) : q.gcd (k % q) = q.gcd k := by
  rw [Nat.gcd_comm q (k % q)]
  exact (Nat.gcd_rec q k).symm

private theorem gcd_val_mul_unit {q : ℕ} [NeZero q] {x : ZMod q} (hx : IsUnit x) (y : ZMod q) :
    q.gcd (x * y).val = q.gcd y.val := by
  have hcop : x.val.Coprime q := by rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  rw [ZMod.val_mul, gcd_with_mod, hcop.gcd_mul_left_cancel_right]

theorem gcd_z_eq_gcd_n_add_one (c : PeakCycle m) {q : ℕ} (hq : q.Coprime 6) (i : Fin m) :
    q.gcd (c.z i) = q.gcd (c.n i + 1) := by
  have h2 := ((hq.of_dvd_right (by decide : 2 ∣ 6)).symm).pow_left (c.a i)
  have h3 := ((hq.of_dvd_right (by decide : 3 ∣ 6)).symm).pow_left (multiplicity 3 (c.u i))
  rw [c.n_add_one_eq, c.u_eq_pow_mul_z, ← mul_assoc, (h2.mul_left h3).gcd_mul_left_cancel_right]

/-- 一个复合模数同时读出每个峰上实际出现的所有因子。 -/
theorem gcd_z_eq_gcd_residue (c : PeakCycle m) {q : ℕ} [NeZero q] (hq : q.Coprime 6) (i : Fin m)
    (k : ℕ) : q.gcd (c.z (i + (k : Fin m))) =
      q.gcd (((c.n i : ZMod q) + c.residueDrift q i k + c.residuePhase q i k).val) := by
  have he : c.residuePhase q i k * ((c.n (i + (k : Fin m)) : ZMod q) + 1) =
      (c.n i : ZMod q) + c.residueDrift q i k + c.residuePhase q i k := by
    rw [mul_add, mul_one, c.residuePhase_n hq]
  rw [← he, gcd_val_mul_unit (c.residuePhase_isUnit hq i k), ← Nat.cast_one, ← Nat.cast_add,
    ZMod.val_natCast, gcd_with_mod, c.gcd_z_eq_gcd_n_add_one hq]

private theorem gcd_z_le_u (c : PeakCycle m) (q : ℕ) (i : Fin m) : q.gcd (c.z i) ≤ c.u i := by
  apply Nat.le_of_dvd (c.u_pos i)
  rw [c.u_eq_pow_mul_z]
  exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _

/-- 把复合模数读出的共同因子逐峰代入倒数和。 -/
theorem lam_lt_gcd_factor_bound (c : PeakCycle m) (q : ℕ) :
    c.Lam < ∑ i : Fin m, 1 / ((2 : ℝ) ^ c.a i * (q.gcd (c.z i) : ℝ) - 1) := by
  refine c.lam_lt_u.trans_le (Finset.sum_le_sum fun i _ => ?_)
  have h2 : (2 : ℝ) ≤ 2 ^ c.a i := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (c.ha i)
  have hg := Nat.gcd_pos_of_pos_right q (c.z_pos i)
  have hg' : (1 : ℝ) ≤ (q.gcd (c.z i) : ℝ) := by exact_mod_cast hg
  have hpos : 0 < (2 : ℝ) ^ c.a i * (q.gcd (c.z i) : ℝ) - 1 := by nlinarith
  have hle : (q.gcd (c.z i) : ℝ) ≤ (c.u i : ℝ) := by
    exact_mod_cast c.gcd_z_le_u q i
  apply one_div_le_one_div_of_le hpos
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hle (by positivity)) 1

/-- 保留每个峰的入段下降长度，得到联合因子脚本所用的逐项界。 -/
theorem lam_lt_incoming_gcd_factor_bound (c : PeakCycle m) (q : ℕ) :
    c.Lam < ∑ i : Fin m, ((2 : ℝ) ^ c.b i - 1) /
      (2 ^ c.b i * (2 ^ c.a (i + 1) * (q.gcd (c.z (i + 1)) : ℝ) - 1) + 1) := by
  refine c.lam_lt_U3.trans_le (Finset.sum_le_sum fun i _ => ?_)
  have hu : (q.gcd (c.z (i + 1)) : ℝ) ≤ (c.u (i + 1) : ℝ) := by
    exact_mod_cast c.gcd_z_le_u q (i + 1)
  have hrel : (3 : ℝ) ^ c.a i * c.u i = 2 ^ c.b i * (c.n (i + 1) : ℝ) + 1 := by
    exact_mod_cast c.u_relation i
  have hg : (1 : ℝ) ≤ (q.gcd (c.z (i + 1)) : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right q (c.z_pos (i + 1))
  have ha : (1 : ℝ) ≤ 2 ^ c.a (i + 1) := one_le_pow₀ (by norm_num)
  have hb : (1 : ℝ) ≤ 2 ^ c.b i := one_le_pow₀ (by norm_num)
  have hprod : (1 : ℝ) ≤ 2 ^ c.a (i + 1) * (q.gcd (c.z (i + 1)) : ℝ) := by
    simpa using mul_le_mul ha hg (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  rw [hrel, c.n_real]
  apply div_le_div_of_nonneg_left (sub_nonneg.mpr hb)
  · positivity
  · gcongr

end Collatz.PeakCycle
