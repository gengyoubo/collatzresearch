import CollatzLean.WindowError

/-! # 用窗口进位刻画整数循环 -/

namespace Collatz

/-- 对窗口同余类取上整。结果存为相对窗口代表元的提升量。 -/
noncomputable def carryWindowLift (S L : ℕ) (w : ℕ → Bool) (approx : ℕ → ℝ) (i : ℕ) : ℤ :=
  ⌈(approx i - cyclicWindowResidue S w i L) / (2 : ℝ) ^ L⌉

/-- 提升后的窗口状态。 -/
def carryWindowState (S L : ℕ) (w : ℕ → Bool) (lift : ℕ → ℤ) (i : ℕ) : ℤ :=
  cyclicWindowResidue S w i L + (2 : ℤ) ^ L * lift i

/-- 相邻提升状态的仿射误差除以 `2^L`，符号与 `windowStepError` 相反。 -/
def windowCarry (S L : ℕ) (w : ℕ → Bool) (lift : ℕ → ℤ) (i : ℕ) : ℤ :=
  2 * lift (i + 1) - (3 : ℤ) ^ bit (w (i % S)) * lift i - windowStepError S L w i

theorem windowCarry_affine (S L : ℕ) (w : ℕ → Bool) (lift : ℕ → ℤ) (i : ℕ) :
    2 * carryWindowState S L w lift (i + 1) -
        3 ^ bit (w (i % S)) * carryWindowState S L w lift i - bit (w (i % S)) =
      (2 : ℤ) ^ L * windowCarry S L w lift i := by
  unfold carryWindowState windowCarry
  linear_combination -(windowStepError_affine S L w i)

/-- 在有理数上递推，因此第一次非整除仍保留为非整数。 -/
def carryCorrection (w : ℕ → Bool) (d : ℕ → ℤ) : ℕ → ℚ
  | 0 => 0
  | i + 1 => ((3 : ℚ) ^ bit (w i) * carryCorrection w d i - d i) / 2

/-- 图中的两种排除情形。 -/
def CarryFails (S : ℕ) (w : ℕ → Bool) (d : ℕ → ℤ) : Prop :=
  (∃ i ≤ S, ¬ ∃ n : ℕ, carryCorrection w d i = (n : ℚ)) ∨ carryCorrection w d S ≠ 0

/-- 从初值 `x` 出发按奇偶位作仿射演化。 -/
def carryAffinePoint (w : ℕ → Bool) (x : ℚ) (i : ℕ) : ℚ :=
  ((3 : ℚ) ^ wOdd w i * x + wRem w i) / (2 : ℚ) ^ i

@[simp] theorem carryAffinePoint_zero (w : ℕ → Bool) (x : ℚ) :
    carryAffinePoint w x 0 = x := by
  simp [carryAffinePoint, wOdd, wRem]

theorem carryAffinePoint_step (w : ℕ → Bool) (x : ℚ) (i : ℕ) :
    2 * carryAffinePoint w x (i + 1) =
      3 ^ bit (w i) * carryAffinePoint w x i + bit (w i) := by
  simp only [carryAffinePoint, wOdd, wRem, pow_add, pow_succ, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℚ) ^ i ≠ 0 := by positivity
  field_simp

/-- 由仿射递推唯一确定的有理周期轨道。 -/
def carryWordPoint (S : ℕ) (w : ℕ → Bool) (i : ℕ) : ℚ :=
  carryAffinePoint w ((wRem w S : ℚ) / (wD w S : ℚ)) i

theorem carryWordPoint_closed (S : ℕ) (w : ℕ → Bool) (hD : wD w S ≠ 0) :
    carryWordPoint S w S = carryWordPoint S w 0 := by
  have hn : (wD w S : ℚ) ≠ 0 := by exact_mod_cast hD
  unfold carryWordPoint
  rw [carryAffinePoint_zero]
  unfold carryAffinePoint
  have hp : (2 : ℚ) ^ S ≠ 0 := by positivity
  field_simp
  push_cast [wD]
  ring

private theorem carryCorrection_affine {S L : ℕ} (w : ℕ → Bool) (lift : ℕ → ℤ)
    (i : ℕ) (hi : i ≤ S) :
    (carryWindowState S L w lift i : ℚ) + (2 : ℚ) ^ L *
        carryCorrection w (windowCarry S L w lift) i =
      carryAffinePoint w (carryWindowState S L w lift 0 : ℚ) i := by
  induction i with
  | zero => simp [carryCorrection]
  | succ i ih =>
    have hs := carryAffinePoint_step w (carryWindowState S L w lift 0 : ℚ) i
    have h := windowCarry_affine S L w lift i
    rw [Nat.mod_eq_of_lt (show i < S by omega)] at h
    have hq : (2 : ℚ) * carryWindowState S L w lift (i + 1) -
          3 ^ bit (w i) * carryWindowState S L w lift i - bit (w i) =
        (2 : ℚ) ^ L * windowCarry S L w lift i := by exact_mod_cast h
    unfold carryCorrection at ⊢
    linear_combination (hq - hs + (3 : ℚ) ^ bit (w i) * ih (by omega)) / 2

private theorem carryCorrection_closes_iff {S L : ℕ} {w : ℕ → Bool} {lift : ℕ → ℤ}
    (hclose : carryWindowState S L w lift S = carryWindowState S L w lift 0) :
    carryCorrection w (windowCarry S L w lift) S = 0 ↔
      wD w S * carryWindowState S L w lift 0 = wRem w S := by
  have ha := carryCorrection_affine (S := S) (L := L) w lift S le_rfl
  rw [hclose, carryAffinePoint] at ha
  have hp : (2 : ℚ) ^ S ≠ 0 := by positivity
  have hL : (2 : ℚ) ^ L ≠ 0 := by positivity
  have he := (eq_div_iff hp).mp ha
  have hscaled : (wD w S : ℚ) * carryWindowState S L w lift 0 - wRem w S =
      -((2 : ℚ) ^ S * (2 : ℚ) ^ L) * carryCorrection w (windowCarry S L w lift) S := by
    push_cast [wD]
    linear_combination he
  constructor
  · intro hz
    rw [hz, mul_zero] at hscaled
    exact_mod_cast sub_eq_zero.mp hscaled
  · intro hz
    have hq : (wD w S : ℚ) * carryWindowState S L w lift 0 = wRem w S := by exact_mod_cast hz
    rw [hq, sub_self] at hscaled
    exact (mul_eq_zero.mp hscaled.symm).resolve_left (neg_ne_zero.mpr (mul_ne_zero hp hL))

private theorem ratDen_dvd_of_eq {x : ℚ} {a : ℤ} {m : ℕ} (h : x = (a : ℚ) / m) :
    x.den ∣ m := by
  have hd := Rat.den_dvd a (m : ℤ)
  rw [Int.natCast_dvd_natCast] at hd
  simpa only [Rat.divInt_eq_div, Int.cast_natCast, ← h] using hd

/-- 若有理进位回到零，则所有中间进位都是整数。 -/
theorem carryCorrection_integer_of_closed {S : ℕ} {w : ℕ → Bool} {d : ℕ → ℤ}
    (hclose : carryCorrection w d S = 0) {i : ℕ} (hi : i ≤ S) :
    ∃ z : ℤ, carryCorrection w d i = (z : ℚ) := by
  have hf (j : ℕ) : ∃ z : ℤ, carryCorrection w d j = (z : ℚ) / (2 : ℚ) ^ j := by
    induction j with
    | zero => exact ⟨0, by simp [carryCorrection]⟩
    | succ j ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨3 ^ bit (w j) * z - 2 ^ j * d j, ?_⟩
      rw [carryCorrection, hz, pow_succ]
      push_cast
      have hp : (2 : ℚ) ^ j ≠ 0 := by positivity
      field_simp
  have hb (k j : ℕ) (hj : j + k = S) :
      ∃ z : ℤ, carryCorrection w d j = (z : ℚ) / (3 : ℚ) ^ k := by
    induction k generalizing j with
    | zero =>
      have h : j = S := by omega
      subst j
      exact ⟨0, by simp [hclose]⟩
    | succ k ih =>
      obtain ⟨z, hz⟩ := ih (j + 1) (by omega)
      have hs : (3 : ℚ) ^ bit (w j) * carryCorrection w d j =
          2 * ((z : ℚ) / (3 : ℚ) ^ k) + d j := by
        have hh := hz
        rw [carryCorrection] at hh
        linarith only [hh]
      have hp : (3 : ℚ) ^ k ≠ 0 := by positivity
      refine ⟨(2 * z + 3 ^ k * d j) * 3 ^ (1 - bit (w j)), ?_⟩
      rw [pow_succ]
      cases hw : w j <;> simp [hw, bit] at hs ⊢ <;> push_cast <;>
        field_simp at hs ⊢ <;> linarith only [hs]
  obtain ⟨z₂, hz₂⟩ := hf i
  obtain ⟨z₃, hz₃⟩ := hb (S - i) i (by omega)
  have hd₂ : (carryCorrection w d i).den ∣ 2 ^ i :=
    ratDen_dvd_of_eq (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz₂)
  have hd₃ : (carryCorrection w d i).den ∣ 3 ^ (S - i) :=
    ratDen_dvd_of_eq (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz₃)
  have hc : Nat.Coprime (2 ^ i) (3 ^ (S - i)) := Nat.Coprime.pow _ _ (by decide)
  have hd : (carryCorrection w d i).den = 1 := Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hd₂ hd₃)
  exact ⟨_, (Rat.intCast_num_of_den_eq_one hd).symm⟩

private theorem carryWindowState_bounds (S L : ℕ) (w : ℕ → Bool) (approx : ℕ → ℝ) (i : ℕ) :
    approx i ≤ (carryWindowState S L w (carryWindowLift S L w approx) i : ℝ) ∧
      (carryWindowState S L w (carryWindowLift S L w approx) i : ℝ) < approx i + (2 : ℝ) ^ L := by
  let a : ℝ := cyclicWindowResidue S w i L
  let H : ℝ := (2 : ℝ) ^ L
  let y := (approx i - a) / H
  have hh : 0 < H := by dsimp [H]; positivity
  have he : H * y = approx i - a := by dsimp only [y]; field_simp
  have h₁ := mul_le_mul_of_nonneg_left (Int.le_ceil y) hh.le
  have h₂ := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one y) hh
  rw [he] at h₁
  rw [mul_add, mul_one, he] at h₂
  unfold carryWindowState carryWindowLift
  push_cast
  change approx i ≤ a + H * (⌈y⌉ : ℝ) ∧ a + H * (⌈y⌉ : ℝ) < approx i + H
  exact ⟨by linarith only [h₁], by linarith only [h₂]⟩

private theorem carryWindowState_at_end {S L : ℕ} {w : ℕ → Bool} {approx : ℕ → ℝ}
    (hclose : approx S = approx 0) :
    carryWindowState S L w (carryWindowLift S L w approx) S =
      carryWindowState S L w (carryWindowLift S L w approx) 0 := by
  have hr := cyclicWindowResidue_start_mod S L w S
  rw [Nat.mod_self] at hr
  simp only [carryWindowState, carryWindowLift, hclose, ← hr]

/-- 若第一个非零进位是 `1`、`-1` 或 `-3`，下一步不能是非负整数。 -/
theorem carryFails_of_first_defect {S i : ℕ} {w : ℕ → Bool} {d : ℕ → ℤ}
    (hi : i < S) (hprev : ∀ j < i, d j = 0)
    (hd : d i = 1 ∨ d i = -1 ∨ d i = -3) : CarryFails S w d := by
  have hzero : carryCorrection w d i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [carryCorrection, ih (by omega) (fun j hj => hprev j (by omega)), hprev i (by omega)]
      norm_num
  left
  refine ⟨i + 1, by omega, ?_⟩
  rintro ⟨n, hn⟩
  rw [carryCorrection, hzero, mul_zero, zero_sub] at hn
  have hq : -(d i : ℚ) = 2 * n := by linarith
  have hz : -d i = 2 * (n : ℤ) := by exact_mod_cast hq
  omega

end Collatz
