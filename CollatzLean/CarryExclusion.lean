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
  linear_combination windowStepError_affine S L w i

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
  ring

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
      cases hw : w j <;> simp [hw, bit] at hs ⊢ <;>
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

/-- 只需起点的近似误差小于一个同余间距。其余位置要求近似值从下方逼近。 -/
theorem carryFails_iff_not_dvd {S L : ℕ} {w : ℕ → Bool} {approx : ℕ → ℝ}
    (hS : 1 ≤ S) (hD : 0 < wD w S) (hclose : approx S = approx 0)
    (hbelow : ∀ i ≤ S, approx i ≤ (carryWordPoint S w i : ℝ))
    (hstart : wD w S ∣ (wRem w S : ℤ) →
      (carryWordPoint S w 0 : ℝ) - approx 0 < (2 : ℝ) ^ L) :
    CarryFails S w (windowCarry S L w (carryWindowLift S L w approx)) ↔
      ¬ wD w S ∣ (wRem w S : ℤ) := by
  let lift := carryWindowLift S L w approx
  let n := carryWindowState S L w lift
  let u := carryCorrection w (windowCarry S L w lift)
  have hend : n S = n 0 := carryWindowState_at_end hclose
  have hiff : u S = 0 ↔ wD w S * n 0 = wRem w S := carryCorrection_closes_iff hend
  change ((∃ i ≤ S, ¬ ∃ k : ℕ, u i = (k : ℚ)) ∨ u S ≠ 0) ↔ _
  constructor
  · intro hfail hd
    have hstart := hstart hd
    obtain ⟨q, hq⟩ := hd
    have hDq : (wD w S : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hx : carryWordPoint S w 0 = (q : ℚ) := by
      unfold carryWordPoint
      rw [carryAffinePoint_zero]
      apply (div_eq_iff hDq).mpr
      exact_mod_cast (show (wRem w S : ℤ) = q * wD w S by rw [hq, mul_comm])
    have hdiv : (2 : ℤ) ^ L ∣ wD w S * (q - n 0) := by
      refine ⟨windowError S L w - wD w S * lift 0, ?_⟩
      have he := wRem_eq_wD_mul_windowResidue_add_windowError S L w
      rw [hq] at he
      dsimp only [n, carryWindowState]
      linear_combination he
    have hcop : IsCoprime ((2 : ℤ) ^ L) (wD w S) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show S ≠ 0 by omega)
      exact ((D_coprime_two k (wOdd w (k + 1))).pow_right (n := L)).symm
    have hdiff : (2 : ℤ) ^ L ∣ q - n 0 := hcop.dvd_of_dvd_mul_left hdiv
    have hxr : (carryWordPoint S w 0 : ℝ) = (q : ℝ) := by exact_mod_cast hx
    have hb := carryWindowState_bounds S L w approx 0
    have h₀ := hbelow 0 (Nat.zero_le S)
    rw [hxr] at h₀ hstart
    have hs : |(q : ℝ) - (n 0 : ℝ)| < (2 : ℝ) ^ L :=
      abs_lt.mpr ⟨by linarith only [h₀, hb.2], by linarith only [hstart, hb.1]⟩
    have hs' : |q - n 0| < (2 : ℤ) ^ L := by exact_mod_cast hs
    have hq0 : q = n 0 := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdiff hs')
    have hz := hiff.mpr (by rw [← hq0, hq])
    rcases hfail with ⟨i, hi, hbad⟩ | hbad
    · obtain ⟨z, hzi⟩ := carryCorrection_integer_of_closed hz hi
      change u i = (z : ℚ) at hzi
      have he := carryCorrection_affine (S := S) (L := L) w lift i hi
      change (n i : ℚ) + (2 : ℚ) ^ L * u i = carryAffinePoint w (n 0 : ℚ) i at he
      have hbase : (n 0 : ℚ) = (wRem w S : ℚ) / (wD w S : ℚ) := by
        rw [← hq0, ← carryAffinePoint_zero w ((wRem w S : ℚ) / (wD w S : ℚ))]
        exact hx.symm
      rw [hbase, hzi] at he
      have hreal : (n i : ℝ) + (2 : ℝ) ^ L * (z : ℝ) = (carryWordPoint S w i : ℝ) := by
        unfold carryWordPoint
        exact_mod_cast he
      have hn : 0 ≤ z := by
        by_contra! hneg
        have hzle : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
        have hm := mul_le_mul_of_nonneg_left hzle (show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity)
        have hupper := (carryWindowState_bounds S L w approx i).2
        change (n i : ℝ) < approx i + (2 : ℝ) ^ L at hupper
        linarith only [hreal, hm, hupper, hbelow i hi]
      apply hbad
      exact ⟨z.toNat, hzi.trans (by exact_mod_cast (Int.toNat_of_nonneg hn).symm)⟩
    · exact hbad hz
  · intro hn
    right
    intro hz
    exact hn ⟨n 0, (hiff.mp hz).symm⟩

/-- 共同缩放时，只需限制起点的误差乘积。 -/
theorem scaledCarryFails_iff_not_dvd {S L : ℕ} {w : ℕ → Bool} {κ : ℝ}
    (hS : 1 ≤ S) (hD : 0 < wD w S) (hκ : κ ≤ 1)
    (hstart : wD w S ∣ (wRem w S : ℤ) →
      (1 - κ) * (carryWordPoint S w 0 : ℝ) < (2 : ℝ) ^ L) :
    CarryFails S w (windowCarry S L w
      (carryWindowLift S L w (fun i => κ * (carryWordPoint S w i : ℝ)))) ↔
      ¬ wD w S ∣ (wRem w S : ℤ) := by
  refine carryFails_iff_not_dvd hS hD ?_ ?_ ?_
  · rw [carryWordPoint_closed S w hD.ne']
  · intro i _
    have hd : (0 : ℚ) < (wD w S : ℚ) := by exact_mod_cast hD
    have hn : 0 ≤ carryWordPoint S w i := by
      unfold carryWordPoint carryAffinePoint
      positivity
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hκ (by exact_mod_cast hn)
  · intro hd
    have he : (carryWordPoint S w 0 : ℝ) - κ * (carryWordPoint S w 0 : ℝ) =
        (1 - κ) * (carryWordPoint S w 0 : ℝ) := by ring
    rw [he]
    exact hstart hd

/-- 共同缩放后的向上取整只产生有限几种整数进位。 -/
theorem scaledWindowCarry_bounds {S L i : ℕ} {w : ℕ → Bool} {κ : ℝ}
    (hi : i < S) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) :
    let d := windowCarry S L w (carryWindowLift S L w
      (fun j => κ * (carryWordPoint S w j : ℝ))) i
    if w i then -3 ≤ d ∧ d ≤ 1 else 0 ≤ d ∧ d ≤ 1 := by
  let approx (j : ℕ) : ℝ := κ * (carryWordPoint S w j : ℝ)
  let lift := carryWindowLift S L w approx
  let n := carryWindowState S L w lift
  let H : ℝ := 2 ^ L
  let e (j : ℕ) : ℝ := (n j : ℝ) - approx j
  let d := windowCarry S L w lift i
  change if w i then -3 ≤ d ∧ d ≤ 1 else 0 ≤ d ∧ d ≤ 1
  have hH : 1 ≤ H := by dsimp [H]; exact one_le_pow₀ (by norm_num)
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have he (j : ℕ) : 0 ≤ e j ∧ e j < H := by
    have h := carryWindowState_bounds S L w approx j
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hstep : 2 * (carryWordPoint S w (i + 1) : ℝ) =
      (3 : ℝ) ^ bit (w i) * (carryWordPoint S w i : ℝ) + bit (w i) := by
    unfold carryWordPoint
    exact_mod_cast carryAffinePoint_step w ((wRem w S : ℚ) / (wD w S : ℚ)) i
  have happ : 2 * approx (i + 1) - (3 : ℝ) ^ bit (w i) * approx i = κ * bit (w i) := by
    dsimp only [approx]
    linear_combination κ * hstep
  have h := windowCarry_affine S L w lift i
  rw [Nat.mod_eq_of_lt hi] at h
  have hc : 2 * (n (i + 1) : ℝ) - (3 : ℝ) ^ bit (w i) * (n i : ℝ) - bit (w i) =
      H * (d : ℝ) := by
    dsimp only [n, H, d]
    exact_mod_cast h
  have herr : H * (d : ℝ) = 2 * e (i + 1) - 3 ^ bit (w i) * e i - (1 - κ) * bit (w i) := by
    rw [← hc]
    dsimp only [e]
    linear_combination happ
  cases hb : w i with
  | false =>
    norm_num [hb, bit] at herr ⊢
    have hl : (-1 : ℝ) < (d : ℝ) := (mul_lt_mul_iff_left₀ hHp).mp
      (by linarith only [herr, (he i).2, (he (i + 1)).1])
    have hu : (d : ℝ) < 2 := (mul_lt_mul_iff_left₀ hHp).mp
      (by linarith only [herr, (he i).1, (he (i + 1)).2])
    have hl' : (-1 : ℤ) < d := by exact_mod_cast hl
    have hu' : d < 2 := by exact_mod_cast hu
    omega
  | true =>
    norm_num [hb, bit] at herr ⊢
    have hl : (-4 : ℝ) < (d : ℝ) := (mul_lt_mul_iff_left₀ hHp).mp
      (by linarith only [herr, hκ₀, hH, (he i).2, (he (i + 1)).1])
    have hu : (d : ℝ) < 2 := (mul_lt_mul_iff_left₀ hHp).mp
      (by linarith only [herr, hκ₁, (he i).1, (he (i + 1)).2])
    have hl' : (-4 : ℤ) < d := by exact_mod_cast hl
    have hu' : d < 2 := by exact_mod_cast hu
    omega

/-- 非平凡候选的进位排除命题。 -/
def G2CarryExclusion : Prop :=
  ∀ (w : ℕ → Bool) (S L : ℕ) (κ : ℝ), 1 ≤ S → 3 ^ wOdd w S < 2 ^ S →
    2 < wRem w S / (2 ^ S - 3 ^ wOdd w S) → κ ≤ 1 →
    (1 - κ) * (carryWordPoint S w 0 : ℝ) < (2 : ℝ) ^ L →
    CarryFails S w (windowCarry S L w
      (carryWindowLift S L w (fun i => κ * (carryWordPoint S w i : ℝ))))

/-- 全称的进位排除与原 G2 等价。 -/
theorem g2_iff_carryExclusion : G2 ↔ G2CarryExclusion := by
  have hcast {S : ℕ} {w : ℕ → Bool} (h : 3 ^ wOdd w S < 2 ^ S) :
      wD w S = ((2 ^ S - 3 ^ wOdd w S : ℕ) : ℤ) := by
    rw [Int.natCast_sub h.le]
    simp [wD]
  constructor
  · intro hg w S L κ hS hD hq hκ hs
    have hd : 0 < wD w S := by rw [hcast hD]; exact_mod_cast Nat.sub_pos_of_lt hD
    apply (scaledCarryFails_iff_not_dvd hS hd hκ (fun _ => hs)).mpr
    rw [hcast hD, Int.natCast_dvd_natCast]
    intro h
    exact (not_lt_of_ge (hg w S hS hD h)) hq
  · intro hg w S hS hD hdvd
    by_contra! hq
    have hd : 0 < wD w S := by rw [hcast hD]; exact_mod_cast Nat.sub_pos_of_lt hD
    have hs : (1 - (1 : ℝ)) * (carryWordPoint S w 0 : ℝ) < (2 : ℝ) ^ 0 := by norm_num
    have h := (scaledCarryFails_iff_not_dvd hS hd le_rfl (fun _ => hs)).mp
      (hg w S 0 1 hS hD hq le_rfl hs)
    apply h
    rw [hcast hD, Int.natCast_dvd_natCast]
    exact hdvd

/-- 进位排除加上轨道有界性，等价于完整的 Collatz 猜想。 -/
theorem carryExclusion_and_noDiv_iff :
    G2CarryExclusion ∧ NoDivergentOrbit ↔ CollatzConjecture := by
  rw [← g2_iff_carryExclusion, G2_iff_noNontrivialCycle]
  exact noCycle_and_noDiv_iff_conjecture

private theorem carryCorrection_zero_of_prefix {w : ℕ → Bool} {d : ℕ → ℤ} {i : ℕ}
    (hprev : ∀ j < i, d j = 0) : carryCorrection w d i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [carryCorrection, ih (fun j hj => hprev j (by omega)), hprev i (by omega)]
    norm_num

/-- 若第一个非零进位是 `1`、`-1` 或 `-3`，下一步不能是非负整数。 -/
theorem carryFails_of_first_defect {S i : ℕ} {w : ℕ → Bool} {d : ℕ → ℤ}
    (hi : i < S) (hprev : ∀ j < i, d j = 0)
    (hd : d i = 1 ∨ d i = -1 ∨ d i = -3) : CarryFails S w d := by
  have hzero := carryCorrection_zero_of_prefix (w := w) hprev
  left
  refine ⟨i + 1, by omega, ?_⟩
  rintro ⟨n, hn⟩
  rw [carryCorrection, hzero, mul_zero, zero_sub] at hn
  have hq : -(d i : ℚ) = 2 * n := by linarith
  have hz : -d i = 2 * (n : ℤ) := by exact_mod_cast hq
  omega

/-- 共同缩放的第一个非零进位若不是 `-2`，便可排除候选。 -/
theorem scaledCarryFails_of_first_ne_neg_two {S L i : ℕ} {w : ℕ → Bool} {κ : ℝ}
    (hi : i < S) (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) :
    let d := windowCarry S L w (carryWindowLift S L w
      (fun j => κ * (carryWordPoint S w j : ℝ)))
    (∀ j < i, d j = 0) → d i ≠ 0 → d i ≠ -2 → CarryFails S w d := by
  dsimp only
  intro hprev hne₀ hne₂
  apply carryFails_of_first_defect hi hprev
  have hb := scaledWindowCarry_bounds (L := L) (w := w) hi hκ₀ hκ₁
  split at hb <;> omega

/-- 首次进位 `-2` 将修正量变成 1，紧接的进位为偶数时仍可排除。 -/
theorem carryFails_of_first_neg_two_next_even {S i : ℕ} {w : ℕ → Bool} {d : ℕ → ℤ}
    (hi : i + 1 < S) (hprev : ∀ j < i, d j = 0) (hd : d i = -2)
    (heven : Even (d (i + 1))) : CarryFails S w d := by
  have hone : carryCorrection w d (i + 1) = 1 := by
    rw [carryCorrection, carryCorrection_zero_of_prefix hprev, hd]
    norm_num
  left
  refine ⟨i + 2, by omega, ?_⟩
  rintro ⟨n, hn⟩
  rw [show i + 2 = (i + 1) + 1 by omega, carryCorrection, hone, mul_one] at hn
  have hq : (3 : ℚ) ^ bit (w (i + 1)) - d (i + 1) = 2 * n := by linarith only [hn]
  have hz : (3 : ℤ) ^ bit (w (i + 1)) - d (i + 1) = 2 * (n : ℤ) := by exact_mod_cast hq
  obtain ⟨m, hm⟩ := heven
  cases hb : w (i + 1) <;> norm_num [hb, bit, hm] at hz <;> omega

end Collatz
