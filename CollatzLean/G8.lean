import CollatzLean.G7Defect
import CollatzLean.G2Reduction
import CollatzLean.Spacing
import CollatzLean.G7

/-! # G8：本原循环串的接合矩阵最终满秩猜想

G8 与 G3 使用相同的奇数步数上界。保留旧的互质窗口命题 G8Coprime。
-/

namespace Collatz.G8
open G7.HalfWindow G7.Defect Polynomial Matrix

/-- 所有总长度为 ⌊S/2⌋ 的窗口共享同一个整圈商候选 a。 -/
def Common (S R : ℕ) (w : ℕ → Bool) (a : ℕ) : Prop :=
  ∀ k l : ℕ, k+l = S/2 →
    ∃ v u, Fits S R k l w v ∧ Fits S R k l w u ∧
      wRem v S ≤ a*(2^S-3^R) ∧ a*(2^S-3^R) ≤ wRem u S ∧
      a*(2^S-3^R) ≡ wRem w S [MOD step S R k l w]

/-- 第一行是 F(-2+Z) 的系数，以下每行按顺序排列 −5 和 1。 -/
noncomputable def B (R : ℕ) (F : Polynomial ℤ) : Matrix (Fin (R+1)) (Fin (R+1)) ℚ :=
  Matrix.of fun i j => Fin.cases (↑((taylor (-2) F).coeff j.val) : ℚ)
    (fun k : Fin R => (if k.succ = j then 1 else 0) -
      (if k.castSucc = j then 5 else 0)) i

/-- 右乘这个单位下三角矩阵，消去所有次对角线元素。 -/
private def L (R : ℕ) : Matrix (Fin (R+1)) (Fin (R+1)) ℚ :=
  Matrix.of fun i j => if j ≤ i then 5^(i.val-j.val) else 0

private theorem det_L (R : ℕ) : (L R).det = 1 := by
  have hl : (L R).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [L, not_le.mpr hij]
  rw [Matrix.det_of_isLowerTriangular _ hl]
  simp [L]

private theorem row {R : ℕ} (F : Polynomial ℤ) (i : Fin R) (j : Fin (R+1)) :
    (B R F * L R) i.succ j = L R i.succ j - 5*L R i.castSucc j := by
  simp [Matrix.mul_apply, B, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem det_B {R : ℕ} (F : Polynomial ℤ) (hF : F.natDegree ≤ R) :
    (B R F).det = (↑(F.eval 3) : ℚ) := by
  have hu : (B R F * L R).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    cases i using Fin.cases with
    | zero => exact (Nat.not_lt_zero j.val hij).elim
    | succ i =>
      rw [row]
      have hv : j.val ≤ i.val := Nat.le_of_lt_succ hij
      have h : j ≤ i.castSucc := hv
      simp only [L, of_apply, if_pos h, if_pos hij.le, Fin.val_succ, Fin.val_castSucc]
      rw [show i.val + 1 - j.val = i.val - j.val + 1 by omega, pow_succ']
      ring
  have hd (i : Fin R) : (B R F * L R) i.succ i.succ = 1 := by
    rw [row]
    simp [L, show ¬ i.succ ≤ i.castSucc from Nat.not_succ_le_self i.val]
  have h0 : (B R F * L R) 0 0 = (↑(F.eval 3) : ℚ) := by
    have deg : (taylor (-2) F).natDegree < R+1 := by rw [natDegree_taylor]; omega
    have he := (taylor (-2) F).eval_eq_sum_range' deg 5
    rw [taylor_eval, show (5 : ℤ) + -2 = 3 by decide] at he
    rw [he, ← Fin.sum_univ_eq_sum_range]
    simp [Matrix.mul_apply, B, L]
  have he := Matrix.det_of_isUpperTriangular hu
  rw [Matrix.det_mul, det_L, mul_one, Fin.prod_univ_succ, h0] at he
  simpa [hd] using he

theorem degree_defect (w : ℕ → Bool) (a : ℤ) (s : ℕ) :
    (defectPoly w a s).natDegree ≤ wOdd w s := by
  have hh : (horner w a s).natDegree ≤ wOdd w s := by
    induction s with
    | zero => simp [horner, wOdd]
    | succ i ih =>
      cases h : w i with
      | false => simpa [horner,h,wOdd,bit] using ih
      | true =>
        rw [horner, if_pos h, wOdd, h]
        refine natDegree_add_le_of_degree_le ?_ ?_
        · exact natDegree_mul_le.trans (by simp [bit]; omega)
        · simp
  unfold defectPoly
  exact (natDegree_sub_le _ _).trans (max_le hh (by rw [natDegree_C]; exact Nat.zero_le _))

theorem rank_iff {R : ℕ} (F : Polynomial ℤ) (hF : F.natDegree ≤ R) :
    (B R F).rank = R+1 ↔ F.eval 3 ≠ 0 := by
  have h : (B R F).rank = Fintype.card (Fin (R+1)) ↔ F.eval 3 ≠ 0 := by
    rw [← Matrix.mulVec_surjective_iff_rank_eq_card, Matrix.mulVec_surjective_iff_isUnit,
        Matrix.isUnit_iff_isUnit_det, det_B F hF, isUnit_iff_ne_zero]
    simp
  simpa using h

end Collatz.G8

namespace Collatz
open G7.HalfWindow G7.Defect

/-- 旧版 G8：互质、最高点起算、共同候选，要求在全部尺度上满秩。 -/
def G8Coprime : Prop :=
  ∀ S R, Admissible S R → ∀ w, Peak S R w → ∀ a : ℕ, G8.Common S R w a →
    (G8.B R (defectPoly w a S)).rank = R+1

theorem G8.rank_iff_defect {S R : ℕ} {w : ℕ → Bool} (hw : Peak S R w)
    {a M d : ℤ} (hm : M ≠ 0)
    (hd : (wRem w S : ℤ) - a*(2^S-3^R) = M*d) :
    (G8.B R (defectPoly w a S)).rank = R+1 ↔ d ≠ 0 := by
  rw [G8.rank_iff _ ((G8.degree_defect w a S).trans hw.1.le),
      eval_defect, hw.1, hd]
  simp [hm]

theorem G8Coprime_iff_not_dvd : G8Coprime ↔
    ∀ S R, Admissible S R → ∀ w, Peak S R w → ¬ (2^S-3^R) ∣ wRem w S := by
  have key : ∀ S R, Admissible S R → ∀ w, Peak S R w → ∀ a : ℕ,
      (G8.B R (defectPoly w a S)).rank = R+1 ↔ wRem w S ≠ a*(2^S-3^R) := by
    intro S R ha w hw a
    rw [G8.rank_iff _ ((G8.degree_defect w a S).trans hw.1.le), eval_defect, hw.1,
        sub_ne_zero]
    have hp : 3^R ≤ 2^S := ha.2.2.2.2.le
    rw [show (2:ℤ)^S-3^R = ((2^S-3^R : ℕ) : ℤ) by
      rw [Nat.cast_sub hp]; push_cast; rfl]
    exact_mod_cast Iff.rfl
  constructor
  · intro h S R ha w hw hdiv
    obtain ⟨a,he⟩ := hdiv
    rw [mul_comm] at he
    have hc : G8.Common S R w a := by
      intro k l _
      have hf : Fits S R k l w w := ⟨hw,fun _ _ _ => rfl⟩
      exact ⟨w,w,hf,hf,he.le,he.ge,by rw [he]⟩
    exact (key S R ha w hw a).mp (h S R ha w hw a hc) he
  · intro h S R ha w hw a _
    apply (key S R ha w hw a).mpr
    intro he
    exact h S R ha w hw ⟨a,he.trans (mul_comm _ _)⟩

namespace G8

/-- 对任意起点取整圈有理数的下取整，不需要窗口筛选。 -/
def quotient (w : ℕ → Bool) (S : ℕ) : ℕ := wRem w S / (2^S - 3^wOdd w S)

def Full (w : ℕ → Bool) (S : ℕ) : Prop :=
  (B (wOdd w S) (defectPoly w (quotient w S) S)).rank = wOdd w S + 1

theorem full_iff {w : ℕ → Bool} {S : ℕ} (hlt : 3^wOdd w S < 2^S) :
    Full w S ↔ ¬ (2^S - 3^wOdd w S) ∣ wRem w S := by
  unfold Full quotient
  rw [rank_iff _ (degree_defect _ _ _), eval_defect, sub_ne_zero]
  rw [show (2:ℤ)^S-3^wOdd w S = ((2^S-3^wOdd w S : ℕ) : ℤ) by
    rw [Nat.cast_sub hlt.le]; push_cast; rfl]
  rw [← Nat.cast_mul, ne_eq, Nat.cast_inj, eq_comm, Nat.dvd_iff_div_mul_eq]

/-- 下取整后，行列式正是最小非负余数。 -/
theorem det_quotient {w : ℕ → Bool} {S : ℕ} (hlt : 3^wOdd w S < 2^S) :
    (B (wOdd w S) (defectPoly w (quotient w S) S)).det =
    (↑(wRem w S % (2^S - 3^wOdd w S)) : ℚ) := by
  rw [det_B _ (degree_defect _ _ _), G7.Defect.eval_defect]
  rw [show (2:ℤ)^S-3^wOdd w S = ((2^S-3^wOdd w S : ℕ) : ℤ) by
    rw [Nat.cast_sub hlt.le]; push_cast; rfl]
  unfold quotient
  rw [← Nat.cast_mul, ← Nat.cast_sub (Nat.div_mul_le_self _ _)]
  rw [← Nat.mod_eq_sub_div_mul]
  push_cast
  rfl

private theorem rotation_at (w : ℕ → Bool) {S : ℕ} (i j : ℕ) (hj : j < S) :
    rotN w S i j = w ((j+i)%S) := by
  induction i generalizing j with
  | zero => simp [rotN, Nat.mod_eq_of_lt hj]
  | succ i ih =>
    rw [rotN, rotW]
    split
    · rename_i h
      rw [ih _ h, show j+1+i = j+(i+1) by omega]
    · rename_i h
      rw [ih 0 (by omega), show j+(i+1) = S+i by omega, Nat.add_mod_left, zero_add]

/-- 当前余数为偶数时，下一余数至多是它的 3^b / 2 倍。 -/
private theorem even_step {D m r s : ℕ} (hD : Nat.Coprime D 2) (hs : s < D)
    (h : 2*s ≡ m*r [MOD D]) (he : r % 2 = 0) : 2*s ≤ m*r := by
  have heq : m*r = 2*(m*(r/2)) := by
    calc
      m*r = m*(2*(r/2)) := congrArg (m * ·) (by omega)
      _ = _ := by ring
  rw [heq] at h ⊢
  have hc : s ≡ m*(r/2) [MOD D] := Nat.ModEq.cancel_left_of_coprime hD h
  exact Nat.mul_le_mul_left 2 (hc.le_of_lt_add (by omega))

/-- 不需要互质性、本原性或窗口。对整圈取下取整，非整除等价于某个旋转的余数为奇数。 -/
theorem odd_rotation_iff (w : ℕ → Bool) {S : ℕ} (hS : 1 ≤ S)
    (hlt : 3^wOdd w S < 2^S) :
    Full w S ↔ ∃ i < S, (wRem (rotN w S i) S % (2^S-3^wOdd w S)) % 2 = 1 := by
  rw [full_iff hlt, Nat.dvd_iff_mod_eq_zero]
  let D := 2^S - 3^wOdd w S
  let r := fun i => wRem (rotN w S i) S % D
  change r 0 ≠ 0 ↔ ∃ i < S, r i % 2 = 1
  have hd : 0 < D := Nat.sub_pos_of_lt hlt
  have hc : Nat.Coprime D 2 := by
    apply Nat.coprime_two_right.mpr
    rw [Nat.odd_sub' hlt.le]
    exact iff_of_true ((show Odd (3 : ℕ) from ⟨1, rfl⟩).pow)
      (Even.pow_of_ne_zero (show Even (2 : ℕ) from ⟨1, rfl⟩) (by omega))
  have step (i : ℕ) (hi : i < S) (he : r i % 2 = 0) :
      2*r (i+1) ≤ 3^bit (w i) * r i := by
    apply even_step hc (Nat.mod_lt _ hd) _ he
    refine ((Nat.mod_modEq _ D).mul_left 2).trans (Nat.ModEq.trans ?_
      ((Nat.mod_modEq _ D).mul_left (3^bit (w i))).symm)
    have eq : 2*wRem (rotN w S (i+1)) S =
        3^bit (w i)*wRem (rotN w S i) S + bit (w i)*D := by
      obtain ⟨n,rfl⟩ : ∃ n, S = n+1 := ⟨S-1, by omega⟩
      have hr := rot_identity (rotN w (n+1) i) n
      rw [wOdd_rotN, rotation_at w i 0 (by omega), zero_add, Nat.mod_eq_of_lt hi] at hr
      unfold D
      rw [rotN, Nat.mul_sub, ← Nat.add_sub_assoc
        (Nat.mul_le_mul_left (bit (w i)) hlt.le), ← hr, Nat.add_sub_cancel]
    rw [eq]
    simp [Nat.ModEq]
  constructor
  · intro h
    by_contra! hall
    have acc (i : ℕ) (hi : i ≤ S) : 2^i * r i ≤ 3^wOdd w i * r 0 := by
      induction i with
      | zero => simp [wOdd]
      | succ i ih =>
        have hs := step i hi (by have := hall i hi; omega)
        rw [wOdd, pow_add, pow_succ]
        calc
          _ = 2^i*(2*r (i+1)) := by ring
          _ ≤ 2^i*(3^bit (w i)*r i) := Nat.mul_le_mul_left _ hs
          _ = 3^bit (w i)*(2^i*r i) := by ring
          _ ≤ 3^bit (w i)*(3^wOdd w i*r 0) := Nat.mul_le_mul_left _ (ih (by omega))
          _ = _ := by ring
    have hclose : r S = r 0 := by
      have hw : ∀ t < S, rotN w S S t = w t := by
        intro t ht
        rw [rotation_at w S t ht, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      unfold r
      rw [(w_congr hw).2, rotN]
    have hh := acc S le_rfl
    rw [hclose] at hh
    exact (Nat.not_lt_of_ge hh) (Nat.mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero h))
  · rintro ⟨i,hi,ho⟩ hz
    have zero (j : ℕ) (hj : j ≤ i) : r j = 0 := by
      induction j with
      | zero => exact hz
      | succ j ih =>
        have hj0 := ih (by omega)
        have hs := step j (by omega) (by rw [hj0])
        rw [hj0, mul_zero] at hs
        omega
    rw [zero i le_rfl] at ho
    contradiction

/-- 在给定阈值之上，每个可能产生非平凡整数循环的本原串都满秩。 -/
def Above (K : ℕ) : Prop :=
  ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S →
    3^wOdd w S < 2^S → 3 ≤ quotient w S → K < wOdd w S → Full w S

/-- G3 的固定上界版本。 -/
def Bound (K : ℕ) : Prop :=
  ∀ n S : ℕ, 1 ≤ n → n ≠ 1 → n ≠ 2 → 1 ≤ S → T^[S] n = n →
    (∀ q, 0 < q → q < S → T^[q] n ≠ n) → oddCount S n ≤ K

/-- 在真实周期上，奇偶串本原恰好等价于周期最小。 -/
theorem primitive_iff {n S : ℕ} {w : ℕ → Bool} (hS : 1 ≤ S)
    (hp : T^[S] n = n) (hw : ∀ t < S, w t = trajWord n t) :
    WordPrimitive w S ↔ ∀ q, 0 < q → q < S → T^[q] n ≠ n := by
  have hmod : Function.Periodic (trajWord n) S := by
    intro t
    unfold trajWord
    rw [Function.iterate_add_apply, hp]
  constructor
  · intro h q hq hqs he
    obtain ⟨t,ht,hd⟩ := h q hq hqs
    apply hd
    rw [hw _ (Nat.mod_lt _ hS), hw _ ht, hmod.map_mod_nat]
    unfold trajWord
    rw [Function.iterate_add_apply, he]
  · intro h q hq hqs
    by_contra! hall
    apply h q hq hqs
    apply periodic_of_shift_parity
    intro t
    have he := hall (t % S) (Nat.mod_lt _ hS)
    rw [Nat.mod_add_mod, hw _ (Nat.mod_lt _ hS), hw _ (Nat.mod_lt _ hS),
        hmod.map_mod_nat, hmod.map_mod_nat] at he
    simpa only [bit_trajWord] using congrArg bit he

theorem above_iff (K : ℕ) : Above K ↔ Bound K := by
  constructor
  · intro h n S hn h1 h2 hS hp hm
    obtain ⟨hlt,hd,hq⟩ := (periodic_iff_word hn hS).mp hp
    have hw : WordPrimitive (trajWord n) S :=
      (primitive_iff hS hp (fun _ _ => rfl)).mpr hm
    by_contra! hk
    have ha : 3 ≤ quotient (trajWord n) S := by unfold quotient; rw [hq]; omega
    rw [← wOdd_trajWord] at hk
    exact (full_iff hlt).mp (h _ _ hS hw hlt ha hk) hd
  · intro h w S hS hw hlt ha hk
    apply (full_iff hlt).mpr
    intro hd
    obtain ⟨hp,hpbits⟩ := boehm_sontacchi hlt hd
    have he : ∀ t < S, w t = trajWord (quotient w S) t := by
      intro t ht
      apply bit_inj
      rw [bit_trajWord]
      exact (hpbits t ht).symm
    have hm := (primitive_iff hS hp he).mp hw
    have hc := h (quotient w S) S (by omega) (by omega) (by omega) hS hp hm
    rw [(w_congr he).1, wOdd_trajWord] at hk
    exact (Nat.not_lt_of_ge hc) hk

end G8

/-- 新版 G8（待证）：本原串的接合矩阵在统一阈值之上满秩。 -/
def G8 : Prop := ∃ K : ℕ, G8.Above K

theorem G8_iff_G3 : G8 ↔ G3 := exists_congr G8.above_iff

theorem G3_of_G8 : G8 → G3 := G8_iff_G3.mp

theorem G8_of_G3 : G3 → G8 := G8_iff_G3.mpr

theorem G8_iff_G7 : G8 ↔ G7 := G8_iff_G3.trans G7_iff_G3.symm

end Collatz
