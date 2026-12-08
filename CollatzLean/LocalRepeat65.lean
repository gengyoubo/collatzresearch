import CollatzLean.LocalRepeat

/-! # G2.1a 的有限证明 -/

namespace Collatz

private def lower65 (i : ℕ) : Bool := mechanicalWord 65 41 0 i

private def swap65 (p i : ℕ) : Bool :=
  lower65 (Equiv.swap p ((p + 1) % 65) i)

private def shift65 (w : ℕ → Bool) (q i : ℕ) : Bool := w ((i + q) % 65)

private structure SwapWitness where
  center : ℕ
  left : ℕ
  right : ℕ
  past : ℕ
  numerator : ℕ
  deriving Inhabited

-- 按交换位置列出最小旋转位置及窗口见证。同位交换的行由判定跳过。
private def swapWitnesses : Array SwapWitness := #[
  ⟨19, 0, 19, 2, 360469831098348668399⟩,
  ⟨2, 2, 10, 1, 275041045958634818155⟩,
  ⟨19, 0, 19, 2, 359084763106699707887⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨5, 2, 21, 1, 308845287761756750987⟩,
  ⟨19, 0, 19, 2, 359700348880765912559⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨8, 0, 11, 2, 346875059790268925423⟩,
  ⟨19, 0, 19, 2, 360247536235491427823⟩,
  ⟨10, 2, 13, 1, 261728564496364849771⟩,
  ⟨19, 0, 19, 2, 358788369956223387119⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨13, 2, 21, 1, 293868746116703036555⟩,
  ⟨19, 0, 19, 2, 359436888302564738543⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨16, 2, 21, 1, 330026450439583496687⟩,
  ⟨19, 1, 20, 1, 360013349054868162031⟩,
  ⟨18, 2, 21, 1, 249092107483350778219⟩,
  ⟨38, 0, 19, 2, 364625035073295549935⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨21, 2, 10, 1, 279652731977062206059⟩,
  ⟨19, 5, 13, 1, 359221628202603581579⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨24, 2, 21, 1, 314033434532487562379⟩,
  ⟨19, 8, 27, 1, 359822006743791578063⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨27, 0, 11, 2, 352711724907341088239⟩,
  ⟨19, 12, 23, 1, 360355676558180908271⟩,
  ⟨29, 2, 13, 1, 266106063334168971883⟩,
  ⟨19, 2, 18, 1, 358932557053142694383⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨32, 2, 21, 1, 298793432309232673931⟩,
  ⟨19, 0, 19, 2, 359565054610937456111⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨35, 2, 21, 1, 335566722406179338735⟩,
  ⟨19, 0, 38, 2, 360127274662310577647⟩,
  ⟨37, 2, 21, 1, 253247311458297659755⟩,
  ⟨19, 0, 11, 2, 358628021191982253551⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨40, 2, 10, 1, 284327336448877447787⟩,
  ⟨19, 0, 38, 2, 359294356067683730927⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨43, 2, 21, 1, 319292364563279709323⟩,
  ⟨19, 0, 38, 2, 359886653734973933039⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨46, 0, 11, 2, 358628021191982253551⟩,
  ⟨19, 0, 38, 2, 360413140550343001583⟩,
  ⟨48, 2, 13, 1, 270543285547649845867⟩,
  ⟨19, 0, 22, 2, 359009175709358818799⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨51, 2, 29, 1, 303785307299398657163⟩,
  ⟨19, 0, 19, 2, 359633160083129566703⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨54, 2, 29, 1, 341182581770116069871⟩,
  ⟨19, 0, 19, 2, 360187812859814675951⟩,
  ⟨56, 2, 29, 1, 257459205981250208107⟩,
  ⟨19, 0, 19, 2, 358708738788654384623⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨59, 2, 10, 1, 289065717787199064683⟩,
  ⟨19, 0, 19, 2, 359366105042503402991⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨62, 2, 10, 1, 324623043568891528331⟩,
  ⟨19, 0, 19, 2, 359950430601480308207⟩,
  ⟨0, 0, 0, 0, 0⟩,
  ⟨0, 0, 19, 2, 364625035073295549935⟩
]

private def witness (p : Fin 65) : SwapWitness := swapWitnesses[p.val]!

private def centered65 (p : Fin 65) : ℕ → Bool :=
  shift65 (swap65 p) (witness p).center

private def witnessIndex (row : SwapWitness) (j : Fin 3) : ℕ :=
  if j.val = 0 then 0 else if j.val = 1 then row.left else row.right

private def scaledDrift (w : ℕ → Bool) (num den i : ℕ) : ℤ :=
  (num : ℤ) * wOdd w i - (den : ℤ) * i

private abbrev actualSwap (p : Fin 65) : Prop :=
  lower65 p ≠ lower65 ((p.val + 1) % 65)

private abbrev witnessOK (p : Fin 65) : Prop :=
  let row := witness p
  let w := centered65 p
  row.center < 65 ∧ wRem w 65 = row.numerator ∧ wOdd (shift65 (swap65 p) 0) 65 = 41 ∧
    row.left < row.right ∧ row.right < 65 ∧ row.past ≤ 65 ∧
    (∀ t : Fin 12, w ((row.left + t.val) % 65) = w ((row.right + t.val) % 65)) ∧
    (∀ t : Fin row.past,
      w ((row.left + 65 - row.past + t.val) % 65) = w ((row.right + 65 - row.past + t.val) % 65)) ∧
    1 ≤ wOdd (fun t => w ((row.right + 65 - row.past + t) % 65)) row.past ∧
    ∀ u v : Fin 3,
      scaledDrift w 3 2 (witnessIndex row u) - scaledDrift w 3 2 (witnessIndex row v) ≤ 6 ∧
      scaledDrift w 8 5 (witnessIndex row u) - scaledDrift w 8 5 (witnessIndex row v) ≤ 15

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkedWitnesses : ∀ p : Fin 65, actualSwap p → witnessOK p := by
  decide +kernel

private def numeratorAt (p : Fin 65) (i : ℕ) : ℕ :=
  wRem (shift65 (swap65 p) i) 65

private def nextNumerator (p : Fin 65) (i c : ℕ) : ℕ :=
  let b := bit (swap65 p (i % 65))
  (3 ^ b * c + b * (2 ^ 65 - 3 ^ 41)) / 2

-- 一次遍历所有旋转，用旋转恒等式更新分子。
private def checkNumerators (p : Fin 65) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, i, c =>
    decide (i = (witness p).center ∨ (witness p).numerator < c) &&
      checkNumerators p count (i + 1) (nextNumerator p i c)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem checkedNumerators : ∀ p : Fin 65, actualSwap p →
    checkNumerators p 65 0 (numeratorAt p 0) = true := by
  decide +kernel

private theorem phase_shift (a t : ℕ) :
    mechanicalWord 65 41 a t = lower65 ((t + (46 * a) % 65) % 65) := by
  let q := (46 * a) % 65
  have hq : q * 41 ≡ a [MOD 65] := by
    have hmul : (46 * a) * 41 ≡ a [MOD 65] := by
      rw [show 46 * a * 41 = (29 * a) * 65 + a by ring]
      exact Nat.mul_modulus_add_modEq_iff.mpr Nat.ModEq.rfl
    exact ((Nat.mod_modEq (46 * a) 65).mul_right 41).trans hmul
  have ht : ((t + q) % 65) * 41 ≡ t * 41 + a [MOD 65] := by
    exact ((Nat.mod_modEq (t + q) 65).mul_right 41).trans (by
      rw [Nat.add_mul]
      exact hq.add_left _)
  unfold lower65 mechanicalWord
  simp only [Nat.add_zero]
  exact congrArg (fun z : ℕ => decide (65 - 41 ≤ z)) ht.symm

private theorem injective_shift65 {q i j : ℕ} (hi : i < 65) (hj : j < 65)
    (h : (i + q) % 65 = (j + q) % 65) : i = j := by
  have he : i ≡ j [MOD 65] := Nat.ModEq.add_right_cancel' q h
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using he

private theorem shift_swap65 {p t : ℕ} (hp : p < 65) (ht : t < 65) (q : ℕ) :
    (Equiv.swap p ((p + 1) % 65) t + q) % 65 =
      Equiv.swap ((p + q) % 65) ((((p + q) % 65) + 1) % 65) ((t + q) % 65) := by
  have hnext : (((p + 1) % 65) + q) % 65 = (((p + q) % 65) + 1) % 65 := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1
    omega
  rw [← hnext]
  by_cases htp : t = p
  · subst t
    simp
  · by_cases htn : t = (p + 1) % 65
    · subst t
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne htp htn,
        Equiv.swap_apply_of_ne_of_ne
          (fun he => htp (injective_shift65 ht hp he))
          (fun he => htn (injective_shift65 ht (Nat.mod_lt _ (by decide)) he))]

private theorem rotation_congr65 {w v : ℕ → Bool} (h : ∀ t < 65, w t = v t) (q : ℕ) :
    ∀ t < 65, rotN w 65 q t = rotN v 65 q t := by
  induction q with
  | zero => exact h
  | succ q ih =>
    intro t ht
    by_cases hn : t + 1 < 65
    · simpa only [rotN, rotW, ite_eq_left hn] using ih (t + 1) hn
    · simpa only [rotN, rotW, ite_eq_right hn] using ih 0 (by decide)

private theorem shift65_periodic (w : ℕ → Bool) (q : ℕ) : Function.Periodic (shift65 w q) 65 := by
  intro t
  unfold shift65
  rw [show t + 65 + q = (t + q) + 65 by omega, Nat.add_mod_right]

private theorem numerator_succ (p : Fin 65) (i : ℕ)
    (hcount : wOdd (shift65 (swap65 p) 0) 65 = 41) :
    numeratorAt p (i + 1) = nextNumerator p i (numeratorAt p i) := by
  have hword (t : ℕ) (ht : t < 65) :
      rotN (shift65 (swap65 p) 0) 65 i t = shift65 (swap65 p) i t := by
    rw [rotN_of_periodic (shift65_periodic (swap65 p) 0) i t ht]
    simp [shift65]
  have hj := (w_congr hword).1
  rw [wOdd_rotN _ 64 i, hcount] at hj
  have hnext (t : ℕ) (ht : t < 65) :
      rotW (shift65 (swap65 p) i) 65 t = shift65 (swap65 p) (i + 1) t := by
    have h := rotN_of_periodic (shift65_periodic (swap65 p) i) 1 t ht
    simpa only [rotN, shift65, show t + 1 + i = t + (i + 1) by omega] using h
  have he := rot_identity (shift65 (swap65 p) i) 64
  rw [(w_congr hnext).2, ← hj] at he
  simp only [shift65, Nat.zero_add] at he
  unfold numeratorAt nextNumerator
  norm_num at he ⊢
  omega

private theorem checkNumerators_sound (p : Fin 65)
    (hcount : wOdd (shift65 (swap65 p) 0) 65 = 41) (count i q : ℕ)
    (hlo : i ≤ q) (hhi : q < i + count)
    (hcheck : checkNumerators p count i (numeratorAt p i) = true)
    (hne : q ≠ (witness p).center) : (witness p).numerator < numeratorAt p q := by
  induction count generalizing i with
  | zero => omega
  | succ count ih =>
    simp only [checkNumerators, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    by_cases heq : q = i
    · subst q
      exact hcheck.1.resolve_left hne
    · apply ih (i := i + 1) (by omega) (by omega)
      rw [numerator_succ p i hcount]
      exact hcheck.2

private theorem checkedMinimum (p q : Fin 65) (h : actualSwap p)
    (hcount : wOdd (shift65 (swap65 p) 0) 65 = 41)
    (hne : q.val ≠ (witness p).center) :
    (witness p).numerator < wRem (shift65 (swap65 p) q) 65 :=
  checkNumerators_sound p hcount 65 0 q.val (Nat.zero_le _) q.isLt (checkedNumerators p h) hne

private theorem logb_three_interval : (3 : ℝ) / 2 ≤ Real.logb 2 3 ∧ Real.logb 2 3 ≤ 8 / 5 := by
  have h₁ := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
    (show (2 : ℝ) ^ (3 : ℕ) < 3 ^ (2 : ℕ) by norm_num)
  have h₂ := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
    (show (3 : ℝ) ^ (5 : ℕ) < 2 ^ (8 : ℕ) by norm_num)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h₁ h₂
  norm_num at h₁ h₂
  constructor <;> linarith

private theorem width_le_of_scaled {w : ℕ → Bool} {row : SwapWitness}
    (h : ∀ u v : Fin 3,
      scaledDrift w 3 2 (witnessIndex row u) - scaledDrift w 3 2 (witnessIndex row v) ≤ 6 ∧
      scaledDrift w 8 5 (witnessIndex row u) - scaledDrift w 8 5 (witnessIndex row v) ≤ 15) :
    localRepeatWidth (fun t => (wOdd w t : ℝ) * Real.logb 2 3 - t) row.left row.right ≤ 3 := by
  let I : Finset ℕ := {0, row.left, row.right}
  let d := fun t => (wOdd w t : ℝ) * Real.logb 2 3 - t
  have hI : I.Nonempty := ⟨0, by simp [I]⟩
  change I.sup' hI d - I.inf' hI d ≤ 3
  obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup' hI d
  obtain ⟨y, hy, hmin⟩ := Finset.exists_mem_eq_inf' hI d
  have hidx (t : ℕ) (ht : t ∈ I) : ∃ u : Fin 3, witnessIndex row u = t := by
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨u, hu⟩ := hidx x hx
  obtain ⟨v, hv⟩ := hidx y hy
  obtain ⟨hlo, hhi⟩ := h u v
  rw [hu, hv] at hlo hhi
  unfold scaledDrift at hlo hhi
  have hl : (3 : ℝ) * wOdd w x - 2 * x - (3 * wOdd w y - 2 * y) ≤ 6 := by
    exact_mod_cast hlo
  have hh : (8 : ℝ) * wOdd w x - 5 * x - (8 * wOdd w y - 5 * y) ≤ 15 := by
    exact_mod_cast hhi
  rw [hmax, hmin]
  dsimp only [d]
  rcases logb_three_interval with ⟨hloα, hhiα⟩
  by_cases hxy : wOdd w y ≤ wOdd w x
  · have hnonneg : (0 : ℝ) ≤ (wOdd w x : ℝ) - wOdd w y := by exact sub_nonneg.mpr (by exact_mod_cast hxy)
    nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hhiα)]
  · have hnonneg : (0 : ℝ) ≤ (wOdd w y : ℝ) - wOdd w x := by
      exact sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hxy)))
    nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hloα)]

/-- S = 65、R = 41 时，机械词一次相邻交换后的局部重复见证存在。 -/
theorem g21_single_swap65 : G21SingleSwap65 := by
  intro w hswap hmin
  obtain ⟨a, p, hp, hd, hw⟩ := hswap
  let q : Fin 65 := ⟨(46 * a) % 65, Nat.mod_lt _ (by decide)⟩
  let p' : Fin 65 := ⟨(p + q.val) % 65, Nat.mod_lt _ (by decide)⟩
  have hnext : (((p + 1) % 65) + q.val) % 65 = ((p'.val + 1) % 65) := by
    dsimp only [p']
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1
    omega
  have hactive : actualSwap p' := by
    rw [phase_shift a p, phase_shift a ((p + 1) % 65)] at hd
    change lower65 p' ≠ lower65 (((p + 1) % 65 + q.val) % 65) at hd
    rwa [hnext] at hd
  have hphase (t : ℕ) (ht : t < 65) : w t = shift65 (swap65 p') q t := by
    rw [hw t ht, phase_shift]
    change lower65 ((Equiv.swap p ((p + 1) % 65) t + q.val) % 65) =
      lower65 (Equiv.swap p'.val ((p'.val + 1) % 65) ((t + q.val) % 65))
    rw [shift_swap65 hp ht q.val]
  let row := witness p'
  have hcert := checkedWitnesses p' hactive
  change witnessOK p' at hcert
  obtain ⟨hcenter, hnum, hcount, hij, hj, hpast, hfuture, hback, hodd, hwidth⟩ := hcert
  let step := (row.center + 65 - q.val) % 65
  have hstep : step < 65 := Nat.mod_lt _ (by decide)
  have hshift : (step + q.val) % 65 = row.center := by
    have hq := q.isLt
    have hc : row.center < 65 := hcenter
    dsimp only [step]
    rw [Nat.mod_add_mod, show row.center + 65 - q.val + q.val = row.center + 65 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  have hr (t : ℕ) (ht : t < 65) : rotN w 65 step t = centered65 p' t := by
    rw [rotation_congr65 hphase step t ht,
      rotN_of_periodic (shift65_periodic (swap65 p') q) step t ht]
    change swap65 p' ((t + step + q.val) % 65) = swap65 p' ((t + row.center) % 65)
    rw [Nat.add_assoc, ← Nat.add_mod_mod, hshift]
  have hcentered : wRem w 65 ≤ row.numerator := by
    have hh := hmin step hstep
    rw [(w_congr hr).2, hnum] at hh
    exact hh
  have hq : q.val = row.center := by
    by_contra hne
    have hlt := checkedMinimum p' q hactive hcount hne
    rw [← (w_congr hphase).2] at hlt
    exact (not_lt_of_ge hcentered) hlt
  have hsame (t : ℕ) (ht : t < 65) : w t = centered65 p' t := by
    change w t = shift65 (swap65 p') row.center t
    rw [← hq]
    exact hphase t ht
  have hat (t : ℕ) : w (t % 65) = centered65 p' (t % 65) := hsame _ (Nat.mod_lt _ (by decide))
  refine ⟨row.left, row.right, 12, row.past, hij, hj, le_rfl, by decide, hpast, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hat, hat]
    exact hfuture ⟨t, ht⟩
  · intro t ht
    rw [hat, hat]
    exact hback ⟨t, ht⟩
  · rw [(w_congr (fun t _ => hat (row.right + 65 - row.past + t))).1]
    exact hodd
  · have hle (t : ℕ) (ht : t ∈ ({0, row.left, row.right} : Finset ℕ)) : t ≤ 65 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      have hlr : row.left < row.right := hij
      have hlt : row.right < 65 := hj
      rcases ht with rfl | rfl | rfl <;> omega
    unfold localRepeatWidth deviationWidth
    have hsame_drift (t : ℕ) (ht : t ∈ ({0, row.left, row.right} : Finset ℕ)) :
        (wOdd w t : ℝ) * Real.logb 2 3 - t =
          (wOdd (centered65 p') t : ℝ) * Real.logb 2 3 - t := by
      rw [(w_congr (fun m hm => hsame m (hm.trans_le (hle t ht)))).1]
    have hI : ({0, row.left, row.right} : Finset ℕ).Nonempty := ⟨0, by simp⟩
    rw [Finset.sup'_congr hI rfl hsame_drift, Finset.inf'_congr hI rfl hsame_drift]
    exact width_le_of_scaled hwidth

end Collatz
