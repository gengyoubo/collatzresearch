import CollatzLean.WordRepeat

/-! # 机械词的整数循环判据

互素斜率 R/S 的各截距给出同一个旋转类。选择截距 S − R − 1 和 S − R，
得到只在开头交换 01 与 10 的两个串，因此可以应用相邻交换的最大公约数判据。
-/

namespace Collatz

/-- 斜率 r/s、截距 a/s 的下机械词。余数达到 s − r 时，下一步跨过一个整数。 -/
def mechanicalWord (s r a i : ℕ) : Bool :=
  decide (s - r ≤ (i * r + a) % s)

private theorem mechanicalWord_div_step {s r : ℕ} (hr : r < s) (a i : ℕ) :
    ((i + 1) * r + a) / s = (i * r + a) / s + bit (mechanicalWord s r a i) := by
  rw [show (i + 1) * r + a = (i * r + a) + r by ring]
  rw [Nat.add_div (by omega : 0 < s), Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, add_zero]
  have h : s ≤ (i * r + a) % s + r ↔ s - r ≤ (i * r + a) % s := by omega
  by_cases hbit : s - r ≤ (i * r + a) % s
  · simp [mechanicalWord, bit, hbit, h.mpr hbit]
  · simp [mechanicalWord, bit, hbit, mt h.mp hbit]

/-- 前 i 位的奇数步数由两端的整除商给出。 -/
theorem mechanical_word_prefix_count {s r : ℕ} (hr : r < s) (a i : ℕ) :
    wOdd (mechanicalWord s r a) i + a / s = (i * r + a) / s := by
  induction i with
  | zero => simp [wOdd]
  | succ i ih =>
    rw [wOdd, mechanicalWord_div_step hr]
    omega

/-- 前 s 位恰好包含 r 个奇数步。 -/
theorem mechanical_word_wOdd {s r : ℕ} (hr : r < s) (a : ℕ) :
    wOdd (mechanicalWord s r a) s = r := by
  have hs := mechanical_word_prefix_count hr a s
  rw [Nat.mul_add_div (by omega : 0 < s)] at hs
  omega

private theorem residue_injective {s r a i j : ℕ} (hc : Nat.Coprime r s)
    (hi : i < s) (hj : j < s) (h : (i * r + a) % s = (j * r + a) % s) : i = j := by
  have hmod : i * r + a ≡ j * r + a [MOD s] := h
  have hindex := Nat.ModEq.cancel_right_of_coprime hc.symm (Nat.ModEq.add_right_cancel' a hmod)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hindex

private theorem exists_residue_index {s r a b : ℕ} (hc : Nat.Coprime r s) (hb : b < s) :
    ∃ i < s, (i * r + a) % s = b := by
  let f (i : Fin s) : Fin s := ⟨(i.val * r + a) % s, Nat.mod_lt _ (Nat.zero_lt_of_lt hb)⟩
  have hinj : Function.Injective f := by
    intro i j h
    exact Fin.ext (residue_injective hc i.isLt j.isLt (congrArg Fin.val h))
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨b, hb⟩
  exact ⟨i.val, i.isLt, congrArg Fin.val hi⟩

/-- 互素斜率的机械词有一个非零旋转，与原词只可能在一对循环相邻位不同。 -/
theorem mechanical_word_close_rotation {s r : ℕ} (hr0 : 0 < r) (hr : r < s)
    (hc : Nat.Coprime r s) (a : ℕ) :
    ∃ q p : ℕ, 0 < q ∧ q < s ∧ p < s ∧
      ∀ t < s, mechanicalWord s r a t ≠ mechanicalWord s r a ((t + q) % s) →
        t = p ∨ t = (p + 1) % s := by
  have hs : 0 < s := by omega
  obtain ⟨q, hq, hqr⟩ := exists_residue_index (a := 0) hc (by omega : 1 < s)
  rw [Nat.add_zero] at hqr
  have hq0 : 0 < q := by
    by_contra! hn
    have hzero : q = 0 := by omega
    simp [hzero] at hqr
  obtain ⟨p, hp, hpr⟩ := exists_residue_index (a := a) hc (by omega : s - r - 1 < s)
  have hshift (t : ℕ) : (((t + q) % s) * r + a) % s = (((t * r + a) % s) + 1) % s := by
    have he : ((t + q) % s) * r + a ≡ (t + q) * r + a [MOD s] :=
      ((Nat.mod_modEq (t + q) s).mul_right r).add_right a
    rw [show (t + q) * r + a = (t * r + a) + q * r by ring] at he
    exact (he.trans ((show q * r ≡ 1 [MOD s] by simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < s)] using hqr).add_left _)).trans
      (Nat.mod_modEq (t * r + a) s |>.add_right 1 |>.symm)
  have hnext : (((p + 1) % s) * r + a) % s = s - 1 := by
    have he : ((p + 1) % s) * r + a ≡ (p * r + a) + r [MOD s] := by
      have := ((Nat.mod_modEq (p + 1) s).mul_right r).add_right a
      convert this using 1
      ring
    calc
      _ = ((p * r + a) + r) % s := he
      _ = ((s - r - 1) + r) % s := by rw [← Nat.mod_add_mod, hpr]
      _ = s - 1 := by rw [show s - r - 1 + r = s - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  refine ⟨q, p, hq0, hq, hp, ?_⟩
  intro t ht hne
  by_contra! haway
  have h0 : (t * r + a) % s ≠ s - r - 1 :=
    fun he => haway.1 (residue_injective hc ht hp (he.trans hpr.symm))
  have h1 : (t * r + a) % s ≠ s - 1 :=
    fun he => haway.2 (residue_injective hc ht (Nat.mod_lt _ hs) (he.trans hnext.symm))
  have hlt := Nat.mod_lt (t * r + a) hs
  apply hne
  unfold mechanicalWord
  rw [hshift, Nat.mod_eq_of_lt (show (t * r + a) % s + 1 < s by omega)]
  have hbit : s - r ≤ (t * r + a) % s ↔ s - r ≤ (t * r + a) % s + 1 := by omega
  simp only [hbit]

private theorem mechanicalWord_periodic (s r a : ℕ) : Function.Periodic (mechanicalWord s r a) s := by
  intro i
  unfold mechanicalWord
  rw [show (i + s) * r + a = (i * r + a) + r * s by ring, Nat.add_mul_mod_self_right]

/-- 对周期函数做有限串旋转等价于移动输入。 -/
theorem rotN_of_periodic {w : ℕ → Bool} {k : ℕ} (hp : Function.Periodic w k)
    (n : ℕ) : ∀ i < k, rotN w k n i = w (i + n) := by
  induction n with
  | zero => simp [rotN]
  | succ n ih =>
    intro i hi
    by_cases hnext : i + 1 < k
    · rw [rotN, rotW, ite_eq_left hnext, ih _ hnext, show i + 1 + n = i + (n + 1) by omega]
    · have hk : 0 < k := by omega
      rw [rotN, rotW, ite_eq_right hnext, ih 0 hk, zero_add, show i + (n + 1) = n + k by omega, hp n]

private theorem wG_congr {w v : ℕ → Bool} {k : ℕ} (h : ∀ i < k, w i = v i) :
    wG w k = wG v k := by
  obtain ⟨hj, hc⟩ := w_congr h
  simp only [wG, wD, hj, hc]

private theorem wG_mechanicalWord_phase {s r : ℕ} (hs : 0 < s) (hc : Nat.Coprime r s) (a : ℕ) :
    wG (mechanicalWord s r a) s = wG (mechanicalWord s r 0) s := by
  let f (i : Fin s) : Fin s := ⟨(i.val * r) % s, Nat.mod_lt _ hs⟩
  have hinj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    apply residue_injective (a := 0) hc i.isLt j.isLt
    simpa [f] using congrArg Fin.val h
  obtain ⟨offset, hoffset⟩ := Finite.surjective_of_injective hinj ⟨a % s, Nat.mod_lt _ hs⟩
  have hres : (offset.val * r) % s = a % s := congrArg Fin.val hoffset
  have hword (i : ℕ) (hi : i < s) :
      rotN (mechanicalWord s r 0) s offset.val i = mechanicalWord s r a i := by
    rw [rotN_of_periodic (mechanicalWord_periodic s r 0) _ _ hi]
    unfold mechanicalWord
    rw [Nat.add_zero, Nat.add_mul, Nat.add_mod (i * r) (offset.val * r), hres,
      ← Nat.add_mod (i * r) a]
  have hrot : wG (rotN (mechanicalWord s r 0) s offset.val) s = wG (mechanicalWord s r 0) s := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
    unfold wG
    rw [wD_rotN]
    exact G_rotN _ _ _
  exact (wG_congr hword).symm.trans hrot

/-- 互素斜率 0 < r/s < 1 的机械词满足 G = 1，对任意截距 a/s 成立。 -/
theorem mechanical_word_G_one {s r : ℕ} (hr0 : 0 < r) (hr : r < s) (hc : Nat.Coprime r s)
    (a : ℕ) : wG (mechanicalWord s r a) s = 1 := by
  let phase := s - r - 1
  have hs : 0 < s := by omega
  have h0 : (0 * r + phase) % s = s - r - 1 := by
    rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (show phase < s by dsimp [phase]; omega)]
  have h1 : (1 * r + phase) % s = s - 1 := by
    rw [Nat.one_mul, show r + phase = s - 1 by dsimp [phase]; omega, Nat.mod_eq_of_lt (by omega)]
  have hstep (i : ℕ) :
      (i * r + (phase + 1)) % s = ((i * r + phase) % s + 1) % s := by
    rw [← Nat.add_assoc, Nat.mod_add_mod]
  have hw0 : mechanicalWord s r phase 0 = false := by
    simp only [mechanicalWord, h0, decide_eq_false_iff_not]
    omega
  have hw1 : mechanicalWord s r phase 1 = true := by
    simp only [mechanicalWord, h1, decide_eq_true_eq]
    omega
  have hw0' : mechanicalWord s r (phase + 1) 0 = true := by
    simp only [mechanicalWord, hstep, h0, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hw1' : mechanicalWord s r (phase + 1) 1 = false := by
    simp only [mechanicalWord, hstep, h1, decide_eq_false_iff_not]
    rw [show s - 1 + 1 = s by omega, Nat.mod_self]
    omega
  have hsame (i : ℕ) (hi : 2 ≤ i) (his : i < s) :
      mechanicalWord s r (phase + 1) i = mechanicalWord s r phase i := by
    have hne0 : (i * r + phase) % s ≠ s - r - 1 := by
      intro he
      have := residue_injective hc his (show 0 < s by omega) (he.trans h0.symm)
      omega
    have hne1 : (i * r + phase) % s ≠ s - 1 := by
      intro he
      have := residue_injective hc his (show 1 < s by omega) (he.trans h1.symm)
      omega
    have hlt := Nat.mod_lt (i * r + phase) hs
    unfold mechanicalWord
    rw [hstep, Nat.mod_eq_of_lt (by omega)]
    have hbit : s - r ≤ (i * r + phase) % s + 1 ↔ s - r ≤ (i * r + phase) % s := by
      omega
    simp only [hbit]
  let suf := fun i => mechanicalWord s r phase (i + 2)
  let w10 := appendW (0 + 2) (appendW 0 (fun _ => false) (fun i => decide (i = 0))) suf
  let w01 := appendW (0 + 2) (appendW 0 (fun _ => false) (fun i => decide (i = 1))) suf
  have hword10 (i : ℕ) (hi : i < s) : w10 i = mechanicalWord s r (phase + 1) i := by
    rcases i with _ | _ | i
    · exact hw0'.symm
    · exact hw1'.symm
    · change w10 (i + 2) = mechanicalWord s r (phase + 1) (i + 2)
      have htail : w10 (2 + i) = suf i := appendW_add
      rw [show i + 2 = 2 + i by omega, htail]
      simpa only [suf, Nat.add_comm] using (hsame (i + 2) (by omega) hi).symm
  have hword01 (i : ℕ) (hi : i < s) : w01 i = mechanicalWord s r phase i := by
    rcases i with _ | _ | i
    · exact hw0.symm
    · exact hw1.symm
    · change w01 (i + 2) = mechanicalWord s r phase (i + 2)
      have htail : w01 (2 + i) = suf i := appendW_add
      rw [show i + 2 = 2 + i by omega, htail]
      simp only [suf, Nat.add_comm]
  have hgcd : Nat.gcd (wG w10 s) (wG w01 s) = 1 := by
    rw [show s = 0 + 2 + (s - 2) by omega]
    exact G_coprime_adjacent_swap (fun _ => false) suf 0 (s - 2)
  rw [wG_congr hword10, wG_congr hword01, wG_mechanicalWord_phase hs hc (phase + 1),
    wG_mechanicalWord_phase hs hc phase, Nat.gcd_self] at hgcd
  exact (wG_mechanicalWord_phase hs hc a).trans hgcd

/-- 若 D = 2ˢ − 3ʳ > 1，则互素斜率的机械词不产生整数循环。 -/
theorem mechanical_word_no_cycle {s r : ℕ} (hr0 : 0 < r) (hr : r < s) (hc : Nat.Coprime r s)
    (a : ℕ) (hD : 1 < (2 : ℤ) ^ s - 3 ^ r) :
    ¬ wD (mechanicalWord s r a) s ∣ (wRem (mechanicalWord s r a) s : ℤ) := by
  apply not_dvd_of_G_lt (z := 1)
  · simp [mechanical_word_G_one hr0 hr hc a]
  · simpa only [abs_one, wD, mechanical_word_wOdd hr] using hD


private theorem reduced_slope_lt {s r : ℕ} (hr : r < s) :
    r / Nat.gcd r s < s / Nat.gcd r s := by
  have h : (r / Nat.gcd r s) * Nat.gcd r s < (s / Nat.gcd r s) * Nat.gcd r s := by
    simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left r s), Nat.div_mul_cancel (Nat.gcd_dvd_right r s)] using hr
  exact Nat.lt_of_mul_lt_mul_right h

private theorem mechanicalWord_scale {s r d : ℕ} (hr : r < s) (hd : 0 < d) (a : ℕ) :
    mechanicalWord (s * d) (r * d) a = mechanicalWord s r (a / d) := by
  have hfloor (i : ℕ) : (i * (r * d) + a) / (s * d) = (i * r + a / d) / s := by
    rw [Nat.mul_comm s d, ← Nat.div_div_eq_div_mul,
      show i * (r * d) + a = d * (i * r) + a by ring, Nat.mul_add_div hd]
  funext i
  apply bit_inj
  have hlarge := mechanicalWord_div_step (Nat.mul_lt_mul_of_pos_right hr hd) a i
  have hsmall := mechanicalWord_div_step hr (a / d) i
  rw [hfloor, hfloor] at hlarge
  omega

private theorem mechanicalWord_reduce {s r : ℕ} (hr : r < s) (a : ℕ) :
    let d := Nat.gcd r s
    mechanicalWord s r a = mechanicalWord (s / d) (r / d) (a / d) := by
  intro d
  have hd : 0 < d := Nat.gcd_pos_of_pos_right r (by omega)
  have h := mechanicalWord_scale (d := d) (reduced_slope_lt hr) hd a
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_right r s), Nat.div_mul_cancel (Nat.gcd_dvd_left r s)] at h
  exact h

/-- 约分斜率后，原机械词由较短的机械词重复得到。截距参数同时向下除以 gcd。 -/
theorem mechanical_word_repeat {s r : ℕ} (hr : r < s) (a : ℕ) :
    let d := Nat.gcd r s
    mechanicalWord s r a = repeatW (mechanicalWord (s / d) (r / d) (a / d)) (s / d) := by
  intro d
  rw [mechanicalWord_reduce hr a]
  funext i
  exact ((mechanicalWord_periodic (s / d) (r / d) (a / d)).map_mod_nat i).symm

/-- 非互素斜率的机械词有保持所有字位的非零循环移位。 -/
theorem mechanical_word_exact_short_rotation {S R : ℕ} (hRS : R < S)
    (hcop : ¬ Nat.Coprime R S) (a : ℕ) :
    ∃ q, 0 < q ∧ q < S ∧
      ∀ t, mechanicalWord S R a ((t + q) % S) = mechanicalWord S R a t := by
  let g := Nat.gcd R S
  have hS : 0 < S := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_right R hS
  have hg' : 1 < g := by
    change g ≠ 1 at hcop
    omega
  refine ⟨S / g, Nat.div_pos (Nat.gcd_le_right R hS) hg, Nat.div_lt_self hS hg', ?_⟩
  intro t
  rw [(mechanicalWord_periodic S R a).map_mod_nat, mechanicalWord_reduce hRS a]
  exact mechanicalWord_periodic (S / g) (R / g) (a / g) t

/-- 任意斜率 0 < r/s < 1 的机械词，其 G 恰好是重复所乘的几何和。 -/
theorem mechanical_word_G_exact {s r : ℕ} (hr0 : 0 < r) (hr : r < s) (a : ℕ) :
    let d := Nat.gcd r s
    wG (mechanicalWord s r a) s = wRepeatFactor (mechanicalWord (s / d) (r / d) (a / d)) (s / d) d := by
  intro d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left s hr0
  have hr' : 0 < r / d := Nat.div_pos (Nat.gcd_le_left s hr0) hd
  have hc : Nat.Coprime (r / d) (s / d) := Nat.coprime_div_gcd_div_gcd hd
  let w := mechanicalWord (s / d) (r / d) (a / d)
  have hw : mechanicalWord s r a = w := mechanicalWord_reduce hr a
  have hs : s / d * d = s := Nat.div_mul_cancel (Nat.gcd_dvd_right r s)
  have hg := wG_repeat (mechanicalWord_periodic (s / d) (r / d) (a / d)) d
  rw [hs, mechanical_word_G_one hr' (reduced_slope_lt hr) hc, mul_one] at hg
  rw [hw]
  exact hg

private theorem reduced_powers_eq_one {s r : ℕ} (hr0 : 0 < r) (hr : r < s)
    (h : (2 : ℤ) ^ s - 3 ^ r = 1) : s = 2 ∧ r = 1 := by
  have hpow : (2 : ℕ) ^ s = 3 ^ r + 1 := by
    have h' : (2 : ℤ) ^ s = 3 ^ r + 1 := by linarith only [h]
    exact_mod_cast h'
  have hthree : ∀ j : ℕ, (3 : ℕ) ^ j % 8 = 1 ∨ (3 : ℕ) ^ j % 8 = 3 := by
    intro j
    induction j with
    | zero => exact Or.inl (by decide)
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with hmod | hmod <;> rw [hmod] <;> decide
  have hs : s < 3 := by
    by_contra! hs
    have htwo : (2 : ℕ) ^ s % 8 = 0 := by
      rw [show s = 3 + (s - 3) by omega, pow_add, Nat.mul_mod]
      norm_num
    have hm := congrArg (fun x : ℕ => x % 8) hpow
    rw [htwo, Nat.add_mod] at hm
    rcases hthree r with hmod | hmod <;> rw [hmod] at hm <;> norm_num at hm
  omega

/-- 若正分母的机械词产生整数循环，则其起点 c/D 是 1 或 2。 -/
theorem mechanical_word_only_trivial {s r : ℕ} (hr0 : 0 < r) (hr : r < s) (a : ℕ)
    (hD : 0 < wD (mechanicalWord s r a) s)
    (hdiv : wD (mechanicalWord s r a) s ∣ (wRem (mechanicalWord s r a) s : ℤ)) :
    let D := wD (mechanicalWord s r a) s
    let c := (wRem (mechanicalWord s r a) s : ℤ)
    c = D ∨ c = 2 * D := by
  intro D c
  let d := Nat.gcd r s
  let w := mechanicalWord (s / d) (r / d) (a / d)
  let F := wRepeatFactor w (s / d) d
  have hp := mechanicalWord_periodic (s / d) (r / d) (a / d)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left s hr0
  have hF : 0 < F := wRepeatFactor_pos w (s / d) hd
  have hw : mechanicalWord s r a = w := mechanicalWord_reduce hr a
  have hs : s / d * d = s := Nat.div_mul_cancel (Nat.gcd_dvd_right r s)
  have hDfact : D = (F : ℤ) * wD w (s / d) := by
    change wD (mechanicalWord s r a) s = _
    rw [hw]
    have hrep : wD w (s / d * d) = (F : ℤ) * wD w (s / d) := wD_repeat hp d
    rwa [hs] at hrep
  have hcfact : c = (F : ℤ) * wRem w (s / d) := by
    change (wRem (mechanicalWord s r a) s : ℤ) = _
    rw [hw]
    have hrep : wRem w (s / d * d) = F * wRem w (s / d) := wRem_repeat hp d
    rw [hs] at hrep
    exact_mod_cast hrep
  have hG : wG (mechanicalWord s r a) s = D.natAbs := Int.gcd_eq_natAbs_right hdiv
  rw [mechanical_word_G_exact hr0 hr a, hDfact, Int.natAbs_mul, Int.natAbs_natCast] at hG
  have hAbs : (wD w (s / d)).natAbs = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hF
    simpa only [mul_one] using hG.symm
  have hbase_pos : 0 < wD w (s / d) := by
    change 0 < D at hD
    rw [hDfact] at hD
    exact pos_of_mul_pos_right hD (by positivity : 0 ≤ (F : ℤ))
  have hbase_one : wD w (s / d) = 1 := by
    have h := Int.natAbs_of_nonneg hbase_pos.le
    rwa [hAbs, Int.natCast_one, eq_comm] at h
  have hr' : 0 < r / d := Nat.div_pos (Nat.gcd_le_left s hr0) hd
  have hlt : r / d < s / d := reduced_slope_lt hr
  have hcount : wOdd w (s / d) = r / d := mechanical_word_wOdd hlt _
  have hpowers : (2 : ℤ) ^ (s / d) - 3 ^ (r / d) = 1 := by
    simpa only [wD, hcount] using hbase_one
  obtain ⟨hs2, hr1⟩ := reduced_powers_eq_one hr' hlt hpowers
  have hbase_c : wRem w (s / d) = 1 ∨ wRem w (s / d) = 2 := by
    dsimp only [w]
    rw [hs2, hr1]
    rcases Nat.mod_two_eq_zero_or_one (a / d) with hmod | hmod <;>
      norm_num [mechanicalWord, wRem, bit, Nat.add_mod, hmod]
  rw [hcfact, hDfact, hbase_one]
  rcases hbase_c with h | h <;> simp [h, mul_comm]

end Collatz
