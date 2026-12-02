import CollatzLean.GcdBound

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

/-- 前 s 位恰好包含 r 个奇数步。 -/
theorem mechanical_word_wOdd {s r : ℕ} (hr : r < s) (a : ℕ) :
    wOdd (mechanicalWord s r a) s = r := by
  have h : ∀ i, wOdd (mechanicalWord s r a) i + a / s = (i * r + a) / s := by
    intro i
    induction i with
    | zero => simp [wOdd]
    | succ i ih =>
      rw [wOdd, mechanicalWord_div_step hr]
      omega
  have hs := h s
  rw [Nat.mul_add_div (by omega : 0 < s)] at hs
  omega

private theorem residue_injective {s r a i j : ℕ} (hc : Nat.Coprime r s)
    (hi : i < s) (hj : j < s) (h : (i * r + a) % s = (j * r + a) % s) : i = j := by
  have hmod : i * r + a ≡ j * r + a [MOD s] := h
  have hindex := Nat.ModEq.cancel_right_of_coprime hc.symm (Nat.ModEq.add_right_cancel' a hmod)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hindex

private theorem mechanicalWord_periodic (s r a : ℕ) : Function.Periodic (mechanicalWord s r a) s := by
  intro i
  unfold mechanicalWord
  rw [show (i + s) * r + a = (i * r + a) + r * s by ring, Nat.add_mul_mod_self_right]

private theorem rotN_of_periodic {w : ℕ → Bool} {k : ℕ} (hp : Function.Periodic w k)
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

end Collatz
