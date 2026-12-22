import CollatzLean.MultiPeak

/-!
# 多峰循环的单位因子与峰间公因子

`z i` 是 `n i + 1` 去掉全部 2、3 因子后的正整数。峰间传递中的
奇素因子由平移项 `2 ^ (b i) - 1` 约束。组合多段后，`carry` 给出
两个端点的公因子判据，也给出单位部分的同余传递。
-/

namespace Collatz.PeakCycle

open Fin.NatCast

variable {m : ℕ} [NeZero m]

/-- 去掉 `u i` 的全部 3 因子。`u i` 已经是奇数。 -/
noncomputable def z (c : PeakCycle m) (i : Fin m) : ℕ :=
  c.u i / 3 ^ multiplicity 3 (c.u i)

theorem u_eq_pow_mul_z (c : PeakCycle m) (i : Fin m) :
    c.u i = 3 ^ multiplicity 3 (c.u i) * c.z i := by
  exact (Nat.mul_div_cancel' (pow_multiplicity_dvd 3 (c.u i))).symm

theorem z_pos (c : PeakCycle m) (i : Fin m) : 0 < c.z i := by
  have hu := c.u_pos i
  rw [c.u_eq_pow_mul_z i] at hu
  exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hu)

theorem z_coprime_six (c : PeakCycle m) (i : Fin m) : (c.z i).Coprime 6 := by
  have h2 : ¬ 2 ∣ c.z i := fun hd => by
    have h : 2 ∣ c.u i := by rw [c.u_eq_pow_mul_z]; exact dvd_mul_of_dvd_right hd _
    have := c.u_odd i
    omega
  have h3 : ¬ 3 ∣ c.z i := fun hd => by
    have h : 3 ^ (multiplicity 3 (c.u i) + 1) ∣ c.u i := by
      conv_rhs => rw [c.u_eq_pow_mul_z i]
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left _ hd
    exact pow_succ_multiplicity_not_dvd (by have := c.u_pos i; omega) h
  exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm)

/-- Unstripped exponent of 3 in the multiplier for a segment. -/
def transferAscents (c : PeakCycle m) (i : Fin m) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, c.a (i + (j : Fin m))

/-- Exponent of 2 in the multiplier for the ending odd part. -/
def transferHalvings (c : PeakCycle m) (i : Fin m) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (c.a (i + (j : Fin m) + 1) + c.b (i + (j : Fin m)))

/-- 平移项在 `k` 段里的累积。 -/
def carry (c : PeakCycle m) (i : Fin m) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 3 ^ c.a (i + (k : Fin m)) * c.carry i k +
      2 ^ c.transferHalvings i k * (2 ^ c.b (i + (k : Fin m)) - 1)

theorem step_transfer (c : PeakCycle m) (i : Fin m) :
    2 ^ (c.a (i + 1) + c.b i) * c.u (i + 1) = 3 ^ c.a i * c.u i + (2 ^ c.b i - 1) := by
  have h := c.coupled i
  have hpos := c.two_pow_b_sub_one_pos i
  omega

theorem transfer_u (c : PeakCycle m) (i : Fin m) (k : ℕ) :
    2 ^ c.transferHalvings i k * c.u (i + (k : Fin m)) =
      3 ^ c.transferAscents i k * c.u i + c.carry i k := by
  induction k with
  | zero => simp [transferHalvings, transferAscents, carry]
  | succ k ih =>
    have ha : c.transferAscents i (k + 1) = c.transferAscents i k + c.a (i + (k : Fin m)) :=
      Finset.sum_range_succ _ _
    have hb : c.transferHalvings i (k + 1) =
        c.transferHalvings i k + (c.a (i + (k : Fin m) + 1) + c.b (i + (k : Fin m))) :=
      Finset.sum_range_succ _ _
    rw [ha, hb, pow_add (2 : ℕ) (c.transferHalvings i k) _,
      pow_add (3 : ℕ) (c.transferAscents i k) _, Nat.cast_succ, ← add_assoc,
      mul_assoc, c.step_transfer, carry]
    calc _ = 3 ^ c.a (i + (k : Fin m)) * (2 ^ c.transferHalvings i k * c.u (i + (k : Fin m))) +
        2 ^ c.transferHalvings i k * (2 ^ c.b (i + (k : Fin m)) - 1) := by ring
      _ = _ := by rw [ih]; ring

/-- 同一个区间去掉端点的 3 因子后，仍是一条完整仿射关系。 -/
theorem transfer_z (c : PeakCycle m) (i : Fin m) (k : ℕ) :
    (2 ^ c.transferHalvings i k * 3 ^ multiplicity 3 (c.u (i + (k : Fin m)))) * c.z (i + (k : Fin m)) =
      3 ^ (c.transferAscents i k + multiplicity 3 (c.u i)) * c.z i + c.carry i k := by
  rw [pow_add, mul_assoc, mul_assoc, ← c.u_eq_pow_mul_z, ← c.u_eq_pow_mul_z]
  exact c.transfer_u i k

theorem dvd_u_iff_dvd_z (c : PeakCycle m) (i : Fin m) {d : ℕ} (hd : d.Coprime 6) :
    d ∣ c.u i ↔ d ∣ c.z i := by
  rw [c.u_eq_pow_mul_z i]
  exact ((hd.of_dvd_right (by decide : 3 ∣ 6)).pow_right _).dvd_mul_left

theorem dvd_end_z_iff (c : PeakCycle m) (i : Fin m) (k : ℕ) {d : ℕ}
    (hd : d.Coprime 6) (hi : d ∣ c.z i) :
    d ∣ c.z (i + (k : Fin m)) ↔ d ∣ c.carry i k := by
  rw [← c.dvd_u_iff_dvd_z (i + (k : Fin m)) hd,
    ← ((hd.of_dvd_right (by decide : 2 ∣ 6)).pow_right (c.transferHalvings i k)).dvd_mul_left,
    c.transfer_u]
  exact Nat.dvd_add_right (dvd_mul_of_dvd_right ((c.dvd_u_iff_dvd_z i hd).mpr hi) _)

theorem dvd_start_z_iff (c : PeakCycle m) (i : Fin m) (k : ℕ) {d : ℕ}
    (hd : d.Coprime 6) (hi : d ∣ c.z (i + (k : Fin m))) :
    d ∣ c.z i ↔ d ∣ c.carry i k := by
  have hsum : d ∣ 3 ^ c.transferAscents i k * c.u i + c.carry i k := by
    rw [← c.transfer_u]
    exact dvd_mul_of_dvd_right ((c.dvd_u_iff_dvd_z _ hd).mpr hi) _
  rw [← c.dvd_u_iff_dvd_z i hd,
    ← ((hd.of_dvd_right (by decide : 3 ∣ 6)).pow_right (c.transferAscents i k)).dvd_mul_left]
  exact ⟨fun h => (Nat.dvd_add_right h).mp hsum, fun h => (Nat.dvd_add_left h).mp hsum⟩

theorem gcd_transfer_left (c : PeakCycle m) (i : Fin m) (k : ℕ) :
    (c.z i).gcd (c.z (i + (k : Fin m))) = (c.z i).gcd (c.carry i k) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact (c.dvd_end_z_iff i k ((c.z_coprime_six i).of_dvd_left (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact (c.dvd_end_z_iff i k ((c.z_coprime_six i).of_dvd_left (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)

theorem gcd_transfer_right (c : PeakCycle m) (i : Fin m) (k : ℕ) :
    (c.z i).gcd (c.z (i + (k : Fin m))) = (c.z (i + (k : Fin m))).gcd (c.carry i k) := by
  rw [Nat.gcd_comm (c.z i)]
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact (c.dvd_start_z_iff i k ((c.z_coprime_six _).of_dvd_left (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _)
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact (c.dvd_start_z_iff i k ((c.z_coprime_six _).of_dvd_left (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _)

theorem gcd_z_succ (c : PeakCycle m) (i : Fin m) :
    (c.z i).gcd (c.z (i + 1)) = (c.z i).gcd (2 ^ c.b i - 1) := by
  simpa [carry, transferHalvings] using c.gcd_transfer_left i 1

theorem coprime_z_succ_of_b_eq_one (c : PeakCycle m) (i : Fin m) (hb : c.b i = 1) :
    (c.z i).Coprime (c.z (i + 1)) := by
  rw [Nat.coprime_iff_gcd_eq_one, c.gcd_z_succ, hb]
  simp

theorem dvd_carry (c : PeakCycle m) (i : Fin m) (k d : ℕ)
    (h : ∀ j < k, d ∣ 2 ^ c.b (i + (j : Fin m)) - 1) : d ∣ c.carry i k := by
  induction k with
  | zero => simp [carry]
  | succ k ih =>
    rw [carry]
    apply dvd_add
    · exact dvd_mul_of_dvd_right (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) _
    · exact dvd_mul_of_dvd_right (h k (Nat.lt_succ_self k)) _

theorem modEq_transfer_z (c : PeakCycle m) (i : Fin m) (k : ℕ) {d : ℕ}
    (hd : d ∣ c.carry i k) :
    (2 ^ c.transferHalvings i k * 3 ^ multiplicity 3 (c.u (i + (k : Fin m)))) * c.z (i + (k : Fin m)) ≡
      3 ^ (c.transferAscents i k + multiplicity 3 (c.u i)) * c.z i [MOD d] := by
  rw [c.transfer_z]
  simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_left
    (3 ^ (c.transferAscents i k + multiplicity 3 (c.u i)) * c.z i)

/-- 除去任意共同因子 `f` 后，剩余单位仍按同一对乘数传递。 -/
theorem modEq_transfer_z_div (c : PeakCycle m) (i : Fin m) (k : ℕ) {d f : ℕ}
    (hf : f ∣ c.z i) (hc : f * d ∣ c.carry i k) :
    (2 ^ c.transferHalvings i k * 3 ^ multiplicity 3 (c.u (i + (k : Fin m)))) *
        (c.z (i + (k : Fin m)) / f) ≡
      3 ^ (c.transferAscents i k + multiplicity 3 (c.u i)) * (c.z i / f) [MOD d] := by
  have hf0 : f ≠ 0 := by
    intro h
    have hp := c.z_pos i
    simp [h] at hf
    omega
  have hf' := (c.dvd_end_z_iff i k ((c.z_coprime_six i).of_dvd_left hf) hf).mpr
    (dvd_of_mul_right_dvd hc)
  apply Nat.ModEq.mul_left_cancel' hf0
  have ht := c.modEq_transfer_z i k hc
  rw [mul_left_comm f, Nat.mul_div_cancel' hf', mul_left_comm f, Nat.mul_div_cancel' hf]
  exact ht

/-- 一段内每个峰都含有 `d`，当且仅当起点和各下降平移项都含有 `d`。 -/
theorem dvd_all_z_iff (c : PeakCycle m) (i : Fin m) (k : ℕ) {d : ℕ} (hd : d.Coprime 6) :
    (∀ j : ℕ, j ≤ k → d ∣ c.z (i + (j : Fin m))) ↔
      (d ∣ c.z i ∧ ∀ j : ℕ, j < k → d ∣ 2 ^ c.b (i + (j : Fin m)) - 1) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Nat.zero_le k), fun j hj => ?_⟩
    have hj' : d ∣ c.z (i + (j : Fin m) + 1) := by
      simpa [Nat.cast_succ, add_assoc] using h (j + 1) hj
    have ht := (c.dvd_end_z_iff (i + (j : Fin m)) 1 hd (h j hj.le)).mp (by simpa using hj')
    simpa [carry, transferHalvings] using ht
  · rintro ⟨hi, h⟩ j hj
    exact (c.dvd_end_z_iff i j hd hi).mpr (c.dvd_carry i j d (fun t ht => h t (ht.trans_le hj)))

/-- 共同因子的出现次数由含该因子的下降段数限制。 -/
theorem twice_factor_count_le (c : PeakCycle m) (d : ℕ) :
    2 * (∑ i : Fin m, if d ∣ c.z i then 1 else 0) ≤
      m + (∑ i : Fin m, if d ∣ 2 ^ c.b i - 1 then 1 else 0) := by
  let hit (i : Fin m) : ℕ := if d ∣ c.z i then 1 else 0
  let edge (i : Fin m) : ℕ := if d ∣ 2 ^ c.b i - 1 then 1 else 0
  have h (i : Fin m) : hit i + hit (i + 1) ≤ 1 + edge i := by
    dsimp [hit, edge]
    by_cases hi : d ∣ c.z i
    · by_cases hj : d ∣ c.z (i + 1)
      · have hg := Nat.dvd_gcd hi hj
        rw [c.gcd_z_succ] at hg
        simp [hi, hj, hg.trans (Nat.gcd_dvd_right _ _)]
      · simp [hi, hj]
    · by_cases hj : d ∣ c.z (i + 1) <;> simp [hi, hj]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have hshift : ∑ i : Fin m, hit (i + 1) = ∑ i : Fin m, hit i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin m)) _ _ (fun _ => rfl)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hshift] at hs
  have hone : (∑ _ : Fin m, (1 : ℕ)) = m := by simp
  rw [hone] at hs
  change 2 * (∑ i : Fin m, hit i) ≤ m + ∑ i : Fin m, edge i
  omega

private theorem sum_range_natCast (f : Fin m → ℕ) :
    (∑ j ∈ Finset.range m, f (j : Fin m)) = ∑ j : Fin m, f j := by
  simpa using (Fin.sum_univ_eq_sum_range (fun j : ℕ => f (j : Fin m)) m).symm

theorem transferAscents_full (c : PeakCycle m) (i : Fin m) : c.transferAscents i m = c.R := by
  calc c.transferAscents i m = ∑ j : Fin m, c.a (i + j) := sum_range_natCast (fun j => c.a (i + j))
    _ = c.R := Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)

theorem transferHalvings_full (c : PeakCycle m) (i : Fin m) : c.transferHalvings i m = c.S := by
  have ha : (∑ j : Fin m, c.a (i + j + 1)) = ∑ j, c.a j :=
    Fintype.sum_equiv ((Equiv.addRight (1 : Fin m)).trans (Equiv.addLeft i)) _ _
      (fun j => by simp [add_assoc])
  have hb : (∑ j : Fin m, c.b (i + j)) = ∑ j, c.b j :=
    Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
  calc c.transferHalvings i m = ∑ j : Fin m, (c.a (i + j + 1) + c.b (i + j)) :=
        sum_range_natCast (fun j => c.a (i + j + 1) + c.b (i + j))
    _ = c.S := by rw [S, Finset.sum_add_distrib, Finset.sum_add_distrib, ha, hb]

theorem carry_full (c : PeakCycle m) (i : Fin m) :
    c.carry i m = (2 ^ c.S - 3 ^ c.R) * c.u i := by
  have h := c.transfer_u i m
  rw [c.transferAscents_full, c.transferHalvings_full] at h
  have hm : (m : Fin m) = 0 := by simp
  rw [hm, add_zero] at h
  rw [Nat.sub_mul, h]
  omega

/-- 分母中与所选模数共享的部分，可从更高模数的闭合余数中约掉。 -/
theorem carry_div_modEq (c : PeakCycle m) (i : Fin m) {q d : ℕ}
    (hd : d ∣ 2 ^ c.S - 3 ^ c.R) (hdpos : 0 < d) :
    ((2 ^ c.S - 3 ^ c.R) / d) * c.u i ≡ (c.carry i m % (d * q)) / d [MOD q] := by
  have hD := Nat.mul_div_cancel' hd
  have hrem : d ∣ c.carry i m % (d * q) := by
    apply (Nat.dvd_mod_iff (dvd_mul_right d q)).mpr
    rw [c.carry_full]
    exact dvd_mul_of_dvd_left hd _
  apply Nat.ModEq.mul_left_cancel' hdpos.ne'
  rw [← mul_assoc, hD, ← c.carry_full, Nat.mul_div_cancel' hrem]
  exact (Nat.mod_modEq _ _).symm

/-- 若剩余分母与模数互素，较高精度的闭合式只允许一个起始模根。 -/
theorem carry_lifted_unique (c : PeakCycle m) (i : Fin m) {q d x : ℕ}
    (hd : d ∣ 2 ^ c.S - 3 ^ c.R) (hdpos : 0 < d)
    (hc : q.Coprime ((2 ^ c.S - 3 ^ c.R) / d))
    (hx : (2 ^ c.S - 3 ^ c.R) * x ≡ c.carry i m [MOD d * q]) : x ≡ c.u i [MOD q] := by
  have hm : d * (((2 ^ c.S - 3 ^ c.R) / d) * x) ≡
      d * (((2 ^ c.S - 3 ^ c.R) / d) * c.u i) [MOD d * q] := by
    rwa [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hd, ← c.carry_full]
  exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one (Nat.ModEq.mul_left_cancel' hdpos.ne' hm)

/-- 模数所能看到的完整单位因子，等于约去分母因子后的闭合余数的公因子。 -/
theorem gcd_z_eq_gcd_lifted_carry (c : PeakCycle m) (i : Fin m) {q d : ℕ}
    (hq : q.Coprime 6) (hd : d ∣ 2 ^ c.S - 3 ^ c.R) (hdpos : 0 < d)
    (hc : q.Coprime ((2 ^ c.S - 3 ^ c.R) / d)) :
    q.gcd (c.z i) = q.gcd ((c.carry i m % (d * q)) / d) := by
  calc q.gcd (c.z i) = q.gcd (c.u i) := by
        rw [c.u_eq_pow_mul_z, ((hq.of_dvd_right (by decide : 3 ∣ 6)).symm.pow_left _).gcd_mul_left_cancel_right]
    _ = q.gcd (((2 ^ c.S - 3 ^ c.R) / d) * c.u i) := (hc.symm.gcd_mul_left_cancel_right _).symm
    _ = _ := by
      rw [Nat.gcd_comm q, Nat.gcd_comm q]
      exact (c.carry_div_modEq i hd hdpos).gcd_eq

/-- 任选一段，给出其两端单位公因子在选定模数中的精确部分。 -/
theorem gcd_arc_eq_gcd_lifted_carry (c : PeakCycle m) (i : Fin m) (k : ℕ) {q d : ℕ}
    (hq : q.Coprime 6) (hd : d ∣ 2 ^ c.S - 3 ^ c.R) (hdpos : 0 < d)
    (hc : q.Coprime ((2 ^ c.S - 3 ^ c.R) / d)) :
    q.gcd ((c.z i).gcd (c.z (i + (k : Fin m)))) =
      (q.gcd (c.carry i k)).gcd ((c.carry i m % (d * q)) / d) := by
  rw [c.gcd_transfer_left, ← Nat.gcd_assoc, c.gcd_z_eq_gcd_lifted_carry i hq hd hdpos hc]
  simp [Nat.gcd_assoc, Nat.gcd_comm, Nat.gcd_left_comm]

private theorem reduced_dvd_cancel {d b x : ℕ} (hd : 0 < d) (h : d ∣ b * x) :
    d / d.gcd b ∣ x := by
  let g := d.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b hd
  have hdg : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d b)).symm
  have hbg : b = g * (b / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d b)).symm
  have hmul : g * (d / g) ∣ g * ((b / g) * x) := by
    rw [← hdg, ← mul_assoc, ← hbg]
    exact h
  have hco : Nat.Coprime (d / g) (b / g) := Nat.coprime_div_gcd_div_gcd hg
  exact hco.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg).mp hmul)

theorem carry_factor_div_gcd_dvd_z (c : PeakCycle m) (i : Fin m) {d : ℕ}
    (hd : d.Coprime 6) (hc : d ∣ c.carry i m) :
    d / d.gcd (2 ^ c.S - 3 ^ c.R) ∣ c.z i := by
  have hd0 : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h
    simp [h] at hd
  have h : d ∣ (2 ^ c.S - 3 ^ c.R) * c.u i := c.carry_full i ▸ hc
  exact (c.dvd_u_iff_dvd_z i (hd.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))).mp
    (reduced_dvd_cancel hd0 h)

/-- 两个拆分都使 `A + B * 2^t` 整除时，其步数之差受约分后的分母限制。 -/
theorem descent_split_difference_dvd {D A B s t : ℕ} (hD : 0 < D) (hodd : D.Coprime 2)
    (hst : s ≤ t) (hs : D ∣ A + B * 2 ^ s) (ht : D ∣ A + B * 2 ^ t) :
    D / D.gcd B ∣ 2 ^ (t - s) - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  have hdiff := Nat.dvd_sub ht hs
  rw [Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib, pow_add,
    ← Nat.mul_sub_one, mul_left_comm B] at hdiff
  simpa using reduced_dvd_cancel hD ((hodd.pow_right s).dvd_of_dvd_mul_left hdiff)

/-- 在给定宽度内，只能有一个满足闭合整除条件的拆分。 -/
theorem descent_split_unique_of_bound {D A B s t L : ℕ} (hD : 0 < D) (hodd : D.Coprime 2)
    (hbound : 2 ^ L - 1 < D / D.gcd B) (hsL : s ≤ L) (htL : t ≤ L)
    (hs : D ∣ A + B * 2 ^ s) (ht : D ∣ A + B * 2 ^ t) : s = t := by
  have impossible {x y : ℕ} (hx : D ∣ A + B * 2 ^ x) (hy : D ∣ A + B * 2 ^ y)
      (hxy : x < y) (hyL : y ≤ L) : False := by
    have h := descent_split_difference_dvd hD hodd hxy.le hx hy
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le y x |>.trans hyL)
    have hpos : 0 < 2 ^ (y - x) - 1 := by
      have htwo := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ y - x by omega)
      simp only [pow_one] at htwo
      omega
    have hle := Nat.le_of_dvd hpos h
    omega
  rcases lt_trichotomy s t with h | h | h
  · exact (impossible hs ht h htL).elim
  · exact h
  · exact (impossible ht hs h hsL).elim

/-- 下降平移项共有的因子，与闭合分母约分后整除每个单位部分。 -/
theorem descent_factor_div_gcd_dvd_z (c : PeakCycle m) (i : Fin m) {d : ℕ}
    (hd : d.Coprime 6) (he : ∀ j, d ∣ 2 ^ c.b j - 1) :
    d / d.gcd (2 ^ c.S - 3 ^ c.R) ∣ c.z i :=
  c.carry_factor_div_gcd_dvd_z i hd
    (c.dvd_carry i m d (fun j _ => he (i + (j : Fin m))))

private theorem sum_range_translate (f : Fin m → ℕ) (i : Fin m) (k l : ℕ) :
    (∑ j ∈ Finset.range (k + l), f (i + (j : Fin m))) =
      (∑ j ∈ Finset.range k, f (i + (j : Fin m))) +
        ∑ j ∈ Finset.range l, f (i + (k : Fin m) + (j : Fin m)) := by
  rw [Finset.sum_range_add]
  simp [Nat.cast_add, add_assoc]

theorem carry_add (c : PeakCycle m) (i : Fin m) (k l : ℕ) :
    c.carry i (k + l) =
      3 ^ c.transferAscents (i + (k : Fin m)) l * c.carry i k +
        2 ^ c.transferHalvings i k * c.carry (i + (k : Fin m)) l := by
  have ha : c.transferAscents i (k + l) =
      c.transferAscents i k + c.transferAscents (i + (k : Fin m)) l :=
    sum_range_translate c.a i k l
  have hb : c.transferHalvings i (k + l) =
      c.transferHalvings i k + c.transferHalvings (i + (k : Fin m)) l :=
    sum_range_translate (fun j => c.a (j + 1) + c.b j) i k l
  have h := c.transfer_u i (k + l)
  rw [ha, hb, Nat.cast_add, ← add_assoc, pow_add (2 : ℕ), pow_add (3 : ℕ), mul_assoc] at h
  apply Nat.add_left_cancel (n := (3 ^ c.transferAscents i k *
    3 ^ c.transferAscents (i + (k : Fin m)) l) * c.u i)
  rw [← h, c.transfer_u (i + (k : Fin m)) l]
  calc _ = 3 ^ c.transferAscents (i + (k : Fin m)) l *
        (2 ^ c.transferHalvings i k * c.u (i + (k : Fin m))) +
        2 ^ c.transferHalvings i k * c.carry (i + (k : Fin m)) l := by ring
    _ = _ := by rw [c.transfer_u i k]; ring

/-- 在闭合分母的任意 6-互素因子上，互补两段的公因子必须完全相同。 -/
theorem gcd_complementary_carries (c : PeakCycle m) (i : Fin m) {k q : ℕ}
    (hk : k ≤ m) (hq : q.Coprime 6) (hD : q ∣ 2 ^ c.S - 3 ^ c.R) :
    q.gcd (c.carry i k) = q.gcd (c.carry (i + (k : Fin m)) (m - k)) := by
  have hsplit := c.carry_add i k (m - k)
  rw [Nat.add_sub_of_le hk] at hsplit
  have hfactor {d : ℕ} (hd : d ∣ q) :
      d ∣ c.carry i k ↔ d ∣ c.carry (i + (k : Fin m)) (m - k) := by
    have hd6 := hq.of_dvd_left hd
    have h2 := (hd6.of_dvd_right (by decide : 2 ∣ 6)).pow_right (c.transferHalvings i k)
    have h3 := (hd6.of_dvd_right (by decide : 3 ∣ 6)).pow_right
      (c.transferAscents (i + (k : Fin m)) (m - k))
    have hfull : d ∣ c.carry i m := by
      rw [c.carry_full]
      exact dvd_mul_of_dvd_left (hd.trans hD) _
    rw [hsplit] at hfull
    constructor
    · intro h
      exact h2.dvd_mul_left.mp ((Nat.dvd_add_right (h3.dvd_mul_left.mpr h)).mp hfull)
    · intro h
      exact h3.dvd_mul_left.mp ((Nat.dvd_add_left (h2.dvd_mul_left.mpr h)).mp hfull)
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((hfactor (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((hfactor (Nat.gcd_dvd_left _ _)).mpr (Nat.gcd_dvd_right _ _))

/-- 若一个分母因子能穿过整圈其余下降段，它也必须能穿过剩下的一段。 -/
theorem exceptional_descent_dvd_of_denominator_factor (c : PeakCycle m) (i : Fin m) {q : ℕ}
    (hq : q.Coprime 6) (hD : q ∣ 2 ^ c.S - 3 ^ c.R)
    (hrest : ∀ j < m - 1, q ∣ 2 ^ c.b (i + 1 + (j : Fin m)) - 1) :
    q ∣ 2 ^ c.b i - 1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  have h := c.gcd_complementary_carries i hm hq hD
  -- 实例化 k = 1 后，h 中是 `i + ((1 : ℕ) : Fin m)`，先化成 `i + 1` 再改写。
  simp only [Nat.cast_one] at h
  rw [Nat.gcd_eq_left (c.dvd_carry (i + 1) (m - 1) q hrest)] at h
  have hd := Nat.gcd_dvd_right q (c.carry i 1)
  rw [h] at hd
  simpa [carry, transferHalvings] using hd

/-- 若其余下降平移量都被整除，两个例外项必须在闭合分母的因子上抵消。 -/
theorem two_exceptional_descents_dvd (c : PeakCycle m) (i : Fin m) {k q : ℕ}
    (hk : k + 2 ≤ m) (hq : q.Coprime 6) (hD : q ∣ 2 ^ c.S - 3 ^ c.R)
    (hmid : ∀ t < k, q ∣ 2 ^ c.b (i + 1 + (t : Fin m)) - 1)
    (hrest : ∀ t < m - (k + 2), q ∣ 2 ^ c.b (i + ((k + 2 : ℕ) : Fin m) + (t : Fin m)) - 1) :
    q ∣ 3 ^ c.transferAscents (i + 1) (k + 1) * (2 ^ c.b i - 1) +
      2 ^ c.transferHalvings i (k + 1) * (2 ^ c.b (i + ((k + 1 : ℕ) : Fin m)) - 1) := by
  have hg := c.gcd_complementary_carries i hk hq hD
  rw [Nat.gcd_eq_left (c.dvd_carry _ _ q hrest)] at hg
  have hd := Nat.gcd_dvd_right q (c.carry i (k + 2))
  rw [hg] at hd
  have hblock := c.carry_add i 1 k
  rw [Nat.add_comm 1 k, Nat.cast_one] at hblock
  have hfirst : c.carry i 1 = 2 ^ c.b i - 1 := by simp [carry, transferHalvings]
  rw [hfirst] at hblock
  have ha : c.transferAscents (i + 1) (k + 1) = c.transferAscents (i + 1) k +
      c.a (i + ((k + 1 : ℕ) : Fin m)) := by
    have h := Finset.sum_range_succ (fun j : ℕ => c.a (i + 1 + (j : Fin m))) k
    simpa [transferAscents, Nat.cast_add, add_assoc, add_comm, add_left_comm] using h
  have hsplit : c.carry i (k + 2) =
      3 ^ c.transferAscents (i + 1) (k + 1) * (2 ^ c.b i - 1) +
        2 ^ c.transferHalvings i (k + 1) * (2 ^ c.b (i + ((k + 1 : ℕ) : Fin m)) - 1) +
        3 ^ c.a (i + ((k + 1 : ℕ) : Fin m)) * (2 ^ c.transferHalvings i 1 * c.carry (i + 1) k) := by
    rw [show k + 2 = k + 1 + 1 by omega, carry, hblock, ha, pow_add]
    ring
  rw [hsplit] at hd
  exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (c.dvd_carry (i + 1) k q hmid) _) _)).mp hd

/-- 两条互补峰段共享的因子，在与闭合分母约分后仍整除两端。 -/
theorem arc_factor_div_gcd_dvd_z_gcd (c : PeakCycle m) (i : Fin m) {k d : ℕ}
    (hk : k ≤ m) (hd : d.Coprime 6) (hf : d ∣ c.carry i k)
    (hr : d ∣ c.carry (i + (k : Fin m)) (m - k)) :
    d / d.gcd (2 ^ c.S - 3 ^ c.R) ∣ (c.z i).gcd (c.z (i + (k : Fin m))) := by
  have hfull : d ∣ c.carry i m := by
    have he := c.carry_add i k (m - k)
    rw [Nat.add_sub_of_le hk] at he
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hr _)
  have hi := c.carry_factor_div_gcd_dvd_z i hd hfull
  have hq := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d (2 ^ c.S - 3 ^ c.R))
  exact Nat.dvd_gcd hi ((c.dvd_end_z_iff i k (hd.of_dvd_left hq) hi).mpr (hq.trans hf))

theorem carry_pos (c : PeakCycle m) (i : Fin m) {k : ℕ} (hk : 0 < k) :
    0 < c.carry i k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [carry]
    have h : 0 < 2 ^ c.b (i + (k : Fin m)) - 1 := c.two_pow_b_sub_one_pos _
    positivity

private theorem multiplicity_unit_pow_mul {p a x : ℕ} [hp : Fact p.Prime]
    (ha : 0 < a) (hpa : ¬ p ∣ a) (hx : x ≠ 0) (k : ℕ) :
    multiplicity p (a ^ k * x) = multiplicity p x := by
  have hnd : ¬ p ∣ a ^ k := fun hn => hpa (hp.out.dvd_of_dvd_pow hn)
  rw [Nat.multiplicity_mul (p := p) (by positivity) hx,
    multiplicity_eq_zero_of_not_dvd hnd, zero_add]

/-- 两条互补段在 `p ≥ 5` 的指数不等时，闭合平移量无法在 `p` 处抵消。 -/
theorem multiplicity_of_unequal_arcs (c : PeakCycle m) (i : Fin m) {k p : ℕ} [Fact p.Prime]
    (hk : 0 < k) (hkm : k < m) (hp : 5 ≤ p)
    (hne : multiplicity p (c.carry i k) ≠ multiplicity p (c.carry (i + (k : Fin m)) (m - k))) :
    multiplicity p (2 ^ c.S - 3 ^ c.R) + multiplicity p (c.z i) =
      min (multiplicity p (c.carry i k)) (multiplicity p (c.carry (i + (k : Fin m)) (m - k))) := by
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hp3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have h1 := (c.carry_pos i hk).ne'
  have h2 := (c.carry_pos (i + (k : Fin m)) (Nat.sub_pos_of_lt hkm)).ne'
  have hsplit := c.carry_add i k (m - k)
  rw [Nat.add_sub_of_le hkm.le] at hsplit
  let A := 3 ^ c.transferAscents (i + (k : Fin m)) (m - k)
  let B := 2 ^ c.transferHalvings i k
  have ha : multiplicity p (A * c.carry i k) = multiplicity p (c.carry i k) :=
    multiplicity_unit_pow_mul (by decide) hp3 h1 _
  have hb : multiplicity p (B * c.carry (i + (k : Fin m)) (m - k)) =
      multiplicity p (c.carry (i + (k : Fin m)) (m - k)) :=
    multiplicity_unit_pow_mul (by decide) hp2 h2 _
  have hleft : A * c.carry i k ≠ 0 := by dsimp [A]; exact mul_ne_zero (by positivity) h1
  have hright : B * c.carry (i + (k : Fin m)) (m - k) ≠ 0 := by
    dsimp [B]; exact mul_ne_zero (by positivity) h2
  have hl : multiplicity p (c.carry i m) =
      min (multiplicity p (c.carry i k)) (multiplicity p (c.carry (i + (k : Fin m)) (m - k))) := by
    rw [hsplit]
    change multiplicity p (A * c.carry i k + B * c.carry (i + (k : Fin m)) (m - k)) = _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le, add_comm, Collatz.mult_add_eq_of_lt hright hleft (by rwa [ha, hb]), ha]
    · rw [min_eq_right hgt.le, Collatz.mult_add_eq_of_lt hleft hright (by rwa [ha, hb]), hb]
  have hD : 2 ^ c.S - 3 ^ c.R ≠ 0 := by
    have ht := (c.carry_pos i (Nat.pos_of_ne_zero (NeZero.ne m))).ne'
    rw [c.carry_full] at ht
    exact (mul_ne_zero_iff.mp ht).1
  have hu : c.u i ≠ 0 := by have := c.u_pos i; omega
  rw [c.carry_full, Nat.multiplicity_mul (p := p) hD hu] at hl
  have hz : multiplicity p (c.u i) = multiplicity p (c.z i) := by
    conv_lhs => rw [c.u_eq_pow_mul_z i]
    exact multiplicity_unit_pow_mul (by decide) hp3 (c.z_pos i).ne' _
  simpa only [hz] using hl

/-- 每段的正平移使归一化的峰底奇数因子不下降。 -/
theorem transfer_u_lower (c : PeakCycle m) (i : Fin m) (k : ℕ) :
    3 ^ c.transferAscents i k * c.u i ≤ 2 ^ c.transferHalvings i k * c.u (i + (k : Fin m)) := by
  rw [c.transfer_u]
  exact Nat.le_add_right _ _

/-- 从任意一峰出发，只用后续的比例和对数间隙就能给该峰的奇数因子设上界。 -/
theorem lam_mul_u_lt_relative_sum (c : PeakCycle m) (i : Fin m) :
    c.Lam * (c.u i : ℝ) < ∑ k : Fin m,
      (((2 : ℝ) ^ c.b (i + k) - 1) / (3 : ℝ) ^ c.a (i + k)) *
        ((2 : ℝ) ^ c.transferHalvings i k.val / (3 : ℝ) ^ c.transferAscents i k.val) := by
  have hpos : (0 : ℝ) < c.u i := by exact_mod_cast (c.u_pos i)
  have hrot : (∑ k : Fin m, ((2 : ℝ) ^ c.b (i + k) - 1) / ((3 : ℝ) ^ c.a (i + k) * c.u (i + k))) =
      ∑ j : Fin m, ((2 : ℝ) ^ c.b j - 1) / ((3 : ℝ) ^ c.a j * c.u j) :=
    Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)
  have h := mul_lt_mul_of_pos_right c.lam_lt_U3 hpos
  rw [← hrot, Finset.sum_mul] at h
  refine h.trans_le (Finset.sum_le_sum fun k _ => ?_)
  have hle : (3 : ℝ) ^ c.transferAscents i k.val * c.u i ≤
      (2 : ℝ) ^ c.transferHalvings i k.val * c.u (i + k) := by
    have ht := c.transfer_u_lower i k.val
    rw [Fin.cast_val_eq_self] at ht
    exact_mod_cast ht
  have hk : (0 : ℝ) < c.u (i + k) := by exact_mod_cast (c.u_pos (i + k))
  have hratio : (c.u i : ℝ) / c.u (i + k) ≤
      (2 : ℝ) ^ c.transferHalvings i k.val / (3 : ℝ) ^ c.transferAscents i k.val := by
    rw [div_le_div_iff₀ hk (by positivity), mul_comm (c.u i : ℝ)]
    exact hle
  have hb : (1 : ℝ) ≤ 2 ^ c.b (i + k) := one_le_pow₀ (by norm_num)
  calc _ = (((2 : ℝ) ^ c.b (i + k) - 1) / (3 : ℝ) ^ c.a (i + k)) *
        ((c.u i : ℝ) / c.u (i + k)) := by simp [div_eq_mul_inv, mul_inv_rev, mul_comm, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (div_nonneg (sub_nonneg.mpr hb) (by positivity))

end Collatz.PeakCycle
