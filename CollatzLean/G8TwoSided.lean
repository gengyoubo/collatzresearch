import CollatzLean.G8SmallGap

/-! # G8.1：上方整圈与下方区间的双向丢番图逼近 -/

namespace Collatz.G8.TwoSided
open Real

private theorem chord {d t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (2 : ℝ)^(t*d) ≤ t * (2 : ℝ)^d + (1-t) := by
  have h := (convexOn_rpow_left (show (0:ℝ) < 2 by norm_num)).2
    (Set.mem_univ d) (Set.mem_univ (0:ℝ)) ht (sub_nonneg.mpr ht') (by ring)
  simpa [smul_eq_mul] using h

private theorem quarter : (2:ℝ)^((1:ℝ)/4) ≤ 6/5 := by
  by_contra! h
  have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 6/5 by norm_num) h.le 4
  rw [← Real.rpow_mul_natCast (by norm_num)] at he
  norm_num at he

private theorem sixteenth : (2:ℝ)^((-1:ℝ)/16) ≤ 23/24 := by
  by_contra! h
  have he := pow_le_pow_left₀ (show (0:ℝ) ≤ 23/24 by norm_num) h.le 16
  rw [← Real.rpow_mul_natCast (by norm_num)] at he
  norm_num [Real.rpow_neg_one] at he

/-- 由两次进位的第一条端点界，得到严格二次误差界。 -/
theorem error_bound {δ Δ : ℝ} (hd : 0 < δ) (hsmall : δ ≤ 1/4)
    (h : 2 - (2:ℝ)^δ < (2:ℝ)^(-Δ)) : Δ < δ + δ^2 := by
  have hp : 1 ≤ (2:ℝ)^δ := Real.one_le_rpow (by norm_num) hd.le
  have hx : (2:ℝ)^δ ≤ 1+4/5*δ := by
    have t := chord (d := 1/4) (t := 4*δ) (by positivity) (by linarith)
    rw [show 4*δ*(1/4) = δ by ring] at t
    linarith [mul_le_mul_of_nonneg_left quarter hd.le]
  have hy : (2:ℝ)^(-(δ^2)) ≤ 1-2/3*δ^2 := by
    have t := chord (d := -1/16) (t := 16*δ^2) (by positivity) (by nlinarith)
    rw [show 16*δ^2*(-1/16) = -(δ^2) by ring] at t
    linarith [mul_le_mul_of_nonneg_left sixteenth (sq_nonneg δ)]
  by_contra! he
  have h1 := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) (neg_le_neg he)
  have h2 := mul_lt_mul_of_pos_left (h.trans_le h1) (show (0:ℝ) < 2^δ by positivity)
  rw [← Real.rpow_add (by norm_num), show δ + -(δ+δ^2) = -(δ^2) by ring] at h2
  have hs := pow_le_pow_left₀ (sub_nonneg.mpr hp)
    (show (2:ℝ)^δ - 1 ≤ 4/5*δ by linarith) 2
  nlinarith [sq_pos_of_pos hd]

/-- v ≤ R，但窄误差使 v = R 不可能。行列式严格小于 2Rδ。 -/
theorem determinant_bound {S R u v : ℕ} {α δ Δ : ℝ}
    (hr : 0 < R) (hv : v ≤ R) (hu : δ = S - (R:ℝ)*α) (hl : Δ = (v:ℝ)*α-u)
    (hd : 0 < δ) (hs : δ ≤ 1/4) (hb : R*δ ≤ 1) (hp : 0 < Δ)
    (he : 2 - (2:ℝ)^δ < (2:ℝ)^(-Δ)) :
    S*v = R*u+1 ∧ 1 < 2*(R:ℝ)*δ ∧ v < R := by
  have hx := error_bound hd hs he
  have hR : 0 < (R:ℝ) := by exact_mod_cast hr
  have hvr : v < R := by
    refine lt_of_le_of_ne hv ?_
    intro hh
    subst v
    have h1 : (u:ℝ) < S := by linarith
    have h2 : (u:ℝ) + 1 ≤ S := by exact_mod_cast (show u+1 ≤ S by exact_mod_cast h1)
    nlinarith
  have hv' : (v:ℝ)+1 ≤ R := by exact_mod_cast hvr
  have hdet : (S:ℝ)*v - R*u = v*δ + R*Δ := by rw [hu, hl]; ring
  have hp' : 0 < (S:ℝ)*v - R*u := by rw [hdet]; positivity
  have hh : (S:ℝ)*v - R*u < 2*(R:ℝ)*δ := by
    rw [hdet]
    nlinarith [mul_lt_mul_of_pos_left hx hR, mul_le_mul_of_nonneg_right hv' hd.le,
      mul_le_mul_of_nonneg_right hb hd.le]
  have h1 : R*u < S*v := by exact_mod_cast (show (R:ℝ)*u < S*v by linarith)
  have h2 : S*v < R*u + 2 := by exact_mod_cast (show (S:ℝ)*v < R*u+2 by linarith)
  have ha : S*v = R*u+1 := by omega
  have ha' : (S:ℝ)*v = R*u+1 := by exact_mod_cast ha
  exact ⟨ha, by linarith, hvr⟩

/-- 行列式为 1 时，两条幂差没有非平凡公因子。 -/
theorem coprime_gaps {S R u v : ℕ} (hS : 0 < S)
    (ha : 3^R < 2^S) (hb : 2^u < 3^v) (he : S*v = R*u+1) :
    Nat.Coprime (2^S-3^R) (3^v-2^u) := by
  let g := Nat.gcd (2^S-3^R) (3^v-2^u)
  have hm : 2^S ≡ 3^R [MOD g] :=
    (Nat.modEq_sub ha.le).of_dvd (Nat.gcd_dvd_left _ _)
  have hn : 3^v ≡ 2^u [MOD g] :=
    (Nat.modEq_sub hb.le).of_dvd (Nat.gcd_dvd_right _ _)
  have hk := (hm.pow v).trans (by
    rw [← pow_mul, mul_comm R v, pow_mul]
    exact hn.pow R : (3^R)^v ≡ (2^u)^R [MOD g])
  rw [← pow_mul, ← pow_mul, he, mul_comm R u, pow_succ] at hk
  have hc : Nat.Coprime (2^S-3^R) 2 := by
    apply Nat.coprime_two_right.mpr
    rw [Nat.odd_sub' ha.le]
    exact iff_of_true ((show Odd (3 : ℕ) from ⟨1,rfl⟩).pow)
      (Even.pow_of_ne_zero (show Even (2 : ℕ) from ⟨1,rfl⟩) (by omega))
  have hgc : Nat.Coprime g (2^(u*R)) :=
    (hc.of_dvd_left (Nat.gcd_dvd_left _ _)).pow_right _
  have hf : 2 ≡ 1 [MOD g] := Nat.ModEq.cancel_left_of_coprime hgc
    (by simpa only [mul_one] using hk)
  have hh := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp hf.symm
  exact Nat.eq_one_of_dvd_one hh

private theorem gap_ratio (S R : ℕ) :
    (2:ℝ)^((S:ℝ)-R*Real.logb 2 3) = (2:ℝ)^S / 3^R := by
  rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, mul_comm (R:ℝ),
    Real.rpow_mul_natCast (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      (by norm_num)]

/-- 直接从两条整数幂差的第一条严格端点界得到行列式和改进阈值。 -/
theorem from_powers {S R u v : ℕ}
    (hr : 0 < R) (hv : v ≤ R) (hS : 3^R < 2^S) (hu : 2^u < 3^v)
    (hz : (3:ℤ)^R * (3^v-2^u) < 3^v * (2^S-3^R))
    (hs : (S:ℝ) - R*Real.logb 2 3 ≤ 1/4)
    (hb : (R:ℝ)*((S:ℝ)-R*Real.logb 2 3) ≤ 1) :
    S*v = R*u+1 ∧ 1 < 2*(R:ℝ)*((S:ℝ)-R*Real.logb 2 3) ∧ v < R := by
  refine determinant_bound (S := S) (u := u) (α := Real.logb 2 3)
    (Δ := (v:ℝ)*Real.logb 2 3-u) hr hv rfl rfl ?_ hs hb ?_ ?_
  · by_contra! h
    have hm := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) h
    rw [Real.rpow_zero, gap_ratio S R] at hm
    have hl := (div_le_iff₀ (by positivity : (0:ℝ) < 3^R)).mp hm
    have he : (3:ℝ)^R < 2^S := by exact_mod_cast hS
    linarith
  · by_contra! h
    have hm := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
      (show (0:ℝ) ≤ u-v*Real.logb 2 3 by linarith)
    rw [Real.rpow_zero, gap_ratio u v] at hm
    have hl := (le_div_iff₀ (by positivity : (0:ℝ) < 3^v)).mp hm
    have he : (2:ℝ)^u < 3^v := by exact_mod_cast hu
    linarith
  · rw [neg_sub, gap_ratio S R, gap_ratio u v]
    have hz' : (3:ℝ)^R * (3^v-2^u) < 3^v * (2^S-3^R) := by exact_mod_cast hz
    field_simp
    linarith

/-- Farey 搜索的完整性。给定分母不超过 R 的下、上邻居 a/b 和 p/q，
若约分后的 S/R 在上方且 Rδ ≤ 1，则它必须就是上邻居。 -/
theorem upper_neighbor {S R a b p q : ℕ} {α : ℝ}
    (hR : 0 < R) (hb : 0 < b) (hbR : b ≤ R) (hq : q ≤ R)
    (hdet : p*b = q*a+1) (hlo : (a:ℝ) < b*α) (hhi : (q:ℝ)*α < p)
    (hup : R*p ≤ S*q) (hs : 0 < (S:ℝ)-R*α)
    (hbound : (R:ℝ)*((S:ℝ)-R*α) ≤ 1)
    (hcop : Nat.Coprime S R) : p = S ∧ q = R := by
  have hp : R*a < S*b := by
    have hr' : (0:ℝ) < R := by exact_mod_cast hR
    have hb' : (0:ℝ) < b := by exact_mod_cast hb
    have h : (R:ℝ)*a < S*b := by
      nlinarith [mul_pos hr' (sub_pos.mpr hlo), mul_pos hb' hs]
    exact_mod_cast h
  have he : S*q = R*p := by
    by_contra! h
    have hm : R*p+1 ≤ S*q := by omega
    have hd : (p:ℝ)*b = q*a+1 := by exact_mod_cast hdet
    have hp' : (R:ℝ)*a+1 ≤ S*b := by exact_mod_cast hp
    have hm' : (R:ℝ)*p+1 ≤ S*q := by exact_mod_cast hm
    have key : ((S:ℝ)-R*α) =
        (S*b-(R:ℝ)*a)*(p-q*α)+(S*q-(R:ℝ)*p)*(b*α-a) := by
      linear_combination -((S:ℝ)-R*α) * hd
    have hg : (b:ℝ)*α-a < S-R*α := by
      nlinarith only [key, hhi, mul_le_mul_of_nonneg_right
        (show (1:ℝ) ≤ S*b-(R:ℝ)*a by linarith) (sub_nonneg.mpr hhi.le),
        mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ S*q-(R:ℝ)*p by linarith)
          (sub_nonneg.mpr hlo.le)]
    have hr' : (0:ℝ) < R := by exact_mod_cast hR
    have hb' : (b:ℝ) ≤ R := by exact_mod_cast hbR
    have hx : (S:ℝ)*b < R*a+2 := by
      nlinarith [mul_lt_mul_of_pos_left hg hr', mul_le_mul_of_nonneg_right hb' hs.le]
    have hn : S*b < R*a+2 := by exact_mod_cast hx
    have h1 : (S:ℤ)*b = R*a+1 := by exact_mod_cast (show S*b = R*a+1 by omega)
    have h2 : (p:ℤ)*b = q*a+1 := by exact_mod_cast hdet
    have h3 : (R:ℤ) = q - (S*q-(R:ℤ)*p)*b := by
      linear_combination (q:ℤ)*h1 - (R:ℤ)*h2
    have hmz : (R:ℤ)*p+1 ≤ S*q := by exact_mod_cast hm
    have hbz : (0:ℤ) < b := by exact_mod_cast hb
    have hqz : (q:ℤ) ≤ R := by exact_mod_cast hq
    nlinarith
  have hv : R ∣ q := hcop.symm.dvd_of_dvd_mul_left ⟨p, he⟩
  have hq0 : 0 < q := by
    by_contra! h
    have h0 : q = 0 := by omega
    rw [h0,mul_zero] at he
    have hp0 := (Nat.mul_eq_zero.mp he.symm).resolve_left hR.ne'
    rw [hp0,zero_mul] at hdet
    omega
  have hf : q = R := le_antisymm hq (Nat.le_of_dvd hq0 hv)
  rw [hf, mul_comm S] at he
  exact ⟨(Nat.eq_of_mul_eq_mul_left hR he).symm,hf⟩

end Collatz.G8.TwoSided
