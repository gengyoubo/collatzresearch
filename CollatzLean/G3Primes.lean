import CollatzLean.G3_2

/-! # G3.2 的无条件下界
奇数步使 v₃(n+1) 增加一。偶数步的标记记录这个赋值。
以下结论对每条闭轨道成立，不要求最小周期。 -/

namespace Collatz.G3Primes
open Finset G3Marked UniqueFactorizationMonoid
noncomputable section

def potential (n : ℕ) : ℕ := (n+1).factorization 3
def repeats (n : ℕ) : ℕ := (mark n).factorization 3 - 1

theorem odd_step {n : ℕ} (h : n % 2 = 1) :
    potential (T n) = potential n + 1 := by
  have ht := two_mul_T n
  rw [h, pow_one] at ht
  have he : 2 * (T n + 1) = 3 * (n + 1) := by omega
  have hv := congrArg (fun x : ℕ => x.factorization 3) he
  change (2 * (T n + 1)).factorization 3 = (3 * (n + 1)).factorization 3 at hv
  rw [Nat.factorization_mul (by decide) (by omega),
      Nat.factorization_mul (by decide) (by omega),
      Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
      Nat.prime_three.factorization_self] at hv
  unfold potential
  omega

theorem step (n : ℕ) :
    potential n + 2*(n%2) ≤ potential (T n) + repeats n + 1 := by
  by_cases h : n % 2 = 1
  · rw [odd_step h]
    omega
  · have he : n % 2 = 0 := by omega
    have hm : mark n = n + 1 := by simp [mark, he]
    unfold repeats potential
    rw [hm]
    omega

theorem path (n S : ℕ) :
    potential n + 2 * oddCount S n ≤
      potential (T^[S] n) + (∑ t ∈ range S, repeats (T^[t] n)) + S := by
  induction S with
  | zero => simp [oddCount]
  | succ S ih =>
    rw [oddCount, sum_range_succ, Function.iterate_succ_apply']
    have := step (T^[S] n)
    omega

theorem cycle_repeats {n S : ℕ} (hp : T^[S] n = n) :
    2 * oddCount S n ≤ S + ∑ t ∈ range S, repeats (T^[t] n) := by
  have h := path n S
  rw [hp] at h
  omega

theorem radical_bound (z : ℕ) :
    3 ^ (z.factorization 3 - 1) * radical z ∣ z := by
  generalize hv : z.factorization 3 = k
  cases k with
  | zero => simpa using (radical_dvd_self : radical z ∣ z)
  | succ k =>
    have hd : 3 ^ z.factorization 3 ∣ z := Nat.ordProj_dvd z 3
    rw [hv] at hd
    obtain ⟨b, hb⟩ := hd
    rw [hb, Nat.succ_sub_one]
    have hr : radical (3^(k+1) * b) ∣ 3 * b :=
      dvd_trans radical_mul_dvd (mul_dvd_mul
        (dvd_trans radical_pow_dvd radical_dvd_self) radical_dvd_self)
    exact (mul_dvd_mul_left (3^k) hr).trans (by rw [← mul_assoc, ← pow_succ])

theorem local_bound (n : ℕ) : (repeats n : ℝ) * Real.log 3 ≤ excess n := by
  have h := Nat.le_of_dvd (G3_2.mark_ge_one n) (radical_bound (mark n))
  have hr : 0 < ((radical (mark n) : ℕ) : ℝ) := by exact_mod_cast Nat.radical_pos (mark n)
  have hm : (3 : ℝ)^repeats n * ((radical (mark n) : ℕ) : ℝ) ≤ (mark n : ℝ) := by
    unfold repeats
    exact_mod_cast h
  have hl := Real.log_le_log (by positivity) hm
  rw [Real.log_mul (by positivity) hr.ne', Real.log_pow] at hl
  exact le_sub_iff_add_le.mpr hl

/-- 逐点重复素因子的总对数至少为 (2R-S) log 3。 -/
theorem cycle_lower {n S : ℕ} (hp : T^[S] n = n) :
    (2 * (oddCount S n : ℝ) - S) * Real.log 3 ≤ total excess n S := by
  have h : 2 * (oddCount S n : ℝ) ≤
      S + ∑ t ∈ range S, (repeats (T^[t] n) : ℝ) := by
    exact_mod_cast cycle_repeats hp
  have h' := mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr h)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
  rw [Finset.sum_mul] at h'
  exact h'.trans (sum_le_sum fun _ _ => local_bound _)


private theorem rem_bound (n d : ℕ) : rem d n + 2^d ≤ 3^d := by
  induction d with
  | zero => simp [rem]
  | succ d ih =>
    rw [rem, pow_succ 2, pow_succ 3 d]
    rcases Nat.mod_two_eq_zero_or_one (T^[d] n) with h | h <;> rw [h] <;>
      norm_num <;> omega

/-- 同一个正整数 q 整除两个不同时间的标记时，q ≤ 3^d。
    包含 d 为整个周期、只有一次命中的情形。 -/
theorem gap {n d q : ℕ} (hd : 0 < d)
    (h₀ : q ∣ mark n) (h₁ : q ∣ mark (T^[d] n)) : q ≤ 3^d := by
  let m := T^[d] n
  let a := 3 ^ oddCount d n
  let u := 2^d * mark m
  let v := a * mark n
  have hu : q ∣ u := dvd_mul_of_dvd_right h₁ _
  have hv : q ∣ v := dvd_mul_of_dvd_right h₀ _
  have hne : u ≠ v := by
    have hu2 : 2 ∣ u := dvd_mul_of_dvd_left (dvd_pow_self 2 hd.ne') _
    have hmark : mark n % 2 = 1 := by unfold mark; omega
    have ha : a % 2 = 1 := by
      unfold a
      generalize oddCount d n = r
      induction r with
      | zero => decide
      | succ r ih => rw [pow_succ]; omega
    have hv2 : v % 2 = 1 := by
      unfold v
      rw [Nat.mul_mod, ha, hmark]
    omega
  have ha : a ≤ 3^d := Nat.pow_le_pow_right (by decide) (oddCount_le n d)
  have he : 2^d * m = a * n + rem d n := k_step n d
  have hrem := rem_bound n d
  have bound (x y : ℕ) : y*x ≤ y*mark x ∧ y*mark x ≤ y*x + y := by
    have h : mark x ≤ x+1 := by unfold mark; omega
    exact ⟨Nat.mul_le_mul_left _ (Nat.le_add_right _ _),
      by simpa [mul_add] using Nat.mul_le_mul_left y h⟩
  have hmu : 2^d*m ≤ u ∧ u ≤ 2^d*m + 2^d := bound m _
  have hmv : a*n ≤ v ∧ v ≤ a*n + a := bound n _
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hv hu)).trans (by omega)
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hu hv)).trans (by omega)


/-- 单个素数在一个位置贡献的完整重复幂。 -/
def repPow (p n : ℕ) := p ^ ((mark n).factorization p - 1)
def weight (p n : ℕ) := Real.log (repPow p n : ℝ)

theorem repPow_dvd (p n : ℕ) : repPow p n ∣ mark n :=
  dvd_trans (pow_dvd_pow p (Nat.sub_le _ 1)) (Nat.ordProj_dvd (mark n) p)

theorem weight_le {p : ℕ} (hp : 2 ≤ p) (n : ℕ) : weight p n ≤ height n := by
  apply Real.log_le_log
  · unfold repPow
    positivity
  · exact_mod_cast Nat.le_of_dvd (G3_2.mark_ge_one n) (repPow_dvd p n)

private theorem separated {p i j L : ℕ} (hp : 2 ≤ p) (n : ℕ) (hij : i < j) (hj : j < L)
    (hi' : (L:ℝ) * Real.log 3 < weight p (T^[i] n)) :
    weight p (T^[j] n) ≤ (L:ℝ) * Real.log 3 := by
  let x := T^[i] n
  let y := T^[j] n
  have he : T^[j-i] x = y := by
    unfold x y
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  have aux (q : ℕ) (hq : 0 < q) (hx : q ∣ mark x) (hy : q ∣ mark y) :
      Real.log (q:ℝ) ≤ (L:ℝ)*Real.log 3 := by
    rw [← he] at hy
    have h := (gap (Nat.sub_pos_of_lt hij) hx hy).trans
      (Nat.pow_le_pow_right (by decide) (show j-i ≤ L by omega))
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h)
  rcases le_total ((mark x).factorization p - 1) ((mark y).factorization p - 1) with h | h
  · have hd : repPow p x ∣ repPow p y := pow_dvd_pow p h
    exact False.elim (hi'.not_ge (aux _ (by unfold repPow; positivity)
      (repPow_dvd p x) (hd.trans (repPow_dvd p y))))
  · have hd : repPow p y ∣ repPow p x := pow_dvd_pow p h
    exact aux _ (by unfold repPow; positivity) (hd.trans (repPow_dvd p x)) (repPow_dvd p y)

/-- 一个窗口至多有一个位置的同一素数贡献超过 L log 3。 -/
theorem window {p : ℕ} (hp : 2 ≤ p) (n L : ℕ) (hL : 0 < L) :
    total (weight p) n L ≤ height n + (L:ℝ)*((L:ℝ)*Real.log 3) := by
  let f (i : ℕ) := weight p (T^[i] n)
  let B := (L:ℝ) * Real.log 3
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range L) f (nonempty_range_iff.mpr hL.ne')
  have hjL := mem_range.mp hj
  have hmain : f j ≤ height n + B := by
    refine (weight_le hp _).trans ((shift_height n j).trans (add_le_add_right ?_ _))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjL.le) (Real.log_nonneg (by norm_num))
  have haux (i : ℕ) (hi : i ∈ range L) (hne : i ≠ j) : f i ≤ B := by
    by_contra! h
    have h' := h.trans_le (hmax i hi)
    rcases lt_or_gt_of_ne hne with hij | hij
    · exact h'.not_ge (separated hp n hij hjL h)
    · exact h.not_ge (separated hp n hij (mem_range.mp hi) h')
  calc
    total (weight p) n L ≤ ∑ i ∈ range L, ((if i = j then height n else 0) + B) := by
      apply sum_le_sum
      intro i hi
      split
      · subst i; exact hmain
      · rename_i hne; rw [zero_add]; exact haux i hi hne
    _ = _ := by simp [sum_add_distrib, hjL, B]

/-- 无条件的统一估计。阈值 K 与素数 p 无关。 -/
theorem single_small {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ γ : G3_2.Cycle, K < γ.R → ∀ p : ℕ, 2 ≤ p →
      total (weight p) γ.n γ.S ≤ ε * total height γ.n γ.S := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2 / ε)
  have hl : 0 < (L:ℝ) := (by positivity : 0 < 2 / ε).trans hL
  let C := (L:ℝ)*((L:ℝ)*Real.log 3)
  obtain ⟨K,hK⟩ := bounded_average C
  refine ⟨K, fun γ hr p hp => ?_⟩
  have hh : (γ.S:ℝ) * C < total height γ.n γ.S :=
    lt_of_not_ge fun h => hr.not_ge (hK _ _ γ.len γ.closed γ.minimal h)
  have h := sum_le_sum (s := range γ.S) fun t _ =>
    window hp (T^[t] γ.n) L (by exact_mod_cast hl)
  rw [sum_windows _ γ.closed, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h
  change (L:ℝ) * _ ≤ total height γ.n γ.S + (γ.S:ℝ)*C at h
  apply le_of_mul_le_mul_left _ hl
  rw [← mul_assoc]
  have hb := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hL).le γ.height_pos.le
  linarith only [h,hh,hb]


/-- 若接受窗口上界，则整个比例在每个非空的无界周期族上都趋于零。 -/
theorem all_small_of_window (upper : WindowUpper) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ γ : G3_2.Cycle, K < γ.R → γ.ratio < ε := by
  obtain ⟨L,hL⟩ := exists_nat_gt (max 2 (3 / ε))
  have hl : (2:ℝ) < L := (le_max_left _ _).trans_lt hL
  have hl' : (3:ℝ) < L * ε := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hL)
  obtain ⟨C,hC⟩ := cycle_upper upper (L := L) (by exact_mod_cast hl.le)
  obtain ⟨K,hK⟩ := bounded_average C
  refine ⟨K, fun γ hr => ?_⟩
  have hh : (γ.S:ℝ) * C < total height γ.n γ.S :=
    lt_of_not_ge fun h => hr.not_ge (hK _ _ γ.len γ.closed γ.minimal h)
  apply (div_lt_iff₀ γ.height_pos).mpr
  apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ (L:ℝ))
  rw [← mul_assoc]
  have hb := mul_lt_mul_of_pos_right hl' γ.height_pos
  linarith only [hC _ _ γ.pos γ.closed,hh,hb]

end
end Collatz.G3Primes
