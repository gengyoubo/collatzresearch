import CollatzLean.G2Stage4Logs

/-! # 第四阶段：偶数步的贡献与 Farey 邻分数筛选 -/
namespace Collatz.Stage4
open Real Finset

/-- 对每个奇步，1/(3x) 由倒数下降量控制。偶步的上升量至多 1/(2B)。 -/
theorem step {B x : ℕ} (hb : 1 ≤ B) (hx : 1 ≤ x) (hy : B ≤ T x) :
    ((x%2 : ℕ) : ℝ)/(3*x) ≤
      1/(x : ℝ) - 1/(T x : ℝ) + (1 - ((x%2 : ℕ) : ℝ))/(2*B) := by
  have px : (0 : ℝ) < x := by exact_mod_cast hx
  have py : (0 : ℝ) < T x := by exact_mod_cast T_pos hx
  have pb : (0 : ℝ) < B := by exact_mod_cast hb
  have he := two_mul_T x
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · rw [h, pow_zero, one_mul, add_zero] at he
    have e : 2 * (T x : ℝ) = x := by exact_mod_cast he
    have le : (B : ℝ) ≤ T x := by exact_mod_cast hy
    rw [h, Nat.cast_zero, ← e]
    field_simp
    linarith
  · rw [h, pow_one] at he
    have e : 2 * (T x : ℝ) = 3*x+1 := by exact_mod_cast he
    rw [h, Nat.cast_one, sub_self, zero_div, add_zero]
    field_simp
    linarith

theorem gap_even {B n S : ℕ} (hb : 1 ≤ B) (hn : 1 ≤ n) (hp : T^[S] n = n)
    (hm : ∀ i, B ≤ T^[i] n) :
    (S : ℝ)*log 2 - oddCount S n*log 3 ≤ (S - (oddCount S n : ℝ))/(2*B) := by
  let f := fun i : ℕ => 1/(T^[i] n : ℝ)
  have ht : ∑ i ∈ range S, (f i - f (i+1)) = 0 := by
    simp only [← neg_sub (f (_+1)) (f _), sum_neg_distrib]
    rw [sum_range_sub f, show f S = f 0 by simp [f,hp], sub_self, neg_zero]

  have hc : (oddCount S n : ℝ) = ∑ i ∈ range S, ((T^[i] n%2 : ℕ) : ℝ) := by
    rw [oddCount_eq_sum, Nat.cast_sum]
  refine (cycle_gap_le_sum_inv hn hp).trans ?_
  calc
    _ ≤ ∑ i ∈ range S, ((f i - f (i+1)) + (1 - ((T^[i] n%2 : ℕ) : ℝ))/(2*B)) := by
      apply sum_le_sum
      intro i _
      have h := hm (i+1)
      rw [Function.iterate_succ_apply'] at h
      unfold f
      rw [Function.iterate_succ_apply']
      exact step hb (T_iter_pos hn i) h
    _ = _ := by
      rw [sum_add_distrib, ht, zero_add, ← sum_div, sum_sub_distrib, ← hc,
        sum_const, card_range, nsmul_eq_mul, mul_one]

/-- 精确的斜率夹逼，无需计算上千亿次幂。 -/
theorem slopes {S R : ℕ} (hr : 1 ≤ R)
    (hl : 0 < (S : ℝ)*log 2 - R*log 3)
    (hu : (S : ℝ)*log 2 - R*log 3 ≤ (S - (R : ℝ))/(2*2^71)) :
    103768467013*R < 65470613321*S ∧ 150701682652*S < 238856515799*R := by
  have pr : (0 : ℝ) < R := by exact_mod_cast hr
  have ps := Nat.cast_nonneg (α := ℝ) S
  have l := mul_le_mul_of_nonneg_right log2_cert.1.le ps
  have u := mul_le_mul_of_nonneg_right log2_cert.2.le ps
  have a := mul_le_mul_of_nonneg_right log3_cert.1.le pr.le
  have b := mul_le_mul_of_nonneg_right log3_cert.2.le pr.le
  constructor
  · suffices (103768467013 : ℝ)*R < 65470613321*S by exact_mod_cast this
    linarith only [hl,u,a,pr]
  · suffices (150701682652 : ℝ)*S < 238856515799*R by exact_mod_cast this
    linarith only [hu,l,b,pr]

theorem candidates {S R : ℕ} (hr : 1 ≤ R)
    (hl : 0 < (S : ℝ)*log 2 - R*log 3)
    (hu : (S : ℝ)*log 2 - R*log 3 ≤ (S - (R : ℝ))/(2*2^71))
    (hR : R < 216172295973) :
    (S = 114208327604 ∧ R = 72057431991) ∨
    (S = 217976794617 ∧ R = 137528045312) ∨
    (S = 228416655208 ∧ R = 144114863982) ∨
    (S = 332185122221 ∧ R = 209585477303) := by
  obtain ⟨hlow,hup⟩ := slopes hr hl hu
  let i : ℤ := 65470613321*S - 103768467013*R
  let j : ℤ := 114208327604*R - 72057431991*S
  have er : (R : ℤ) = 72057431991*i + 65470613321*j := by unfold i j; ring
  have es : (S : ℤ) = 114208327604*i + 103768467013*j := by unfold i j; ring
  have hi : 1 ≤ i := by unfold i; omega
  have hj : 1 ≤ i+3*j := by unfold i j; omega
  have hj0 : 0 ≤ j := by omega
  have hi2 : i ≤ 2 := by omega
  have hj2 : j ≤ 2 := by omega
  have hbad : ¬ (S = 321745261630 ∧ R = 202998658633) := by
    rintro ⟨rfl,rfl⟩
    norm_num at hl
    linarith only [hl,log2_cert.2,log3_cert.1]
  interval_cases i <;> interval_cases j <;> omega



theorem below_cut {S R : ℕ} (hr : 1 ≤ R)
    (hl : 0 < (S : ℝ)*log 2 - R*log 3)
    (hu : (S : ℝ)*log 2 - R*log 3 ≤ (S - (R : ℝ))/(2*2^71))
    (hR : R < 216172295973) :
    (R : ℝ) * cycleDefect S R < 3 := by
  apply (mul_lt_mul_iff_left₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp
  rw [mul_assoc, cycleDefect_mul_log]
  rcases candidates hr hl hu hR with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num <;> linarith only [log2_cert.2,log3_cert.1]

/-- 第一个未被斜率与阈值排除的参数对。只断言实数不等式，不声称存在循环。 -/
theorem first_survivor :
    let S : ℕ := 342624982812
    let R : ℕ := 216172295973
    3 < (R : ℝ)*cycleDefect S R ∧ cycleDefect S R < 1/2 ∧
    (S : ℝ)*log 2 - R*log 3 < (S - (R : ℝ))/(2*2^71) := by
  dsimp only
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨(mul_lt_mul_iff_left₀ hp).mp ?_, (mul_lt_mul_iff_left₀ hp).mp ?_, ?_⟩
  · rw [mul_assoc, cycleDefect_mul_log]
    norm_num
    linarith only [log2_cert.1,log3_cert.2]
  · rw [cycleDefect_mul_log]
    norm_num
    linarith only [log2_cert.2,log3_cert.1]
  · norm_num
    linarith only [log2_cert.2,log3_cert.1]

/-- 第四阶段的已证范围。允许 3D > c，平凡循环由最小周期单独排除。 -/
theorem stage4_below {w : ℕ → Bool} {S : ℕ} (hv : BarinaVerified (2^71))
    (hs : 1 ≤ S) (hw : WordPrimitive w S) (hr : 1 ≤ wOdd w S)
    (hD : 3^wOdd w S < 2^S) (hR : wOdd w S < 216172295973)
    (ha : 3 ≤ (wOdd w S : ℝ) * cycleDefect S (wOdd w S)) :
    5 * Nat.gcd (wRem w S) (2^S - 3^wOdd w S) ≤ 2^S - 3^wOdd w S := by
  apply (five_gcd_iff_not_dvd (Nat.sub_pos_of_lt hD) (powGap_coprime_six hs hr hD)).mpr
  intro hd
  let n := G8.quotient w S
  obtain ⟨hp, hbits⟩ := boehm_sontacchi hD hd
  change T^[S] n = n at hp
  have he : ∀ t < S, w t = trajWord n t := by
    intro t h
    apply bit_inj
    rw [bit_trajWord]
    exact (hbits t h).symm
  have hm : Function.minimalPeriod T n = S := by
    refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le hs hp) (le_of_not_gt ?_)
    intro h
    exact (G8.primitive_iff hs hp he).mp hw _ (one_le_minimalPeriod hs hp) h
      Function.iterate_minimalPeriod
  by_cases hn : 3 ≤ n
  · rw [(w_congr he).1, wOdd_trajWord] at ha hr hR
    have hn' : 1 ≤ n := by omega
    have hl := mul_pos (cycleDefect_pos hn' hs hp) (log_pos (by norm_num : (1 : ℝ) < 2))
    rw [cycleDefect_mul_log] at hl
    have hu := gap_even (B := 2^71) Nat.one_le_two_pow hn' hp
      (cycle_mem_ge_of_barina hv hn' hs hp (by omega) (by omega))
    rw [Nat.cast_pow, Nat.cast_ofNat] at hu
    exact (not_lt.mpr ha) (below_cut (S := S) (R := oddCount S n) hr hl hu hR)
  · have hp2 : T^[2] n = n := by interval_cases n <;> decide
    have hu : S ≤ 2 := hm ▸ Function.IsPeriodicPt.minimalPeriod_le (by decide : 0 < 2) hp2
    have hle : wOdd w S ≤ 2 := by rw [(w_congr he).1,wOdd_trajWord]; exact (oddCount_le _ _).trans hu
    have h2 : (wOdd w S : ℝ) ≤ 2 := by exact_mod_cast hle
    have hhalf : (1:ℝ)/2 ≤ cycleDefect S (wOdd w S) := by
      by_contra! h
      nlinarith [mul_lt_mul_of_pos_left h (show (0:ℝ) < wOdd w S by exact_mod_cast hr)]
    exact (five_gcd_iff_not_dvd (Nat.sub_pos_of_lt hD) (powGap_coprime_six hs hr hD)).mp
      (Stage.stage3_verified hv w S hs hw hr hD hhalf) hd

/-- 对任意固定的正高度下界 B，上面两个实数约束仍留下任意大的参数。
构造 S/R 只用于证明筛法的局限，并未构造本原串或整数周期。 -/
theorem unbounded_survivors (B N : ℕ) (hb : 1 ≤ B) :
    ∃ S R : ℕ, N ≤ R ∧ 3 ≤ (R : ℝ)*cycleDefect S R ∧
      1/5 < cycleDefect S R ∧ cycleDefect S R ≤ 2/5 ∧
      (S : ℝ)*log 2 - R*log 3 < 27/80 ∧
      (S : ℝ)*log 2 - R*log 3 < (S - (R : ℝ))/(2*B) := by
  let a := logb 2 3
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have ha : 3/2 < a ∧ a < 8/5 := by
    unfold a Real.logb
    rw [lt_div_iff₀ h2, div_lt_iff₀ h2]
    constructor <;> linarith [log_two_lt_d9, log_two_gt_d9, log_three_gt_d9, log_three_lt_d9]
  let m := N+2*B+16
  let s := ⌈(m : ℝ)*a⌉₊ + 1
  let d := 2*a - 3
  have hd : 0 < d := by unfold d; linarith
  let u := (s : ℝ) - m*a - 2/5
  have hu : 0 ≤ u := by
    unfold u s
    push_cast
    linarith [Nat.le_ceil ((m : ℝ)*a)]
  let k := ⌈u/d⌉₊
  have hk : u ≤ (k : ℝ)*d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hk' : (k : ℝ)*d < u+d := by
    have h := Nat.ceil_lt_add_one (div_nonneg hu hd.le)
    have hh := mul_lt_mul_of_pos_right h hd
    rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at hh
    exact hh
  let S := s+3*k
  let R := m+2*k
  have e : cycleDefect S R = u+2/5-k*d := by
    unfold cycleDefect S R u d a
    push_cast
    ring
  have hlo : 1/5 < cycleDefect S R := by
    rw [e]
    have : d < 1/5 := by unfold d; linarith
    linarith
  have hhi : cycleDefect S R ≤ 2/5 := by rw [e]; linarith
  have hr : (2:ℝ)*B+16 ≤ R := by exact_mod_cast (show 2*B+16 ≤ R by unfold R m; omega)
  have hB : (0:ℝ) < B := by exact_mod_cast hb
  have hr' : (16:ℝ) ≤ R := by linarith
  have hg : (S : ℝ)*log 2 - R*log 3 < 27/80 := by
    rw [← cycleDefect_mul_log]
    linarith [mul_le_mul_of_nonneg_right hhi h2.le, log_two_lt_d9]
  refine ⟨S,R,by unfold R m; omega, ?_,hlo,hhi,hg,?_⟩
  · nlinarith
  · apply hg.trans
    rw [lt_div_iff₀ (by positivity)]
    change 1/5 < (S : ℝ) - R*a at hlo
    linarith [mul_lt_mul_of_pos_left ha.1 (by linarith : (0:ℝ) < R)]

end Collatz.Stage4
