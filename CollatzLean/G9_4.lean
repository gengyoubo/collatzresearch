import CollatzLean.G9
import CollatzLean.G3_1
import CollatzLean.CycleLength

/-! # G9.4：同向时的严格角度上界

见 G9.4.md。θ 只用其零集，φ 在这个零集上由高度公式给出。
AngleFloor 和 EventuallyFloor 是显式前提，文件没有假定 G9 或 G10。 -/

namespace Collatz
noncomputable section

namespace G9_4

/-- 同向判据的两个坐标 (c,k) 和 (D,1)，其中 k 是正整数。 -/
def ThetaZero (w : ℕ → Bool) (S : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ wRem w S = (2^S - 3^wOdd w S) * k

theorem gram_iff (c D k : ℤ) :
    (c*D+k)^2 = (c^2+k^2)*(D^2+1) ↔ c = D*k := by
  have h : (c^2+k^2)*(D^2+1) - (c*D+k)^2 = (c-D*k)^2 := by ring
  rw [eq_comm, ← sub_eq_zero, h, sq_eq_zero_iff, sub_eq_zero]

theorem theta_iff {w : ℕ → Bool} {S : ℕ} (hs : 1 ≤ S) (hw : WordPrimitive w S)
    (hl : 3^wOdd w S < 2^S) (hr : 1 < wOdd w S) :
    ThetaZero w S ↔ (2^S - 3^wOdd w S) ∣ wRem w S := by
  constructor
  · rintro ⟨k,_,hk⟩
    exact ⟨k,hk⟩
  · intro hd
    have hq := G9.large_quotient hs hw hl hr hd
    exact ⟨G8.quotient w S, by omega, (Nat.mul_div_cancel' hd).symm⟩

def heightLog (w : ℕ → Bool) (S t : ℕ) : ℝ :=
  Real.log 3 * (((wOdd w S : ℝ) * t - (S : ℝ) * wOdd w t) / S)

def moment (w : ℕ → Bool) (S : ℕ) (p : ℝ) : ℝ :=
  (∑ t ∈ Finset.range S, Real.exp (p * heightLog w S t)) / S

def secSq (w : ℕ → Bool) (S : ℕ) : ℝ := moment w S 2 * moment w S (-2)

def mu (S R : ℕ) : ℝ :=
  let m : ℝ := ↑(S / Nat.gcd S R)
  Real.sinh (Real.log 3) / (m * Real.sinh (Real.log 3 / m))

def target (w : ℕ → Bool) (S : ℕ) : ℝ := mu S (wOdd w S) ^ 2 + 1 / 10000

/-- 量词限于正分母、本原、至少两次奇数步的串。 -/
def OnCycles (P : (ℕ → Bool) → ℕ → Prop) : Prop :=
  ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S →
    3^wOdd w S < 2^S → 1 < wOdd w S → ThetaZero w S → P w S

def AngleFloor : Prop := OnCycles fun w S => target w S ≤ secSq w S

/-- 约分后分子仍有下界。这里不能把 S 的下界直接用于 m。 -/
theorem reduced_ge {S R : ℕ} (hl : 1054 * R < S * 665)
    (hu : S * 306 < 485 * R) : 1539 ≤ S / Nat.gcd S R := by
  let g := Nat.gcd S R
  have hs : S / g * g = S := Nat.div_mul_cancel (Nat.gcd_dvd_left S R)
  have hr : R / g * g = R := Nat.div_mul_cancel (Nat.gcd_dvd_right S R)
  have h₁ : 1054 * (R/g) < S/g * 665 := by
    apply Nat.lt_of_mul_lt_mul_right (a := g)
    rw [mul_assoc, hr, mul_right_comm, hs]
    exact hl
  have h₂ : S/g * 306 < 485 * (R/g) := by
    apply Nat.lt_of_mul_lt_mul_right (a := g)
    rw [mul_right_comm, hs, mul_assoc, hr]
    exact hu
  change 1539 ≤ S / g
  omega

set_option exponentiation.threshold 2000 in
/-- 只需验证 100000 以下的轨道，便可排除所有小 m。 -/
theorem min_m (hv : CycleLength.VerifiedBelow 100000) :
    OnCycles fun w S => 1539 ≤ S / Nat.gcd S (wOdd w S) := by
  intro w S hs hw hl hr ht
  have hd := (theta_iff hs hw hl hr).mp ht
  have hq := G9.large_quotient hs hw hl hr hd
  obtain ⟨hp,hb⟩ := boehm_sontacchi hl hd
  let n := G8.quotient w S
  have he : ∀ t < S, w t = trajWord n t := by
    intro t h
    apply bit_inj
    rw [bit_trajWord]
    exact (hb t h).symm
  have hmin := CycleLength.cycle_ge_of_verified hv (n := n) (by omega)
    (by omega) (by omega) hs hp
  have hc := cycle_min_bound (n := n) (by omega) hp hmin
  rw [← wOdd_trajWord, ← (w_congr he).1] at hc
  apply reduced_ge
  · exact CycleLength.lo_of (by decide : (2:ℕ)^1054 < 3^665) hl (by omega)
  · exact CycleLength.hi_of (by decide : 1 ≤ 100000)
      (by decide : (3 * 100000 + 1 : ℕ)^306 < 2^485 * 100000^306) hc (by omega)

def EventuallyFloor : Prop :=
  ∃ K : ℕ, OnCycles fun w S => K < wOdd w S → target w S ≤ secSq w S

end G9_4

open G9_4

/-- G9.4（待证）。 -/
def G9_4 : Prop := OnCycles fun w S => secSq w S < target w S

def G9_4Eventually : Prop :=
  ∃ K : ℕ, OnCycles fun w S => K < wOdd w S → secSq w S < target w S

namespace G9_4

/-- 两个范数之积写成 P，内积写成 I。逐坐标取倒数时 I = S。
    这里保留截图中的非严格不等号。 -/
theorem norm_criterion {P I M : ℝ} (hp : 0 ≤ P) (hi : 0 < I) (hm : 0 ≤ M) :
    P ≤ Real.sqrt (M + 1/10000) * I ↔ (P/I)^2 - M ≤ 1/10000 := by
  rw [← div_le_iff₀ hi, Real.le_sqrt (div_nonneg hp hi.le) (by positivity)]
  constructor <;> intro h <;> linarith

/-- 逐坐标同向方程相减。T 的增量是 wQ，Q 的下一项是 2Q/3^w。 -/
theorem cut_step {Q q T T' total x y k D p w : ℝ}
    (hQ : 0 < Q) (hstep : p*q = 2*Q)
    (hbit : p*w = 3*w) (ht : T' = T + w*Q)
    (hx : 3*Q*x + (total-T) = k*D)
    (hy : 3*q*y + (total-T') = k*D) :
    2*y = p*x + w := by
  apply mul_left_cancel₀ (show 3*Q ≠ 0 by positivity)
  linear_combination p * hy - p * hx - 3*y * hstep + p * ht + Q * hbit

/-- 一个奇偶对的上界。A 是该弧上的乘积，L 是去掉首个奇数点后的乘积上界，
    f = exp(-jΔ/S)。这里不需要取对数。 -/
theorem mixed_ratio_lt {x y A L E f : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < A) (he : A ≤ E) (hl : A ≤ (1+1/(3*x))*L) (hf : f < 1) :
    f*A*x/y < min (E*x) ((x+1/3)*L) / y := by
  apply div_lt_div_of_pos_right _ hy
  have h : f*A*x < A*x := by
    rw [mul_assoc]
    exact mul_lt_of_lt_one_left (by positivity) hf
  apply lt_min (h.trans_le (mul_le_mul_of_nonneg_right he hx.le))
  refine h.trans_le ((mul_le_mul_of_nonneg_right hl hx.le).trans_eq ?_)
  field_simp

/-- G9.4-mixed.md 中从混合配对公式和整数上界归结到 J 的最后一步。
    只对有贡献的配对求和。J 的全局估计 hJ 尚待证明。 -/
theorem upper_of_mixed {ι : Type*} {s : Finset ι} {K u Y : ι → ℝ}
    {w : ℕ → Bool} {S : ℕ}
    (he : (S:ℝ)^2 * (secSq w S - mu S (wOdd w S)^2) =
      64/9 * ∑ i ∈ s, K i)
    (hk : ∀ i ∈ s, K i ≤ 6 * (u i)^2)
    (hu : ∀ i ∈ s, 1 ≤ u i ∧ u i < Y i)
    (hJ : (∑ i ∈ s, (Y i)^2) < 3/1280000 * (S:ℝ)^2) :
    secSq w S < target w S := by
  have hsum : (∑ i ∈ s, K i) ≤ 6 * ∑ i ∈ s, (Y i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨h1,h2⟩ := hu i hi
    exact (hk i hi).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) h2.le 2) (by norm_num))
  unfold target
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (S:ℝ))
  linarith

/-- 当纸面有理性判据将等号限制在两端点的贡献时，m ≥ 134 已足够。 -/
theorem endpoint_lt {m g p : ℝ} (hm : 134 ≤ m) (hg : 0 < g) :
    64 * p * (g-p) / (9 * (m*g)^2) < 1/10000 := by
  have hm' : 0 < m := by linarith
  rw [div_lt_iff₀ (by positivity : 0 < 9 * (m*g)^2)]
  have hh : 134 * g ≤ m*g := mul_le_mul_of_nonneg_right hm hg.le
  have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 134*g) hh 2
  nlinarith [sq_nonneg (g-2*p), sq_pos_of_pos hg]

theorem moment_pos (w : ℕ → Bool) {S : ℕ} (hs : 1 ≤ S) (p : ℝ) :
    0 < moment w S p := by
  apply div_pos _ (by exact_mod_cast (show 0 < S from hs))
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _)
    ⟨0, Finset.mem_range.mpr hs⟩

def center (w : ℕ → Bool) (S : ℕ) (z : ℝ) : ℝ :=
  (z * moment w S 2 + moment w S (-2) / z) / 2

theorem center_gap (w : ℕ → Bool) (S : ℕ) {z : ℝ} (hz : 0 < z) :
    center w S z ^ 2 - secSq w S =
      ((z * moment w S 2 - moment w S (-2) / z) / 2)^2 := by
  unfold center secSq
  field_simp
  ring

theorem upper_iff_center (w : ℕ → Bool) {S : ℕ} (hs : 1 ≤ S) :
    secSq w S < target w S ↔ ∃ z : ℝ, 0 < z ∧ center w S z ^ 2 < target w S := by
  constructor
  · intro h
    have ha := moment_pos w hs 2
    have hb := moment_pos w hs (-2)
    let z := Real.sqrt (moment w S (-2) / moment w S 2)
    have hz : 0 < z := Real.sqrt_pos.2 (div_pos hb ha)
    have he : z^2 = moment w S (-2) / moment w S 2 := Real.sq_sqrt (by positivity)
    have ht : z * moment w S 2 = moment w S (-2) / z := by
      apply (eq_div_iff hz.ne').2
      rw [show z * moment w S 2 * z = z^2 * moment w S 2 by ring, he,
        div_mul_cancel₀ _ ha.ne']
    refine ⟨z,hz,?_⟩
    have hg := center_gap w S hz
    rw [ht, sub_self, zero_div, zero_pow (by decide : 2 ≠ 0), sub_eq_zero] at hg
    exact hg.trans_lt h
  · rintro ⟨z,hz,h⟩
    have hg := center_gap w S hz
    exact lt_of_le_of_lt (sub_nonneg.mp ((sq_nonneg _).trans hg.ge)) h

theorem mu_le (S R : ℕ) : mu S R ≤ 61 / 50 := by
  let m : ℝ := ↑(S / Nat.gcd S R)
  change Real.sinh (Real.log 3) / (m * Real.sinh (Real.log 3 / m)) ≤ 61 / 50
  rcases (show 0 ≤ m by unfold m; positivity).eq_or_lt with hm | hm
  · rw [← hm]
    norm_num
  have hl := Real.log_three_gt_d9
  have h : Real.log 3 ≤ m * Real.sinh (Real.log 3 / m) := by
    rw [mul_comm, ← div_le_iff₀ hm]
    exact Real.self_le_sinh_iff.mpr (div_nonneg (by linarith) hm.le)
  rw [Real.sinh_log (by norm_num : (0 : ℝ) < 3), div_le_iff₀ (by linarith :
    0 < m * Real.sinh (Real.log 3 / m))]
  linarith

/-- 纸面折回估计给出 hc 后，严格小于号仍有余量。 -/
theorem upper_of_band_estimate {w : ℕ → Bool} {S : ℕ} (hs : 1 ≤ S)
    {z a : ℝ} (hz : 0 < z) (ha : 0 ≤ a) (hw : a ≤ 1/300)
    (hc : center w S z ≤ mu S (wOdd w S) + (32/9) * a^2) :
    secSq w S < target w S := by
  apply (upper_iff_center w hs).mpr
  refine ⟨z,hz,?_⟩
  have hp : 0 < center w S z := by
    unfold center
    exact div_pos (add_pos (mul_pos hz (moment_pos w hs _))
      (div_pos (moment_pos w hs _) hz)) (by norm_num)
  have hm := mu_le S (wOdd w S)
  have hu : center w S z ≤ mu S (wOdd w S) + 32/810000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 1/300 + a by positivity)]
  unfold target
  nlinarith [sq_le_sq₀ hp.le (hp.le.trans hu) |>.mpr hu]

theorem eventually_of_upper (h : G9_4) : G9_4Eventually :=
  ⟨1, fun w S hs hw hl hr ht _ => h w S hs hw hl hr ht⟩

/-- 反向估计最后的数值步骤。v = V/S²，L = log₂ S，r 为相位的编码开销。
    方差下界、窗口的编码不等式及其长度估计在 G9.4.md 中证明。 -/
theorem strict_floor_of_code {w : ℕ → Bool} {S : ℕ} {v L r N : ℝ}
    (hv : mu S (wOdd w S)^2 + 64/9 * v ≤ secSq w S)
    (hr : r ≤ L/2 - 1) (hn : 0 ≤ N) (hN : N ≤ 16*L + 12)
    (hc : secSq w S ≤ target w S → L ≤ r + N * (1/50 + 1/500 + 600*v)) :
    target w S < secSq w S := by
  by_contra! hu
  have h := hc hu
  unfold target at hu
  have he : (1:ℝ)/50 + 1/500 + 600*v ≤ 1/32 := by linarith
  linarith [mul_le_mul_of_nonneg_left he hn]

theorem eventually_iff_G9 (hf : EventuallyFloor) : G9_4Eventually ↔ G9 := by
  constructor
  · rintro ⟨K,h⟩
    obtain ⟨L,f⟩ := hf
    refine ⟨max 1 (max K L), fun w S hs hw hl hk hd => ?_⟩
    have hr : 1 < wOdd w S := by omega
    have ht := (theta_iff hs hw hl hr).mpr hd
    exact (h w S hs hw hl hr ht (by omega)).not_ge (f w S hs hw hl hr ht (by omega))
  · rintro ⟨K,h⟩
    exact ⟨K, fun w S hs hw hl hr ht hk =>
      (h w S hs hw hl hk ((theta_iff hs hw hl hr).mp ht)).elim⟩

theorem of_G2 (h : G2) : G9_4 := by
  intro w S hs hw hl hr ht
  have hd := (theta_iff hs hw hl hr).mp ht
  have hq := G9.large_quotient hs hw hl hr hd
  have hu : G8.quotient w S ≤ 2 := h w S hs hl hd
  omega

theorem iff_G2 (hf : AngleFloor) : G9_4 ↔ G2 := by
  refine ⟨?_,of_G2⟩
  intro h
  apply G2_of_noNontrivialCycle
  intro n k hn hk hp
  by_contra! hn'
  let S := Function.minimalPeriod T n
  have hs : 1 ≤ S := Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.mk_mem_periodicPts (show 0 < k from hk) hp)
  have hper : T^[S] n = n := Function.iterate_minimalPeriod (f := T) (x := n)
  have hw : WordPrimitive (trajWord n) S := by
    apply (G8.primitive_iff hs hper (fun _ _ => rfl)).mpr
    intro q hq hqs he
    exact (not_le.mpr hqs) (Function.IsPeriodicPt.minimalPeriod_le hq he)
  obtain ⟨hl,hd,_⟩ := (periodic_iff_word hn hs).mp hper
  have hr : 1 < wOdd (trajWord n) S := by
    rw [wOdd_trajWord]
    rw [wOdd_trajWord] at hl
    have hc := G3_1.cycle_cone hn hn'.1 hn'.2 hper
    by_contra! hu
    rcases (show oddCount S n = 0 ∨ oddCount S n = 1 by omega) with e | e
    · rw [e, pow_zero] at hl
      rw [e, pow_zero, pow_zero, mul_one] at hc
      omega
    · rw [e, pow_one] at hl
      rw [e, pow_one, pow_one] at hc
      omega
  have ht := (theta_iff hs hw hl hr).mpr hd
  exact (h _ _ hs hw hl hr ht).not_ge (hf _ _ hs hw hl hr ht)

/-! ### 算术张量几何的矩阵情形，见 G9.4-atg.md -/

/-- 长度为三的窗口 100 恰好读取余数 5。 -/
theorem word100_iff (x : ℕ) :
    x % 2 = 1 ∧ T x % 2 = 0 ∧ T (T x) % 2 = 0 ↔ x % 8 = 5 := by
  constructor
  · rintro ⟨hx,hy,hz⟩
    rw [T_of_even hy, T_of_odd hx] at hz
    rw [T_of_odd hx] at hy
    omega
  · intro h
    have hx : x % 2 = 1 := by omega
    have hy : T x % 2 = 0 := by rw [T_of_odd hx]; omega
    refine ⟨hx,hy,?_⟩
    rw [T_of_even hy, T_of_odd hx]
    omega

/-- 交叉配对给出 hpair 后，即使允许非严格的上界，模 8 计数仍有严格限制。 -/
theorem count_five_bound {N S K energy : ℝ} (hs : 0 < S)
    (hk : 2 < K) (hpair : K * (N*(N+1)/2) ≤ energy)
    (hupper : energy ≤ 9/640000*S^2) : N < 3/800*S := by
  by_contra! hge
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hge
  have hj : 0 < N*(N+1)/2 := by positivity
  nlinarith [mul_lt_mul_of_pos_right hk hj, pow_le_pow_left₀ (by positivity) hge 2]

/-- 目标列中一个是 1，一个是 0。若近似矩阵两行相同且另一误差为偶数，
    对应实误差的差是奇整数。两项至少耗费 1/2 的平方误差。 -/
theorem collision_cost {u v : ℝ} {k : ℤ} (h : u - v = 1 + 2 * (k : ℝ)) :
    1/2 ≤ u^2 + v^2 := by
  have h' : (1:ℝ) ≤ (u-v)^2 := by
    rw [h]
    rcases le_or_gt 0 k with hk | hk
    · have ht : (0:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    · have ht : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [sq_nonneg ((k:ℝ)+1)]
  nlinarith [sq_nonneg (u+v)]

/-- ATG 定理 2.1 的数值推论。q ≥ 2，b ≤ q，实误差相对范数 ≤ 1/4。
    用 1/2 上界对数损失，外部秩定理仅作为参数。 -/
theorem block_rank_bound {N R b q : ℝ} (hn : 0 ≤ N) (hr : 0 ≤ R)
    (hq : 2 ≤ q) (hb : b ≤ q)
    (h : 15/16 * N * (q - 1/2) ≤ R * (q+b)) : N ≤ 3 * R := by
  apply le_of_mul_le_mul_right _ (show 0 < q by linarith)
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hq), mul_le_mul_of_nonneg_left hb hr,
    mul_nonneg hr (show 0 ≤ q by linarith)]

/-- 配对恒等式和各块的秩下界给出充分条件。加权秩上界 hcost 尚待证明。 -/
theorem upper_of_block_rank {ι : Type*} {s : Finset ι} {K N R : ι → ℝ}
    {w : ℕ → Bool} {S : ℕ}
    (he : (S:ℝ)^2 * (secSq w S - mu S (wOdd w S)^2) =
      64/9 * ∑ i ∈ s, K i * N i)
    (hk : ∀ i ∈ s, 0 ≤ K i)
    (hr : ∀ i ∈ s, N i ≤ 3 * R i)
    (hcost : (∑ i ∈ s, K i * R i) < 3/640000 * (S:ℝ)^2) :
    secSq w S < target w S := by
  have hs : (∑ i ∈ s, K i * N i) ≤ 3 * ∑ i ∈ s, K i * R i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr i hi) (hk i hi)
  unfold target
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (S:ℝ))
  linarith

/-! ### 多切口共享指标，见 G9.4-shared.md -/

/-- (1,1/M) 与 (1,M) 的外积。四个坐标按行排列。 -/
theorem dyadic_pair {M : ℝ} (hm : 0 < M) :
    (1:ℝ) * 1 - M * (1/M) = 0 ∧
    (1:ℝ) + 0 + 0 = 1 ∧ M + (-M) + 0 = 0 ∧
    (1:ℝ)/M + 0 + (-(1/M)) = 0 ∧ (1/M) * M = 1 := by
  simp [hm.ne']

/-- 保留 15N/16 以上的标签。余下的标签以相邻两项配对。 -/
theorem shared_rounding (N : ℕ) (hn : 0 < N) :
    let s := 15*N/16 + 1
    s ≤ N ∧ 16*s ≥ 15*N+1 ∧ (s+1)/2 = 15*N/32 + 1 ∧
      32*((s+1)/2) ≤ 15*N+32 := by
  dsimp
  omega

/-- 每对的平方误差为 1/P，P = 4^q。 -/
theorem shared_error {N s pairs P : ℝ} (hn : 0 < N)
    (hs : 15*N+1 ≤ 16*s) (hp : pairs ≤ N/2) (hq : 8*N < P) :
    N-s+pairs/P < N/16 := by
  have h : pairs/P < 1/16 := (div_lt_iff₀ (by linarith : 0 < P)).mpr (by linarith)
  linarith

/-- 从中心区与尾部的组合估计得到原有的加权秩门槛。
    C 是加权秩除以周期平方，a 是相对加宽量，t 是相对带外权重。 -/
theorem shared_budget {C a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hc : C ≤ (2001/1000)*(15/128*a^2+a/262144) + (606/100)*t*(1+t))
    (h : (a ≤ 1/225 ∧ t = 0) ∨ (a ≤ 1/256 ∧ t ≤ 1/6000000)) :
    C < 3/640000 := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1,h2⟩
  · nlinarith [pow_le_pow_left₀ ha h1 2]
  · nlinarith [pow_le_pow_left₀ ha h1 2, pow_le_pow_left₀ ht h2 2]

/-! ### 整数切口、带外权重与加权秩，见 G9.4-tails.md -/

/-- 平移后的逐切口恒等式。对全部 t 相乘并约去循环乘积即可得到 λ。 -/
theorem tail_product_step (x : ℕ) :
    4 * T x + 1 = 3 ^ (x % 2) * (2*x + 1) := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · rw [T_of_even hx, hx, pow_zero]
    omega
  · rw [T_of_odd hx, hx, pow_one]
    omega

/-- 保留两个端点的因子，对任意有限轨道相乘。 -/
theorem tail_product_arc (x S : ℕ) :
    (3:ℝ)^oddCount S x * (4*x+1) *
      (∏ t ∈ Finset.range S, (4*(T^[t] x : ℝ)+2)/(4*(T^[t] x : ℝ)+1)) =
    2^S * (4*(T^[S] x : ℝ)+1) := by
  induction S with
  | zero => simp [oddCount]
  | succ S ih =>
    rw [Finset.prod_range_succ, oddCount, pow_add, pow_succ,
      Function.iterate_succ_apply']
    have he : (4:ℝ)*(T (T^[S] x) : ℝ)+1 =
        (3:ℝ)^(T^[S] x % 2) * (2*(T^[S] x : ℝ)+1) := by
      exact_mod_cast tail_product_step (T^[S] x)
    rw [he]
    generalize (∏ t ∈ Finset.range S, (4*(T^[t] x : ℝ)+2)/(4*(T^[t] x : ℝ)+1)) = P at *
    field_simp
    linear_combination (4*(T^[S] x : ℝ)+2) * ih

theorem tail_product {x S : ℕ} (h : T^[S] x = x) :
    (∏ t ∈ Finset.range S, (4*(T^[t] x : ℝ)+2)/(4*(T^[t] x : ℝ)+1)) =
    2^S / (3:ℝ)^oddCount S x := by
  have he := tail_product_arc x S
  rw [h] at he
  apply (eq_div_iff (by positivity : (3:ℝ)^oddCount S x ≠ 0)).mpr
  apply mul_right_cancel₀ (by positivity : (4:ℝ)*x+1 ≠ 0)
  linarith

/-- 以 B 为中心点上限，A 和 C 为两侧上限。相邻两条边的余差强制 B 下调。 -/
theorem tail_neighbor {a x c A B C p q u w : ℝ}
    (ha : a ≤ A) (hx : x ≤ B) (hc : c ≤ C) (hp : 0 ≤ p) (hq : 0 < q)
    (hl : 2*x = p*a+u) (hr : 2*c = q*x+w) :
    max 0 (max ((2*B-p*A-u)/2) (-(2*C-q*B-w)/q)) ≤ B-x := by
  refine max_le (by linarith) (max_le ?_ ?_)
  · linarith [mul_le_mul_of_nonneg_left ha hp]
  · apply (div_le_iff₀ hq).mpr
    linarith

/-- 与最小可行点 A 相比，实际点 X 占用的非负乘积余量。 -/
theorem tail_ratio {A X : ℝ} (ha : 0 ≤ A) (hx : A ≤ X) :
    0 ≤ 2*(X-A)/((4*A+1)*(2*X+1)) ∧
    (4*A+2)/(4*A+1) / ((4*X+2)/(4*X+1)) =
      1 + 2*(X-A)/((4*A+1)*(2*X+1)) := by
  have h : 0 ≤ X := ha.trans hx
  constructor
  · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx)) (by positivity)
  · field_simp
    ring

/-- 所有排序后的位置只能共享一份乘积余量。 -/
theorem tail_slack {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    1 + ∑ i ∈ s, p i ≤ ∏ i ∈ s, (1+p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hn : 0 ≤ ∑ j ∈ s, p j := Finset.sum_nonneg fun j _ => hp j
    nlinarith [mul_nonneg (hp i) hn, mul_le_mul_of_nonneg_left ih (hp i)]

/-- 将带外代价减去同一个乘子乘以所用余量，然后逐项取上界。 -/
theorem tail_dual {ι : Type*} {s : Finset ι} {p cost cap : ι → ℝ}
    {P r : ℝ} (hp : ∀ i, 0 ≤ p i) (hr : 0 ≤ r)
    (hprod : ∏ i ∈ s, (1+p i) = P)
    (hc : ∀ i ∈ s, cost i - r * p i ≤ cap i) :
    ∑ i ∈ s, cost i ≤ r*(P-1) + ∑ i ∈ s, cap i := by
  have h := tail_slack s p hp
  rw [hprod] at h
  have hu := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hu
  linarith [mul_le_mul_of_nonneg_left h hr]

/-- 对数等式保留了乘积的全部信息，故乘子可以取任意符号。 -/
theorem tail_log_dual {ι : Type*} {s : Finset ι} {f cost cap : ι → ℝ}
    {P r : ℝ} (hp : ∀ i ∈ s, 0 < f i) (hprod : ∏ i ∈ s, f i = P)
    (hc : ∀ i ∈ s, cost i - r * Real.log (f i) ≤ cap i) :
    ∑ i ∈ s, cost i ≤ r * Real.log P + ∑ i ∈ s, cap i := by
  have hu := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Real.log_prod
    (fun i hi => (hp i hi).ne'), hprod] at hu
  linarith

/-- 若已知端点在带内，跨界时相差 m 的两个候选中至少一个在带内。 -/
theorem tail_crossing {h m n r : ℤ} (hr : 0 ≤ r) (hm : r ≤ m)
    (hn : 0 ≤ n) (hl : 0 ≤ h) (hu : h < m+n) :
    ((0 ≤ h-r ∧ h-r < m+n) ∨ (0 ≤ h-r+m ∧ h-r+m < m+n)) ∧
    ((0 ≤ h+r ∧ h+r < m+n) ∨ (0 ≤ h+r-m ∧ h+r-m < m+n)) := by
  omega

/-- 宽度恰好为 m 时，给定折回估计即可用完整单位矩阵过秩门槛。 -/
theorem tail_fold_budget {t P mu F : ℝ} (ht : t ≤ 1/110000)
    (hm : mu ≤ 61/50) (hP : 0 ≤ P) (hp : P ≤ mu + 3/2*t)
    (hf : F ≤ P^2) : 9/64 * (F - mu^2) < 3/640000 := by
  have hu : P ≤ mu + 3/220000 := by linarith
  nlinarith [pow_le_pow_left₀ hP hu 2]

/-- 中心带两端各多留一个高度。已代入 m ≥ 1539 及 9^(1/m) ≤ 101/100。 -/
theorem tail_fold_two {t P mu F : ℝ} (ht : t ≤ 1/150000)
    (hm : mu ≤ 61/50) (hP : 0 ≤ P)
    (hp : P ≤ mu + 64/(9*1539^2) + 303/200*t)
    (hf : F ≤ P^2) : 9/64 * (F - mu^2) < 3/640000 := by
  apply tail_fold_budget (t := 1/110000) le_rfl hm hP _ hf
  linarith

/-- 给定互异窗口的码长估计，相位开销不超过 81/8 + (L-32)/16。 -/
theorem tail_floor_of_code {L N r a t : ℝ}
    (hl : 32 ≤ L) (hn : 0 ≤ N) (hN : N ≤ 16*L+12)
    (hr : r ≤ 81/8+(L-32)/16) (ha : a ≤ 1/225)
    (hc : t ≤ 1/256 → L ≤ r + N*(a+1/175+(8+1/175)*t)) :
    1/256 < t := by
  by_contra! ht
  have he : a+1/175+(8+1/175)*t ≤ 1/24 := by linarith
  linarith [hc ht, mul_le_mul_of_nonneg_left he hn]

/-- 给定偏移量的概率编码估计，推出加强的角度下界。码长以比特计。 -/
theorem gibbs_floor_of_code {L N r v F M : ℝ}
    (hl : 32 ≤ L) (hn : 0 ≤ N) (hN : N ≤ 16*L+12)
    (hr : r ≤ 11+(L-32)/16) (hv : M + 64/9*v ≤ F)
    (hc : F ≤ M + 1/900 → L ≤ r + N*((80*v+3/200)/(69/100))) :
    M + 1/900 < F := by
  by_contra! hu
  have he : (80*v+3/200)/(69/100) ≤ 1/25 := by linarith
  linarith [hc hu, mul_le_mul_of_nonneg_left he hn]

/-- 给定奇偶配对恒等式和逐块秩下界，得到全部允许精度下的加权下界。 -/
theorem weighted_rank_floor {ι : Type*} {s : Finset ι} {K N R : ι → ℝ}
    {S F M : ℝ} (hs : 0 < S)
    (he : S^2 * (F-M) = 64/9 * ∑ i ∈ s, K i * N i)
    (hk : ∀ i ∈ s, 0 ≤ K i)
    (hr : ∀ i ∈ s, 45/128 * N i ≤ R i)
    (hf : M + 1/900 < F) :
    45/819200 * S^2 < ∑ i ∈ s, K i * R i := by
  have h : 45/128 * ∑ i ∈ s, K i * N i ≤ ∑ i ∈ s, K i * R i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr i hi) (hk i hi)
  linarith [mul_lt_mul_of_pos_left hf (pow_pos hs 2)]

end G9_4
end
end Collatz
