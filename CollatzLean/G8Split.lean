import CollatzLean.G8

/-! # G8 接合矩阵的四块分解与下取整进位

B = N + H + P + I₊：N 为次对角线 −5 的幂零阵，H + P 为只有第 0 行的秩一阵，
I₊ 为去掉第 0 行的幂等投影。下面 R 行合起来是 J = N + I₊ = I₊(I + N)。

第二部分是纯整数代数：把有理循环点 c/D 写成 q + r/D，相邻两点的下取整之间产生
进位 κ。κ 与余数 r 同奇偶，整圈的进位加权分子恰好是 −r₀。
用 `odd_rotation_iff` 的旋转递推 2c' = 3^b c + bD 代入，即得：
满秩 ⇔ 某个进位为奇数 ⇔ 某处下取整的奇偶与串不符。说明见 G8-split.md。
-/

namespace Collatz.G8.Split
open Polynomial Matrix

/-! ## 矩阵的四块 -/

/-- J = N + I₊：第 0 行为零，第 k+1 行在第 k+1 列为 1、第 k 列为 −5。 -/
def J (R : ℕ) : Matrix (Fin (R+1)) (Fin (R+1)) ℚ :=
  Matrix.of fun i j => Fin.cases 0
    (fun k : Fin R => (if k.succ = j then 1 else 0) - (if k.castSucc = j then 5 else 0)) i

/-- H + P：只有第 0 行，即 F(−2+Z) 的系数。 -/
noncomputable def top (R : ℕ) (F : Polynomial ℤ) : Matrix (Fin (R+1)) (Fin (R+1)) ℚ :=
  Matrix.of fun i j => if i = 0 then ((taylor (-2) F).coeff j.val : ℚ) else 0

theorem B_eq (R : ℕ) (F : Polynomial ℤ) : B R F = J R + top R F := by
  ext i j
  cases i using Fin.cases <;> simp [B, J, top, Fin.succ_ne_zero]

/-- J 的核方向 κ = (1, 5, …, 5^R)，与串无关。 -/
theorem J_mulVec_kappa (R : ℕ) : (J R).mulVec (fun j => (5 : ℚ) ^ j.val) = 0 := by
  ext i
  cases i using Fin.cases with
  | zero => simp [J, Matrix.mulVec, dotProduct]
  | succ k =>
    simp [J, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]
    try ring

/-! ## 下取整进位（整数代数） -/

/-- 一步进位：若 2c' = m·c + b·D，c = qD + r，c' = q'D + r'，
则 κ = 2q' − m q − b 满足 κD = m r − 2 r'。 -/
theorem carry_step {D m b c c' q q' r r' : ℤ}
    (h1 : 2*c' = m*c + b*D) (h2 : c = q*D + r) (h3 : c' = q'*D + r') :
    (2*q' - m*q - b)*D = m*r - 2*r' := by
  linear_combination h1 + m*h2 - 2*h3

/-- 余数都取在 [0, D) 时，进位落在 [−1, m)。 -/
theorem carry_bounds {D m κ r r' : ℤ} (hD : 0 < D) (hm : 0 < m)
    (hr : 0 ≤ r) (hr' : r < D) (hs : 0 ≤ r') (hs' : r' < D)
    (h : κ*D = m*r - 2*r') : -1 ≤ κ ∧ κ < m := by
  constructor
  · by_contra hk
    push_neg at hk
    have : κ*D ≤ -2*D := by nlinarith
    nlinarith [mul_nonneg hm.le hr]
  · by_contra hk
    push_neg at hk
    have : m*D ≤ κ*D := by nlinarith
    nlinarith [mul_pos hm (sub_pos.mpr hr')]

/-- D、m 都为奇数时，进位与当前余数同奇偶。 -/
theorem carry_parity {D m κ r r' : ℤ} (hD : ¬ Even D) (hm : ¬ Even m)
    (h : κ*D = m*r - 2*r') : Even κ ↔ Even r := by
  have he := congrArg Even h
  simpa [Int.even_mul, Int.even_sub, hD, hm] using he

/-- D 为奇数时，余数的奇偶 = 分子奇偶 + 下取整奇偶。 -/
theorem rem_parity {D c q r : ℤ} (hD : ¬ Even D) (h : c = q*D + r) :
    Even r ↔ (Even c ↔ Even q) := by
  rw [show r = c - q*D by linarith, Int.even_sub, Int.even_mul]
  simp [hD]

/-- 进位加权的分子：与 wRem 同一递推，只是权重由 bit (w t) 换成 κ t。 -/
def carryNum (w : ℕ → Bool) (κ : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | t+1 => 3^bit (w t) * carryNum w κ t + 2^t * κ t

theorem carryNum_mul (w : ℕ → Bool) {D : ℤ} {κ r : ℕ → ℤ} (t : ℕ)
    (h : ∀ u < t, κ u * D = 3^bit (w u) * r u - 2 * r (u+1)) :
    carryNum w κ t * D = 3^wOdd w t * r 0 - 2^t * r t := by
  induction t with
  | zero => simp [carryNum, wOdd]
  | succ t ih =>
    rw [carryNum, wOdd]
    linear_combination (3:ℤ)^bit (w t) * ih (fun u hu => h u (by omega)) +
      2^t * h t (by omega)

/-- 整圈闭合时，进位加权分子恰好等于 −r₀。 -/
theorem carryNum_cycle (w : ℕ → Bool) {S : ℕ} {D : ℤ} {κ r : ℕ → ℤ}
    (hD : D = 2^S - 3^wOdd w S) (hD0 : D ≠ 0)
    (h : ∀ t < S, κ t * D = 3^bit (w t) * r t - 2 * r (t+1)) (hS : r S = r 0) :
    carryNum w κ S = -r 0 := by
  have hm := carryNum_mul w S h
  rw [hS] at hm
  have hz : (carryNum w κ S + r 0) * D = 0 := by
    linear_combination hm + r 0 * hD
  rcases mul_eq_zero.mp hz with hz | hz
  · linarith
  · exact absurd hz hD0

/-- 余数全为零时，进位全为零。 -/
theorem carry_zero_of_rem_zero {D : ℤ} {w : ℕ → Bool} {κ r : ℕ → ℤ} (hD0 : D ≠ 0)
    (h : ∀ t, κ t * D = 3^bit (w t) * r t - 2 * r (t+1)) (hr : ∀ t, r t = 0) (t : ℕ) :
    κ t = 0 := by
  have := h t
  rw [hr t, hr (t+1)] at this
  simpa [hD0] using this

theorem carryNum_zero (w : ℕ → Bool) {κ : ℕ → ℤ} (hκ : ∀ t, κ t = 0) (t : ℕ) :
    carryNum w κ t = 0 := by
  induction t with
  | zero => simp [carryNum]
  | succ t ih => simp [carryNum, ih, hκ]

/-- 反过来，整圈上进位全为零时，余数 r₀ 为零：整数循环 ⇔ 没有进位。 -/
theorem rem_zero_of_carry_zero (w : ℕ → Bool) {S : ℕ} {D : ℤ} {κ r : ℕ → ℤ}
    (hD : D = 2^S - 3^wOdd w S) (hD0 : D ≠ 0)
    (h : ∀ t < S, κ t * D = 3^bit (w t) * r t - 2 * r (t+1)) (hS : r S = r 0)
    (hκ : ∀ t, κ t = 0) : r 0 = 0 := by
  have h1 := carryNum_cycle w hD hD0 h hS
  rw [carryNum_zero w hκ] at h1
  linarith

theorem carryNum_neg (w : ℕ → Bool) (κ : ℕ → ℤ) (t : ℕ) :
    carryNum w (fun u => -κ u) t = -carryNum w κ t := by
  induction t with
  | zero => simp [carryNum]
  | succ t ih =>
    simp only [carryNum, ih]
    ring

/-- 数字逐位不减，分子也不减。 -/
theorem carryNum_mono (w : ℕ → Bool) {d d' : ℕ → ℤ} (t : ℕ) (h : ∀ u < t, d u ≤ d' u) :
    carryNum w d t ≤ carryNum w d' t := by
  induction t with
  | zero => simp [carryNum]
  | succ t ih =>
    simp only [carryNum]
    have h1 := ih (fun u hu => h u (by omega))
    have h2 := h t (by omega)
    have p3 : (0:ℤ) ≤ 3^bit (w t) := by positivity
    have p2 : (0:ℤ) ≤ 2^t := by positivity
    linarith [mul_le_mul_of_nonneg_left h1 p3, mul_le_mul_of_nonneg_left h2 p2]

/-! ## 代入真实的旋转 -/

/-- 与 G8.lean 中的私有引理相同：第 i 个旋转的第 j 位。 -/
private theorem rotAt (w : ℕ → Bool) {S : ℕ} (i j : ℕ) (hj : j < S) :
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

/-- 旋转递推 2c_{i+1} = 3^{b_i} c_i + b_i D（整数形式）。 -/
theorem rot_step (w : ℕ → Bool) {S i : ℕ} (hi : i < S) :
    2 * (wRem (rotN w S (i+1)) S : ℤ) =
      3^bit (w i) * (wRem (rotN w S i) S : ℤ) + (bit (w i) : ℤ) * (2^S - 3^wOdd w S) := by
  obtain ⟨n, rfl⟩ : ∃ n, S = n+1 := ⟨S-1, by omega⟩
  have hr := rot_identity (rotN w (n+1) i) n
  rw [wOdd_rotN, rotAt w i 0 (by omega), zero_add, Nat.mod_eq_of_lt hi] at hr
  rw [rotN]
  have hz := congrArg (Nat.cast : ℕ → ℤ) hr
  push_cast at hz
  linear_combination hz

theorem rot_period (w : ℕ → Bool) (S : ℕ) : wRem (rotN w S S) S = wRem w S := by
  have hw : ∀ t < S, rotN w S S t = w t := by
    intro t ht
    rw [rotAt w S t ht, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  exact (w_congr hw).2

/-- D = 2^S − 3^R（整数）。 -/
def Dz (w : ℕ → Bool) (S : ℕ) : ℤ := 2^S - 3^wOdd w S

/-- 第 t 个有理循环点的下取整 q_t。 -/
def flr (w : ℕ → Bool) (S t : ℕ) : ℤ := (wRem (rotN w S t) S : ℤ) / Dz w S

/-- 第 t 个旋转的余数 r_t。 -/
def rmd (w : ℕ → Bool) (S t : ℕ) : ℤ := (wRem (rotN w S t) S : ℤ) % Dz w S

/-- 下取整进位 κ_t = 2q_{t+1} − 3^{b_t} q_t − b_t。 -/
def fcarry (w : ℕ → Bool) (S t : ℕ) : ℤ :=
  2 * flr w S (t+1) - 3^bit (w t) * flr w S t - bit (w t)

theorem fcarry_mul (w : ℕ → Bool) {S t : ℕ} (ht : t < S) :
    fcarry w S t * Dz w S = 3^bit (w t) * rmd w S t - 2 * rmd w S (t+1) := by
  have hs := rot_step w ht
  have e0 := Int.mul_ediv_add_emod (wRem (rotN w S t) S : ℤ) (2^S - 3^wOdd w S)
  have e1 := Int.mul_ediv_add_emod (wRem (rotN w S (t+1)) S : ℤ) (2^S - 3^wOdd w S)
  unfold fcarry flr rmd Dz
  linear_combination 2 * e1 - (3:ℤ)^bit (w t) * e0 + hs

theorem Dz_pos (w : ℕ → Bool) {S : ℕ} (hlt : 3^wOdd w S < 2^S) : 0 < Dz w S := by
  have h : (3:ℤ)^wOdd w S < 2^S := by exact_mod_cast hlt
  unfold Dz
  linarith

theorem Dz_odd (w : ℕ → Bool) {S : ℕ} (hS : 1 ≤ S) : ¬ Even (Dz w S) := by
  rw [Int.not_even_iff_odd]
  unfold Dz
  exact (Even.pow_of_ne_zero even_two (by omega : S ≠ 0) : Even ((2:ℤ)^S)).sub_odd
    ((show Odd (3:ℤ) from ⟨1, by norm_num⟩).pow)

theorem rmd_period (w : ℕ → Bool) (S : ℕ) : rmd w S S = rmd w S 0 := by
  unfold rmd
  rw [rot_period, rotN]

theorem fcarry_ge (w : ℕ → Bool) {S t : ℕ} (hlt : 3^wOdd w S < 2^S) (ht : t < S) :
    -1 ≤ fcarry w S t := by
  have hD := Dz_pos w hlt
  exact (carry_bounds hD (by positivity)
    (Int.emod_nonneg _ hD.ne') (Int.emod_lt_of_pos _ hD)
    (Int.emod_nonneg _ hD.ne') (Int.emod_lt_of_pos _ hD) (fcarry_mul w ht)).1

/-- 进位与余数同奇偶。 -/
theorem fcarry_even_iff (w : ℕ → Bool) {S t : ℕ} (hS : 1 ≤ S) (ht : t < S) :
    Even (fcarry w S t) ↔ Even (rmd w S t) :=
  carry_parity (Dz_odd w hS)
    (Int.not_even_iff_odd.mpr ((show Odd (3:ℤ) from ⟨1, by norm_num⟩).pow))
    (fcarry_mul w ht)

/-- c mod D 等于进位加权分子取负。 -/
theorem carryNum_fcarry (w : ℕ → Bool) {S : ℕ} (hlt : 3^wOdd w S < 2^S) :
    carryNum w (fcarry w S) S = -rmd w S 0 :=
  carryNum_cycle w rfl (Dz_pos w hlt).ne' (fun _ ht => fcarry_mul w ht) (rmd_period w S)

/-- 失配分子上界：r₀ 不超过只在奇数进位处取数字 1 的分子。 -/
theorem rmd_le_mismatch (w : ℕ → Bool) {S : ℕ} (hlt : 3^wOdd w S < 2^S) :
    rmd w S 0 ≤ carryNum w (fun u => if fcarry w S u % 2 = 0 then 0 else 1) S := by
  have key : ∀ u < S, -fcarry w S u ≤ (if fcarry w S u % 2 = 0 then (0:ℤ) else 1) := by
    intro u hu
    have := fcarry_ge w hlt hu
    split_ifs <;> omega
  have hm := carryNum_mono w S (d := fun u => -fcarry w S u)
    (d' := fun u => if fcarry w S u % 2 = 0 then (0:ℤ) else 1) key
  rw [carryNum_neg, carryNum_fcarry w hlt] at hm
  linarith

/-- odd_rotation_iff 的进位形式：满秩 ⇔ 存在奇数进位。 -/
theorem full_iff_odd_carry (w : ℕ → Bool) {S : ℕ} (hS : 1 ≤ S) (hlt : 3^wOdd w S < 2^S) :
    Full w S ↔ ∃ t < S, ¬ Even (fcarry w S t) := by
  rw [odd_rotation_iff w hS hlt]
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  rw [fcarry_even_iff w hS ht, Int.not_even_iff_odd, Int.odd_iff]
  unfold rmd Dz
  rw [show (2:ℤ)^S-3^wOdd w S = ((2^S-3^wOdd w S : ℕ) : ℤ) by
    rw [Nat.cast_sub hlt.le]; push_cast; rfl]
  rw [← Int.natCast_mod]
  generalize wRem (rotN w S t) S % (2^S - 3^wOdd w S) = x
  omega

/-- 奇数步上没有失配时，进位为 2（「加一」）当且仅当 3r ≥ 2D，即小数部分 ≥ 2/3。 -/
theorem carry_two_iff {D κ r r' : ℤ} (hs : 0 ≤ r') (hs' : r' < D)
    (h : κ*D = 3*r - 2*r') (hκ : κ = 0 ∨ κ = 2) : κ = 2 ↔ 2*D ≤ 3*r := by
  rcases hκ with rfl | rfl
  · simp only [show (0:ℤ) ≠ 2 by norm_num, false_iff, not_le]
    linarith
  · simp only [eq_self_iff_true, true_iff]
    linarith

/-- 单失配：若除最后一位外所有进位都是偶数，且不是整数循环，则最后一位的进位必为 −1。 -/
theorem last_carry_of_single (w : ℕ → Bool) {S : ℕ} (hS : 1 ≤ S) (hlt : 3^wOdd w S < 2^S)
    (hev : ∀ u, u + 1 < S → Even (fcarry w S u)) (hr : rmd w S 0 ≠ 0) :
    fcarry w S (S-1) = -1 := by
  obtain ⟨n, rfl⟩ : ∃ n, S = n+1 := ⟨S-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hc := carryNum_fcarry w hlt
  rw [carryNum] at hc
  have hX : 0 ≤ carryNum w (fcarry w (n+1)) n := by
    have hm := carryNum_mono w n (d := fun _ => (0:ℤ)) (d' := fcarry w (n+1))
      (fun u hu => by
        have h1 := fcarry_ge w hlt (show u < n+1 by omega)
        have h2 := Int.even_iff.mp (hev u (by omega))
        omega)
    rwa [carryNum_zero w (κ := fun _ => (0:ℤ)) (fun _ => rfl)] at hm
  have hpos : 0 < rmd w (n+1) 0 :=
    lt_of_le_of_ne (Int.emod_nonneg _ (Dz_pos w hlt).ne') (Ne.symm hr)
  have hge := fcarry_ge w hlt (show n < n+1 by omega)
  have p3 : (0:ℤ) ≤ 3^bit (w n) := by positivity
  have p2 : (0:ℤ) < 2^n := by positivity
  have hneg : fcarry w (n+1) n < 0 := by
    by_contra hk
    push_neg at hk
    nlinarith [mul_nonneg p3 hX, mul_nonneg p2.le hk]
  omega

/-! ## 影子引理 -/

/-- 沿串 w 强制走：y ↦ (3^b y + b)/2，不看 y 的奇偶。 -/
noncomputable def forced (w : ℕ → Bool) (y : ℚ) : ℕ → ℚ
  | 0 => y
  | t+1 => (3^bit (w t) * forced w y t + bit (w t)) / 2

/-- 同一串上的两条强制轨道，差按 3^{o_t}/2^t 缩放。 -/
theorem forced_sub (w : ℕ → Bool) (x y : ℚ) (t : ℕ) :
    forced w x t - forced w y t = 3^wOdd w t / 2^t * (x - y) := by
  induction t with
  | zero => simp [forced, wOdd]
  | succ t ih =>
    rw [forced, forced, wOdd]
    linear_combination (3:ℚ)^bit (w t) / 2 * ih

/-- 影子：若 a 比 b 大出的量小于 b 离下一个整数的距离，则下取整相同。 -/
theorem floor_shadow {a b : ℚ} (h0 : 0 ≤ a - b) (h1 : a - b < 1 - Int.fract b) :
    ⌊a⌋ = ⌊b⌋ := by
  rw [Int.floor_eq_iff]
  unfold Int.fract at h1
  constructor <;> linarith [Int.floor_le b]

/-- 强制轨道的闭式：forced w y t = (3^{o_t} y + c_t) / 2^t。 -/
theorem forced_eq (w : ℕ → Bool) (y : ℚ) (t : ℕ) :
    forced w y t = (3^wOdd w t * y + wRem w t) / 2^t := by
  induction t with
  | zero => simp [forced, wOdd, wRem]
  | succ t ih =>
    rw [forced, ih, wOdd, wRem]
    push_cast
    field_simp
    ring

/-- 有理循环的起点是强制轨道的不动点。 -/
theorem forced_cycle (w : ℕ → Bool) (S : ℕ) (hD : (2:ℚ)^S - 3^wOdd w S ≠ 0) :
    forced w ((wRem w S : ℚ) / (2^S - 3^wOdd w S)) S = (wRem w S : ℚ) / (2^S - 3^wOdd w S) := by
  rw [forced_eq]
  field_simp
  ring

theorem forced_congr (w v : ℕ → Bool) (y : ℚ) (t : ℕ) (h : ∀ u < t, w u = v u) :
    forced w y t = forced v y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [forced, forced, ih (fun u hu => h u (by omega)), h t (by omega)]

theorem forced_append (w : ℕ → Bool) (y : ℚ) (a n : ℕ) :
    forced w y (a + n) = forced (fun t => w (a + t)) (forced w y a) n := by
  induction n with
  | zero => simp [forced]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [forced, ih]

/-- 平凡循环的尾巴 0101…（偶数步、奇数步交替）。 -/
def tw : ℕ → Bool := fun t => decide (t % 2 = 1)

/-- 每走一圈平凡循环，与 2 的偏差乘 3/4。 -/
theorem forced_tail (y : ℚ) (k : ℕ) : forced tw y (2*k) = 2 + (3/4)^k * (y - 2) := by
  induction k with
  | zero => simp [forced]
  | succ k ih =>
    have h0 : tw (2*k) = false := by
      unfold tw
      simp only [decide_eq_false_iff_not]
      omega
    have h1 : tw (2*k+1) = true := by
      unfold tw
      simp only [decide_eq_true_eq]
      omega
    rw [show 2*(k+1) = 2*k+1+1 by ring, forced, forced, ih, h0, h1,
      show bit true = 1 from rfl, show bit false = 0 from rfl]
    push_cast
    ring

/-- 头部 h（前 S0 位）后接尾巴 (01)^k。 -/
def cat (h : ℕ → Bool) (S0 : ℕ) : ℕ → Bool := fun t => if t < S0 then h t else tw (t - S0)

theorem forced_cat (h : ℕ → Bool) (S0 k : ℕ) (y : ℚ) :
    forced (cat h S0) y (S0 + 2*k) = 2 + (3/4)^k * (forced h y S0 - 2) := by
  have hc : forced (cat h S0) y S0 = forced h y S0 :=
    forced_congr _ _ _ _ (fun u hu => by simp [cat, hu])
  have hs : (fun t => cat h S0 (S0 + t)) = tw := by
    funext t
    simp [cat]
  rw [forced_append, hc, hs, forced_tail]

/-- 影子引理的闭合方程：ε = x₀ − 2 满足 ε = (3/4)^k (a + β ε)，
其中 a = y_{S0} − 2 是从 2 出发的强制轨道的偏差，β = 3^{R0}/2^{S0}。 -/
theorem shadow_eps (h : ℕ → Bool) (S0 k : ℕ) (x : ℚ)
    (hx : forced (cat h S0) x (S0 + 2*k) = x) :
    x - 2 = (3/4)^k * ((forced h 2 S0 - 2) + 3^wOdd h S0 / 2^S0 * (x - 2)) := by
  rw [forced_cat] at hx
  have hs := forced_sub h x 2 S0
  linear_combination (3/4:ℚ)^k * hs - hx

/-- 显式衰减：当 (3/4)^k β ≤ 1/2 时，0 ≤ ε ≤ 2 (3/4)^k a。 -/
theorem shadow_eps_bound (h : ℕ → Bool) (S0 k : ℕ) (x : ℚ)
    (hx : forced (cat h S0) x (S0 + 2*k) = x) (ha : 0 ≤ forced h 2 S0 - 2)
    (hb : (3/4:ℚ)^k * (3^wOdd h S0 / 2^S0) ≤ 1/2) :
    0 ≤ x - 2 ∧ x - 2 ≤ 2 * (3/4)^k * (forced h 2 S0 - 2) := by
  have e := shadow_eps h S0 k x hx
  have hl : 0 ≤ (3/4:ℚ)^k := by positivity
  have hla := mul_nonneg hl ha
  have hpos : 0 ≤ x - 2 := by nlinarith
  refine ⟨hpos, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hb hpos]

/-- 代入真实的有理循环起点 c/D。 -/
theorem shadow_eps_cycle (h : ℕ → Bool) (S0 k : ℕ)
    (hD : (2:ℚ)^(S0+2*k) - 3^wOdd (cat h S0) (S0+2*k) ≠ 0) :
    (wRem (cat h S0) (S0+2*k) : ℚ) / (2^(S0+2*k) - 3^wOdd (cat h S0) (S0+2*k)) - 2 =
      (3/4)^k * ((forced h 2 S0 - 2) + 3^wOdd h S0 / 2^S0 *
        ((wRem (cat h S0) (S0+2*k) : ℚ) / (2^(S0+2*k) - 3^wOdd (cat h S0) (S0+2*k)) - 2)) :=
  shadow_eps h S0 k _ (forced_cycle _ _ hD)

/-! ## W 族：c mod D = 3^{R−3} -/

theorem wOdd_append (w : ℕ → Bool) (a n : ℕ) :
    wOdd w (a + n) = wOdd w a + wOdd (fun t => w (a + t)) n := by
  induction n with
  | zero => simp [wOdd]
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [wOdd, ih]
    omega

theorem wOdd_tw (k : ℕ) : wOdd tw (2*k) = k := by
  induction k with
  | zero => simp [wOdd]
  | succ k ih =>
    have h0 : tw (2*k) = false := by
      unfold tw
      simp only [decide_eq_false_iff_not]
      omega
    have h1 : tw (2*k+1) = true := by
      unfold tw
      simp only [decide_eq_true_eq]
      omega
    rw [show 2*(k+1) = 2*k+1+1 by ring, wOdd, wOdd, ih, h0, h1]
    simp [bit]

theorem wOdd_cat (h : ℕ → Bool) (S0 k : ℕ) : wOdd (cat h S0) (S0 + 2*k) = wOdd h S0 + k := by
  have hs : (fun t => cat h S0 (S0 + t)) = tw := by
    funext t
    simp [cat]
  have hc := (w_congr (w := cat h S0) (v := h) (N := S0) (fun u hu => by simp [cat, hu])).1
  rw [wOdd_append, hs, wOdd_tw, hc]

/-- W 的头部：下取整轨道 2 3 5 9 14 7 11 17 26 13 20 10 5 8 4，第 0 位失配。 -/
def Wh (t : ℕ) : Bool := (4847 : ℕ).testBit t

theorem Wh_odd : wOdd Wh 15 = 9 := by decide +kernel

theorem Wh_rem : wRem Wh 15 = 26899 := by decide +kernel

/-- 从 2 出发沿 W 的头部强制走，终点是 2 + 3^6/2^15。 -/
theorem forced_Wh : forced Wh 2 15 = 2 + 729/32768 := by
  rw [forced_eq, Wh_odd, Wh_rem]
  norm_num

theorem W_wOdd (k : ℕ) : wOdd (cat Wh 15) (15 + 2*k) = 9 + k := by
  rw [wOdd_cat, Wh_odd]

/-- W_k 的分子：c = 2D + 3^{R−3}，其中 S = 15 + 2k，R = 9 + k。 -/
theorem W_rem_q (k : ℕ) :
    (wRem (cat Wh 15) (15 + 2*k) : ℚ) = 2 * ((2:ℚ)^(15+2*k) - 3^(9+k)) + 3^(6+k) := by
  have hA : (3:ℚ)^(9+k) = 19683 * 3^k := by rw [pow_add]; norm_num
  have hB : (2:ℚ)^(15+2*k) = 32768 * 4^k := by rw [pow_add, pow_mul]; norm_num
  have h6 : (3:ℚ)^(6+k) = 729 * 3^k := by rw [pow_add]; norm_num
  have hLB : (3/4:ℚ)^k * 4^k = 3^k := by rw [← mul_pow]; norm_num
  have h34 : (3:ℚ)^k ≤ 4^k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h3 : (0:ℚ) < 3^k := by positivity
  have hDpos : (0:ℚ) < 32768 * 4^k - 19683 * 3^k := by linarith
  have e := shadow_eps_cycle Wh 15 k (by rw [W_wOdd, hA, hB]; exact hDpos.ne')
  rw [W_wOdd, Wh_odd, forced_Wh, hA, hB] at e
  rw [hA, hB, h6]
  set X := (wRem (cat Wh 15) (15 + 2*k) : ℚ) / (32768 * 4^k - 19683 * 3^k) with hXdef
  have hX : X * (32768 * 4^k - 19683 * 3^k) = (wRem (cat Wh 15) (15 + 2*k) : ℚ) :=
    div_mul_cancel₀ _ hDpos.ne'
  linear_combination (-1:ℚ) * hX + 32768 * 4^k * e + (729 + 19683 * (X - 2)) * hLB

/-- W_k 的余数：c mod D = 3^{R−3}（对所有 k）。 -/
theorem W_rem_mod (k : ℕ) :
    wRem (cat Wh 15) (15 + 2*k) % (2^(15+2*k) - 3^(9+k)) = 3^(6+k) := by
  have h34 := Nat.pow_le_pow_left (show 3 ≤ 4 by norm_num) k
  have h4 : 0 < 4^k := by positivity
  have hA : 3^(9+k) = 19683 * 3^k := by rw [pow_add]; norm_num
  have hB : 2^(15+2*k) = 32768 * 4^k := by rw [pow_add, pow_mul]; norm_num
  have h6 : 3^(6+k) = 729 * 3^k := by rw [pow_add]; norm_num
  have hlt : 3^(9+k) < 2^(15+2*k) := by rw [hA, hB]; omega
  have hsmall : 3^(6+k) < 2^(15+2*k) - 3^(9+k) := by rw [hA, hB, h6]; omega
  have hN : wRem (cat Wh 15) (15 + 2*k) = 3^(6+k) + (2^(15+2*k) - 3^(9+k)) * 2 := by
    have hq : ((wRem (cat Wh 15) (15 + 2*k) : ℕ) : ℚ) =
        ((3^(6+k) + (2^(15+2*k) - 3^(9+k)) * 2 : ℕ) : ℚ) := by
      rw [W_rem_q]
      push_cast [Nat.cast_sub hlt.le]
      ring
    exact_mod_cast hq
  rw [hN, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]

/-! ## 一般整数循环的影子引理 -/

/-- 周期为 SC 的串，平移 SC 的倍数不变。 -/
theorem per_shift (c : ℕ → Bool) (SC : ℕ) (hper : ∀ t, c (t + SC) = c t) (k t : ℕ) :
    c (SC*k + t) = c t := by
  induction k with
  | zero => simp
  | succ k ih => rw [show SC*(k+1) + t = (SC*k + t) + SC by ring, hper, ih]

/-- 绕整数循环 C（串 c，长 SC，经过 n）走 k 圈，与 n 的偏差乘 λ^k，λ = 3^{R_C}/2^{S_C}。 -/
theorem forced_cycle_iter (c : ℕ → Bool) (SC : ℕ) (hper : ∀ t, c (t + SC) = c t)
    (n : ℚ) (hn : forced c n SC = n) (δ : ℚ) (k : ℕ) :
    forced c (n + δ) (SC*k) = n + (3^wOdd c SC / 2^SC)^k * δ := by
  induction k with
  | zero => simp [forced]
  | succ k ih =>
    have hs : (fun t => c (SC*k + t)) = c := by
      funext t
      exact per_shift c SC hper k t
    rw [show SC*(k+1) = SC*k + SC by ring, forced_append, hs, ih]
    have hd := forced_sub c (n + (3^wOdd c SC / 2^SC)^k * δ) n SC
    rw [hn] at hd
    linear_combination hd

/-- 头部 h（前 S0 位）后接循环串 c。 -/
def catC (h c : ℕ → Bool) (S0 : ℕ) : ℕ → Bool := fun t => if t < S0 then h t else c (t - S0)

theorem forced_catC (h c : ℕ → Bool) (S0 SC : ℕ) (hper : ∀ t, c (t + SC) = c t)
    (n : ℚ) (hn : forced c n SC = n) (y : ℚ) (k : ℕ) :
    forced (catC h c S0) y (S0 + SC*k) =
      n + (3^wOdd c SC / 2^SC)^k * (forced h y S0 - n) := by
  have hc : forced (catC h c S0) y S0 = forced h y S0 :=
    forced_congr _ _ _ _ (fun u hu => by simp [catC, hu])
  have hs : (fun t => catC h c S0 (S0 + t)) = c := by
    funext t
    simp [catC]
  rw [forced_append, hc, hs]
  have := forced_cycle_iter c SC hper n hn (forced h y S0 - n) k
  rw [show n + (forced h y S0 - n) = forced h y S0 by ring] at this
  exact this

/-- 一般循环的闭合方程：ε = x₀ − n 满足 ε = λ^k (a + β ε)，a = y_{S0} − n。 -/
theorem shadow_eps_C (h c : ℕ → Bool) (S0 SC : ℕ) (hper : ∀ t, c (t + SC) = c t)
    (n : ℚ) (hn : forced c n SC = n) (k : ℕ) (x : ℚ)
    (hx : forced (catC h c S0) x (S0 + SC*k) = x) :
    x - n = (3^wOdd c SC / 2^SC)^k *
      ((forced h n S0 - n) + 3^wOdd h S0 / 2^S0 * (x - n)) := by
  rw [forced_catC h c S0 SC hper n hn] at hx
  have hs := forced_sub h x n S0
  linear_combination (3^wOdd c SC / 2^SC : ℚ)^k * hs - hx

/-- 显式衰减：λ^k β ≤ 1/2 且 a ≥ 0 时，0 ≤ ε ≤ 2 λ^k a。 -/
theorem shadow_eps_C_bound (h c : ℕ → Bool) (S0 SC : ℕ) (hper : ∀ t, c (t + SC) = c t)
    (n : ℚ) (hn : forced c n SC = n) (k : ℕ) (x : ℚ)
    (hx : forced (catC h c S0) x (S0 + SC*k) = x) (ha : 0 ≤ forced h n S0 - n)
    (hb : (3^wOdd c SC / 2^SC : ℚ)^k * (3^wOdd h S0 / 2^S0) ≤ 1/2) :
    0 ≤ x - n ∧ x - n ≤ 2 * (3^wOdd c SC / 2^SC : ℚ)^k * (forced h n S0 - n) := by
  have e := shadow_eps_C h c S0 SC hper n hn k x hx
  have hl : 0 ≤ (3^wOdd c SC / 2^SC : ℚ)^k := by positivity
  have hla := mul_nonneg hl ha
  have hpos : 0 ≤ x - n := by nlinarith
  refine ⟨hpos, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hb hpos]

/-- 尾巴上的下取整：沿 C 走时，偏差 δ 被放大 3^{o_t}/2^t 倍；只要放大后仍小于 1，
下取整就与 C 上的整数点相同。 -/
theorem tail_floor (c : ℕ → Bool) (n δ : ℚ) (t : ℕ) (hδ : 0 ≤ δ)
    (hint : (⌊forced c n t⌋ : ℚ) = forced c n t)
    (hsmall : 3^wOdd c t / 2^t * δ < 1) :
    ⌊forced c (n + δ) t⌋ = ⌊forced c n t⌋ := by
  apply floor_shadow
  · rw [forced_sub, show n + δ - n = δ by ring]
    exact mul_nonneg (by positivity) hδ
  · rw [forced_sub, show n + δ - n = δ by ring]
    unfold Int.fract
    rw [hint, sub_self, sub_zero]
    exact hsmall

end Collatz.G8.Split
