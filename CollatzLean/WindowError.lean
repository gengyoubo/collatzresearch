import CollatzLean.ShortCycleWindows

/-! # G6 的窗口误差整除形式 -/

namespace Collatz

/-- 窗口解码状态在单步仿射公式中的有符号误差，尚未除去 2^L。 -/
private def windowStepNumerator (S L : ℕ) (w : ℕ → Bool) (i : ℕ) : ℤ :=
  (3 : ℤ) ^ bit (w (i % S)) * cyclicWindowResidue S w i L + bit (w (i % S)) -
    2 * cyclicWindowResidue S w (i + 1) L

/-- 单步误差 eᵢ，将有符号仿射误差除去公共因子 2^L。 -/
def windowStepError (S L : ℕ) (w : ℕ → Bool) (i : ℕ) : ℤ :=
  windowStepNumerator S L w i / (2 : ℤ) ^ L

private theorem windowStepNumerator_eq {S L : ℕ} {w : ℕ → Bool} (i : ℕ) (hL : 0 < L) :
    windowStepNumerator S L w i =
      2 * ((T (cyclicWindowResidue S w i L) : ℤ) - cyclicWindowResidue S w (i + 1) L) := by
  have hbit := cyclicWindowResidue_parity S w i L 0 hL
  rw [Function.iterate_zero_apply, Nat.add_zero] at hbit
  have ht :
      (2 : ℤ) * (T (cyclicWindowResidue S w i L) : ℤ) =
        3 ^ bit (w (i % S)) * cyclicWindowResidue S w i L + bit (w (i % S)) := by
    exact_mod_cast (show 2 * T (cyclicWindowResidue S w i L) =
      3 ^ bit (w (i % S)) * cyclicWindowResidue S w i L + bit (w (i % S)) by
        rw [two_mul_T, hbit])
  unfold windowStepNumerator
  linarith only [ht]

private theorem windowStepNumerator_dvd (S L : ℕ) (w : ℕ → Bool) (i : ℕ) :
    (2 : ℤ) ^ L ∣ windowStepNumerator S L w i := by
  cases L with
  | zero => simp
  | succ L =>
    rw [windowStepNumerator_eq i (Nat.succ_pos L)]
    have hsame (t : ℕ) (ht : t < L) :
        T^[t] (T (cyclicWindowResidue S w i (L + 1))) % 2 =
          T^[t] (cyclicWindowResidue S w (i + 1) (L + 1)) % 2 := by
      rw [← Function.iterate_succ_apply,
        cyclicWindowResidue_parity S w i (L + 1) (t + 1) (by omega),
        cyclicWindowResidue_parity S w (i + 1) (L + 1) t (by omega),
        show i + (t + 1) = i + 1 + t by omega]
    obtain ⟨z, hz⟩ := two_pow_dvd_of_same hsame
    exact ⟨z, by rw [hz, pow_succ]; ring⟩

private theorem windowStepError_mul (S L : ℕ) (w : ℕ → Bool) (i : ℕ) :
    (2 : ℤ) ^ L * windowStepError S L w i = windowStepNumerator S L w i := by
  rw [windowStepError, mul_comm, Int.ediv_mul_cancel (windowStepNumerator_dvd S L w i)]

/-- 清除单步窗口误差的分母，得到原仿射递推的误差。 -/
theorem windowStepError_affine (S L : ℕ) (w : ℕ → Bool) (i : ℕ) :
    (2 : ℤ) ^ L * windowStepError S L w i =
      (3 : ℤ) ^ bit (w (i % S)) * cyclicWindowResidue S w i L + bit (w (i % S)) -
        2 * cyclicWindowResidue S w (i + 1) L :=
  windowStepError_mul S L w i

theorem cyclicWindowResidue_start_mod (S L : ℕ) (w : ℕ → Bool) (i : ℕ) :
    cyclicWindowResidue S w (i % S) L = cyclicWindowResidue S w i L := by
  apply terras_injective (cyclicWindowResidue_lt ..) (cyclicWindowResidue_lt ..)
  intro t ht
  rw [cyclicWindowResidue_parity _ _ _ _ _ ht, cyclicWindowResidue_parity _ _ _ _ _ ht,
    Nat.mod_add_mod]

/-- 窗口长为正时，eᵢ = 0 恰好表示这一条整数边满足 T。 -/
theorem windowStepError_eq_zero_iff {S L : ℕ} {w : ℕ → Bool} (i : ℕ) (hL : 0 < L) :
    windowStepError S L w i = 0 ↔
      T (cyclicWindowResidue S w i L) = cyclicWindowResidue S w ((i + 1) % S) L := by
  rw [cyclicWindowResidue_start_mod]
  have h := windowStepError_mul S L w i
  rw [windowStepNumerator_eq i hL] at h
  have hp : (2 : ℤ) ^ L ≠ 0 := by positivity
  constructor
  · intro hz
    rw [hz, mul_zero] at h
    omega
  · intro he
    rw [he, sub_self, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hp

/-- 按原仿射递推累积前 k 条边的误差。k = S 时得到整圈误差 E_L。 -/
def windowErrorPrefix (S L : ℕ) (w : ℕ → Bool) : ℕ → ℤ
  | 0 => 0
  | k + 1 => 3 ^ bit (w (k % S)) * windowErrorPrefix S L w k +
      2 ^ k * windowStepError S L w k

private theorem windowErrorPrefix_identity (S L : ℕ) (w : ℕ → Bool) (k : ℕ) (hk : k ≤ S) :
    (3 : ℤ) ^ wOdd w k * cyclicWindowResidue S w 0 L + wRem w k =
      2 ^ k * cyclicWindowResidue S w k L + 2 ^ L * windowErrorPrefix S L w k := by
  induction k with
  | zero => simp [wOdd, wRem, windowErrorPrefix]
  | succ k ih =>
    have hkS : k < S := by omega
    have hstep := (windowStepError_mul S L w k).symm
    unfold windowStepNumerator at hstep
    rw [Nat.mod_eq_of_lt hkS] at hstep
    rw [wOdd, pow_add, wRem, windowErrorPrefix, Nat.mod_eq_of_lt hkS, pow_succ]
    push_cast
    linear_combination (3 : ℤ) ^ bit (w k) * ih hkS.le + (2 : ℤ) ^ k * hstep

/-- 整圈误差 E_L。 -/
def windowError (S L : ℕ) (w : ℕ → Bool) : ℤ := windowErrorPrefix S L w S

/-- 整圈仿射常数分解为 D a₀ + 2^L E_L。 -/
theorem wRem_eq_wD_mul_windowResidue_add_windowError (S L : ℕ) (w : ℕ → Bool) :
    (wRem w S : ℤ) =
      wD w S * cyclicWindowResidue S w 0 L + (2 : ℤ) ^ L * windowError S L w := by
  have ha : cyclicWindowResidue S w S L = cyclicWindowResidue S w 0 L := by
    simpa only [Nat.mod_self] using (cyclicWindowResidue_start_mod S L w S).symm
  have h := windowErrorPrefix_identity S L w S le_rfl
  rw [ha] at h
  unfold wD windowError
  linear_combination h

private theorem wD_coprime_two_pow {S L : ℕ} {w : ℕ → Bool} (hS : 1 ≤ S) :
    IsCoprime (wD w S) ((2 : ℤ) ^ L) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0)
  exact (D_coprime_two k (wOdd w (k + 1))).pow_right

private theorem dvd_windowError_iff_of_dvd_wD {S L : ℕ} {w : ℕ → Bool} {d : ℤ}
    (hS : 1 ≤ S) (hd : d ∣ wD w S) :
    d ∣ windowError S L w ↔ d ∣ (wRem w S : ℤ) := by
  have ha : d ∣ wD w S * (cyclicWindowResidue S w 0 L : ℤ) := dvd_mul_of_dvd_left hd _
  have hcop : IsCoprime d ((2 : ℤ) ^ L) :=
    IsCoprime.of_isCoprime_of_dvd_left (wD_coprime_two_pow hS) hd
  rw [wRem_eq_wD_mul_windowResidue_add_windowError]
  constructor
  · intro he
    exact dvd_add ha (dvd_mul_of_dvd_right he _)
  · intro hc
    apply hcop.dvd_of_dvd_mul_left
    simpa only [add_sub_cancel_left] using dvd_sub hc ha

/-- 因为 D 与 2 互素，D 整除整圈误差当且仅当 D 整除原仿射常数。 -/
theorem wD_dvd_windowError_iff {S L : ℕ} {w : ℕ → Bool} (hS : 1 ≤ S) :
    wD w S ∣ windowError S L w ↔ wD w S ∣ (wRem w S : ℤ) :=
  dvd_windowError_iff_of_dvd_wD hS dvd_rfl

/-- 将仿射常数换成任意窗口长度的误差，保持与 D 的最大公约数。 -/
theorem windowError_gcd_eq {S L : ℕ} {w : ℕ → Bool} (hS : 1 ≤ S) :
    Int.gcd (windowError S L w) (wD w S) = wG w S := by
  unfold wG
  apply Nat.dvd_antisymm
  · have hd := Int.gcd_dvd_right (windowError S L w) (wD w S)
    exact Int.dvd_gcd ((dvd_windowError_iff_of_dvd_wD hS hd).mp (Int.gcd_dvd_left _ _)) hd
  · have hd := Int.gcd_dvd_right (wRem w S : ℤ) (wD w S)
    exact Int.dvd_gcd ((dvd_windowError_iff_of_dvd_wD hS hd).mpr (Int.gcd_dvd_left _ _)) hd

private theorem wD_eq_natCast_sub {S : ℕ} {w : ℕ → Bool} (hD : 3 ^ wOdd w S < 2 ^ S) :
    wD w S = ((2 ^ S - 3 ^ wOdd w S : ℕ) : ℤ) := by
  rw [Int.natCast_sub hD.le]
  simp [wD]

/-- 将有符号误差的整除条件接回 G6 的自然数分母和分子。 -/
theorem windowError_dvd_iff {S L : ℕ} {w : ℕ → Bool} (hS : 1 ≤ S)
    (hD : 3 ^ wOdd w S < 2 ^ S) :
    wD w S ∣ windowError S L w ↔ (2 ^ S - 3 ^ wOdd w S) ∣ wRem w S := by
  rw [wD_dvd_windowError_iff hS]
  rw [wD_eq_natCast_sub hD]
  exact Int.natCast_dvd_natCast

/-- 将 G6 的整除前提改为 D ∣ E_L，保留原结论。 -/
def G6WindowError (L : ℕ) : Prop :=
  ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → 3 ^ wOdd w S < 2 ^ S →
    wD w S ∣ windowError S L w → wRem w S / (2 ^ S - 3 ^ wOdd w S) ≤ 2

/-- 对任意固定 L，误差整除形式与 G6 等价。 -/
theorem g6_iff_windowError (L : ℕ) : G6 ↔ G6WindowError L := by
  constructor
  · intro h w S hS hD he
    exact h w S hS hD ((windowError_dvd_iff hS hD).mp he)
  · intro h w S hS hD hc
    exact h w S hS hD ((windowError_dvd_iff hS hD).mpr hc)

/-- 零长度窗口的解码状态为零，所以初始误差就是原仿射常数。 -/
theorem windowError_zero_length (S : ℕ) (w : ℕ → Bool) :
    windowError S 0 w = (wRem w S : ℤ) := by
  simpa [cyclicWindowResidue] using
    (wRem_eq_wD_mul_windowResidue_add_windowError S 0 w).symm

/-- 窗口从 L 位延伸到 L+1 位时补上的二进制位。 -/
def windowLiftBit (S L : ℕ) (w : ℕ → Bool) : ℕ :=
  if T^[L] (cyclicWindowResidue S w 0 L) % 2 = bit (w (L % S)) then 0 else 1

private theorem cyclicWindowResidue_succ_eq_lift (S L : ℕ) (w : ℕ → Bool) :
    cyclicWindowResidue S w 0 (L + 1) =
      cyclicWindowResidue S w 0 L + 2 ^ L * windowLiftBit S L w := by
  simp only [cyclicWindowResidue, windowLiftBit, Nat.zero_add]
  split <;> simp

/-- 延长一位时，E_L 等于两倍的下一项加上 D 乘新补上的位。 -/
theorem windowError_succ (S L : ℕ) (w : ℕ → Bool) :
    windowError S L w = 2 * windowError S (L + 1) w + wD w S * windowLiftBit S L w := by
  have h := wRem_eq_wD_mul_windowResidue_add_windowError S L w
  have hnext := wRem_eq_wD_mul_windowResidue_add_windowError S (L + 1) w
  rw [cyclicWindowResidue_succ_eq_lift, pow_succ] at hnext
  push_cast at hnext
  have hz : (2 : ℤ) ^ L * (windowError S L w -
      (2 * windowError S (L + 1) w + wD w S * windowLiftBit S L w)) = 0 := by
    linear_combination hnext - h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by positivity))

/-- D 为奇数，新补上的位可由当前误差的奇偶性直接读取。 -/
theorem windowLiftBit_eq_emod {S L : ℕ} {w : ℕ → Bool} (hS : 1 ≤ S) :
    (windowLiftBit S L w : ℤ) = windowError S L w % 2 := by
  have hD : wD w S % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (wD w S) with hd | hd
    · have hdvd : (2 : ℤ) ∣ wD w S := Int.dvd_iff_emod_eq_zero.mpr hd
      have hcop : IsCoprime (2 : ℤ) 2 := IsCoprime.of_isCoprime_of_dvd_left
        (by simpa only [pow_one] using (wD_coprime_two_pow (w := w) (L := 1) hS)) hdvd
      exact ((by decide : Int.gcd 2 2 ≠ 1) (Int.isCoprime_iff_gcd_eq_one.mp hcop)).elim
    · exact hd
  have hb : (windowLiftBit S L w : ℤ) % 2 = windowLiftBit S L w := by
    unfold windowLiftBit
    split <;> norm_num
  conv_rhs => rw [windowError_succ S L w, Int.add_emod, Int.mul_emod, Int.mul_emod (wD w S)]
  simp [hD, hb]

/-- 从当前误差和 D 直接计算下一项，无需重新解码窗口。 -/
theorem windowError_succ_eq_ediv {S L : ℕ} {w : ℕ → Bool} (hS : 1 ≤ S) :
    windowError S (L + 1) w =
      (windowError S L w - wD w S * (windowError S L w % 2)) / 2 := by
  rw [← windowLiftBit_eq_emod hS, windowError_succ S L w]
  simp

/-- 只用整数 D 和当前误差计算下一项。 -/
def windowErrorNext (D E : ℤ) : ℤ := (E - D * (E % 2)) / 2

/-- 从 c 开始迭代整数递推，与直接解码窗口得到的误差相同。 -/
theorem windowError_eq_iterate {S : ℕ} {w : ℕ → Bool} (hS : 1 ≤ S) (L : ℕ) :
    windowError S L w = (windowErrorNext (wD w S))^[L] (wRem w S : ℤ) := by
  induction L with
  | zero => exact windowError_zero_length S w
  | succ L ih =>
    rw [Function.iterate_succ_apply', ← ih, windowError_succ_eq_ediv hS]
    rfl

/-- 零是误差递推的不动点。 -/
theorem windowError_succ_eq_zero_of_eq_zero {S L : ℕ} {w : ℕ → Bool} (hS : 1 ≤ S)
    (h : windowError S L w = 0) : windowError S (L + 1) w = 0 := by
  rw [windowError_succ_eq_ediv hS, h]
  simp

/-- 用 0 ≤ a₀ ≤ 2^L−1 给出误差的精确整数区间。 -/
theorem windowError_bounds {S L : ℕ} {w : ℕ → Bool} (hD : 0 ≤ wD w S) :
    (wRem w S : ℤ) - wD w S * ((2 : ℤ) ^ L - 1) ≤ (2 : ℤ) ^ L * windowError S L w ∧
    (2 : ℤ) ^ L * windowError S L w ≤ (wRem w S : ℤ) := by
  have ha : (cyclicWindowResidue S w 0 L : ℤ) < (2 : ℤ) ^ L := by
    exact_mod_cast cyclicWindowResidue_lt S w 0 L
  have htop := mul_le_mul_of_nonneg_left (show
    (cyclicWindowResidue S w 0 L : ℤ) ≤ (2 : ℤ) ^ L - 1 by omega) hD
  have hbase : 0 ≤ wD w S * (cyclicWindowResidue S w 0 L : ℤ) := by positivity
  have h := wRem_eq_wD_mul_windowResidue_add_windowError S L w
  constructor <;> linarith only [htop, hbase, h]

private theorem neg_wD_lt_windowError {S L : ℕ} {w : ℕ → Bool} (hD : 0 < wD w S) :
    -wD w S < windowError S L w := by
  have hlo := (windowError_bounds (L := L) hD.le).1
  have hc : (0 : ℤ) ≤ wRem w S := by positivity
  apply (mul_lt_mul_iff_left₀ (show (0 : ℤ) < (2 : ℤ) ^ L by positivity)).mp
  linarith only [hlo, hc, hD]

/-- 当 2^L 超过 c 后，误差被限制在有限个整数 (−D, 0] 中。 -/
theorem windowError_mem_Ioc_of_pow_gt_wRem {S L : ℕ} {w : ℕ → Bool} (hD : 0 < wD w S)
    (hpow : (wRem w S : ℤ) < (2 : ℤ) ^ L) :
    windowError S L w ∈ Set.Ioc (-wD w S) 0 := by
  refine ⟨neg_wD_lt_windowError hD, ?_⟩
  have hhi := (windowError_bounds (L := L) hD.le).2.trans_lt hpow
  have hlt : windowError S L w < 1 := by
    apply (mul_lt_mul_iff_left₀ (show (0 : ℤ) < (2 : ℤ) ^ L by positivity)).mp
    rw [one_mul, mul_comm]
    exact hhi
  omega

/-- 若 c < D·2^L，误差落在 (−D,D)，此时零误差与 D ∣ c 等价。 -/
theorem windowError_eq_zero_iff_of_height_bound {S L : ℕ} {w : ℕ → Bool}
    (hS : 1 ≤ S) (hD : 0 < wD w S) (hheight : (wRem w S : ℤ) < wD w S * (2 : ℤ) ^ L) :
    windowError S L w = 0 ↔ wD w S ∣ (wRem w S : ℤ) := by
  rw [← wD_dvd_windowError_iff hS]
  constructor
  · rintro hz
    rw [hz]
    exact dvd_zero _
  · intro hd
    have hhi := (windowError_bounds (L := L) hD.le).2
    have hp : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
    have h₁ : -wD w S < windowError S L w := neg_wD_lt_windowError hD
    have h₂ : windowError S L w < wD w S := by
      apply (mul_lt_mul_iff_left₀ hp).mp
      linarith only [hhi, hheight]
    exact Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr ⟨h₁, h₂⟩)

private theorem wD_pos_of_pow_lt {S : ℕ} {w : ℕ → Bool} (hD : 3 ^ wOdd w S < 2 ^ S) :
    0 < wD w S := by
  unfold wD
  exact sub_pos.mpr (by exact_mod_cast hD)

/-- 整数性等价于误差递推最终到达零。 -/
theorem exists_windowError_eq_zero_iff {S : ℕ} {w : ℕ → Bool}
    (hS : 1 ≤ S) (hD : 3 ^ wOdd w S < 2 ^ S) :
    (∃ L, windowError S L w = 0) ↔ (2 ^ S - 3 ^ wOdd w S) ∣ wRem w S := by
  constructor
  · rintro ⟨L, hz⟩
    apply (windowError_dvd_iff (L := L) hS hD).mp
    rw [hz]
    exact dvd_zero _
  · intro hc
    let L := Nat.log 2 (wRem w S) + 1
    have hpos := wD_pos_of_pow_lt hD
    have hpow : (wRem w S : ℤ) < (2 : ℤ) ^ L := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (wRem w S)
    have hle : (2 : ℤ) ^ L ≤ wD w S * (2 : ℤ) ^ L := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1 : ℤ) ≤ wD w S by omega) (by positivity : 0 ≤ (2 : ℤ) ^ L)
    refine ⟨L, (windowError_eq_zero_iff_of_height_bound hS hpos (hpow.trans_le hle)).mpr ?_⟩
    rw [wD_eq_natCast_sub hD]
    exact Int.natCast_dvd_natCast.mpr hc

/-- 误差归零时，当前窗口解码的整数就是 c/D。 -/
theorem windowResidue_eq_quotient_of_windowError_eq_zero {S L : ℕ} {w : ℕ → Bool}
    (hD : 3 ^ wOdd w S < 2 ^ S) (hz : windowError S L w = 0) :
    cyclicWindowResidue S w 0 L = wRem w S / (2 ^ S - 3 ^ wOdd w S) := by
  have h := wRem_eq_wD_mul_windowResidue_add_windowError S L w
  rw [hz, mul_zero, add_zero, wD_eq_natCast_sub hD, ← Int.natCast_mul] at h
  have hn : wRem w S = (2 ^ S - 3 ^ wOdd w S) * cyclicWindowResidue S w 0 L := by
    exact_mod_cast h
  rw [hn, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hD)]

/-- G6 的零误差形式。 -/
def G6WindowErrorZero : Prop :=
  ∀ (w : ℕ → Bool) (S L : ℕ), 1 ≤ S → 3 ^ wOdd w S < 2 ^ S →
    windowError S L w = 0 → cyclicWindowResidue S w 0 L ≤ 2

/-- 原 G6 等价于误差递推一旦到达零，解出的整数至多为 2。 -/
theorem g6_iff_windowError_zero : G6 ↔ G6WindowErrorZero := by
  constructor
  · intro h w S L hS hD hz
    rw [windowResidue_eq_quotient_of_windowError_eq_zero hD hz]
    exact h w S hS hD ((exists_windowError_eq_zero_iff hS hD).mp ⟨L, hz⟩)
  · intro h w S hS hD hc
    obtain ⟨L, hz⟩ := (exists_windowError_eq_zero_iff hS hD).mpr hc
    rw [← windowResidue_eq_quotient_of_windowError_eq_zero hD hz]
    exact h w S L hS hD hz

end Collatz
