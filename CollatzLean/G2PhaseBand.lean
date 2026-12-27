import CollatzLean.G2Reduction

/-!
# G2.2′ 的逐相位区间与模提升

只用前缀奇步数和小整数半径构造区间。若模数足够大，每条边的模等式
自动成为整数等式。对任意模数，缺少可行相位都是严格的排除证书。
-/

namespace Collatz.G2Height

/-- 前缀校正 wRem w i / 2^i 的逐步向上取整界。 -/
def radius (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => (3^bit (w i) * radius w i + bit (w i) + 1) / 2

theorem radius_step (w : ℕ → Bool) (i : ℕ) :
    3^bit (w i) * radius w i + bit (w i) ≤ 2 * radius w (i+1) := by
  rw [radius]
  omega

theorem rem_le_radius (w : ℕ → Bool) (i : ℕ) :
    wRem w i ≤ 2^i * radius w i := by
  induction i with
  | zero => simp [wRem]
  | succ i ih =>
    rw [wRem, pow_succ]
    have h := Nat.mul_le_mul_left (3^bit (w i)) ih
    have k := Nat.mul_le_mul_left (2^i) (radius_step w i)
    linarith only [h,k]

/-- 3^a n / 2^i ≤ y ≤ 3^a n / 2^i + radius w i。 -/
def Band (w : ℕ → Bool) (n i y : ℕ) : Prop :=
  3^wOdd w i * n ≤ 2^i * y ∧
  2^i * y ≤ 3^wOdd w i * n + 2^i * radius w i

/-- 各点可选整数代表，相邻只要求模 M 的同余，固定起终点 n。 -/
def Fits (w : ℕ → Bool) (S n M : ℕ) : Prop :=
  ∃ x : ℕ → ℕ, x 0 = n ∧ x S = n ∧ (∀ i ≤ S, Band w n i (x i)) ∧
    ∀ i < S, 2*x (i+1) ≡ 3^bit (w i) * x i + bit (w i) [MOD M]

/-- 无论模数大小，闭合解都通过筛选。 -/
theorem fits_of_closed {w : ℕ → Bool} {S n : ℕ} (M : ℕ)
    (hd : 3^wOdd w S < 2^S) (hc : wRem w S = (2^S - 3^wOdd w S)*n) :
    Fits w S n M := by
  have he : wAff w n S = 2^S*n := by
    unfold wAff
    rw [hc, ← Nat.add_mul, Nat.add_sub_cancel' hd.le]
  have hv : 2^S ∣ wAff w n S := ⟨n, he⟩
  refine ⟨fun i => T^[i] n, rfl, ?_, ?_, ?_⟩
  · dsimp only
    rw [wAff_orbit hv S le_rfl, he, Nat.mul_div_cancel_left _ (by positivity)]
  · intro i hi
    have hi' : 2^i * T^[i] n = wAff w n i := by
      rw [wAff_orbit hv i hi, Nat.mul_div_cancel' (wAff_dvd hv i hi)]
    unfold Band
    rw [hi', wAff]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (rem_le_radius w i) _⟩
  · intro i hi
    dsimp only
    rw [Function.iterate_succ_apply', two_mul_T, wAff_parity hv i hi]

private theorem eq_of_close {x y M : ℕ} (h : x ≡ y [MOD M])
    (h1 : x < y+M) (h2 : y < x+M) : x = y := by
  have aux {a b : ℕ} (he : a ≡ b [MOD M]) (hab : a < b+M) : a ≤ b := by
    by_contra! hb
    have hd : M ∣ a-b := (Nat.modEq_iff_dvd' hb.le).mp he.symm
    have := Nat.le_of_dvd (by omega : 0 < a-b) hd
    omega
  exact le_antisymm (aux h h1) (aux h.symm h2)

/-- 两个预测值 2y、3^bit x + bit 在同一宽度小于 M 的区间中。 -/
theorem lift_edge {w : ℕ → Bool} {n i x y M : ℕ}
    (hx : Band w n i x) (hy : Band w n (i+1) y)
    (hm : 2 * radius w (i+1) < M)
    (he : 2*y ≡ 3^bit (w i) * x + bit (w i) [MOD M]) :
    2*y = 3^bit (w i) * x + bit (w i) := by
  obtain ⟨xl, xu⟩ := hx
  obtain ⟨yl, yu⟩ := hy
  rw [wOdd, pow_add 3, pow_succ 2 i] at yl yu
  have h₁ := Nat.mul_le_mul_left (3^bit (w i)) xl
  have h₂ := Nat.mul_le_mul_left (3^bit (w i)) xu
  have h₃ := Nat.mul_le_mul_left (2^i) (radius_step w i)
  have h₄ := Nat.mul_lt_mul_of_pos_left hm (by positivity : 0 < 2^i)
  have h₅ := Nat.zero_le (2^i * bit (w i))
  apply eq_of_close he
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^i))
    linarith only [yu,h₁,h₄,h₅]
  · apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2^i))
    linarith only [yl,h₂,h₃,h₄]

theorem closed_of_fits {w : ℕ → Bool} {S n M : ℕ}
    (hm : ∀ i < S, 2 * radius w (i+1) < M) (hf : Fits w S n M) :
    wRem w S = (2^S - 3^wOdd w S)*n := by
  obtain ⟨x, h0, hs, hb, he⟩ := hf
  have ha (i : ℕ) (hi : i ≤ S) : wAff w n i = 2^i * x i := by
    induction i with
    | zero => simp [wAff_zero,h0]
    | succ i ih =>
      have ht := lift_edge (hb i (by omega)) (hb (i+1) hi) (hm i hi) (he i hi)
      rw [wAff_succ, ih (by omega), pow_succ 2, mul_assoc (2^i) 2, ht]
      ring
  have hh := ha S le_rfl
  rw [hs,wAff] at hh
  rw [Nat.sub_mul]
  omega

theorem fits_iff_closed {w : ℕ → Bool} {S n M : ℕ}
    (hd : 3^wOdd w S < 2^S) (hm : ∀ i < S, 2 * radius w (i+1) < M) :
    Fits w S n M ↔ wRem w S = (2^S - 3^wOdd w S)*n :=
  ⟨closed_of_fits hm, fits_of_closed M hd⟩

/-- 模数可按字选取。排除方向无需假设模数超过半径。 -/
def PhaseExclusion : Prop :=
  ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S → Anchor w S →
    3^wOdd w S < 2^S → Large S (wOdd w S) →
    ∀ n : ℕ, Candidate w S n → ∃ f h : ℕ, 0 < f ∧ 0 < h ∧ ¬ Fits w S n (2^f * 3^h)

theorem phaseExclusion_iff : PhaseExclusion ↔ G22' := by
  constructor
  · intro h w S hs hw ha hd hl n hn hc
    obtain ⟨f,k,_,_,hnf⟩ := h w S hs hw ha hd hl n hn
    exact hnf (fits_of_closed _ hd hc)
  · intro h w S hs hw ha hd hl n hn
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.range S)
      (fun i => 2 * radius w (i+1)) ⟨0,Finset.mem_range.mpr hs⟩
    let k := 2 * radius w (j+1) + 1
    refine ⟨Nat.clog 2 k + 1,1,by omega,by decide,?_⟩
    intro hf
    apply h w S hs hw ha hd hl n hn
    apply closed_of_fits _ hf
    intro i hi
    have h1 : 2 * radius w (i+1) ≤ 2 * radius w (j+1) :=
      hj i (Finset.mem_range.mpr hi)
    have h2 : k ≤ 2^(Nat.clog 2 k) := Nat.le_pow_clog (by decide) _
    rw [pow_succ 2, pow_one]
    unfold k at h2 ⊢
    omega

theorem G2_iff_phaseExclusion_and_G24 : G2 ↔ PhaseExclusion ∧ G24 3 := by
  rw [phaseExclusion_iff, G2_iff_G22'_and_G24]

/-- 确定性证书只需少数切口。Walk 由真正的闭合解产生。 -/
def Walk (w : ℕ → Bool) (S : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ i < S, 2*x (i+1) = 3^bit (w i) * x i + bit (w i)

theorem walk_of_closed {w : ℕ → Bool} {S n : ℕ} (hd : 3^wOdd w S < 2^S)
    (hc : wRem w S = (2^S - 3^wOdd w S)*n) :
    ∃ x, x 0 = n ∧ x S = n ∧ Walk w S x := by
  have hv : 2^S ∣ wAff w n S :=
    ⟨n, by unfold wAff; rw [hc, ← Nat.add_mul, Nat.add_sub_cancel' hd.le]⟩
  have hq : wRem w S / (2^S - 3^wOdd w S) = n := by
    rw [hc, Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hd)]
  have hp := (boehm_sontacchi hd ⟨n,hc⟩).1
  rw [hq] at hp
  refine ⟨fun i => T^[i] n, rfl, hp, ?_⟩
  intro i hi
  dsimp only
  rw [Function.iterate_succ_apply', two_mul_T, wAff_parity hv i hi]

def segment (w : ℕ → Bool) (i : ℕ) : ℕ → Bool := fun k => w (i+k)

theorem Walk.arc {w : ℕ → Bool} {S : ℕ} {x : ℕ → ℕ} (h : Walk w S x)
    (i l : ℕ) (hl : i+l ≤ S) :
    2^l * x (i+l) = 3^wOdd (segment w i) l * x i + wRem (segment w i) l := by
  induction l with
  | zero => simp [wOdd,wRem]
  | succ l ih =>
    rw [pow_succ 2, mul_assoc, ← Nat.add_assoc, h (i+l) (by omega), wOdd, wRem, pow_add 3]
    unfold segment at *
    rw [mul_add, mul_left_comm (2^l) _ (x (i+l)), ih (by omega)]
    ring

/-- 一段长度和奇步数给出单侧丢番图约束，无需计算该段常数项。 -/
theorem Walk.lower {w : ℕ → Bool} {S : ℕ} {x : ℕ → ℕ} (h : Walk w S x)
    (i l : ℕ) (hl : i+l ≤ S) : 3^wOdd (segment w i) l * x i ≤ 2^l * x (i+l) := by
  rw [h.arc i l hl]
  exact Nat.le_add_right _ _

/-- 短过去段的 3 进同余。 -/
theorem Walk.past {w : ℕ → Bool} {S : ℕ} {x : ℕ → ℕ} (h : Walk w S x)
    (i l : ℕ) (hl : i+l ≤ S) :
    2^l * x (i+l) ≡ wRem (segment w i) l [MOD 3^wOdd (segment w i) l] := by
  rw [h.arc i l hl]
  exact Nat.ModEq.modulus_mul_add

/-- 短未来段的 2 进同余。 -/
theorem Walk.future {w : ℕ → Bool} {S : ℕ} {x : ℕ → ℕ} (h : Walk w S x)
    (i l : ℕ) (hl : i+l ≤ S) : 2^l ∣ wAff (segment w i) (x i) l :=
  ⟨x (i+l), (h.arc i l hl).symm⟩

end Collatz.G2Height
