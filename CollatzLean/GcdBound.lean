import CollatzLean.AffineGcd

/-!
# G6.E：G(w) = gcd(c, D) 的上界判据

记 k = n + 1，D = 2ᵏ − 3ʲ，G(w) = gcd(c, D)，cᵢ = 串旋转 i 次后的常数项。

* `G_rotN`：G 在任意次旋转下不变（由 `G_rot` 迭代）。
* `G_dvd_rotN`：G 整除每一个旋转余项 cᵢ。
* 相邻交换后两个 G 互素。若交换后的串也是原串的旋转，则 G = 1。
* `G_le_of_pair`（**G ≤ E**）：若 cᵢ − cⱼ = 2ᵃ3ᵇ·z（z ≠ 0），则 G ≤ |z|。
  也就是说，G 不超过任意一个差去掉 2、3 因子后的值，所以 G(w) ≤ E(w)。
* `not_cycle_of_pair`（**E 判据**）：若还有 |z| < D，则 D ∤ c，这个串不是整数循环。
* `G_le_of_combo` / `not_cycle_of_combo`：把差换成任意整数组合 Σ λᵢcᵢ，结论相同（组合判据）。
* `den_rotN`：有理循环点 cᵢ/D 约分后的分母 q 在旋转下不变（「p 在动，q 不动」）。
* `den_eq`：q = |D| / G；`den_eq_one_iff`：q = 1 ⇔ D ∣ c。
-/

namespace Collatz

/-- D = 2ᵏ − 3ʲ。 -/
def wD (w : ℕ → Bool) (k : ℕ) : ℤ := 2 ^ k - 3 ^ wOdd w k

/-- G(w) = gcd(c, D)。 -/
def wG (w : ℕ → Bool) (k : ℕ) : ℕ := Int.gcd (wRem w k) (wD w k)

/-- 长度 k 的串旋转 i 次。 -/
def rotN (w : ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool
  | 0 => w
  | i + 1 => rotW (rotN w k i) k

theorem wOdd_rotN (w : ℕ → Bool) (n i : ℕ) :
    wOdd (rotN w (n + 1) i) (n + 1) = wOdd w (n + 1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [rotN, wOdd_rot, ih]

theorem wD_rotN (w : ℕ → Bool) (n i : ℕ) : wD (rotN w (n + 1) i) (n + 1) = wD w (n + 1) := by
  unfold wD; rw [wOdd_rotN]

/-- G 在任意次旋转下不变。 -/
theorem G_rotN (w : ℕ → Bool) (n i : ℕ) :
    Int.gcd (wRem (rotN w (n + 1) i) (n + 1)) (wD w (n + 1)) = wG w (n + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := G_rot (rotN w (n + 1) i) n
    rw [wOdd_rotN] at h
    unfold wD at ih ⊢
    rw [rotN, h, ih]

/-- G 整除每一个旋转余项 cᵢ。 -/
theorem G_dvd_rotN (w : ℕ → Bool) (n i : ℕ) :
    (wG w (n + 1) : ℤ) ∣ (wRem (rotN w (n + 1) i) (n + 1) : ℤ) := by
  rw [← G_rotN w n i]
  exact Int.gcd_dvd_left _ _

theorem G_dvd_D (w : ℕ → Bool) (k : ℕ) : (wG w k : ℤ) ∣ wD w k := Int.gcd_dvd_right _ _

/-- j ≥ 1 时 G 与 2ᵃ3ᵇ 互素（因为 G ∣ D，而 D 与 6 互素）。 -/
theorem G_coprime (w : ℕ → Bool) (n a b : ℕ) (hj : 1 ≤ wOdd w (n + 1)) :
    IsCoprime (wG w (n + 1) : ℤ) ((2 : ℤ) ^ a * 3 ^ b) := by
  have hD2 : IsCoprime (wD w (n + 1)) 2 := D_coprime_two n (wOdd w (n + 1))
  obtain ⟨m, hm⟩ : ∃ m, wOdd w (n + 1) = m + 1 := ⟨wOdd w (n + 1) - 1, by omega⟩
  have hD3 : IsCoprime (wD w (n + 1)) 3 := by
    unfold wD; rw [hm]; exact D_coprime_three _ _
  exact IsCoprime.of_isCoprime_of_dvd_left (hD2.pow_right.mul_right hD3.pow_right)
    (G_dvd_D w (n + 1))

/-- 把相邻两位 10 换成 01 保持 D 不变，且 D 与两个常数项之差互素。 -/
theorem gcd_D_wRem_adjacent_swap (pre suf : ℕ → Bool) (m n : ℕ) :
    let k := m + 2 + n
    let w10 := appendW (m + 2) (appendW m pre (fun i => decide (i = 0))) suf
    let w01 := appendW (m + 2) (appendW m pre (fun i => decide (i = 1))) suf
    wD w01 k = wD w10 k ∧ Int.gcd (wD w10 k) ((wRem w01 k : ℤ) - wRem w10 k) = 1 := by
  dsimp only
  have hOdd (mid : ℕ → Bool) (hmid : wOdd mid 2 = 1) :
      wOdd (appendW (m + 2) (appendW m pre mid) suf) (m + 2 + n) =
        wOdd pre m + wOdd suf n + 1 := by
    simp only [wOdd_append, hmid]
    omega
  have hOdd10 := hOdd (fun i => decide (i = 0)) (by decide)
  have hOdd01 := hOdd (fun i => decide (i = 1)) (by decide)
  constructor
  · simp only [wD, hOdd01, hOdd10]
  · rw [wRem_adjacent_swap, ← Int.isCoprime_iff_gcd_eq_one, wD, hOdd10]
    have h2 : IsCoprime ((2 : ℤ) ^ (m + 2 + n) - 3 ^ (wOdd pre m + wOdd suf n + 1)) 2 := by
      rw [show m + 2 + n = (m + 1 + n) + 1 by omega]
      exact D_coprime_two _ _
    exact h2.pow_right.mul_right (D_coprime_three _ _).pow_right

/-- 相邻两位 10 换成 01 后，两个串的 G 互素。 -/
theorem G_coprime_adjacent_swap (pre suf : ℕ → Bool) (m n : ℕ) :
    let k := m + 2 + n
    let w10 := appendW (m + 2) (appendW m pre (fun i => decide (i = 0))) suf
    let w01 := appendW (m + 2) (appendW m pre (fun i => decide (i = 1))) suf
    Nat.gcd (wG w10 k) (wG w01 k) = 1 := by
  intro k w10 w01
  have hSwap : wD w01 k = wD w10 k ∧ Int.gcd (wD w10 k) ((wRem w01 k : ℤ) - wRem w10 k) = 1 :=
    gcd_D_wRem_adjacent_swap pre suf m n
  obtain ⟨hD, hCoprime⟩ := hSwap
  let g := Nat.gcd (wG w10 k) (wG w01 k)
  have h10 : (g : ℤ) ∣ (wG w10 k : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_left (wG w10 k) (wG w01 k)
  have h01 : (g : ℤ) ∣ (wG w01 k : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_right (wG w10 k) (wG w01 k)
  have hd : (g : ℤ) ∣ wD w10 k := h10.trans (G_dvd_D w10 k)
  have hc10 : (g : ℤ) ∣ (wRem w10 k : ℤ) := h10.trans (Int.gcd_dvd_left _ _)
  have hc01 : (g : ℤ) ∣ (wRem w01 k : ℤ) := h01.trans (Int.gcd_dvd_left _ _)
  apply Nat.dvd_one.mp
  change g ∣ 1
  rw [← hCoprime]
  exact_mod_cast Int.dvd_gcd hd (dvd_sub hc01 hc10)

/-- 若相邻交换前后的任一个串满足 D ∣ c，则另一个串的 G 为 1。 -/
theorem swap_of_integer_G_one (pre suf : ℕ → Bool) (m n : ℕ) :
    let k := m + 2 + n
    let w10 := appendW (m + 2) (appendW m pre (fun i => decide (i = 0))) suf
    let w01 := appendW (m + 2) (appendW m pre (fun i => decide (i = 1))) suf
    (wD w10 k ∣ (wRem w10 k : ℤ) → wG w01 k = 1) ∧
      (wD w01 k ∣ (wRem w01 k : ℤ) → wG w10 k = 1) := by
  intro k w10 w01
  have hD : wD w01 k = wD w10 k := (gcd_D_wRem_adjacent_swap pre suf m n).1
  have hG : Nat.gcd (wG w10 k) (wG w01 k) = 1 := G_coprime_adjacent_swap pre suf m n
  have hDvd (w : ℕ → Bool) : wG w k ∣ (wD w k).natAbs := Nat.gcd_dvd_right _ _
  constructor
  · intro h
    have hFull : wG w10 k = (wD w10 k).natAbs := Int.gcd_eq_natAbs_right h
    have hSmall : wG w01 k ∣ wG w10 k := by rw [hFull, ← hD]; exact hDvd w01
    simpa only [Nat.gcd_eq_right hSmall] using hG
  · intro h
    have hFull : wG w01 k = (wD w01 k).natAbs := Int.gcd_eq_natAbs_right h
    have hSmall : wG w10 k ∣ wG w01 k := by rw [hFull, hD]; exact hDvd w10
    simpa only [Nat.gcd_eq_left hSmall] using hG

/-- 若一次相邻交换得到的串也是原串的旋转，则 G = 1。 -/
theorem G_eq_one_of_adjacent_swap_rot (pre suf : ℕ → Bool) (m n i : ℕ) :
    let k := m + 2 + n
    let w10 := appendW (m + 2) (appendW m pre (fun j => decide (j = 0))) suf
    let w01 := appendW (m + 2) (appendW m pre (fun j => decide (j = 1))) suf
    (∀ t < k, rotN w10 k i t = w01 t) → wG w10 k = 1 := by
  intro k w10 w01 hrot
  have hk : k = (m + 1 + n) + 1 := by
    dsimp only [k]
    omega
  have hGrot : wG (rotN w10 k i) k = wG w10 k := by
    rw [hk]
    unfold wG
    rw [wD_rotN]
    exact G_rotN _ _ _
  have hGsame : wG (rotN w10 k i) k = wG w01 k := by
    obtain ⟨hj, hc⟩ := w_congr hrot
    simp only [wG, wD, hj, hc]
  have heq : wG w01 k = wG w10 k := hGsame.symm.trans hGrot
  have hgcd : Nat.gcd (wG w10 k) (wG w01 k) = 1 := G_coprime_adjacent_swap pre suf m n
  simpa only [heq, Nat.gcd_self] using hgcd

/-- 抽象引理：G ∣ 2ᵃ3ᵇz，z ≠ 0 ⇒ G ≤ |z|。 -/
theorem G_le_of_dvd {w : ℕ → Bool} {n a b : ℕ} {z : ℤ} (hj : 1 ≤ wOdd w (n + 1))
    (hdvd : (wG w (n + 1) : ℤ) ∣ 2 ^ a * 3 ^ b * z) (hz0 : z ≠ 0) :
    (wG w (n + 1) : ℤ) ≤ |z| :=
  Int.le_of_dvd (abs_pos.mpr hz0)
    ((dvd_abs _ _).mpr ((G_coprime w n a b hj).dvd_of_dvd_mul_left hdvd))

/-- 若 G ≤ |z| < D，则 D ∤ c。 -/
theorem not_dvd_of_G_lt {w : ℕ → Bool} {k : ℕ} {z : ℤ} (hle : (wG w k : ℤ) ≤ |z|)
    (hlt : |z| < wD w k) : ¬ wD w k ∣ (wRem w k : ℤ) := by
  intro hdvd
  have hpos : 0 ≤ wD w k := le_trans (abs_nonneg _) hlt.le
  have hG : (wG w k : ℤ) = wD w k := by
    unfold wG; rw [Int.gcd_eq_natAbs_right hdvd, Int.natAbs_of_nonneg hpos]
  omega

/-- **G ≤ E**：若 cᵢ − cⱼ = 2ᵃ3ᵇ·z（z ≠ 0），则 G(w) ≤ |z|。 -/
theorem G_le_of_pair (w : ℕ → Bool) (n : ℕ) (hj : 1 ≤ wOdd w (n + 1)) (i j a b : ℕ) (z : ℤ)
    (hz : (wRem (rotN w (n + 1) i) (n + 1) : ℤ) - wRem (rotN w (n + 1) j) (n + 1) =
      2 ^ a * 3 ^ b * z) (hz0 : z ≠ 0) :
    (wG w (n + 1) : ℤ) ≤ |z| :=
  G_le_of_dvd hj (hz ▸ dvd_sub (G_dvd_rotN w n i) (G_dvd_rotN w n j)) hz0

/-- **E 判据**：若某两个旋转余项之差去掉 2、3 因子后，绝对值小于 D（且不为 0），
则 D ∤ c，这个串不是整数循环。 -/
theorem not_cycle_of_pair (w : ℕ → Bool) (n : ℕ) (hj : 1 ≤ wOdd w (n + 1)) (i j a b : ℕ)
    (z : ℤ) (hz : (wRem (rotN w (n + 1) i) (n + 1) : ℤ) - wRem (rotN w (n + 1) j) (n + 1) =
      2 ^ a * 3 ^ b * z) (hz0 : z ≠ 0) (hlt : |z| < wD w (n + 1)) :
    ¬ wD w (n + 1) ∣ (wRem w (n + 1) : ℤ) :=
  not_dvd_of_G_lt (G_le_of_pair w n hj i j a b z hz hz0) hlt

/-- **组合版**：若 Σ λᵢcᵢ = 2ᵃ3ᵇ·z（z ≠ 0），则 G(w) ≤ |z|。 -/
theorem G_le_of_combo (w : ℕ → Bool) (n : ℕ) (hj : 1 ≤ wOdd w (n + 1)) (lam : ℕ → ℤ)
    (N a b : ℕ) (z : ℤ)
    (hz : ∑ i ∈ Finset.range N, lam i * (wRem (rotN w (n + 1) i) (n + 1) : ℤ) =
      2 ^ a * 3 ^ b * z) (hz0 : z ≠ 0) :
    (wG w (n + 1) : ℤ) ≤ |z| :=
  G_le_of_dvd hj (hz ▸ Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (G_dvd_rotN w n i) _) hz0

/-- **组合判据**：若 Σ λᵢcᵢ = 2ᵃ3ᵇ·z，0 < |z| < D，则 D ∤ c。 -/
theorem not_cycle_of_combo (w : ℕ → Bool) (n : ℕ) (hj : 1 ≤ wOdd w (n + 1)) (lam : ℕ → ℤ)
    (N a b : ℕ) (z : ℤ)
    (hz : ∑ i ∈ Finset.range N, lam i * (wRem (rotN w (n + 1) i) (n + 1) : ℤ) =
      2 ^ a * 3 ^ b * z) (hz0 : z ≠ 0) (hlt : |z| < wD w (n + 1)) :
    ¬ wD w (n + 1) ∣ (wRem w (n + 1) : ℤ) :=
  not_dvd_of_G_lt (G_le_of_combo w n hj lam N a b z hz hz0) hlt

/-! ## 分母 q 不变 -/

/-- 有理数 c/D 约分后的分母 = |D| / gcd(c, D)。 -/
theorem den_div_int (c D : ℤ) (hD : D ≠ 0) : ((c : ℚ) / D).den = D.natAbs / Int.gcd c D := by
  rw [Rat.intCast_div_eq_divInt, Rat.den_divInt, ite_eq_right hD, Int.gcd_comm]

/-- q = |D| / G。 -/
theorem den_eq (w : ℕ → Bool) (k : ℕ) (hD : wD w k ≠ 0) :
    (((wRem w k : ℤ) : ℚ) / wD w k).den = (wD w k).natAbs / wG w k :=
  den_div_int _ _ hD

/-- **q 在旋转下不变**：循环上每个有理点 cᵢ/D 的分母都相同（只有分子在动）。 -/
theorem den_rotN (w : ℕ → Bool) (n i : ℕ) :
    (((wRem (rotN w (n + 1) i) (n + 1) : ℤ) : ℚ) / wD w (n + 1)).den =
      (((wRem w (n + 1) : ℤ) : ℚ) / wD w (n + 1)).den := by
  by_cases hD : wD w (n + 1) = 0
  · simp [hD]
  · rw [den_div_int _ _ hD, den_div_int _ _ hD, G_rotN]; rfl

/-- q = 1 ⇔ D ∣ c（整数循环）。 -/
theorem den_eq_one_iff (w : ℕ → Bool) (k : ℕ) (hD : wD w k ≠ 0) :
    (((wRem w k : ℤ) : ℚ) / wD w k).den = 1 ↔ wD w k ∣ (wRem w k : ℤ) :=
  Rat.den_div_intCast_eq_one_iff _ _ hD

end Collatz
