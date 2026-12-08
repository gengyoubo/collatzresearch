import CollatzLean.SignedSum
import CollatzLean.AlgebraBridge

/-!
# 块分解与 N_w = Σ 2^{j+G_j}·3^{R−G_j}

把奇偶串按偶数步分块：w = 0 1^{g₀} 0 1^{g₁} … 0 1^{g_{k−1}}。
记 G_j = g₀ + … + g_{j−1}（`gPre g j`），第 j 个偶数步的位置 j + G_j（`bPos g j`），
R = G_k，S = k + G_k = `bPos g k`。定义

  N_w = Σ_{j<k} 2^{j+G_j}·3^{R−G_j}（`Nw g k`）。

* `evenSum_block`（任意串）：末尾接一个块 0 1^g，偶数位和 P ↦ 3^g·(P + 2^S)。
* `blockWord_sums`：块串的偶数位和就是 N_w，奇数步数是 R。
* `Nw_eq_wRem_add_wD`：**N_w = c + D**（c = 常数项，D = 2^S − 3^R）。
* `cycle_Nw`：若 n 的轨道按块串走且 T^S(n) = n，则 **D·(n + 1) = N_w**（文档里的 D·z₀ = N_w）。
* 性质：
  - `Nw_succ`：N_{k+1} = 3^{g_k}·(N_k + 2^{k+G_k})（每加一块的递推，即 z ↦ r(z + 1)）。
  - `Nw_odd`：k ≥ 1 时 N_w 是奇数（只有 j = 0 项是奇数）。
  - `pow_le_Nw`、`Nw_add_le`：3^R ≤ N_w ≤ 3^R·(2^k − 1)。
  - `Nw_rot`、`Nw_rot_int`：块旋转 **2^{g₀+1}·N_{w′} = 3^{g₀}·(N_w + D)**，w′ 把第一块移到末尾。
  - `Nw_cast_theta`、`dvd_Nw_iff`：在任何 x^R = 2、x^S = 3 的环中
    N_w = Σ_j x^{R(j+G_j) + S(R−G_j)}；结合代数桥梁，D ∣ N_w ⇔ ℤ/D 中 Σ_j t^{RS + e_j} = 0，
    e_j = R·j − k·G_j。
-/

namespace Collatz

/-! ## 记号 -/

/-- G_j = g₀ + … + g_{j−1}。 -/
def gPre (g : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, g i

/-- 第 j 个偶数步的位置 j + G_j。 -/
def bPos (g : ℕ → ℕ) (j : ℕ) : ℕ := j + gPre g j

open Classical in
/-- 块串 0 1^{g₀} 0 1^{g₁} …：位置 t 是偶数步（false）当且仅当 t 是某个 `bPos g j`。 -/
noncomputable def blockWord (g : ℕ → ℕ) (t : ℕ) : Bool :=
  if ∃ j, bPos g j = t then false else true

/-- N_w = Σ_{j<k} 2^{j+G_j}·3^{R−G_j}，R = G_k。 -/
def Nw (g : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, 2 ^ bPos g j * 3 ^ (gPre g k - gPre g j)

theorem gPre_succ (g : ℕ → ℕ) (j : ℕ) : gPre g (j + 1) = gPre g j + g j :=
  Finset.sum_range_succ _ _

theorem gPre_mono (g : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : gPre g i ≤ gPre g j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem bPos_succ (g : ℕ → ℕ) (j : ℕ) : bPos g (j + 1) = bPos g j + 1 + g j := by
  unfold bPos
  rw [gPre_succ]
  omega

theorem bPos_strictMono (g : ℕ → ℕ) : StrictMono (bPos g) :=
  strictMono_nat_of_lt_succ (fun j => by rw [bPos_succ]; omega)

theorem bPos_zero (g : ℕ → ℕ) : bPos g 0 = 0 := by simp [bPos, gPre]

theorem gPre_zero (g : ℕ → ℕ) : gPre g 0 = 0 := by simp [gPre]

theorem Nw_zero (g : ℕ → ℕ) : Nw g 0 = 0 := by simp [Nw]

/-! ## 块串的结构 -/

theorem blockWord_bPos (g : ℕ → ℕ) (j : ℕ) : blockWord g (bPos g j) = false := by
  unfold blockWord
  rw [if_pos ⟨j, rfl⟩]

theorem blockWord_inner (g : ℕ → ℕ) (j i : ℕ) (hi : i < g j) :
    blockWord g (bPos g j + 1 + i) = true := by
  have hne : ¬ ∃ j', bPos g j' = bPos g j + 1 + i := by
    rintro ⟨j', hj'⟩
    have hmono := bPos_strictMono g
    have h1 := bPos_succ g j
    rcases Nat.lt_or_ge j' (j + 1) with h | h
    · have := hmono.monotone (Nat.lt_succ_iff.mp h)
      omega
    · have := hmono.monotone h
      omega
  unfold blockWord
  rw [if_neg hne]

/-! ## 接一个块的递推（任意串） -/

/-- 若 w 在位置 S 是偶数步、在 S+1 … S+g 是奇数步，则
P(S+1+g) = 3^g·(P(S) + 2^S)，奇数步数增加 g。 -/
theorem evenSum_block (w : ℕ → Bool) (S g : ℕ) (h0 : w S = false)
    (h1 : ∀ i < g, w (S + 1 + i) = true) :
    evenSum w (S + 1 + g) = 3 ^ g * (evenSum w S + 2 ^ S) ∧
      wOdd w (S + 1 + g) = wOdd w S + g := by
  have hbt : bit true = 1 := rfl
  have hbf : bit false = 0 := rfl
  have hbnt : bit (!true) = 0 := rfl
  have hbnf : bit (!false) = 1 := rfl
  induction g with
  | zero =>
    simp only [Nat.add_zero]
    rw [evenSum_succ, wOdd, h0, hbf, hbnf]
    constructor <;> ring
  | succ g ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i hi => h1 i (by omega))
    have hw : w (S + 1 + g) = true := h1 g (by omega)
    rw [show S + 1 + (g + 1) = S + 1 + g + 1 by omega, evenSum_succ, wOdd, hw, ih1, ih2, hbt, hbnt]
    constructor <;> ring

/-- **每加一块的递推**：N_{k+1} = 3^{g_k}·(N_k + 2^{k+G_k})。 -/
theorem Nw_succ (g : ℕ → ℕ) (k : ℕ) : Nw g (k + 1) = 3 ^ g k * (Nw g k + 2 ^ bPos g k) := by
  unfold Nw
  rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hle := gPre_mono g (Nat.le_of_lt (Finset.mem_range.mp hj))
    rw [gPre_succ g k, show gPre g k + g k - gPre g j = g k + (gPre g k - gPre g j) by omega]
    ring
  · rw [gPre_succ g k, show gPre g k + g k - gPre g k = g k by omega]
    ring

/-- 块串前 S = k + G_k 位：偶数位和 = N_w，奇数步数 = R。 -/
theorem blockWord_sums (g : ℕ → ℕ) (k : ℕ) :
    evenSum (blockWord g) (bPos g k) = Nw g k ∧ wOdd (blockWord g) (bPos g k) = gPre g k := by
  induction k with
  | zero => simp [bPos, gPre, Nw, evenSum, wOdd]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := evenSum_block (blockWord g) (bPos g k) (g k) (blockWord_bPos g k)
      (fun i hi => blockWord_inner g k i hi)
    rw [bPos_succ, h1, h2, ih.1, ih.2, Nw_succ, gPre_succ]
    exact ⟨rfl, rfl⟩

/-! ## N_w = c + D 与循环方程 D·(n+1) = N_w -/

/-- **N_w = c + D**（ℤ 中）。 -/
theorem Nw_eq_wRem_add_wD (g : ℕ → ℕ) (k : ℕ) :
    (Nw g k : ℤ) = wRem (blockWord g) (bPos g k) + wD (blockWord g) (bPos g k) := by
  rw [← (blockWord_sums g k).1, wD_eq_sub, wRem_eq_oddSum]
  ring

/-- **循环方程**：若 n 的前 S 步奇偶串是块串、且 T^S(n) = n，则 (2^S − 3^R)·(n + 1) = N_w。 -/
theorem cycle_Nw {n : ℕ} (g : ℕ → ℕ) (k : ℕ)
    (hw : ∀ t < bPos g k, trajWord n t = blockWord g t) (hper : T^[bPos g k] n = n) :
    ((2 : ℤ) ^ bPos g k - 3 ^ gPre g k) * (n + 1) = Nw g k := by
  have hc := w_congr hw
  rw [wOdd_trajWord, wRem_trajWord] at hc
  have hsum := blockWord_sums g k
  have hR : oddCount (bPos g k) n = gPre g k := hc.1.trans hsum.2
  have hN := Nw_eq_wRem_add_wD g k
  unfold wD at hN
  rw [hsum.2, ← hc.2] at hN
  have e := k_step n (bPos g k)
  rw [hper, hR] at e
  have e' : ((2 ^ bPos g k * n : ℕ) : ℤ) = ((3 ^ gPre g k * n + rem (bPos g k) n : ℕ) : ℤ) := by
    rw [e]
  push_cast at e'
  rw [hN]
  linear_combination e'

/-! ## 性质 -/

/-- **奇偶性**：k ≥ 1 时 N_w 是奇数（j = 0 项 3^R 是奇数，其余项含 2 因子）。
于是 z₀ = N_w/D 是奇数，起点 n = z₀ − 1 是偶数，与块分解从偶数步开始一致。 -/
theorem Nw_odd (g : ℕ → ℕ) (k : ℕ) : Odd (Nw g (k + 1)) := by
  have h3 : Odd (3 : ℕ) := ⟨1, by norm_num⟩
  induction k with
  | zero =>
    rw [Nw_succ, Nw_zero, bPos_zero, zero_add, pow_zero, mul_one]
    exact h3.pow
  | succ k ih =>
    rw [Nw_succ]
    have hb : bPos g (k + 1) ≠ 0 := by unfold bPos; omega
    exact h3.pow.mul (ih.add_even (Nat.even_pow.mpr ⟨even_two, hb⟩))

/-- **下界**：3^R ≤ N_w（k ≥ 1）。 -/
theorem pow_le_Nw (g : ℕ → ℕ) (k : ℕ) : 3 ^ gPre g (k + 1) ≤ Nw g (k + 1) := by
  induction k with
  | zero =>
    rw [Nw_succ, Nw_zero, gPre_succ, gPre_zero, bPos_zero]
    simp
  | succ k ih =>
    rw [Nw_succ, gPre_succ g (k + 1), pow_add, Nat.mul_comm (3 ^ gPre g (k + 1))]
    exact Nat.mul_le_mul_left _ (le_trans ih (Nat.le_add_right _ _))

/-- **上界**：N_w + 3^R ≤ 3^R·2^k，即 N_w ≤ 3^R·(2^k − 1)。 -/
theorem Nw_add_le (g : ℕ → ℕ) (k : ℕ) : Nw g k + 3 ^ gPre g k ≤ 3 ^ gPre g k * 2 ^ k := by
  induction k with
  | zero => simp [Nw, gPre]
  | succ k ih =>
    rw [Nw_succ, gPre_succ]
    have h2 : 2 ^ bPos g k ≤ 2 ^ k * 3 ^ gPre g k := by
      unfold bPos
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    calc 3 ^ g k * (Nw g k + 2 ^ bPos g k) + 3 ^ (gPre g k + g k)
        = 3 ^ g k * (Nw g k + 3 ^ gPre g k + 2 ^ bPos g k) := by ring
      _ ≤ 3 ^ g k * (3 ^ gPre g k * 2 ^ k + 2 ^ k * 3 ^ gPre g k) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add ih h2)
      _ = 3 ^ (gPre g k + g k) * 2 ^ (k + 1) := by ring

/-! ## 块旋转 -/

/-- 把第一块移到末尾后的间隔序列（长度 k）：g′_j = g_{j+1}（j + 1 < k），g′_{k−1} = g₀。 -/
def gRot (g : ℕ → ℕ) (k : ℕ) (j : ℕ) : ℕ := if j + 1 < k then g (j + 1) else g 0

theorem gPre_rot (g : ℕ → ℕ) (k : ℕ) : ∀ j, j < k → gPre (gRot g k) j + g 0 = gPre g (j + 1)
  | 0, _ => by simp [gPre]
  | j + 1, hj => by
    have ih := gPre_rot g k j (by omega)
    have hr : gRot g k j = g (j + 1) := by unfold gRot; rw [if_pos (by omega)]
    rw [gPre_succ (gRot g k) j, hr, gPre_succ g (j + 1)]
    omega

theorem gPre_rot_total (g : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) : gPre (gRot g k) k = gPre g k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h := gPre_rot g (m + 1) m (by omega)
  have hr : gRot g (m + 1) m = g 0 := by unfold gRot; rw [if_neg (by omega)]
  rw [gPre_succ (gRot g (m + 1)) m, hr]
  omega

/-- **块旋转**：2^{g₀+1}·N_{w′} + 3^{g₀}·3^R = 3^{g₀}·(N_w + 2^S)。 -/
theorem Nw_rot (g : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (g 0 + 1) * Nw (gRot g k) k + 3 ^ g 0 * 3 ^ gPre g k =
      3 ^ g 0 * (Nw g k + 2 ^ bPos g k) := by
  have hR := gPre_rot_total g k hk
  have hterm : ∀ j ∈ Finset.range k,
      2 ^ (g 0 + 1) * (2 ^ bPos (gRot g k) j * 3 ^ (gPre (gRot g k) k - gPre (gRot g k) j)) =
        3 ^ g 0 * (2 ^ bPos g (j + 1) * 3 ^ (gPre g k - gPre g (j + 1))) := by
    intro j hj
    have hjk := Finset.mem_range.mp hj
    have h1 := gPre_rot g k j hjk
    have h2 := gPre_mono g (show j + 1 ≤ k by omega)
    rw [hR]
    unfold bPos
    rw [show (2 : ℕ) ^ (g 0 + 1) * (2 ^ (j + gPre (gRot g k) j) *
          3 ^ (gPre g k - gPre (gRot g k) j)) =
          2 ^ (g 0 + 1 + (j + gPre (gRot g k) j)) * 3 ^ (gPre g k - gPre (gRot g k) j) by
          ring]
    rw [show g 0 + 1 + (j + gPre (gRot g k) j) = j + 1 + gPre g (j + 1) by omega,
      show gPre g k - gPre (gRot g k) j = g 0 + (gPre g k - gPre g (j + 1)) by omega]
    ring
  have hsum := Finset.sum_congr rfl hterm
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hsplit := Finset.sum_range_succ' (fun m => 2 ^ bPos g m * 3 ^ (gPre g k - gPre g m)) k
  have hsplit2 := Finset.sum_range_succ (fun m => 2 ^ bPos g m * 3 ^ (gPre g k - gPre g m)) k
  simp only [bPos_zero, gPre_zero, Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, mul_one]
    at hsplit hsplit2
  unfold Nw
  rw [hsum, ← mul_add]
  congr 1
  omega

/-- 块旋转（ℤ 形式）：**2^{g₀+1}·N_{w′} = 3^{g₀}·(N_w + D)**。对整数循环就是
z₁ = 3^{g₀}(z₀ + 1)/2^{g₀+1}。 -/
theorem Nw_rot_int (g : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℤ) ^ (g 0 + 1) * Nw (gRot g k) k =
      3 ^ g 0 * (Nw g k + (2 ^ bPos g k - 3 ^ gPre g k)) := by
  have h := Nw_rot g k hk
  have h' : ((2 ^ (g 0 + 1) * Nw (gRot g k) k + 3 ^ g 0 * 3 ^ gPre g k : ℕ) : ℤ) =
      ((3 ^ g 0 * (Nw g k + 2 ^ bPos g k) : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  linear_combination h'

/-! ## 与代数桥梁的联系 -/

/-- 在任何 x^R = 2、x^S = 3 的交换环中：N_w = Σ_j x^{R·(j+G_j) + S·(R−G_j)}。
指数 = RS + e_j，e_j = R·j − k·G_j（G_j 偏离直线 R·j/k 的程度）。 -/
theorem Nw_cast_theta {Q : Type*} [CommRing Q] (g : ℕ → ℕ) (k : ℕ) {x : Q}
    (hxR : x ^ gPre g k = 2) (hxS : x ^ bPos g k = 3) :
    (Nw g k : Q) = ∑ j ∈ Finset.range k,
      x ^ (gPre g k * bPos g j + bPos g k * (gPre g k - gPre g j)) := by
  unfold Nw
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add, pow_mul, pow_mul, hxR, hxS]

/-- **整除判据**：设 1 ≤ R、3^R < 2^S、aR = bS + 1，t 是代数桥梁中的 2^a·3^{−b} ∈ ℤ/D。
则 D ∣ N_w ⇔ Σ_j t^{R·(j+G_j) + S·(R−G_j)} = 0（ℤ/D 中）。 -/
theorem dvd_Nw_iff (g : ℕ → ℕ) (k a b : ℕ) (hR : 1 ≤ gPre g k)
    (hD : 3 ^ gPre g k < 2 ^ bPos g k) (hab : a * gPre g k = b * bPos g k + 1) :
    bridgeD (gPre g k) (bPos g k) ∣ Nw g k ↔
      ∑ j ∈ Finset.range k,
        ((bridgeT (gPre g k) (bPos g k) a b : ℤ) : ZMod (bridgeD (gPre g k) (bPos g k))) ^
          (gPre g k * bPos g j + bPos g k * (gPre g k - gPre g j)) = 0 := by
  obtain ⟨htR, htS⟩ := bridge_zmod hR hD hab
  rw [← ZMod.natCast_eq_zero_iff, Nw_cast_theta g k htR htS]

end Collatz
