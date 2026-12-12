import CollatzLean.ThetaZeroSum
import CollatzLean.MechanicalWord
import CollatzLean.LatticeGcd

/-!
# 机械词（Christoffel 词）常数项的闭式

设 0 < R < S，gcd(R, S) = 1，w = `mechanicalWord S R a`（斜率 R/S、截距 a/S 的下机械词，
a = 0 时就是下 Christoffel 词）。在任何满足 x^R = 2、x^S = 3 的交换环里：

  **c(w)·(x − 1) = x^{R(S−1) − (a mod S)}**（`mechanical_wRem_mul_sub_one`）。

证明：由 `wRem_theta`，c = Σ_{i<S, w i} x^{E_i}，E_i = S(R − wOdd(i+1)) + R·i。
对奇数步 i，E_i = K + ρ_i，其中 K = R(S−1) − (a mod S)，ρ_i = ((i+1)R + a) mod S < R。
i ↦ ((i+1)R + a) mod S 是 {0,…,S−1} 的置换（gcd(R,S) = 1），奇数步恰好对应 ρ < R 的那些 i，
所以 c = Σ_{m<R} x^{K+m}，而 (x − 1)·Σ_{m<R} x^{K+m} = x^K(x^R − 1) = x^K。

推论（`mechanical_wRem_coprime`）：D = 2^S − 3^R > 0 时，在 ℤ/D 中取 x = θ（`bridge_zmod`），
x^K 是单位，所以 c 也是单位，即 gcd(c, D) = 1。这是 `mechanical_word_G_one` 的另一个直接证明，
并且给出了逆元的显式公式：c⁻¹ = (θ − 1)·θ^{−K}。
-/

namespace Collatz

open Finset

/-- 与 `MechanicalWord` 里的私有引理相同：i ↦ (i·r + a) mod s 在 [0, s) 上单射。 -/
private theorem cf_residue_injective {s r a i j : ℕ} (hc : Nat.Coprime r s)
    (hi : i < s) (hj : j < s) (h : (i * r + a) % s = (j * r + a) % s) : i = j := by
  have hmod : i * r + a ≡ j * r + a [MOD s] := h
  have hindex := Nat.ModEq.cancel_right_of_coprime hc.symm (Nat.ModEq.add_right_cancel' a hmod)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hindex

/-- i ↦ (i·r + a) mod s 是 {0,…,s−1} 的置换，所以按它重排求和不改变和。 -/
theorem sum_residue_perm {M : Type*} [AddCommMonoid M] {s r : ℕ} (hc : Nat.Coprime r s)
    (a : ℕ) (f : ℕ → M) :
    ∑ i ∈ range s, f ((i * r + a) % s) = ∑ m ∈ range s, f m := by
  have hinj : Set.InjOn (fun i => (i * r + a) % s) (range s : Set ℕ) := by
    intro i hi j hj h
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    exact cf_residue_injective hc hi hj h
  have himage : (range s).image (fun i => (i * r + a) % s) = range s := by
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.image_subset_iff]
      intro i hi
      rw [Finset.mem_range] at hi ⊢
      exact Nat.mod_lt _ (by omega)
    · exact (Finset.card_image_of_injOn hinj).ge
  have h := Finset.sum_image (f := f) hinj
  rw [himage] at h
  exact h.symm

/-- 只在 m < R 处非零的和截断到 range R。 -/
private theorem sum_range_ite_lt {M : Type*} [AddCommMonoid M] {R S : ℕ} (hRS : R ≤ S)
    (g : ℕ → M) :
    ∑ m ∈ range S, (if m < R then g m else 0) = ∑ m ∈ range R, g m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hRS
  induction d with
  | zero =>
    rw [Nat.add_zero]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [if_pos hm]
  | succ d ih =>
    rw [show R + (d + 1) = (R + d) + 1 by omega, Finset.sum_range_succ,
      if_neg (show ¬ (R + d < R) by omega), add_zero]
    exact ih (by omega)

/-- 几何和：(Σ_{m<n} x^{K+m})·(x − 1) = x^{K+n} − x^K。 -/
private theorem geom_mul_sub_one {Q : Type*} [CommRing Q] (x : Q) (K n : ℕ) :
    (∑ m ∈ range n, x ^ (K + m)) * (x - 1) = x ^ (K + n) - x ^ K := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    ring

/-- 逐项：第 i 项 bit(w i)·x^{E_i} 等于 f(((i+1)R + a) mod S)，
f(m) = x^{K+m}（m < R），否则为 0；K = R(S−1) − (a mod S)。 -/
private theorem mechanical_term_eq {Q : Type*} [CommRing Q] {S R : ℕ} (hR0 : 0 < R)
    (hRS : R < S) (a : ℕ) (x : Q) {i : ℕ} (hi : i < S) :
    (bit (mechanicalWord S R a i) : Q) *
        x ^ (S * (R - wOdd (mechanicalWord S R a) (i + 1)) + R * i) =
      if (i * R + (R + a)) % S < R then
        x ^ (R * (S - 1) - a % S + (i * R + (R + a)) % S) else 0 := by
  have hS : 0 < S := by omega
  have hS1 : 1 ≤ S := hS
  -- 前缀计数：wOdd(i) + ⌊a/S⌋ = ⌊(iR + a)/S⌋
  have P0 := mechanical_word_prefix_count hRS a i
  have P1 := mechanical_word_prefix_count hRS a (i + 1)
  have hn' : (i + 1) * R + a = i * R + (R + a) := by ring
  rw [hn'] at P1
  have hstep : wOdd (mechanicalWord S R a) (i + 1) =
      wOdd (mechanicalWord S R a) i + bit (mechanicalWord S R a i) := rfl
  have hb : bit (mechanicalWord S R a i) = 0 ∨ bit (mechanicalWord S R a i) = 1 := by
    have := bit_le_one (mechanicalWord S R a i)
    omega
  have hd0 := Nat.div_add_mod (i * R + a) S
  have hd1 := Nat.div_add_mod (i * R + (R + a)) S
  have hda := Nat.div_add_mod a S
  have hm0 := Nat.mod_lt (i * R + a) hS
  have hma := Nat.mod_lt a hS
  have hWle : wOdd (mechanicalWord S R a) (i + 1) ≤ R := by
    have h := wOdd_mono (mechanicalWord S R a) (show i + 1 ≤ S by omega)
    rwa [mechanical_word_wOdd hRS a] at h
  have hK : a % S ≤ R * (S - 1) :=
    le_trans (by omega : a % S ≤ S - 1) (Nat.le_mul_of_pos_left (S - 1) hR0)
  rcases hb with h0 | h1
  · -- 偶数步：商不变，余数增加 R，所以 ρ ≥ R
    have hq : (i * R + (R + a)) / S = (i * R + a) / S := by omega
    rw [hq] at hd1
    rw [if_neg (show ¬ ((i * R + (R + a)) % S < R) by omega), h0]
    simp
  · -- 奇数步：商加 1，所以 ρ < R
    have hq : (i * R + (R + a)) / S = (i * R + a) / S + 1 := by omega
    have hlt : (i * R + (R + a)) % S < R := by
      rw [hq, mul_add_one] at hd1
      omega
    -- 指数恒等式 E_i = K + ρ_i（在 ℤ 中验证）
    have hexp : S * (R - wOdd (mechanicalWord S R a) (i + 1)) + R * i =
        R * (S - 1) - a % S + (i * R + (R + a)) % S := by
      have key : ((S * (R - wOdd (mechanicalWord S R a) (i + 1)) + R * i : ℕ) : ℤ) =
          ((R * (S - 1) - a % S + (i * R + (R + a)) % S : ℕ) : ℤ) := by
        have e1 := congrArg (Nat.cast : ℕ → ℤ) P1
        have e2 := congrArg (Nat.cast : ℕ → ℤ) hd1
        have e3 := congrArg (Nat.cast : ℕ → ℤ) hda
        push_cast [Nat.cast_sub hWle, Nat.cast_sub hK, Nat.cast_sub hS1] at e1 e2 e3 ⊢
        linear_combination (-(S : ℤ)) * e1 - e2 + e3
      exact Nat.cast_injective key
    rw [if_pos hlt, h1, Nat.cast_one, one_mul, hexp]

/-- **Christoffel 闭式**：0 < R < S、gcd(R, S) = 1，w = `mechanicalWord S R a`。
在任何满足 x^R = 2、x^S = 3 的交换环里，c(w)·(x − 1) = x^{R(S−1) − (a mod S)}。 -/
theorem mechanical_wRem_mul_sub_one {Q : Type*} [CommRing Q] {S R : ℕ} (hR0 : 0 < R)
    (hRS : R < S) (hc : Nat.Coprime R S) (a : ℕ) {x : Q} (hxR : x ^ R = 2) (hxS : x ^ S = 3) :
    ((wRem (mechanicalWord S R a) S : ℕ) : Q) * (x - 1) = x ^ (R * (S - 1) - a % S) := by
  have hθ := wRem_theta hxR hxS (mechanicalWord S R a) S
  rw [mechanical_word_wOdd hRS a] at hθ
  have hterm : ∀ i ∈ range S,
      (bit (mechanicalWord S R a i) : Q) *
          x ^ (S * (R - wOdd (mechanicalWord S R a) (i + 1)) + R * i) =
        (fun m => if m < R then x ^ (R * (S - 1) - a % S + m) else 0)
          ((i * R + (R + a)) % S) := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact mechanical_term_eq hR0 hRS a x hi
  rw [hθ, Finset.sum_congr rfl hterm,
    sum_residue_perm hc (R + a) (fun m => if m < R then x ^ (R * (S - 1) - a % S + m) else 0),
    sum_range_ite_lt hRS.le (fun m => x ^ (R * (S - 1) - a % S + m)),
    geom_mul_sub_one x (R * (S - 1) - a % S) R, pow_add, hxR]
  ring

/-- **推论**：D = 2^S − 3^R > 0 时，机械词的常数项 c 与 D 互素。
（`mechanical_word_G_one` 的另一个证明：ℤ/D 中 c·(θ − 1) = θ^K，θ 是单位。） -/
theorem mechanical_wRem_coprime {S R : ℕ} (hR0 : 0 < R) (hRS : R < S) (hc : Nat.Coprime R S)
    (a : ℕ) (hD : 3 ^ R < 2 ^ S) :
    Nat.Coprime (wRem (mechanicalWord S R a) S) (bridgeD R S) := by
  obtain ⟨b₁, b₂, hab⟩ := bridge_exists_bezout (by omega : 1 ≤ R) hRS hc.symm
  obtain ⟨htR, htS⟩ := bridge_zmod (by omega : 1 ≤ R) hD hab
  generalize ((bridgeT R S b₁ b₂ : ℤ) : ZMod (bridgeD R S)) = t at htR htS
  have hid := mechanical_wRem_mul_sub_one hR0 hRS hc a htR htS
  have h23 : (2 : ZMod (bridgeD R S)) ^ S = 3 ^ R :=
    bridge_two_pow_eq hD (ZMod.natCast_self _)
  have h2 : IsUnit (2 : ZMod (bridgeD R S)) :=
    (LatticeGcd.two_three_units (by omega) hR0 h23).1
  have ht : IsUnit t := by
    have h : IsUnit (t * t ^ (R - 1)) := by
      rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ R by omega), htR]
      exact h2
    exact isUnit_of_mul_isUnit_left h
  have hprod : IsUnit (((wRem (mechanicalWord S R a) S : ℕ) : ZMod (bridgeD R S)) * (t - 1)) := by
    rw [hid]
    exact ht.pow _
  exact (ZMod.isUnit_iff_coprime _ _).mp (isUnit_of_mul_isUnit_left hprod)

end Collatz
