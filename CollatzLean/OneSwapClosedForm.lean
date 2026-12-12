import CollatzLean.ChristoffelClosedForm

/-!
# 机械词做一次相邻交换后常数项的闭式

设 0 < R < S，gcd(R, S) = 1，w = `mechanicalWord S R a`，K = R(S−1) − (a mod S)。
`ChristoffelClosedForm` 给出：在满足 x^R = 2、x^S = 3 的交换环里 c(w)·(x − 1) = x^K。

把 w 在位置 m、m+1 处的两位交换（不跨越首尾），记 j 为这两位之后的奇数步数，N = 2ᵐ·3ʲ。
由 `wRem_adjacent_swap`，交换后的串 w′ 满足 c(w′) = c(w) ± N，所以

* 10 → 01：c(w′)·(x − 1) = x^K + N·(x − 1)（`swap_up_wRem_mul_sub_one`）；
* 01 → 10：c(w′)·(x − 1) = x^K − N·(x − 1)（`swap_down_wRem_mul_sub_one`）。

在 ℤ/D 中取 x = θ（`bridge_zmod`），N = θ^{Rm+Sj}。于是 w′ 是整数循环（D ∣ c(w′)）时

  θ^K = ∓θ^{Rm+Sj}·(θ − 1)（`swap_up_cycle_theta`、`swap_down_cycle_theta`）。

这是一次交换的循环条件在 θ 下的精确形式。项目里已经用别的方法排除了这类循环
（`near_mechanical_six_swaps_only_trivial_uncond`：S ≤ qBr′ 时无条件，任意 S 时要 Rhin 界），
这里只补上代数闭式，不给出新的排除结果。
-/

namespace Collatz

/-- 10 → 01：c(w′)·(x − 1) = x^K + 2ᵐ·3ʲ·(x − 1)。 -/
theorem swap_up_wRem_mul_sub_one {Q : Type*} [CommRing Q] {S R : ℕ} (hR0 : 0 < R)
    (hRS : R < S) (hc : Nat.Coprime R S) (a : ℕ) {x : Q} (hxR : x ^ R = 2) (hxS : x ^ S = 3)
    {pre suf : ℕ → Bool} {m n : ℕ} (hS : m + 2 + n = S)
    (hw : ∀ i < S, mechanicalWord S R a i =
      appendW (m + 2) (appendW m pre (fun i => decide (i = 0))) suf i) :
    ((wRem (appendW (m + 2) (appendW m pre (fun i => decide (i = 1))) suf) S : ℕ) : Q) * (x - 1) =
      x ^ (R * (S - 1) - a % S) + 2 ^ m * 3 ^ wOdd suf n * (x - 1) := by
  have hcf := mechanical_wRem_mul_sub_one hR0 hRS hc a hxR hxS
  rw [(w_congr hw).2] at hcf
  have hsw := wRem_adjacent_swap pre suf m n
  rw [hS] at hsw
  have hQ := congrArg (Int.cast : ℤ → Q) hsw
  push_cast at hQ
  linear_combination hcf + (x - 1) * hQ

/-- 01 → 10：c(w′)·(x − 1) = x^K − 2ᵐ·3ʲ·(x − 1)。 -/
theorem swap_down_wRem_mul_sub_one {Q : Type*} [CommRing Q] {S R : ℕ} (hR0 : 0 < R)
    (hRS : R < S) (hc : Nat.Coprime R S) (a : ℕ) {x : Q} (hxR : x ^ R = 2) (hxS : x ^ S = 3)
    {pre suf : ℕ → Bool} {m n : ℕ} (hS : m + 2 + n = S)
    (hw : ∀ i < S, mechanicalWord S R a i =
      appendW (m + 2) (appendW m pre (fun i => decide (i = 1))) suf i) :
    ((wRem (appendW (m + 2) (appendW m pre (fun i => decide (i = 0))) suf) S : ℕ) : Q) * (x - 1) =
      x ^ (R * (S - 1) - a % S) - 2 ^ m * 3 ^ wOdd suf n * (x - 1) := by
  have hcf := mechanical_wRem_mul_sub_one hR0 hRS hc a hxR hxS
  rw [(w_congr hw).2] at hcf
  have hsw := wRem_adjacent_swap pre suf m n
  rw [hS] at hsw
  have hQ := congrArg (Int.cast : ℤ → Q) hsw
  push_cast at hQ
  linear_combination hcf - (x - 1) * hQ

/-- 10 → 01 的串若是整数循环（D ∣ c(w′)），则 ℤ/D 中 θ^K + θ^{Rm+Sj}·(θ − 1) = 0。 -/
theorem swap_up_cycle_theta {S R : ℕ} (hR0 : 0 < R) (hRS : R < S) (hc : Nat.Coprime R S)
    (a : ℕ) (hD : 3 ^ R < 2 ^ S) {pre suf : ℕ → Bool} {m n : ℕ} (hS : m + 2 + n = S)
    (hw : ∀ i < S, mechanicalWord S R a i =
      appendW (m + 2) (appendW m pre (fun i => decide (i = 0))) suf i)
    (hdvd : bridgeD R S ∣
      wRem (appendW (m + 2) (appendW m pre (fun i => decide (i = 1))) suf) S) :
    ∃ t : ZMod (bridgeD R S), t ^ R = 2 ∧ t ^ S = 3 ∧
      t ^ (R * (S - 1) - a % S) + t ^ (R * m + S * wOdd suf n) * (t - 1) = 0 := by
  obtain ⟨b₁, b₂, hab⟩ := bridge_exists_bezout (by omega : 1 ≤ R) hRS hc.symm
  obtain ⟨htR, htS⟩ := bridge_zmod (by omega : 1 ≤ R) hD hab
  generalize ((bridgeT R S b₁ b₂ : ℤ) : ZMod (bridgeD R S)) = t at htR htS
  have hmain := swap_up_wRem_mul_sub_one hR0 hRS hc a htR htS hS hw
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul] at hmain
  refine ⟨t, htR, htS, ?_⟩
  rw [pow_add, pow_mul, pow_mul, htR, htS]
  linear_combination -hmain

/-- 01 → 10 的串若是整数循环（D ∣ c(w′)），则 ℤ/D 中 θ^K = θ^{Rm+Sj}·(θ − 1)。 -/
theorem swap_down_cycle_theta {S R : ℕ} (hR0 : 0 < R) (hRS : R < S) (hc : Nat.Coprime R S)
    (a : ℕ) (hD : 3 ^ R < 2 ^ S) {pre suf : ℕ → Bool} {m n : ℕ} (hS : m + 2 + n = S)
    (hw : ∀ i < S, mechanicalWord S R a i =
      appendW (m + 2) (appendW m pre (fun i => decide (i = 1))) suf i)
    (hdvd : bridgeD R S ∣
      wRem (appendW (m + 2) (appendW m pre (fun i => decide (i = 0))) suf) S) :
    ∃ t : ZMod (bridgeD R S), t ^ R = 2 ∧ t ^ S = 3 ∧
      t ^ (R * (S - 1) - a % S) = t ^ (R * m + S * wOdd suf n) * (t - 1) := by
  obtain ⟨b₁, b₂, hab⟩ := bridge_exists_bezout (by omega : 1 ≤ R) hRS hc.symm
  obtain ⟨htR, htS⟩ := bridge_zmod (by omega : 1 ≤ R) hD hab
  generalize ((bridgeT R S b₁ b₂ : ℤ) : ZMod (bridgeD R S)) = t at htR htS
  have hmain := swap_down_wRem_mul_sub_one hR0 hRS hc a htR htS hS hw
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_mul] at hmain
  refine ⟨t, htR, htS, ?_⟩
  rw [pow_add, pow_mul, pow_mul, htR, htS]
  linear_combination -hmain

end Collatz
