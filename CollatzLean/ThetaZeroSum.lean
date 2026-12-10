import CollatzLean.AlgebraBridge
import CollatzLean.WordCycles

/-!
# θ 零和形式

`AlgebraBridge` 说明：gcd(S, R) = 1 时 ℤ[X]/(X^R − 2, X^S − 3) ≅ ℤ/D，θ ↦ t = 2^a·3^{−b}。
这里把常数项 c = `wRem w S` 写成 θ 的幂和：

  c = Σ_{i < S, w i} 3^{R − (第 i 位之后剩下的奇数步…)}·2^i
    ≡ Σ_{i < S, w i} θ^{S·(R − wOdd(i+1)) + R·i}      （任何 x^R = 2、x^S = 3 的环里）

于是 **D ∣ c ⇔ R 个 θ 的幂相加为 0**（`dvd_iff_theta_sum`），循环给出一个 θ 零和
（`cycle_theta_zero_sum`）。

* `wRem_eq_sum`：c 的显式和式（ℕ 中的恒等式，不依赖 D）。
* `wRem_theta`：任何交换环 Q 中，若 x^R = 2、x^S = 3，则 c = Σ bit(w i)·x^{S(R − wOdd(i+1)) + R i}。
* `dvd_iff_theta_sum`：在 ℤ/D 中取 x = t，得 D ∣ c ⇔ θ 幂和 = 0。
* `cycle_theta_zero_sum`：长度 k、R 个奇数步的循环在任何 x^R = 2、x^k = 3 的环里给出 θ 零和。

**这个形式能走多远**（数值见 `g3_1/theta_zero_sum.py` 与 `g3_1/README.md` 第 8 节）：
它与 D ∣ c 等价（环同构），本身不带新信息。零和里的 R 个指数构成一条单调格路
（第 m 个奇数步的位置 k_m 递增，3 的指数 R−1−m 递减）。若只用"R 个元素来自 ⟨θ⟩ 且和为 0"
（任意子集，或每个 3-幂各取一项），期望零和数相对 D 是 2^{+4S} 到 2^{+8S}，一点上界都给不出；
只有加上单调性，期望才变成 2^{−0.05S}。而 ⟨θ⟩ = ⟨2, 3⟩ ⊂ (ℤ/D)^× 的阶在数值上接近 D，
不是小阶的单位根群，所以"单位根的零和"（Lam–Leung、Conway–Jones 型定理）用不上。
-/

namespace Collatz

open Finset

/-- 奇数步计数单调。 -/
theorem wOdd_mono (w : ℕ → Bool) : Monotone (wOdd w) :=
  monotone_nat_of_le_succ fun n => by
    show wOdd w n ≤ wOdd w n + bit (w n)
    exact Nat.le_add_right _ _

/-- **c 的显式和式**：c = Σ_{i<k} bit(w i)·3^{wOdd k − wOdd (i+1)}·2^i。 -/
theorem wRem_eq_sum (w : ℕ → Bool) (k : ℕ) :
    wRem w k = ∑ i ∈ range k, bit (w i) * 3 ^ (wOdd w k - wOdd w (i + 1)) * 2 ^ i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : wOdd w (k + 1) = wOdd w k + bit (w k) := rfl
    rw [wRem, Finset.sum_range_succ, ih, Finset.mul_sum, hk, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : wOdd w (i + 1) ≤ wOdd w k := wOdd_mono w (by rw [Finset.mem_range] at hi; omega)
    rw [show wOdd w k + bit (w k) - wOdd w (i + 1) = bit (w k) + (wOdd w k - wOdd w (i + 1)) by
      omega, pow_add]
    ring

/-- **θ 形式**：任何交换环中若 x^R = 2、x^S = 3，则 c = Σ bit(w i)·x^{S(wOdd k − wOdd(i+1)) + R i}。 -/
theorem wRem_theta {Q : Type*} [CommRing Q] {R S : ℕ} {x : Q} (hxR : x ^ R = 2) (hxS : x ^ S = 3)
    (w : ℕ → Bool) (k : ℕ) :
    ((wRem w k : ℕ) : Q) =
      ∑ i ∈ range k, (bit (w i) : Q) * x ^ (S * (wOdd w k - wOdd w (i + 1)) + R * i) := by
  rw [wRem_eq_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add, pow_mul, pow_mul, hxS, hxR]
  ring

/-- **D ∣ c ⇔ θ 零和**（在 ℤ/D 中，θ = t = 2^a·3^{−b}）。 -/
theorem dvd_iff_theta_sum {R S a b : ℕ} (hR : 1 ≤ R) (hD : 3 ^ R < 2 ^ S)
    (hab : a * R = b * S + 1) (w : ℕ → Bool) (k : ℕ) :
    bridgeD R S ∣ wRem w k ↔
      ∑ i ∈ range k, (bit (w i) : ZMod (bridgeD R S)) *
        ((bridgeT R S a b : ℤ) : ZMod (bridgeD R S)) ^ (S * (wOdd w k - wOdd w (i + 1)) + R * i)
        = 0 := by
  obtain ⟨htR, htS⟩ := bridge_zmod hR hD hab
  rw [← ZMod.natCast_eq_zero_iff, wRem_theta htR htS]

/-- **循环给出 θ 零和**：T^k n = n、R = 奇数步数，则在任何 x^R = 2、x^k = 3 的交换环里
Σ_{i<k} (T^i n mod 2)·x^{k(R − R_{i+1}) + R i} = 0（R_{i+1} 是前 i+1 步的奇数步数）。 -/
theorem cycle_theta_zero_sum {Q : Type*} [CommRing Q] {n k : ℕ} (h : T^[k] n = n) {x : Q}
    (hxR : x ^ oddCount k n = 2) (hxS : x ^ k = 3) :
    ∑ i ∈ range k, ((T^[i] n % 2 : ℕ) : Q) *
      x ^ (k * (oddCount k n - oddCount (i + 1) n) + oddCount k n * i) = 0 := by
  have e := wRem_theta hxR hxS (trajWord n) k
  rw [wRem_trajWord] at e
  simp only [wOdd_trajWord, bit_trajWord] at e
  have h23 : (2 : Q) ^ k = 3 ^ oddCount k n := by
    rw [← hxR, ← hxS, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hc := congrArg (Int.cast : ℤ → Q) (cycle_equation h)
  push_cast at hc
  rw [h23, sub_self, zero_mul] at hc
  rw [← e, ← hc]

end Collatz
