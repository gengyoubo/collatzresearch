import CollatzLean.OpenGoals

/-!
# 奇偶串 ⇔ 整数轨道（Böhm–Sontacchi 的逆方向），以及 G2 ⇔ 无非平凡循环

给定奇偶串 w、长度 k，记 j = wOdd w k，c = wRem w k，D = 2ᵏ − 3ʲ > 0。

**定理**（`boehm_sontacchi`）：若 D ∣ c，令 x = c / D，则 x 是 T 的周期点：Tᵏ(x) = x，
并且 x 的前 k 步奇偶序列恰好就是 w。

证明思路（不需要旋转不变性 G(w)，只用到 2 与 3 互素）：
1. 令 Aᵢ = 3^{jᵢ}·x + cᵢ（jᵢ、cᵢ 是 w 前 i 位对应的量）。递推 A_{i+1} = 3^{bᵢ}·Aᵢ + bᵢ·2ⁱ。
2. A_k = 3ʲx + Dx = 2ᵏx，所以 2ᵏ ∣ A_k。
3. 向下归纳：若 2^{i+1} ∣ A_{i+1}，则 2ⁱ ∣ 3^{bᵢ}·Aᵢ，由 gcd(2, 3) = 1 得 2ⁱ ∣ Aᵢ。
4. 令 yᵢ = Aᵢ / 2ⁱ，则 2·y_{i+1} = 3^{bᵢ}·yᵢ + bᵢ，于是 yᵢ 的奇偶就是 bᵢ，且 T(yᵢ) = y_{i+1}。
5. y₀ = x，y_k = x，所以 Tᵏ(x) = x。

推论：G2 ⇔ `NoNontrivialCycle`（「奇偶串形式」与「无非平凡循环」等价）。
-/

namespace Collatz

/-- Aᵢ = 3^{jᵢ}·x + cᵢ。若 x 的轨道按 w 走，则 Aᵢ = 2ⁱ·Tⁱ(x)。 -/
def wAff (w : ℕ → Bool) (x i : ℕ) : ℕ := 3 ^ wOdd w i * x + wRem w i

theorem wAff_zero (w : ℕ → Bool) (x : ℕ) : wAff w x 0 = x := by
  simp [wAff, wOdd, wRem]

/-- 递推：A_{i+1} = 3^{bᵢ}·Aᵢ + bᵢ·2ⁱ。 -/
theorem wAff_succ (w : ℕ → Bool) (x i : ℕ) :
    wAff w x (i + 1) = 3 ^ bit (w i) * wAff w x i + bit (w i) * 2 ^ i := by
  unfold wAff
  rw [wOdd, wRem, pow_add]
  ring

/-- 第 3 步（单步）：2^{i+1} ∣ A_{i+1} ⇒ 2ⁱ ∣ Aᵢ。 -/
theorem wAff_dvd_step {w : ℕ → Bool} {x i : ℕ} (h : 2 ^ (i + 1) ∣ wAff w x (i + 1)) :
    2 ^ i ∣ wAff w x i := by
  rw [wAff_succ] at h
  have h1 : 2 ^ i ∣ 3 ^ bit (w i) * wAff w x i + bit (w i) * 2 ^ i :=
    (pow_dvd_pow 2 (Nat.le_succ i)).trans h
  have h2 : 2 ^ i ∣ 3 ^ bit (w i) * wAff w x i :=
    (Nat.dvd_add_left (dvd_mul_left _ _)).mp h1
  have hcop : Nat.Coprime (2 ^ i) (3 ^ bit (w i)) := Nat.Coprime.pow _ _ (by norm_num)
  exact hcop.dvd_of_dvd_mul_left h2

/-- 第 3 步（向下归纳）：2ᵏ ∣ A_k ⇒ 对所有 i ≤ k 有 2ⁱ ∣ Aᵢ。 -/
theorem wAff_dvd {w : ℕ → Bool} {x k : ℕ} (hk : 2 ^ k ∣ wAff w x k) :
    ∀ i, i ≤ k → 2 ^ i ∣ wAff w x i := by
  have key : ∀ d i, i + d = k → 2 ^ i ∣ wAff w x i := by
    intro d
    induction d with
    | zero => intro i hi; rw [Nat.add_zero] at hi; subst hi; exact hk
    | succ d ih =>
      intro i hi
      exact wAff_dvd_step (ih (i + 1) (by omega))
  intro i hi
  exact key (k - i) i (by omega)

/-- 第 4 步：yᵢ = Aᵢ/2ⁱ 的奇偶是 bᵢ，且 T(yᵢ) = y_{i+1}。 -/
theorem wAff_step {w : ℕ → Bool} {x i : ℕ} (hi : 2 ^ i ∣ wAff w x i)
    (hi1 : 2 ^ (i + 1) ∣ wAff w x (i + 1)) :
    (wAff w x i / 2 ^ i) % 2 = bit (w i) ∧
      T (wAff w x i / 2 ^ i) = wAff w x (i + 1) / 2 ^ (i + 1) := by
  have e := wAff_succ w x i
  obtain ⟨y, hy⟩ := hi
  obtain ⟨y', hy'⟩ := hi1
  rw [hy, hy'] at e
  rw [hy, hy', Nat.mul_div_cancel_left _ (by positivity),
    Nat.mul_div_cancel_left _ (by positivity)]
  -- 消去 2ⁱ：2·y' = 3^b·y + b
  have e2 : 2 * y' = 3 ^ bit (w i) * y + bit (w i) := by
    have : 2 ^ i * (2 * y') = 2 ^ i * (3 ^ bit (w i) * y + bit (w i)) := by
      calc 2 ^ i * (2 * y') = 2 ^ (i + 1) * y' := by ring
        _ = 3 ^ bit (w i) * (2 ^ i * y) + bit (w i) * 2 ^ i := e
        _ = 2 ^ i * (3 ^ bit (w i) * y + bit (w i)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  cases hb : w i with
  | false =>
    have hb' : bit (w i) = 0 := by simp [bit, hb]
    rw [hb'] at e2
    rw [show bit false = 0 by simp [bit]]
    simp only [pow_zero, one_mul, add_zero] at e2
    exact ⟨by omega, by rw [T_of_even (by omega)]; omega⟩
  | true =>
    have hb' : bit (w i) = 1 := by simp [bit, hb]
    rw [hb'] at e2
    rw [show bit true = 1 by simp [bit]]
    simp only [pow_one] at e2
    exact ⟨by omega, by rw [T_of_odd (by omega)]; omega⟩

/-- 若 2ᵏ ∣ A_k，则对 i ≤ k，Tⁱ(x) = Aᵢ / 2ⁱ。 -/
theorem wAff_orbit {w : ℕ → Bool} {x k : ℕ} (hk : 2 ^ k ∣ wAff w x k) :
    ∀ i, i ≤ k → T^[i] x = wAff w x i / 2 ^ i := by
  intro i
  induction i with
  | zero => intro _; simp [wAff_zero]
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact (wAff_step (wAff_dvd hk i (by omega)) (wAff_dvd hk (i + 1) hi)).2

/-- 若 2ᵏ ∣ A_k，则 x 的前 k 步奇偶序列就是 w。 -/
theorem wAff_parity {w : ℕ → Bool} {x k : ℕ} (hk : 2 ^ k ∣ wAff w x k) :
    ∀ i, i < k → T^[i] x % 2 = bit (w i) := by
  intro i hi
  rw [wAff_orbit hk i hi.le]
  exact (wAff_step (wAff_dvd hk i hi.le) (wAff_dvd hk (i + 1) hi)).1

/-- **Böhm–Sontacchi（逆方向）**：若 D = 2ᵏ − 3ʲ > 0 且 D ∣ c，则 x = c/D 满足 Tᵏ(x) = x，
且 x 的前 k 步奇偶序列就是 w。也就是说「D ∣ c」⇔「w 是一个真正的整数循环」。 -/
theorem boehm_sontacchi {w : ℕ → Bool} {k : ℕ} (hlt : 3 ^ wOdd w k < 2 ^ k)
    (hd : (2 ^ k - 3 ^ wOdd w k) ∣ wRem w k) :
    T^[k] (wRem w k / (2 ^ k - 3 ^ wOdd w k)) = wRem w k / (2 ^ k - 3 ^ wOdd w k) ∧
      ∀ i, i < k →
        T^[i] (wRem w k / (2 ^ k - 3 ^ wOdd w k)) % 2 = bit (w i) := by
  obtain ⟨x, hx⟩ := hd
  have hD : 0 < 2 ^ k - 3 ^ wOdd w k := Nat.sub_pos_of_lt hlt
  -- A_k = 3ʲx + Dx = 2ᵏx
  have hA : wAff w x k = 2 ^ k * x := by
    unfold wAff
    rw [hx, ← Nat.add_mul, Nat.add_sub_cancel' hlt.le]
  have hk : 2 ^ k ∣ wAff w x k := ⟨x, hA⟩
  rw [hx, Nat.mul_div_cancel_left _ hD]
  refine ⟨?_, wAff_parity hk⟩
  rw [wAff_orbit hk k le_rfl, hA, Nat.mul_div_cancel_left _ (by positivity)]

/-- 两个方向合起来：正整数 n 是周期 k 的周期点 ⇔ 它的奇偶串满足 D ∣ c 且 c/D = n。 -/
theorem periodic_iff_word {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    T^[k] n = n ↔
      3 ^ wOdd (trajWord n) k < 2 ^ k ∧
        (2 ^ k - 3 ^ wOdd (trajWord n) k) ∣ wRem (trajWord n) k ∧
        wRem (trajWord n) k / (2 ^ k - 3 ^ wOdd (trajWord n) k) = n := by
  rw [wOdd_trajWord, wRem_trajWord]
  constructor
  · intro hper
    have hlt := cycle_pow_lt hn hk hper
    have e := k_step n k
    rw [hper] at e
    have hc : rem k n = (2 ^ k - 3 ^ oddCount k n) * n := by rw [Nat.sub_mul]; omega
    have hD : 0 < 2 ^ k - 3 ^ oddCount k n := Nat.sub_pos_of_lt hlt
    exact ⟨hlt, ⟨n, hc⟩, by rw [hc, Nat.mul_div_cancel_left _ hD]⟩
  · rintro ⟨hlt, hd, hx⟩
    have := (boehm_sontacchi (w := trajWord n) (k := k)
      (by rwa [wOdd_trajWord]) (by rwa [wOdd_trajWord, wRem_trajWord])).1
    rw [wOdd_trajWord, wRem_trajWord, hx] at this
    exact this

/-- 无非平凡循环 ⇒ G2。 -/
theorem G2_of_noNontrivialCycle : NoNontrivialCycle → G2 := by
  intro h2 w k hk hlt hd
  have hcyc := (boehm_sontacchi hlt hd).1
  by_cases hx0 : wRem w k / (2 ^ k - 3 ^ wOdd w k) = 0
  · omega
  · rcases h2 _ k (by omega) hk hcyc with h | h <;> omega

/-- **G2 ⇔ 无非平凡循环**：奇偶串形式的「D ∣ c ⇒ 平凡」与「无非平凡循环」等价。 -/
theorem G2_iff_noNontrivialCycle : G2 ↔ NoNontrivialCycle :=
  ⟨noNontrivialCycle_of_G2, G2_of_noNontrivialCycle⟩

end Collatz
