import CollatzLean.G7Normalized

/-! # G7.1 原命题。G7_1Counterexample.lean 已证明其否定。

用整圈分子写出归一化区间的等价条件。端点由同窗口的合法串给出，
两个端点之间即使不能由任何串实现的整格点也必须检查。
-/

namespace Collatz.G7.HalfWindow

/-- 首位从最高点出发。只使用 w 的前 S 位。 -/
def Peak (S R : ℕ) (w : ℕ → Bool) : Prop :=
  wOdd w S = R ∧ ∀ i ≤ S, R*i ≤ S*wOdd w i

def Admissible (S R : ℕ) : Prop :=
  3 ≤ R ∧ R < S ∧ S < 2*R ∧ Nat.Coprime S R ∧ 3^R < 2^S

/-- 同一个窗口内的合法补全。 -/
def Fits (S R k l : ℕ) (w v : ℕ → Bool) : Prop :=
  Peak S R v ∧ ∀ i < S, (i < k ∨ S-l ≤ i) → v i = w i

def step (S R k l : ℕ) (w : ℕ → Bool) : ℕ :=
  2^k * 3^(R - wOdd w (S-l))

/-- 在补全分子的闭区间中，和原分子模 M 同余的所有整数都不被 D 整除。 -/
def Pass (S R k l : ℕ) (w : ℕ → Bool) : Prop :=
  ∀ v u, Fits S R k l w v → Fits S R k l w u →
    ∀ z : ℕ, wRem v S ≤ z → z ≤ wRem u S →
      z ≡ wRem w S [MOD step S R k l w] → ¬ (2^S - 3^R) ∣ z

theorem pass_excludes {S R k l : ℕ} {w : ℕ → Bool}
    (hw : Peak S R w) (h : Pass S R k l w) : ¬ (2^S - 3^R) ∣ wRem w S := by
  have hf : Fits S R k l w w := ⟨hw, fun _ _ _ => rfl⟩
  exact h w w hf hf _ le_rfl le_rfl (Nat.ModEq.refl _)

/-- 固定尾窗，延长首窗不会破坏已经得到的排除结论。 -/
theorem extend_left {S R k k' l : ℕ} {w : ℕ → Bool}
    (hk : k ≤ k') (h : Pass S R k l w) : Pass S R k' l w := by
  have shrink : ∀ v, Fits S R k' l w v → Fits S R k l w v := by
    intro v hv
    exact ⟨hv.1, fun i hi hi' => hv.2 i hi (hi'.imp_left (fun h₁ => lt_of_lt_of_le h₁ hk))⟩
  have hm : step S R k l w ∣ step S R k' l w :=
    mul_dvd_mul (pow_dvd_pow 2 hk) (dvd_refl _)
  intro v u hv hu z lo hi hz
  exact h v u (shrink v hv) (shrink u hu) z lo hi (hz.of_dvd hm)

end Collatz.G7.HalfWindow

namespace Collatz
open G7.HalfWindow

/-- G7.1，半圈窗口猜想。此处只定义命题。 -/
def G7_1 : Prop :=
  ∀ S R, Admissible S R → ∀ w, Peak S R w →
    ∃ k l : ℕ, 2*(k+l) ≤ S ∧ Pass S R k l w

/-- 可等价地只查总长恰为 ⌊S/2⌋ 的窗口。 -/
theorem G7_1_iff_exact_half : G7_1 ↔
    ∀ S R, Admissible S R → ∀ w, Peak S R w →
      ∃ k l : ℕ, k+l = S/2 ∧ Pass S R k l w := by
  constructor
  · intro h S R ha w hw
    obtain ⟨k,l,hlen,hp⟩ := h S R ha w hw
    exact ⟨S/2-l,l,by omega,extend_left (by omega : k ≤ S/2-l) hp⟩
  · intro h S R ha w hw
    obtain ⟨k,l,hlen,hp⟩ := h S R ha w hw
    exact ⟨k,l,by omega,hp⟩

theorem not_dvd_of_G7_1 (h : G7_1) {S R : ℕ} {w : ℕ → Bool}
    (ha : Admissible S R) (hw : Peak S R w) : ¬ (2^S - 3^R) ∣ wRem w S := by
  obtain ⟨_,_,_,hp⟩ := h S R ha w hw
  exact pass_excludes hw hp

end Collatz
