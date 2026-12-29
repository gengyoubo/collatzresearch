import CollatzLean.G2Rounding

/-! 第二十七篇。相同前缀下的整数入口容量与字 B 的严格预算证书。 -/
namespace Collatz.G2Height.Rounding.EntryCapacity

/-- 相同局部字、相同误差串的两个入口同余模 2^k。 -/
theorem same_prefix {v : ℕ → Bool} {x y e : ℕ → ℕ} {k M : ℕ}
    (hx : Path v k M x e) (hy : Path v k M y e) :
    x 0 ≡ y 0 [MOD 2^k] := by
  have ht : 2^k*x k ≡ 2^k*y k [MOD 2^k] :=
    (dvd_mul_right _ _).modEq_zero_nat.trans (dvd_mul_right _ _).modEq_zero_nat.symm
  rw [hx.total rfl, hy.total rfl] at ht
  have hp : Nat.Coprime (2^k) (3^wOdd v k) := Nat.Coprime.pow _ _ (by norm_num)
  have h₁ := (Nat.ModEq.refl (M * cost v e k) (n := 2^k)).add_right_cancel ht
  have h₂ := (Nat.ModEq.refl (wRem v k) (n := 2^k)).add_right_cancel h₁
  exact Nat.ModEq.cancel_left_of_coprime hp h₂

/-- 整数入口在某区间内只有一个可选代表。 -/
theorem one_entry {a b lo hi q : ℕ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi)
    (hm : a ≡ b [MOD q]) (hw : hi < lo + q) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp hm)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp hm.symm)
    omega

def word (i : ℕ) : Bool :=
  "111101011011111011001101011010011101111010101110100100".toList[i]?.getD '0' == '1'

def entry (z : ℕ) : Prop := 107 ≤ z ∧ z ≤ 119 ∧ z % 6 = 5

def pulse (j i : ℕ) : ℕ := if i = j then 1 else 0

def charged (j : ℕ) : Prop := (2 ≤ j ∧ j < 6) ∨ (32 ≤ j ∧ j < 36)

theorem cost_mono {v : ℕ → Bool} {a b : ℕ → ℕ} (h : ∀ i, a i ≤ b i) (s : ℕ) :
    cost v a s ≤ cost v b s := by
  induction s with
  | zero => exact le_rfl
  | succ i ih =>
    rw [cost, cost]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ (h i))

set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

/-- 相同四位前缀 1101 与两个不同的第五位，迫使至少一次正误差。 -/
theorem forced {x e : ℕ → ℕ} (h : Path word 54 6 x e)
    (h₂ : entry (x 2)) (h₃₂ : entry (x 32)) :
    ∃ j, charged j ∧ 1 ≤ e j := by
  by_contra! he
  have zero (j : ℕ) (hj : charged j) : e j = 0 := by have := he j hj; omega
  have a : Path (segment word 2) 4 6 (fun i => x (2+i)) (fun _ => 0) := by
    intro i hi
    have hz := zero (2+i) (by unfold charged; omega)
    simpa only [segment, ← Nat.add_assoc, hz] using h (2+i) (by omega)
  have b : Path (segment word 32) 4 6 (fun i => x (32+i)) (fun _ => 0) := by
    intro i hi
    have hz := zero (32+i) (by unfold charged; omega)
    simpa only [segment, ← Nat.add_assoc, hz] using h (32+i) (by omega)
  have aa : 16*x 6 = 27*x 2 + 23 := by
    have hh := a.total rfl
    change 16*x 6 = 27*x 2 + 23 + 6*0 at hh
    omega
  have bb : 16*x 36 = 27*x 32 + 23 := by
    have hh := b.total rfl
    change 16*x 36 = 27*x 32 + 23 + 6*0 at hh
    omega
  have h6 : 2*x 7 = x 6 + 6*e 6 := by
    simpa [show bit (word 6) = 0 from rfl] using h 6 (by decide)
  have h36 : 2*x 37 = 3*x 36 + 1 + 6*e 36 := by exact h 36 (by decide)
  have eq : x 2 = x 32 :=
    one_entry (q := 16) (lo := 107) (hi := 119) ⟨h₂.1, h₂.2.1⟩
      ⟨h₃₂.1, h₃₂.2.1⟩ (by unfold Nat.ModEq; omega) (by decide)
  clear h₂ h₃₂
  omega

/-- 任意非负误差，无需限制为二进数字。 -/
theorem strict_budget {x e : ℕ → ℕ} (h : Path word 54 6 x e) (h0 : x 0 = 47)
    (h₂ : entry (x 2)) (h₃₂ : entry (x 32)) : 47 < x 54 := by
  obtain ⟨j, hj, he⟩ := forced h h₂ h₃₂
  have hp : ∀ i, pulse j i ≤ e i := by
    intro i
    unfold pulse
    split
    · subst i; exact he
    · exact Nat.zero_le _
  have hg := cost_mono (v := word) hp 54
  have test : ∀ i : Fin 54, charged i →
      2^54 * 47 < 3^wOdd word 54 * 47 + wRem word 54 + 6*cost word (pulse i) 54 := by
    unfold charged
    decide +kernel
  have hit := test ⟨j, by unfold charged at hj; omega⟩ hj
  have ht := h.total h0
  change 2^54 * 47 < 3^wOdd word 54 * 47 + wRem word 54 + 6*cost word (pulse j) 54 at hit
  omega

theorem local_lower {x e : ℕ → ℕ} (h : Path word 54 6 x e) (i k : ℕ)
    (hk : i + k ≤ 54) :
    3^wOdd (segment word i) k * x i ≤ 2^k * x (i+k) := by
  have hp : Path (segment word i) k 6 (fun j => x (i+j)) (fun j => e (i+j)) := by
    intro j hj
    simpa only [segment, ← Nat.add_assoc] using h (i+j) (by omega)
  have ht := hp.total rfl
  dsimp only [Nat.add_zero] at ht
  omega

/-- 由共同预算自动推出两个入口的粗区间，无需额外的区间假设。 -/
theorem no_budget_path {x e : ℕ → ℕ} (h : Path word 54 6 x e)
    (h0 : x 0 = 47) : 47 < x 54 := by
  by_contra! he
  have a : 9*x 0 ≤ 4*x 2 := local_lower h 0 2 (by decide)
  have b : 1853020188851841*x 2 ≤ 4503599627370496*x 54 :=
    local_lower h 2 52 (by decide)
  have c : 10460353203*x 0 ≤ 4294967296*x 32 := local_lower h 0 32 (by decide)
  have d : 1594323*x 32 ≤ 4194304*x 54 := local_lower h 32 22 (by decide)
  have a₁ : 2*x 2 = 3*x 1 + 1 + 6*e 1 := h 1 (by decide)
  have a₂ : 2*x 3 = 3*x 2 + 1 + 6*e 2 := h 2 (by decide)
  have c₁ : 2*x 32 = 3*x 31 + 1 + 6*e 31 := h 31 (by decide)
  have c₂ : 2*x 33 = 3*x 32 + 1 + 6*e 32 := h 32 (by decide)
  have hx : entry (x 2) := by unfold entry; omega
  have hy : entry (x 32) := by unfold entry; omega
  exact (Nat.not_lt_of_ge he) (strict_budget h h0 hx hy)

end Collatz.G2Height.Rounding.EntryCapacity
