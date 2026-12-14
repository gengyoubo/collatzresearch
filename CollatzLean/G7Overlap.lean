import CollatzLean.G8Marked

/-! # G7 一阶比值的奇公因数。窗口中的不同位置按有序对计数。 -/
namespace Collatz.G7.Overlap
open Finset

def factor (x : ℕ → ℤ) (i : ℕ) : ℤ := 1 + 3 * x i
def B (x : ℕ → ℤ) (I : Finset ℕ) := ∏ i ∈ I, factor x i
def summand (x : ℕ → ℤ) (I : Finset ℕ) (i : ℕ) := B x (I.erase i) * x i
def J (x : ℕ → ℤ) (I : Finset ℕ) (S : ℕ) : ℤ :=
  (S:ℤ) * B x I - 2 * ∑ i ∈ I, summand x I i
def orbit (n i : ℕ) : ℤ := T^[i] n

/-- 整系数乘积与原 B 在 3 处的取值相同。 -/
theorem B_eval (n S : ℕ) : (B (orbit n) (oddIdx n S) : ℝ) = (Bpoly n S).eval 3 := by
  rw [Bpoly_eval]
  simp [B, factor, orbit, mul_comm]

/-- 整数 J 正是原算子的一阶取值。 -/
theorem J_eval (n S : ℕ) : (J (orbit n) (oddIdx n S) S : ℝ) = (Jp n S 1).eval 3 := by
  rw [Jp_one, Jpoly, Lop, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Bpoly_derivative_eval, J]
  push_cast
  rw [B_eval, show (3:ℝ)-1=2 by norm_num]
  simp [summand, B, factor, orbit, mul_comm]

private theorem gcd_prod (k : ℤ) (I : Finset ℕ) (f : ℕ → ℤ) :
    gcd k (∏ i ∈ I, f i) ∣ ∏ i ∈ I, gcd k (f i) := by
  induction I using Finset.induction_on with
  | empty => simp only [prod_empty]; exact gcd_dvd_right _ _
  | @insert i I hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact dvd_trans (gcd_mul_dvd_mul_gcd _ _ _) (mul_dvd_mul_left _ ih)

/-- 除去第 i 项后，导数和中的其余各项都含第 i 个因子。 -/
theorem residue (x : ℕ → ℤ) (I : Finset ℕ) (S i : ℕ) (hi : i ∈ I) :
    factor x i ∣ J x I S + 2*x i*B x (I.erase i) := by
  have h : factor x i ∣ ∑ j ∈ I.erase i, summand x I j := by
    apply Finset.dvd_sum
    intro j hj
    have hij : i ∈ I.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (factor x) hij) _
  have hb : factor x i ∣ B x I := Finset.dvd_prod_of_mem _ hi
  rw [J, ← Finset.add_sum_erase I (summand x I) hi,
    show (S:ℤ)*B x I - 2*(summand x I i + ∑ j ∈ I.erase i, summand x I j) +
        2*x i*B x (I.erase i) =
      S*B x I - 2*(∑ j ∈ I.erase i, summand x I j) by unfold summand; ring]
  exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right h _)

/-- 任意奇公共因子整除各有序对 gcd 的乘积。等价于无序对各计两次。 -/
theorem common_dvd_pairs (x : ℕ → ℤ) (I : Finset ℕ) (S : ℕ) {d : ℤ}
    (ho : IsCoprime d 2) (hb : d ∣ B x I) (hj : d ∣ J x I S) :
    d ∣ ∏ i ∈ I, ∏ j ∈ I.erase i, gcd (factor x i) (factor x j) := by
  have h : d ∣ gcd d (B x I) := dvd_gcd (dvd_refl _) hb
  apply dvd_trans (dvd_trans h (gcd_prod d I (factor x)))
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  have hl := gcd_dvd_left d (factor x i)
  have hr := gcd_dvd_right d (factor x i)
  have hm : gcd d (factor x i) ∣ B x (I.erase i) :=
    G8.Marked.derivative_overlap (x := x i) rfl (residue x I S i hi)
      hr (dvd_trans hl hj) (ho.of_isCoprime_of_dvd_left hl)
  exact dvd_trans (dvd_gcd hr hm) (gcd_prod (factor x i) (I.erase i) (factor x))

/-- 直接用于真实轨道，所给两个整数分别表示 B(3) 和 J₁(3)。 -/
theorem orbit_overlap (n S : ℕ) :
    ∃ b j : ℤ, (b:ℝ) = (Bpoly n S).eval 3 ∧ (j:ℝ) = (Jp n S 1).eval 3 ∧
      ∀ d : ℤ, IsCoprime d 2 → d ∣ b → d ∣ j →
        d ∣ ∏ i ∈ oddIdx n S, ∏ k ∈ (oddIdx n S).erase i,
          gcd (factor (orbit n) i) (factor (orbit n) k) :=
  ⟨_,_, B_eval n S, J_eval n S, fun _ => common_dvd_pairs _ _ _⟩

end Collatz.G7.Overlap
