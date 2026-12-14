import CollatzLean.G3Primes

/-! # G9 与四次增长率的严格节省
V 由使用者给定。下界与上界的量词均指最小周期正整数非平凡循环。
这里证明等价关系，不假设任何具体 V 的上界。 -/

namespace Collatz

def G9 : Prop :=
  ∃ K : ℕ, ∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S →
    3^wOdd w S < 2^S → K < wOdd w S → ¬ (2^S-3^wOdd w S) ∣ wRem w S

namespace G9
open G3_2

theorem large_quotient {w : ℕ → Bool} {S : ℕ} (hS : 1 ≤ S)
    (hw : WordPrimitive w S) (hlt : 3^wOdd w S < 2^S)
    (hR : 1 < wOdd w S) (hd : (2^S-3^wOdd w S) ∣ wRem w S) :
    3 ≤ G8.quotient w S := by
  obtain ⟨hp,hb⟩ := boehm_sontacchi hlt hd
  let n := G8.quotient w S
  have he : ∀ t < S, w t = trajWord n t := by
    intro t ht
    apply bit_inj
    rw [bit_trajWord]
    exact (hb t ht).symm
  have hm := (G8.primitive_iff (n := n) hS hp he).mp hw
  have hs : 2 < S := by
    by_contra! h
    have h1 : 9 ≤ 3^wOdd w S := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 2 ≤ wOdd w S from hR)
    have h2 : 2^S ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    omega
  change 3 ≤ n
  by_contra! hn
  apply hm 2 (by decide) hs
  change T^[2] n = n
  interval_cases n <;> decide

theorem iff_G8 : G9 ↔ G8 := by
  constructor
  · rintro ⟨K,hK⟩
    exact ⟨K,fun w S hs hw hlt _ hr => (G8.full_iff hlt).mpr (hK w S hs hw hlt hr)⟩
  · rintro ⟨K,hK⟩
    refine ⟨max K 1,fun w S hs hw hlt hr hd => ?_⟩
    have hq := large_quotient hs hw hlt (by omega) hd
    exact (G8.full_iff hlt).mp (hK w S hs hw hlt hq (by omega)) hd

theorem iff_G3 : G9 ↔ G3 := iff_G8.trans G8_iff_G3

def QuarticFloor (V : ℕ → ℕ → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ γ : Cycle, N < γ.R →
    a * (γ.R : ℝ)^4 ≤ V γ.n γ.S

def Saving (V : ℕ → ℕ → ℝ) : Prop :=
  ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ γ : Cycle,
    V γ.n γ.S ≤ C * (γ.R : ℝ)^((4 : ℝ)-ε)

theorem threshold {R a C ε V : ℝ} (hr : 0 < R) (ha : 0 < a) (he : 0 < ε)
    (lo : a*R^4 ≤ V) (hi : V ≤ C*R^((4:ℝ)-ε)) :
    R ≤ (C/a)^(1/ε) := by
  have h : (1*R)^4 ≤ (C/a)*R^((↑(4:ℕ):ℝ)-ε) := by
    rw [one_mul, div_mul_eq_mul_div]
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm, show ((4:ℕ):ℝ) = 4 by norm_num]
    exact lo.trans hi
  simpa using G7.R_le_of_moment_bound (p := 4) zero_lt_one he hr h

theorem of_saving {V : ℕ → ℕ → ℝ} (lo : QuarticFloor V) (hi : Saving V) : G9 := by
  obtain ⟨a,ha,N,hN⟩ := lo
  obtain ⟨C,ε,_,he,hC⟩ := hi
  apply iff_G3.mpr
  refine ⟨max N ⌈(C/a)^(1/ε)⌉₊, fun n S hn h1 h2 hs hp hm => ?_⟩
  let γ : Cycle := ⟨n,S,hn,h1,h2,hs,hp,hm⟩
  change γ.R ≤ _
  by_cases h : N < γ.R
  · have hr : 0 < (γ.R : ℝ) := by exact_mod_cast (show 0 < γ.R by omega)
    have ht := threshold hr ha he (hN γ h) (hC γ)
    apply le_max_of_le_right
    exact_mod_cast ht.trans (Nat.le_ceil _)
  · omega

theorem saving_of_G9 (V : ℕ → ℕ → ℝ) (h : G9) : Saving V := by
  obtain ⟨K,hK⟩ := iff_G3.mp h
  let F : Set (ℕ × ℕ) := Set.Iic ((3^(2*K),2*K) : ℕ × ℕ)
  obtain ⟨C,hC⟩ := ((Set.finite_Iic ((3^(2*K),2*K) : ℕ × ℕ)).image
    (fun t => V t.1 t.2)).bddAbove
  refine ⟨max C 1,4,by positivity,by norm_num,fun γ => ?_⟩
  have hr := hK γ.n γ.S γ.pos γ.ne1 γ.ne2 γ.len γ.closed γ.minimal
  have hs : γ.S ≤ 2*K :=
    (cycle_len_le γ.pos γ.closed (fun i _ => T_iter_pos γ.pos i) le_rfl).trans (by omega)
  have hd : G3Marked.mark γ.n ∣ G3Marked.mark (T^[γ.S] γ.n) := by rw [γ.closed]
  have hn : γ.n ≤ 3^(2*K) :=
    (Nat.le_add_right γ.n (1-γ.n%2)).trans
      ((G3Primes.gap γ.len (dvd_refl _) hd).trans (Nat.pow_le_pow_right (by decide) hs))
  have hf : (γ.n,γ.S) ∈ F := ⟨hn,hs⟩
  rw [sub_self,Real.rpow_zero,mul_one]
  exact le_trans (hC ⟨(γ.n,γ.S),hf,rfl⟩) (le_max_left _ _)

theorem iff_saving {V : ℕ → ℕ → ℝ} (lo : QuarticFloor V) : G9 ↔ Saving V :=
  ⟨saving_of_G9 V,of_saving lo⟩

end G9
end Collatz
