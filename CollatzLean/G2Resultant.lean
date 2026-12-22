import Mathlib

/-! Resultant divisibility over composite moduli and a height-polynomial example. -/
namespace Collatz.G2Resultant

open Polynomial

/-- A common root mod M gives the entire modulus, including repeated factors. -/
theorem common_root_dvd {M : ℕ} (x : ZMod M) (f g : Polynomial ℤ)
    (hn : g.natDegree ≠ 0)
    (hf : eval₂ (Int.castRingHom (ZMod M)) x f = 0)
    (hg : eval₂ (Int.castRingHom (ZMod M)) x g = 0) :
    (M : ℤ) ∣ f.resultant g f.natDegree g.natDegree := by
  obtain ⟨p, q, _, _, h⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inr hn)
  have h' := congrArg (eval₂ (Int.castRingHom (ZMod M)) x) h
  -- 分两步化简。`C : ℤ →+* ℤ[X]` 本身就是从 ℤ 出发的环同态，`eq_intCast` 会先把
  -- 内层的 `C r` 改成 `↑r`，之后 `eval₂_C` 就用不上了。所以先只用 `eval₂_C`，
  -- 等 `C r` 变成 `Int.castRingHom (ZMod M) r` 之后再用 `eq_intCast`。
  simp only [eval₂_add, eval₂_mul, hf, hg, zero_mul, mul_zero, add_zero, eval₂_C] at h'
  simp only [eq_intCast] at h'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h'.symm

variable {A : Type*} [CommRing A]

/-- Removing the geometric sum from the gap polynomial. -/
theorem shorten (x f p u v : A) (m b : ℕ)
    (hb : 2*x^b = 3)
    (h : (1-x^m)*p = u-x^b*v)
    (hf : f = 1 + (x-1)*p) :
    2*(∑ i ∈ Finset.range m, x^i)*f =
      2*((∑ i ∈ Finset.range m, x^i)-u) + 3*v := by
  rw [hf]
  have he := geom_sum_mul x m
  linear_combination 2*p*he - 2*h + v*hb

/-- The relation 5S-8R=1 reduces the evaluation to 243/256. -/
theorem linear_relation (x : A) (k : ℕ)
    (hr : x^(5*k+3) = 2) (hs : x^(8*k+5) = 3) :
    256*x = 243 := by
  calc
    256*x = (x^(5*k+3))^8*x := by rw [hr]; ring
    _ = (x^(8*k+5))^5 := by
      rw [← pow_mul, ← pow_mul, ← pow_succ]
      congr 1
      omega
    _ = 243 := by rw [hs]; ring

/-- Explicit integer Bézout identity for 2+5X² and 256X-243. -/
theorem linear_certificate (x : A) :
    256^2*(2+5*x^2) - 5*(256*x+243)*(256*x-243) = 426317 := by ring

theorem family_dvd {M : ℕ} (x : ZMod M) (k : ℕ)
    (hr : x^(5*k+3) = 2) (hs : x^(8*k+5) = 3)
    (hp : 2+5*x^2 = 0) : M ∣ 426317 := by
  have he := linear_certificate x
  rw [linear_relation x k hr hs, hp] at he
  rw [← ZMod.natCast_eq_zero_iff]
  simpa using he.symm

end Collatz.G2Resultant

#print axioms Collatz.G2Resultant.common_root_dvd
#print axioms Collatz.G2Resultant.shorten
#print axioms Collatz.G2Resultant.linear_relation
#print axioms Collatz.G2Resultant.family_dvd
