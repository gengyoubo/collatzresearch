import Std

/-! 第三十一篇。五条互不重叠的弧，仅检验终点模 27。 -/
namespace Collatz.TerminalGap

/-- 两段的额外费用缺一不可。 -/
theorem two_arcs {x y u v : Nat}
    (hx : 70 ≤ x ∧ x ≤ 71) (hy : 755 ≤ y ∧ y ≤ 814 ∧ y % 81 = 80)
    (hv : 144 ≤ v ∧ v ≤ 154 ∧ v % 27 = 13)
    (hmono : 243*u ≤ 64*v) :
    31*(2^54-3^34) + 295416123082619 ≤
      41841412812 * (16384*y-177147*x) + 56358560858112 * (64*v-243*u) := by
  have a : 677219 ≤ 16384*y-177147*x := by omega
  have b : 238 ≤ 64*v-243*u := by omega
  change 41453721104277865 + 295416123082619 ≤ _
  omega

/-- 换算到同一归一化高度以后，端点格差的总下界。 -/
theorem five_arcs {a b c d e f g h i j : Nat}
    (ha : a = 47)
    (hb : 429 ≤ b ∧ b ≤ 462 ∧ b % 27 = 22)
    (hd : 362 ≤ d ∧ d ≤ 390 ∧ d % 27 = 20)
    (hf : 306 ≤ f ∧ f ≤ 329 ∧ f % 27 = 20)
    (hh : 258 ≤ h ∧ h ≤ 278 ∧ h % 27 = 26)
    (hj : 435 ≤ j ∧ j ≤ 469 ∧ j % 27 = 26)
    (m2 : 27*c ≤ 16*d)
    (m3 : 27*e ≤ 16*f) (m4 : 27*g ≤ 8*h) (m5 : 27*i ≤ 8*j) :
    47*(2^54-3^34) + 1588242927321088 ≤
    3486784401 * (524288*b-4782969*a) +
    135413275557888 * (16*d-27*c) +
    160489808068608 * (16*f-27*e) +
    380420285792256 * (8*h-27*g) +
    225434243432448 * (8*j-27*i) := by
  have v1 : 13227209 ≤ 524288*b-4782969*a := by omega
  have v2 : 23 ≤ 16*d-27*c := by omega
  have v3 : 23 ≤ 16*f-27*e := by omega
  have v4 : 19 ≤ 8*h-27*g := by omega
  have v5 : 19 ≤ 8*j-27*i := by omega
  change 62849190061324505 + 1588242927321088 ≤ _
  omega

/-- 整数误差小于一个格距时，格点只能精确吻合。 -/
theorem small_gap {A B q : Int} (hq : 0 < q)
    (div : q ∣ A-B) (narrow : -q < A-B ∧ A-B < q) : A = B := by
  obtain ⟨k, hk⟩ := div
  have tri : k < 0 ∨ k = 0 ∨ 0 < k := by omega
  rcases tri with hn | hz | hp
  · have t : q*k ≤ q*(-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · rw [hz, Int.mul_zero] at hk
    omega
  · have t : q*1 ≤ q*k :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

end Collatz.TerminalGap
