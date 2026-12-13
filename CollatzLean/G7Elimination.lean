import CollatzLean.GcdBound

/-!
# G7：两个互补块的多项式消元

在 3^m 处消去一次式和二次式的公共根。先提出两个块平移量的公因子 g，
使最后的界只含一个 g。多项式恒等式在任意交换环成立。
-/
namespace Collatz.G7
open Polynomial

/-- (bTu+av)g 与 ac−bT² 的消元证书。 -/
theorem eliminate_quad {K : Type*} [CommRing K] (a b c g u v T : K) :
    g * (b*T*u + a*v) * (b*T*u - a*v) +
      (a*c - b*T^2) * (g*b*u^2) =
    a * (g * (c*b*u^2 - a*v^2)) := by ring

/-- 第一块长 h、有 m 个奇数步，第二块长 k、有 m+e 个奇数步。 -/
def certificate (h k e : ℕ) (g u v : ℤ) : ℤ :=
  g * (2 ^ (k - h) * 3 ^ e * u^2 - 2 ^ (h - k) * v^2)

theorem two_block_dvd {h k m e : ℕ} {g u v G : ℤ}
    (hc : G ∣ 3 ^ (m+e) * (g*u) + 2 ^ h * (g*v))
    (hd : G ∣ 2 ^ (h+k) - 3 ^ (m+(m+e)))
    (hcop : IsCoprime G 2) :
    G ∣ certificate h k e g u v := by
  have h1 : G ∣ g * (3^e * 3^m * u + 2^h * v) := by
    convert hc using 1
    ring
  have h2 : G ∣ 2^h * 2^k - 3^e * (3^m)^2 := by
    convert hd using 1
    ring
  have he := eliminate_quad ((2:ℤ)^h) (3^e) (2^k) g u v (3^m)
  have h3 : G ∣ 2^h * (g * (2^k * 3^e * u^2 - 2^h * v^2)) := by
    rw [← he]
    exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 := (hcop.pow_right (n := h)).dvd_of_dvd_mul_left h3
  have heq : 2 ^ min h k * certificate h k e g u v =
      g * (2^k * 3^e * u^2 - 2^h * v^2) := by
    have ha : (2:ℤ)^k = 2 ^ min h k * 2 ^ (k-h) := by
      rw [← pow_add, show min h k + (k-h) = k by omega]
    have hb : (2:ℤ)^h = 2 ^ min h k * 2 ^ (h-k) := by
      rw [← pow_add, show min h k + (h-k) = h by omega]
    unfold certificate
    rw [ha, hb]
    ring
  exact hcop.pow_right.dvd_of_dvd_mul_left (heq.symm ▸ h4 :
    G ∣ 2 ^ min h k * certificate h k e g u v)

theorem G_dvd_certificate (x y : ℕ → Bool) (h k m e : ℕ) (g u v : ℤ)
    (hlen : 0 < h+k) (hx : wOdd x h = m) (hy : wOdd y k = m+e)
    (hu : (wRem x h : ℤ) = g*u) (hv : (wRem y k : ℤ) = g*v) :
    (wG (appendW h x y) (h+k) : ℤ) ∣ certificate h k e g u v := by
  let w := appendW h x y
  have hc : (wG w (h+k) : ℤ) ∣ (wRem w (h+k) : ℤ) := Int.gcd_dvd_left _ _
  have hd := G_dvd_D w (h+k)
  have hcop : IsCoprime (wG w (h+k) : ℤ) 2 := by
    apply IsCoprime.of_isCoprime_of_dvd_left _ hd
    unfold wD
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hlen.ne'
    rw [hl]
    exact D_coprime_two _ _
  unfold wD at hd
  unfold w at hc hd hcop
  rw [wRem_append, hy] at hc
  push_cast at hc
  rw [hu, hv] at hc
  rw [wOdd_append, hx, hy] at hd
  exact two_block_dvd hc hd hcop

theorem no_cycle_of_certificate (x y : ℕ → Bool) (h k m e : ℕ) (g u v : ℤ)
    (hlen : 0 < h+k) (hx : wOdd x h = m) (hy : wOdd y k = m+e)
    (hu : (wRem x h : ℤ) = g*u) (hv : (wRem y k : ℤ) = g*v)
    (hne : certificate h k e g u v ≠ 0)
    (hlt : |certificate h k e g u v| < wD (appendW h x y) (h+k)) :
    ¬ wD (appendW h x y) (h+k) ∣ (wRem (appendW h x y) (h+k) : ℤ) := by
  have hd := G_dvd_certificate x y h k m e g u v hlen hx hy hu hv
  exact not_dvd_of_G_lt (Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hd)) hlt

/-! ## 三个切口的联合消元 -/

/-- 块内平移量 U，块外 V，a=2^h，b=3^m，c=2^(S-h)，d=3^(R-m)。
把未约分的两块证书乘上 ab，改写成只含整圈分子和 D 的式子。 -/
theorem raw_certificate {K : Type*} [CommRing K] (a b c d U V : K) :
    a*b*(d*c*U^2 - b*a*V^2) =
    (b*d) * ((a*c-b*d)*U^2 + 2*b*U*(d*U+a*V)) - b^2*(d*U+a*V)^2 := by
  ring

/-- 在模 H 的环中使用。A=3^R，x,y 是连续两个奇数点的未约分分子，
首个间距为 1。三张证书同时为零，迫使 5x 和 5D 同时为零。 -/
theorem three_cut_elimination {K : Type*} [CommRing K] (A D x y : K)
    (hA : IsUnit A) (h6 : IsUnit (6 : K))
    (hr : 2*y = 3*x + D)
    (h01 : A*(D + 6*x) - 9*x^2 = 0)
    (h12 : A*(D + 6*y) - 9*y^2 = 0)
    (h02 : A*(25*D + 90*x) - 81*x^2 = 0) :
    5*x = 0 ∧ 5*D = 0 := by
  have hy : y^2 = 0 := by
    apply (h6.pow 2).mul_left_cancel
    linear_combination h02 - 9*h01 - 4*h12 + 12*A*hr
  have hDy : D + 6*y = 0 := by
    apply hA.mul_left_cancel
    linear_combination h12 + 9*hy
  have hxy : 3*x = 8*y := by linear_combination -hr - hDy
  have hx : x^2 = 0 := by
    apply (h6.pow 2).mul_left_cancel
    linear_combination 4*(3*x+8*y)*hxy + 256*hy
  have hDx : D + 6*x = 0 := by
    apply hA.mul_left_cancel
    linear_combination h01 + 9*hx
  have he : x = y := by
    apply h6.mul_left_cancel
    linear_combination hDx - hDy
  have h5 : 5*x = 0 := by linear_combination hr + hDx + 2*he
  exact ⟨h5, by linear_combination 5*hDx - 6*h5⟩

/-- 若 G ∣ H ∣ 5G，且 H 与 D 的最大公因数是 G，
则 5≤q=D/G 排除了临界等号 H=D。 -/
theorem three_cut_threshold {G H D q : ℕ} (hG : 0 < G) (hH : 0 < H)
    (hGH : G ∣ H) (h5 : H ∣ 5*G) (hgcd : Nat.gcd H D = G)
    (hD : D = G*q) (hq : q = 1 ∨ 5 ≤ q) : 1 < q ↔ H < D := by
  have hle := Nat.le_of_dvd (show 0 < 5*G by omega) h5
  have hlow := Nat.le_of_dvd hH hGH
  rcases hq with h | h
  · rw [h, mul_one] at hD
    omega
  · have hbig : 5*G ≤ D := by
      rw [hD, mul_comm 5 G]
      exact Nat.mul_le_mul_left G h
    have hne : H ≠ D := by
      intro he
      rw [he, Nat.gcd_self] at hgcd
      omega
    omega

end Collatz.G7
