import CollatzLean.CycleLength

/-!
# 块结构：m-循环

把循环的奇偶串按"连续奇数步"分成块，块数记为 m（`blockCount`：偶 → 奇的转折次数）。

1. **块不等式**（`cycle_block_bound`）：n 为奇数、T^k n = n、所有元素 ≥ B，则
   2^S·B^m ≤ 3^R·(B + 1)^m，即 0 < S ln 2 − R ln 3 ≤ m ln(1 + 1/B)。
   和 `cycle_min_bound` 的 2^S·B^R ≤ (3B + 1)^R 比，右边的 R 换成了块数 m。
   证明：令 y = x + 1，奇数步 y ↦ (3/2)y，偶数步 2y' = y + 1；一段偶数步 x₀ → x₀/2^b
   的增益伸缩成 2^b(x_b + 1)/(x₀ + 1) < 1 + 1/x_b，x_b 是下一块的起点（≥ B）。
   Lean 里写成按步归纳的整数不变量（`traj_block`）。
2. **m-循环长度下界**（`mcycle_R_ge`）：Farey 夹逼 p/q < log₂3 < p'/q'，若
   3^{q'}(B + 1)^m < 2^{p'}B^m（p'/q' 离 log₂3 不太近）且 2mq' ≤ B，则 R ≥ q + q'、S ≥ p + p'。
3. **1-循环（Steiner 型）**：先 R 个奇数步、再 S − R 个偶数步。
   * 进位：连续 a 个奇数步 ⇒ 2^a ∣ n + 1（`two_pow_dvd_succ`），于是 n ≥ 2^R − 1；
   * 循环方程：n·D = 3^R − 2^R < 3^R；
   * **Baker 型假设** `LinFormLower c R₀`：R ≥ R₀ 时 3^R ≤ R^c·(2^S − 3^R)；
   * 合起来 2^R ≤ R^c（`one_cycle_bound`）。再配合 `CycleLength` 的 R ≥ 2966（B = 2^20），
     只要 c ≤ 200、R₀ ≤ 2966，就没有非平凡 1-循环（`no_one_cycle`）。

Baker 理论给出的是 |S ln 2 − R ln 3| ≥ R^{−C} 型下界（文献中 log 2、log 3 的显式常数约为 13，
需核对原文），它推出 `LinFormLower` 且 c 远小于 200。这里不形式化 Baker 理论，
和 `VerifiedBelow` 一样作为假设。

**m ≥ 2 为什么没有闭合**：1-循环里唯一的块起点就是最小元，进位给出它 ≥ 2^R − 1（指数大），
循环方程加 Baker 给出它 ≤ R^c（多项式），矛盾。m ≥ 2 时，进位只给出最长块的起点 ≥ 2^{R/m} − 1，
而 Baker 只控制最小元，两者之间的比例没有先验上界；文献（Simons–de Weger、Hercher）
要用多个对数线性型和格约化处理，这里没有做。
-/

namespace Collatz.BlockCycles

open Collatz.CycleLength (VerifiedBelow)

/-! ## 块数与块不等式 -/

/-- 前 j 步中"偶 → 奇"转折的次数（循环时就是奇数块的个数）。 -/
def blockCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => blockCount n j + (if T^[j] n % 2 = 0 ∧ T^[j + 1] n % 2 = 1 then 1 else 0)

/-- **按步归纳的不变量**：若轨道上所有奇数元素 ≥ B，则
2^j·(x_j + x_j mod 2)·B^{m_j} ≤ 3^{R_j}·(n + 1)·(B + 1)^{m_j}。 -/
theorem traj_block {n B : ℕ} (hodd : ∀ i, T^[i] n % 2 = 1 → B ≤ T^[i] n) (j : ℕ) :
    2 ^ j * (T^[j] n + T^[j] n % 2) * B ^ blockCount n j ≤
      3 ^ oddCount j n * (n + 1) * (B + 1) ^ blockCount n j := by
  induction j with
  | zero =>
    simp only [blockCount, oddCount, Function.iterate_zero, Function.iterate_zero_apply, id_eq,
      pow_zero, one_mul, mul_one]
    omega
  | succ j ih =>
    have hT : 2 * T^[j + 1] n = 3 ^ (T^[j] n % 2) * T^[j] n + T^[j] n % 2 := by
      rw [Function.iterate_succ_apply']; exact two_mul_T _
    have hBy : T^[j + 1] n % 2 = 1 → B ≤ T^[j + 1] n := hodd (j + 1)
    have ho : oddCount (j + 1) n = oddCount j n + T^[j] n % 2 := rfl
    have hb : blockCount n (j + 1) = blockCount n j +
        (if T^[j] n % 2 = 0 ∧ T^[j + 1] n % 2 = 1 then 1 else 0) := rfl
    rw [ho, hb]
    generalize T^[j + 1] n = y at hT hBy ⊢
    generalize T^[j] n = x at hT ih ⊢
    split_ifs with hc
    · -- 偶 → 奇：块数加一，用 y ≥ B
      obtain ⟨hx, hy⟩ := hc
      rw [hx, hy, add_zero]
      rw [hx, pow_zero, one_mul, add_zero] at hT
      rw [hx, add_zero] at ih
      have hBy' := hBy hy
      have hy1 : 0 < y := by omega
      have h1 : (y + 1) * B ≤ (B + 1) * y := by nlinarith
      have ih' : 2 ^ (j + 1) * y * B ^ blockCount n j ≤
          3 ^ oddCount j n * (n + 1) * (B + 1) ^ blockCount n j := by
        calc 2 ^ (j + 1) * y * B ^ blockCount n j = 2 ^ j * (2 * y) * B ^ blockCount n j := by ring
          _ = 2 ^ j * x * B ^ blockCount n j := by rw [hT]
          _ ≤ _ := ih
      have key : 2 ^ (j + 1) * (y + 1) * B ^ (blockCount n j + 1) * y ≤
          3 ^ oddCount j n * (n + 1) * (B + 1) ^ (blockCount n j + 1) * y := by
        calc 2 ^ (j + 1) * (y + 1) * B ^ (blockCount n j + 1) * y
            = (2 ^ (j + 1) * y * B ^ blockCount n j) * ((y + 1) * B) := by ring
          _ ≤ (3 ^ oddCount j n * (n + 1) * (B + 1) ^ blockCount n j) * ((B + 1) * y) :=
              Nat.mul_le_mul ih' h1
          _ = 3 ^ oddCount j n * (n + 1) * (B + 1) ^ (blockCount n j + 1) * y := by ring
      exact Nat.le_of_mul_le_mul_right key hy1
    · show 2 ^ (j + 1) * (y + y % 2) * B ^ blockCount n j ≤
        3 ^ (oddCount j n + x % 2) * (n + 1) * (B + 1) ^ blockCount n j
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx
      · -- 偶 → 偶
        have hy : y % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one y with h | h
          · exact h
          · exact absurd ⟨hx, h⟩ hc
        rw [hx, add_zero, hy, add_zero]
        rw [hx, pow_zero, one_mul, add_zero] at hT
        rw [hx, add_zero] at ih
        calc 2 ^ (j + 1) * y * B ^ blockCount n j = 2 ^ j * (2 * y) * B ^ blockCount n j := by ring
          _ = 2 ^ j * x * B ^ blockCount n j := by rw [hT]
          _ ≤ _ := ih
      · -- 奇数步
        rw [hx]
        rw [hx, pow_one] at hT
        rw [hx] at ih
        have h1 : y + y % 2 ≤ y + 1 := by omega
        have h2 : 2 * (y + 1) = 3 * (x + 1) := by omega
        calc 2 ^ (j + 1) * (y + y % 2) * B ^ blockCount n j
            ≤ 2 ^ (j + 1) * (y + 1) * B ^ blockCount n j :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
          _ = 2 ^ j * (2 * (y + 1)) * B ^ blockCount n j := by ring
          _ = 2 ^ j * (3 * (x + 1)) * B ^ blockCount n j := by rw [h2]
          _ = 3 * (2 ^ j * (x + 1) * B ^ blockCount n j) := by ring
          _ ≤ 3 * (3 ^ oddCount j n * (n + 1) * (B + 1) ^ blockCount n j) := Nat.mul_le_mul_left 3 ih
          _ = 3 ^ (oddCount j n + 1) * (n + 1) * (B + 1) ^ blockCount n j := by ring

/-- **块不等式**：n 奇、T^k n = n、所有元素 ≥ B ⇒ 2^S·B^m ≤ 3^R·(B + 1)^m（m = 块数）。 -/
theorem cycle_block_bound {n k B : ℕ} (hodd : n % 2 = 1) (hk : 1 ≤ k) (hper : T^[k] n = n)
    (hmin : ∀ i < k, B ≤ T^[i] n) :
    2 ^ k * B ^ blockCount n k ≤ 3 ^ oddCount k n * (B + 1) ^ blockCount n k := by
  have hp : Function.IsPeriodicPt T k n := hper
  have hall : ∀ i, T^[i] n % 2 = 1 → B ≤ T^[i] n := fun i _ => by
    rw [← hp.iterate_mod_apply i]; exact hmin _ (Nat.mod_lt _ (by omega))
  have h := traj_block hall k
  rw [hper, hodd] at h
  have h' : 2 ^ k * B ^ blockCount n k * (n + 1) ≤
      3 ^ oddCount k n * (B + 1) ^ blockCount n k * (n + 1) := by
    calc 2 ^ k * B ^ blockCount n k * (n + 1) = 2 ^ k * (n + 1) * B ^ blockCount n k := by ring
      _ ≤ 3 ^ oddCount k n * (n + 1) * (B + 1) ^ blockCount n k := h
      _ = 3 ^ oddCount k n * (B + 1) ^ blockCount n k * (n + 1) := by ring
  exact Nat.le_of_mul_le_mul_right h' (by omega)

/-- 块不等式（由验证界）：所有 n < B 都到 1 ⇒ 非平凡循环满足 2^S·B^m ≤ 3^R·(B + 1)^m。 -/
theorem block_bound_of_verified {B n k : ℕ} (hV : VerifiedBelow B) (hodd : n % 2 = 1)
    (h1 : n ≠ 1) (h2 : n ≠ 2) (hk : 1 ≤ k) (hper : T^[k] n = n) :
    2 ^ k * B ^ blockCount n k ≤ 3 ^ oddCount k n * (B + 1) ^ blockCount n k :=
  cycle_block_bound hodd hk hper
    (CycleLength.cycle_ge_of_verified hV (by omega) h1 h2 hk hper)

/-! ## 一个初等幂不等式 -/

/-- (B + 1)^N·(B − N) ≤ B^{N+1}（N ≤ B），即 (1 + 1/B)^N ≤ 1/(1 − N/B)。 -/
theorem succ_pow_mul_le (B N : ℕ) (h : N ≤ B) : (B + 1) ^ N * (B - N) ≤ B ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨t, rfl⟩ : ∃ t, B = N + 1 + t := ⟨B - (N + 1), by omega⟩
    have e1 : N + 1 + t - (N + 1) = t := by omega
    have e2 : N + 1 + t - N = t + 1 := by omega
    have ih' := ih (by omega)
    rw [e2] at ih'
    rw [e1]
    calc (N + 1 + t + 1) ^ (N + 1) * t = (N + 1 + t + 1) ^ N * ((N + 1 + t + 1) * t) := by ring
      _ ≤ (N + 1 + t + 1) ^ N * ((N + 1 + t) * (t + 1)) :=
          Nat.mul_le_mul_left _ (by nlinarith)
      _ = (N + 1 + t) * ((N + 1 + t + 1) ^ N * (t + 1)) := by ring
      _ ≤ (N + 1 + t) * (N + 1 + t) ^ (N + 1) := Nat.mul_le_mul_left _ ih'
      _ = (N + 1 + t) ^ (N + 1 + 1) := by ring

/-- 2N ≤ B ⇒ (B + 1)^N ≤ 2·B^N。 -/
theorem succ_pow_le_two_mul (B N : ℕ) (h : 2 * N ≤ B) : (B + 1) ^ N ≤ 2 * B ^ N := by
  rcases Nat.eq_zero_or_pos B with hB | hB
  · have hN : N = 0 := by omega
    subst hN; simp
  · have key : (B + 1) ^ N * B ≤ 2 * B ^ N * B := by
      calc (B + 1) ^ N * B ≤ (B + 1) ^ N * (2 * (B - N)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * ((B + 1) ^ N * (B - N)) := by ring
        _ ≤ 2 * B ^ (N + 1) := Nat.mul_le_mul_left _ (succ_pow_mul_le B N (by omega))
        _ = 2 * B ^ N * B := by ring
    exact Nat.le_of_mul_le_mul_right key hB

/-! ## m-循环的长度下界（Farey） -/

/-- **整数形式**：3^R < 2^S、2^S·B^m ≤ 3^R·(B + 1)^m，Farey 邻居 p'q = pq' + 1，
2^p < 3^q，3^{q'}(B + 1)^m < 2^{p'}B^m，2mq' ≤ B ⇒ R ≥ q + q'。 -/
theorem farey_block {S R B m p q p' q' : ℕ} (hR : 1 ≤ R) (hq' : 1 ≤ q') (hlt : 3 ^ R < 2 ^ S)
    (hblk : 2 ^ S * B ^ m ≤ 3 ^ R * (B + 1) ^ m) (hdet : p' * q = p * q' + 1)
    (hlo : 2 ^ p < 3 ^ q) (hhi : 3 ^ q' * (B + 1) ^ m < 2 ^ p' * B ^ m)
    (hsmall : 2 * (m * q') ≤ B) : q + q' ≤ R := by
  have hl := CycleLength.lo_of hlo hlt hR
  have hbb : B ^ m ≤ (B + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ B) m
  rcases lt_trichotomy (S * q') (p' * R) with h | h | h
  · exact CycleLength.farey_lower hdet hl h
  · -- S/R = p'/q'：gcd(p', q') = 1 ⇒ R = q't，矛盾
    exfalso
    have hg : Nat.gcd q' p' ∣ 1 := by
      have h1 : Nat.gcd q' p' ∣ p' * q := Dvd.dvd.mul_right (Nat.gcd_dvd_right q' p') q
      have h2 : Nat.gcd q' p' ∣ p * q' := Dvd.dvd.mul_left (Nat.gcd_dvd_left q' p') p
      have h3 := Nat.dvd_sub h1 h2
      rwa [hdet, Nat.add_sub_cancel_left] at h3
    have hcop : Nat.Coprime q' p' := Nat.dvd_one.mp hg
    have hd : q' ∣ p' * R := ⟨S, by rw [← h, Nat.mul_comm]⟩
    obtain ⟨t, rfl⟩ := hcop.dvd_of_dvd_mul_left hd
    have ht : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, Nat.mul_zero] at hR; omega
      · exact h0
    have hS : S = p' * t := Nat.eq_of_mul_eq_mul_right hq' (by rw [h]; ring)
    subst hS
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    generalize B ^ m = b at hblk hhi hbb
    generalize (B + 1) ^ m = b1 at hblk hhi hbb
    have h2 : (3 ^ q' * b1) ^ (s + 1) < (2 ^ p' * b) ^ (s + 1) := Nat.pow_lt_pow_left hhi (by omega)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h2
    have : 2 ^ (p' * (s + 1)) * b ^ (s + 1) < 2 ^ (p' * (s + 1)) * b ^ (s + 1) :=
      calc 2 ^ (p' * (s + 1)) * b ^ (s + 1) = (2 ^ (p' * (s + 1)) * b) * b ^ s := by ring
        _ ≤ (3 ^ (q' * (s + 1)) * b1) * b ^ s := Nat.mul_le_mul_right _ hblk
        _ ≤ (3 ^ (q' * (s + 1)) * b1) * b1 ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbb s)
        _ = 3 ^ (q' * (s + 1)) * b1 ^ (s + 1) := by ring
        _ < 2 ^ (p' * (s + 1)) * b ^ (s + 1) := h2
    exact lt_irrefl _ this
  · -- S/R > p'/q'：S − Rα ≥ 1/q' > m·log₂(1 + 1/B)，矛盾
    exfalso
    have h3 : 3 ^ q' < 2 ^ p' := by
      by_contra hge
      have : 2 ^ p' * B ^ m ≤ 3 ^ q' * (B + 1) ^ m :=
        Nat.mul_le_mul (not_lt.mp hge) hbb
      omega
    have h4 : 3 ^ (R * q') < 2 ^ (p' * R) := by
      rw [show R * q' = q' * R from Nat.mul_comm _ _, pow_mul, pow_mul]
      exact Nat.pow_lt_pow_left h3 (by omega)
    have h5 : 2 * 2 ^ (p' * R) ≤ 2 ^ (S * q') := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) h
    have h7 : (2 ^ S * B ^ m) ^ q' ≤ (3 ^ R * (B + 1) ^ m) ^ q' := Nat.pow_le_pow_left hblk q'
    simp only [mul_pow, ← pow_mul] at h7
    generalize m * q' = N at h7 hsmall
    have h6 : (B + 1) ^ N ≤ 2 * B ^ N := succ_pow_le_two_mul B N hsmall
    have hpos : 0 < B ^ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0, pow_zero]; norm_num
      · exact pow_pos (by omega) _
    have : 2 * 2 ^ (p' * R) * B ^ N < 2 * 2 ^ (p' * R) * B ^ N :=
      calc 2 * 2 ^ (p' * R) * B ^ N ≤ 2 ^ (S * q') * B ^ N := Nat.mul_le_mul_right _ h5
        _ ≤ 3 ^ (R * q') * (B + 1) ^ N := h7
        _ ≤ 3 ^ (R * q') * (2 * B ^ N) := Nat.mul_le_mul_left _ h6
        _ = 2 * B ^ N * 3 ^ (R * q') := by ring
        _ < 2 * B ^ N * 2 ^ (p' * R) := mul_lt_mul_of_pos_left h4 (Nat.mul_pos two_pos hpos)
        _ = 2 * 2 ^ (p' * R) * B ^ N := by ring
    exact lt_irrefl _ this

/-- n 奇 ⇒ 至少一个奇数步。 -/
theorem one_le_oddCount {n : ℕ} (h : n % 2 = 1) (j : ℕ) : 1 ≤ oddCount (j + 1) n := by
  induction j with
  | zero =>
    show 1 ≤ oddCount 0 n + T^[0] n % 2
    simp only [oddCount, Function.iterate_zero, id_eq]
    omega
  | succ j ih =>
    show 1 ≤ oddCount (j + 1) n + T^[j + 1] n % 2
    omega

/-- **m-循环长度下界**：块数 ≤ m 的循环（所有元素 ≥ B），在 Farey 条件下 R ≥ q + q'、S ≥ p + p'。 -/
theorem mcycle_R_ge {n k B m p q p' q' : ℕ} (hodd : n % 2 = 1) (hk : 1 ≤ k)
    (hper : T^[k] n = n) (hmin : ∀ i < k, B ≤ T^[i] n) (hm : blockCount n k ≤ m)
    (hq' : 1 ≤ q') (hdet : p' * q = p * q' + 1) (hlo : 2 ^ p < 3 ^ q)
    (hhi : 3 ^ q' * (B + 1) ^ m < 2 ^ p' * B ^ m) (hsmall : 2 * (m * q') ≤ B) :
    q + q' ≤ oddCount k n ∧ p + p' ≤ k := by
  have hn : 1 ≤ n := by omega
  have hblk0 := cycle_block_bound hodd hk hper hmin
  have hblk : 2 ^ k * B ^ m ≤ 3 ^ oddCount k n * (B + 1) ^ m := by
    obtain ⟨d, hd⟩ : ∃ d, m = blockCount n k + d := ⟨m - blockCount n k, by omega⟩
    rw [hd]
    calc 2 ^ k * B ^ (blockCount n k + d) = (2 ^ k * B ^ blockCount n k) * B ^ d := by ring
      _ ≤ (3 ^ oddCount k n * (B + 1) ^ blockCount n k) * (B + 1) ^ d :=
          Nat.mul_le_mul hblk0 (Nat.pow_le_pow_left (Nat.le_succ B) d)
      _ = 3 ^ oddCount k n * (B + 1) ^ (blockCount n k + d) := by ring
  have hR : 1 ≤ oddCount k n := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact one_le_oddCount hodd j
  have hlt := cycle_pow_lt hn hk hper
  have hRq := farey_block hR hq' hlt hblk hdet hlo hhi hsmall
  refine ⟨hRq, ?_⟩
  have hl := CycleLength.lo_of hlo hlt hR
  have hq1 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, pow_zero] at hlo
      have := pow_pos (by norm_num : (0 : ℕ) < 2) p
      omega
    · exact h
  have h3 : p * (q + q') ≤ p * oddCount k n := Nat.mul_le_mul_left p hRq
  have h4 : (p + p') * q ≤ k * q := by nlinarith [hdet, h3, hl]
  exact Nat.le_of_mul_le_mul_right h4 hq1

/-! ## 1-循环：进位 + Baker 型假设 -/

/-- **进位**：连续 a 个奇数步 ⇒ 2^a ∣ n + 1。 -/
theorem two_pow_dvd_succ {a : ℕ} : ∀ {n : ℕ}, (∀ i < a, T^[i] n % 2 = 1) → 2 ^ a ∣ n + 1 := by
  induction a with
  | zero => intro n _; simp
  | succ a ih =>
    intro n h
    have h0 : n % 2 = 1 := h 0 (by omega)
    have hT : 2 * T n = 3 * n + 1 := by
      have := two_mul_T n
      rw [h0, pow_one] at this
      exact this
    have hrest : ∀ i < a, T^[i] (T n) % 2 = 1 := fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    have hd := ih hrest
    have e : (T n + 1) * 2 = (n + 1) * 3 := by omega
    have h3 : 2 ^ (a + 1) ∣ (n + 1) * 3 := by
      rw [pow_succ, ← e]
      exact Nat.mul_dvd_mul hd (dvd_refl 2)
    exact (Nat.Coprime.pow_left (a + 1) (by first | decide | norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_right h3

/-- 1-循环（先 R 个奇数步、再偶数步直到 k）：奇数步数 = R，常数项 c = 3^R − 2^R。 -/
theorem one_block_counts {n R k : ℕ} (hodd : ∀ i < R, T^[i] n % 2 = 1)
    (heven : ∀ i, R ≤ i → i < k → T^[i] n % 2 = 0) (hRk : R ≤ k) :
    oddCount k n = R ∧ rem k n + 2 ^ R = 3 ^ R := by
  have h1 : ∀ j ≤ R, oddCount j n = j ∧ rem j n + 2 ^ j = 3 ^ j := by
    intro j hj
    induction j with
    | zero => simp [oddCount, rem]
    | succ j ih =>
      obtain ⟨ho, hr⟩ := ih (by omega)
      have hj' : T^[j] n % 2 = 1 := hodd j (by omega)
      refine ⟨?_, ?_⟩
      · show oddCount j n + T^[j] n % 2 = j + 1
        omega
      · show 3 ^ (T^[j] n % 2) * rem j n + T^[j] n % 2 * 2 ^ j + 2 ^ (j + 1) = 3 ^ (j + 1)
        rw [hj', pow_one, one_mul, pow_succ, pow_succ]
        linarith
  have h2 : ∀ d, R + d ≤ k → oddCount (R + d) n = R ∧ rem (R + d) n + 2 ^ R = 3 ^ R := by
    intro d hd
    induction d with
    | zero => exact h1 R le_rfl
    | succ d ih =>
      obtain ⟨ho, hr⟩ := ih (by omega)
      have he : T^[R + d] n % 2 = 0 := heven (R + d) (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · show oddCount (R + d) n + T^[R + d] n % 2 = R
        omega
      · show 3 ^ (T^[R + d] n % 2) * rem (R + d) n + T^[R + d] n % 2 * 2 ^ (R + d) + 2 ^ R = 3 ^ R
        rw [he, pow_zero, one_mul, zero_mul, add_zero]
        exact hr
  obtain ⟨d, rfl⟩ : ∃ d, k = R + d := ⟨k - R, by omega⟩
  exact h2 d le_rfl

/-- 连续奇数步加上随后的偶数步给出块首尾之间的精确方程。 -/
theorem run_descent_eq {x v a : ℕ} (hodd : ∀ i < v, T^[i] x % 2 = 1)
    (heven : ∀ i, v ≤ i → i < v + a → T^[i] x % 2 = 0) :
    2 ^ v * (2 ^ a * T^[v + a] x + 1) = 3 ^ v * (x + 1) := by
  obtain ⟨hcount, hrem⟩ := one_block_counts hodd heven (by omega)
  have hs := k_step x (v + a)
  rw [hcount] at hs
  calc
    _ = 2 ^ (v + a) * T^[v + a] x + 2 ^ v := by rw [pow_add]; ring
    _ = 3 ^ v * x + (rem (v + a) x + 2 ^ v) := by rw [hs]; ring
    _ = _ := by rw [hrem]; ring

/-- 从一个奇数段降到段尾时，段尾和偶数步数满足相应的 (3)-进同余。 -/
theorem run_descent_dvd {x v a h : ℕ} (hv : h ≤ v)
    (hodd : ∀ i < v, T^[i] x % 2 = 1)
    (heven : ∀ i, v ≤ i → i < v + a → T^[i] x % 2 = 0) :
    3 ^ h ∣ 2 ^ a * T^[v + a] x + 1 := by
  have hc : (3 ^ v).Coprime (2 ^ v) :=
    Nat.Coprime.pow_left v (Nat.Coprime.pow_right v (by decide : Nat.Coprime 3 2))
  refine (pow_dvd_pow 3 hv).trans (hc.dvd_of_dvd_mul_left ?_)
  rw [run_descent_eq hodd heven]
  exact dvd_mul_right _ _

/-- 两个奇数段尾满足同一深度的同余时，过近的偶数步数会强制它们相同。 -/
theorem descent_head_eq_of_close {h a b y z U : ℕ} (hab : a ≤ b)
    (hy : 3 ^ h ∣ 2 ^ a * y + 1) (hz : 3 ^ h ∣ 2 ^ b * z + 1)
    (hyodd : y % 2 = 1) (hyU : y ≤ U) (hzU : z ≤ U)
    (hsmall : 2 ^ (b - a) * U < 3 ^ h) : a = b ∧ y = z := by
  have hmod := (Nat.modEq_zero_iff_dvd.mpr hy).trans (Nat.modEq_zero_iff_dvd.mpr hz).symm
  have hmod := Nat.ModEq.add_right_cancel' 1 hmod
  have hbpow : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_of_le hab]
  rw [hbpow, mul_assoc] at hmod
  have hc : (3 ^ h).Coprime (2 ^ a) :=
    Nat.Coprime.pow_left h (Nat.Coprime.pow_right a (by decide : Nat.Coprime 3 2))
  have hcancel := Nat.ModEq.cancel_left_of_coprime hc hmod
  have hylt : y < 3 ^ h := hyU.trans_lt ((Nat.le_mul_of_pos_left U (by positivity)).trans_lt hsmall)
  have hzlt : 2 ^ (b - a) * z < 3 ^ h := (Nat.mul_le_mul_left _ hzU).trans_lt hsmall
  have hyz := hcancel.eq_of_lt_of_lt hylt hzlt
  have hab' : a = b := by
    by_contra hne
    have hd : 2 ∣ 2 ^ (b - a) := by
      exact dvd_pow_self 2 (by omega)
    have hd' : 2 ∣ y := hyz.symm ▸ dvd_mul_of_dvd_left hd z
    omega
  exact ⟨hab', by simpa [hab'] using hyz⟩

/-- 若下降步数的区间比同余强制的间距窄，则候选段尾至多一个。 -/
theorem descent_head_card_le_one {A : Finset ℕ} {h lower width U : ℕ}
    (hsmall : 2 ^ width * U < 3 ^ h)
    (hcover : ∀ y ∈ A, y % 2 = 1 ∧ y ≤ U ∧
      ∃ a, lower ≤ a ∧ a ≤ lower + width ∧ 3 ^ h ∣ 2 ^ a * y + 1) : A.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro y hy z hz
  obtain ⟨hyodd, hyU, a, ha0, ha1, hay⟩ := hcover y hy
  obtain ⟨hzodd, hzU, b, hb0, hb1, hbz⟩ := hcover z hz
  rcases le_total a b with hab | hba
  · have hpow : 2 ^ (b - a) ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) (by omega)
    exact (descent_head_eq_of_close hab hay hbz hyodd hyU hzU
      ((Nat.mul_le_mul_right U hpow).trans_lt hsmall)).2
  · have hpow : 2 ^ (a - b) ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) (by omega)
    exact (descent_head_eq_of_close hba hbz hay hzodd hzU hyU
      ((Nat.mul_le_mul_right U hpow).trans_lt hsmall)).2.symm

/-- 若上述段尾候选覆盖循环最小值，则一组参数至多给出一个循环的解串。 -/
theorem card_sols_le_period_of_descent_cover {A : Finset ℕ} {S R h lower width U : ℕ}
    (hS : 0 < S) (hgap : 3 ^ R < 2 ^ S) (hcandidates : G3_1.cycleMinima S R ⊆ A)
    (hsmall : 2 ^ width * U < 3 ^ h)
    (hcover : ∀ y ∈ A, y % 2 = 1 ∧ y ≤ U ∧
      ∃ a, lower ≤ a ∧ a ≤ lower + width ∧ 3 ^ h ∣ 2 ^ a * y + 1) :
    (G3_1.sols S R).card ≤ S := by
  have hc := descent_head_card_le_one hsmall hcover
  exact (G3_1.card_sols_le_mul_card_candidates hS hgap hcandidates).trans
    (by simpa using Nat.mul_le_mul_left S hc)

/-- **Baker 型假设**（整数形式）：R ≥ R₀、3^R < 2^S ⇒ 3^R ≤ R^c·(2^S − 3^R)，
即 2^S/3^R − 1 ≥ R^{−c}。由 |S ln 2 − R ln 3| ≥ R^{−C} 型对数线性型下界推出。 -/
def LinFormLower (c R₀ : ℕ) : Prop :=
  ∀ S R : ℕ, R₀ ≤ R → 3 ^ R < 2 ^ S → 3 ^ R ≤ R ^ c * (2 ^ S - 3 ^ R)

/-- **1-循环界**：Baker 型假设下，1-循环满足 2^R ≤ R^c
（进位给出 n ≥ 2^R − 1，循环方程加假设给出 n < R^c）。 -/
theorem one_cycle_bound {c R₀ n k R : ℕ} (hL : LinFormLower c R₀) (hR₀ : R₀ ≤ R) (hR : 1 ≤ R)
    (hodd : ∀ i < R, T^[i] n % 2 = 1) (heven : ∀ i, R ≤ i → i < k → T^[i] n % 2 = 0)
    (hRk : R ≤ k) (hper : T^[k] n = n) : 2 ^ R ≤ R ^ c := by
  obtain ⟨hoc, hrem⟩ := one_block_counts hodd heven hRk
  have hn0 : n % 2 = 1 := hodd 0 (by omega)
  have hn : 1 ≤ n := by omega
  have hk : 1 ≤ k := by omega
  have hlt : 3 ^ R < 2 ^ k := by
    have := cycle_pow_lt hn hk hper
    rwa [hoc] at this
  have hks := k_step n k
  rw [hper, hoc] at hks
  have hDn : (2 ^ k - 3 ^ R) * n = rem k n := by rw [Nat.sub_mul]; omega
  have hB := hL k R hR₀ hlt
  have h2R : 0 < 2 ^ R := pow_pos (by norm_num) R
  have h1 : (2 ^ k - 3 ^ R) * n < (2 ^ k - 3 ^ R) * R ^ c := by
    calc (2 ^ k - 3 ^ R) * n = rem k n := hDn
      _ < 3 ^ R := by omega
      _ ≤ R ^ c * (2 ^ k - 3 ^ R) := hB
      _ = (2 ^ k - 3 ^ R) * R ^ c := Nat.mul_comm _ _
  have hnc : n < R ^ c := Nat.lt_of_mul_lt_mul_left h1
  have hdvd := two_pow_dvd_succ hodd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

-- 基例 2966^200 < 2^2966 要算两千多位的幂。
set_option exponentiation.threshold 5000 in
/-- R ≥ 2966 ⇒ R^200 < 2^R。 -/
theorem pow200_lt_two_pow (d : ℕ) : (2966 + d) ^ 200 < 2 ^ (2966 + d) := by
  induction d with
  | zero => first | norm_num | decide
  | succ d ih =>
    show (2966 + d + 1) ^ 200 < 2 ^ (2966 + d + 1)
    have h1 := succ_pow_le_two_mul (2966 + d) 200 (by omega)
    calc (2966 + d + 1) ^ 200 ≤ 2 * (2966 + d) ^ 200 := h1
      _ < 2 * 2 ^ (2966 + d) := by linarith
      _ = 2 ^ (2966 + d + 1) := by ring

/-- **没有非平凡 1-循环**：所有 n < 2^20 都到 1，且 Baker 型假设成立（c ≤ 200、R₀ ≤ 2966），
则不存在"先 R 个奇数步、再若干偶数步"的循环（n ≠ 1, 2）。 -/
theorem no_one_cycle {c R₀ n k R : ℕ} (hV : VerifiedBelow (2 ^ 20)) (hL : LinFormLower c R₀)
    (hc : c ≤ 200) (hR₀ : R₀ ≤ 2966) (h1 : n ≠ 1) (h2 : n ≠ 2) (hR : 1 ≤ R)
    (hodd : ∀ i < R, T^[i] n % 2 = 1) (heven : ∀ i, R ≤ i → i < k → T^[i] n % 2 = 0)
    (hRk : R ≤ k) (hper : T^[k] n = n) : False := by
  obtain ⟨hoc, -⟩ := one_block_counts hodd heven hRk
  have hn0 : n % 2 = 1 := hodd 0 (by omega)
  have hlen := (CycleLength.cycle_length_ge_2pow20 hV (by omega) h1 h2 (by omega) hper).1
  rw [hoc] at hlen
  have hb := one_cycle_bound hL (le_trans hR₀ hlen) hR hodd heven hRk hper
  have hc' : R ^ c ≤ R ^ 200 := Nat.pow_le_pow_right (by omega) hc
  obtain ⟨d, rfl⟩ : ∃ d, R = 2966 + d := ⟨R - 2966, by omega⟩
  have := pow200_lt_two_pow d
  exact absurd (lt_of_le_of_lt (hb.trans hc') this) (lt_irrefl _)

end Collatz.BlockCycles
