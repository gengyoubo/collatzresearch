# 整数刚性 (Integer rigidity): the constraints on the closure equation c = D·n

Scope: everything in this repository that constrains the **integer** side of a hypothetical
cycle of length `S` with `R` odd steps, i.e. `D = 2^S − 3^R > 0`, `c = wRem w S`, closure
`c = D·n` (equivalently `D ∣ c`, `n = c/D`). All citations are `file:line` inside
`C:\Users\gengy\Desktop\考拉兹猜想`. Status tags used throughout:
**[Lean]** proven in Lean (source present; no local toolchain, so not recompiled here — see
`CollatzLean/Check.lean` for the axiom-check list), **[paper]** proven on paper only,
**[num]** numerically checked by a script, **[FALSE]** refuted with an explicit counterexample,
**[open]**.

Base definitions, so every statement below is unambiguous:

- `bit`, `wOdd`, `wRem` — `CollatzLean/CollatzLean/OpenGoals.lean:49`, `:52`, `:57`
  (`wRem w (k+1) = 3^bit(w k)·wRem w k + bit(w k)·2^k`).
- `wAff w x i = 3^(wOdd w i)·x + wRem w i` — `CollatzLean/CollatzLean/WordCycles.lean:24`.
- `wD w k = 2^k − 3^(wOdd w k)` (as ℤ), `wG w k = gcd(wRem w k, wD w k)` —
  `CollatzLean/CollatzLean/GcdBound.lean:22`, `:25`.
- `G2` itself: `∀ w k, 1 ≤ k → 3^(wOdd w k) < 2^k → D ∣ c → c/D ≤ 2` —
  `CollatzLean/CollatzLean/OpenGoals.lean:79`.

---

## Q1. The candidate-uniqueness result (`Candidate`, `candidate_unique`, `closed_candidate_of_large_cycle`)

### Takeaway
A single integer is pinned down: the *height* `n = c/D` of a hypothetical cycle read from the
lowest point of the log profile. It is pinned by two facts that do not presuppose closure —
an absolute size bound `2n < R²` and a **2-adic condition on only the first
`f = ⌈log₂(R²)⌉` bits** of the word — and uniqueness follows because `2^f ≥ R²` makes the
residue class mod `2^f` wider than the size window. Uniqueness is proven; *exclusion* of the
candidate is the open goal `G22'`.

### Cited findings
- `Anchor w S := ∀ k ≤ S, k·wOdd w S ≤ S·wOdd w k` — the integer, cross-multiplied form of
  "the prefix-centred deviation is never negative", i.e. the start sits at the lowest point of
  the log profile; no rounding of `c/D` is involved — `CollatzLean/CollatzLean/G2Height.lean:16`.
  **[Lean]** `exists_anchor` (`:34`): every word of positive length can be rotated to such a
  point (proof: minimise `z(i) = S·wOdd(phase w S 0, i) − i·R` over `Finset.range S`,
  periodicity from `prefix_add`/`phase_count`, `:19`, `:25`).
- `Large S R := 3 ≤ R·(S − R·log₂3)` — the large-parameter region `Rδ ≥ 3` —
  `CollatzLean/CollatzLean/G2Height.lean:57`. **[Lean]** `large_pos` (`:59`): `Large ⇒ 0 < R`.
- **[Lean]** `denominator_bound` (`G2Height.lean:65`): `Large S R ∧ 3^R < 2^S ⇒ 2·2^S < 3·R·(2^S − 3^R)`.
  This is the step that converts the real threshold `Rδ ≥ 3` into a purely integer lower bound on
  the denominator, using `log t ≤ t − 1` plus `log 2 > 2/3`.
- **[Lean]** `numerator_bound` (`G2Height.lean:112`): if `Anchor w S`, `3^(wOdd w S) < 2^S`,
  `0 < wOdd w S`, then `3·wRem w S ≤ wOdd w S · 2^S`. ("At the lowest point of the log profile,
  `3c ≤ R·2^S`.") Proved by induction with the auxiliary `prefix_scale` (`:89`):
  `2^k·3^R ≤ 2^S·3^(wOdd w k)` for `k ≤ S`.
- **[Lean]** `height_bound` (`G2Height.lean:130`): `2·wRem w S < (wOdd w S)² · (2^S − 3^(wOdd w S))`,
  i.e. the positive real height `H = c/D` satisfies `H < R²/2`. (Same bound is the §9 "reference
  height bound `H < R²/2` for all `Rδ ≥ 3` words" of
  `CollatzLean/research_notes/纯对数动力学/g22_common_height.md:14`.)
- `window R := Nat.clog 2 (R^2)` — the shortest `f` with `2^f ≥ R²` —
  `CollatzLean/CollatzLean/G2Height.lean:138`. **[Lean]** `window_le` (`:140`): `3^R < 2^S ⇒ window R ≤ S`,
  so the prefix never exceeds the whole cycle.
- **`Candidate`**, verbatim (`CollatzLean/CollatzLean/G2Height.lean:153`):
  ```
  def Candidate (w : ℕ → Bool) (S n : ℕ) : Prop :=
    0 < n ∧ 2*n < (wOdd w S)^2 ∧
      2^window (wOdd w S) ∣ wAff w n (window (wOdd w S))
  ```
  Note the definition **does not mention closure**: only positivity, the absolute height bound,
  and 2-adic divisibility of the `f`-bit affine prefix value.
- **[Lean]** `candidate_unique` (`G2Height.lean:157`): `Candidate w S n → Candidate w S m → n = m`.
  Proof mechanism (`:160`–`:166`): `2^f` is coprime to `3^(wOdd w f)`, so
  `2^f ∣ wAff w n f` and `2^f ∣ wAff w m f` give `wAff w n f ≡ wAff w m f [MOD 2^f]`, cancel the
  additive `wRem w f` and the multiplicative `3^(wOdd w f)` to get `n ≡ m [MOD 2^f]`, then
  `R² ≤ 2^f` (`Nat.le_pow_clog`) with `2n, 2m < R²` forces `n = m`.
- **[Lean]** `candidate_of_closed` (`G2Height.lean:169`): `Anchor`, `3^R < 2^S`, `Large`, `0 < n`,
  `wRem w S = (2^S − 3^(wOdd w S))·n` ⇒ `Candidate w S n`. (The 2-adic part comes from
  `wAff_dvd`, `WordCycles.lean:48`.)
- **[Lean]** `closed_candidate_of_large_cycle` — `CollatzLean/CollatzLean/G2Reduction.lean:83`
  (the task's name; `candidate_of_closed` is the `G2Height` lemma it calls at `:103`). Verbatim:
  ```
  theorem closed_candidate_of_large_cycle {n S : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ S)
      (hp : T^[S] n = n) (hl : Large S (wOdd (trajWord n) S)) :
      ∃ i < S, let w := phase (trajWord n) S i
               Anchor w S ∧ Candidate w S (T^[i] n) ∧
                 wRem w S = (2^S - 3^wOdd w S) * T^[i] n
  ```
  i.e. any positive integer `S`-periodic point in the large-parameter region can be rotated so
  that its orbit point *is* the unique candidate and *is* closed.
- The open goal: `G22'` (`CollatzLean/CollatzLean/G2Reduction.lean:37`) asserts
  `∀ w S, 1 ≤ S → WordPrimitive w S → Anchor w S → 3^R < 2^S → Large S R → ∀ n, Candidate w S n →
  wRem w S ≠ (2^S − 3^R)·n`. **[open]**. The split is exact:
  `G2_iff_G22'_and_G24 : G2 ↔ G22' ∧ G24 3` — `G2Reduction.lean:159`; `G24 C` at `:28`.
  README records the status as "uniqueness proven, exclusion unproven" —
  `CollatzLean/README.md:135`, and `:125`.
- Axiom-cleanliness is checked by `#print axioms` on `G2Height.exists_anchor`, `height_bound`,
  `window_le`, `candidate_unique`, `candidate_of_closed`, `closed_candidate_of_large_cycle`,
  `noNontrivialCycle_of_G22'_G24`, `G2_iff_G22'_and_G24` — `CollatzLean/Check.lean:90`–`:100`.

### Inferences
- The object pinned down is *not* the word but the single number `n`; the word only enters
  through `R = wOdd w S` (size window) and through its first `f = ⌈log₂ R²⌉ ≈ 2log₂R` bits
  (2-adic class). So the integer-rigidity budget available at this stage is "one integer in a
  window of width `R²/2`, determined by `O(log R)` bits".
- Because `Candidate` is closure-free, it is a genuine *pre-filter*: any contradiction derived
  from `Candidate ∧ closure` is a legitimate exclusion argument; conversely nothing in
  `Candidate` alone can be contradictory (a closed cycle would satisfy it).

### Gaps
- No Lean proof that any particular candidate fails in general; only word-by-word certificates
  (see Q2).

---

## Q2. The rounding / lattice layer

### Takeaway
`G2Rounding.lean` proves a **minimal-cost (binary-representation) theorem**: among all
non-negative "overpayment" vectors `e` lying in the same fibre mod `2^S`, the one with binary
digits (`e_i ≤ 1`) is cheapest, and hence genuine closure is *equivalent* to "the budget is met
exactly **and** the binary extra cost is zero". The accompanying lattice fact (the set of
reachable costs is the numerical semigroup generated by the weights `2^i·3^(R−a_{i+1})`, with
largest non-representable element exactly `2c − 3^R`) is **numerically verified, not in Lean**.
The two-cut certificate `G22TwoCuts.lean` is a fully Lean-checked exclusion of one concrete
54-bit candidate.

### Cited findings
- Cost recursion `cost w e (i+1) = 3^bit(w i)·cost w e i + 2^i·e i`, `Digits e S := ∀ i < S, e i ≤ 1`
  — `CollatzLean/CollatzLean/G2Rounding.lean:12`, `:16`.
- **[Lean]** `binary_min` (`G2Rounding.lean:26`): if `Digits e S` and
  `cost w e S ≡ cost w g S [MOD 2^S]`, then `cost w e S ≤ cost w g S`. (Per-digit induction with
  `Nat.Coprime (2^i) (3^bit (w i))`.)
- **[Lean]** `all_one` (`G2Rounding.lean:53`): `cost w (fun _ => 1) S + 3^(wOdd w S) = 2^S + 2·wRem w S`,
  i.e. the all-ones cost equals `D + 2c`. This is the exact bridge between the cost lattice and
  the closure quantity.
- `Path w S M x e := ∀ i < S, 2·x(i+1) = 3^bit(w i)·x i + bit(w i) + M·e i` —
  `G2Rounding.lean:62`. **[Lean]** `Path.total` (`:65`):
  `2^S·x S = 3^(wOdd w S)·n + wRem w S + M·cost w e S`.
- **[Lean]** `Path.budget` (`G2Rounding.lean:94`):
  `wRem w S + M·cost w e S + 2^S·n = (2^S − 3^(wOdd w S))·n + 2^S·x S`
  — "the budget gap is exactly `2^S` times the endpoint gap".
- **[Lean]** `endpoint_min` (`G2Rounding.lean:84`): among all non-negative lifts with the same
  endpoint residue mod `M`, the binary one has the smallest endpoint.
- **[Lean]** `overshoot_gap` (`G2Rounding.lean:103`): if `x S ≡ n [MOD M]` and `n < x S`, then
  `(2^S − 3^R)·n + 2^S·M ≤ wRem w S + M·cost w e S` — a quantised overshoot: any strict overrun
  costs at least `2^S·M`.
- **[Lean]** `closed_iff_exact` (`G2Rounding.lean:115`): with `M ≠ 0`, a path, `x 0 = n`,
  `3^R < 2^S`, `x S ≡ n [MOD M]`, `Digits e S`:
  `wRem w S = (2^S − 3^R)·n ↔ x S = n ∧ cost w e S = 0`. This is the precise "equal budget is not
  enough — closure = exact budget **and** zero binary extra cost" statement.
- **The lattice condition itself** is in the verification script, not Lean —
  `CollatzLean/research_notes/纯对数动力学/verify_rounding_lattice.py`:
  - weights `b_i = 2^i·3^(#1 after i)` (`:11`), `sum(b) == 2^S − 3^R + 2c` (`:16`, asserted at `:17`),
  - the unbounded-knapsack / numerical-semigroup fact: **the largest value not representable as a
    non-negative integer combination of the `b_i` is exactly `2c − 3^R`** (`:54`–`:56`),
  - `split(w,t,j)` (`:20`) computes the minimum non-negative cost congruent to `t` modulo
    `2^j·3^(R−a_j)` — i.e. the coset-minimum in the mixed 2/3-adic lattice; `z ≥ 0 ⟺ t` is
    representable (`:63`). **[num]** `check_small` covers all `2^1…2^7` words: output
    `independent knapsack checks: 254 words, 14336 splits`.
  - **[num]** `check_examples` (`:86`) replays the four `(S,R) = (54,34)` words A–D of the phase-band
    note with `M ∈ {6,18}`, `f,h ∈ {(1,1),(1,2),(2,2),(11,2)}`; word **D** at `M = 6` is the only one
    with `paid == budget` and digit support exactly `[33]` (`:104`).
  - **[num]** `witness(p,q,prev_p,prev_q)` (`:112`) builds an infinite family (parameters derived from
    upper convergents of `log₂3`) in which *every admissible smooth modulus* in a whole interval
    strictly underspends the budget. Observed output when run here:
    ```
    family S R n 2826 1783 8191 H 180.25281354132355 all admissible M <= 22 strictly below budget
    family S R n 147308 92941 8388607 H 9378.734811989630 all admissible M <= 446 strictly below budget
    family S R n 703950 444143 536870911 H 46354.884862208580 all admissible M <= 5790 strictly below budget
    ```
    (`witness(485,306,84,53)`, `witness(24727,15601,1054,665)`, `witness(125743,79335,50508,31867)`,
    `:160`–`:162`.) Line `:150` asserts `n·D > 2·c·2^S/3^R`, flagged in the code as
    "sufficient to fail IX's dyadic upper bound".
- **[Lean]** `G22Rounding.lean` (`CollatzLean/research_notes/纯对数动力学/G22Rounding.lean`) is an
  exact rounding certificate for one 54-bit word: `Digits digit 54` (`:18`), `Path word 54 6 x digit`
  (`:23`), `x 54 = 31` (`:29`), `wOdd word 54 = 34` (`:30`),
  `cost word digit 54 = 2^33·3^9` (`:32`), `paid_exactly` (`:34`) and finally
  `not_closed : wRem word 54 ≠ (2^54 − 3^(wOdd word 54))·31` (`:40`), obtained from
  `closed_iff_exact` because the cost is non-zero. 54 local lifting equalities only.
- **[Lean]** `G22TwoCuts.lean` — the two-cut certificate. The word (`:7`) passes *every* single-phase
  mod-18 test but is excluded by combining phases 44 and 49: `count` (`:12`), `primitive` (`:14`),
  `anchor` (`:21`), `large` (`:27`), `candidate : Candidate word 54 31` (`:37`),
  `exclude` (`:43`) and `exclude_all (n) (Candidate word 54 n) → wRem ≠ D·n` (`:68`, which uses
  `candidate_unique` at `:70`). It computes neither `wRem` of the whole cycle nor 54 iterations of `T`.
  The supporting one-sided Diophantine lemmas are **[Lean]**
  `Walk.lower`, `Walk.past`, `Walk.future` — `CollatzLean/CollatzLean/G2PhaseBand.lean:175`, `:181`,
  `:188` (via `Walk.arc`, `:163`); `walk_of_closed` at `:147`.
- The surrounding lattice/phase theory:
  `radius`, `Band`, `Fits` — `G2PhaseBand.lean:13`, `:33`, `:38`; **[Lean]** `rem_le_radius` (`:22`),
  `fits_of_closed` (`:43`), `closed_of_fits` (`:92`), and the **modulus-lifting theorem**
  `fits_iff_closed` (`:108`): if `∀ i < S, 2·radius w (i+1) < M` then `Fits w S n M ↔ c = D·n`.
  `PhaseExclusion` (`:114`) and **[Lean]** `phaseExclusion_iff : PhaseExclusion ↔ G22'` (`:119`),
  `G2_iff_phaseExclusion_and_G24` (`:140`).
- The genuinely *lattice*-flavoured layer (non-homogeneous integer lattice / CVP) is in
  `CollatzLean/research_notes/纯对数动力学/common_height_intervals.md`: all phases sharing one real
  height parameter `x₀` become a `(d+1)`-dimensional inhomogeneous lattice box problem
  `‖Lm − t‖_∞ ≤ 1` (`:115`, `:135`, `:143`); with the Rhin bound only `d ≳ 14.3·log₂R` separated low
  points are needed to push the box-volume/covolume ratio below 1 (`:9`). **[paper]**, and the note
  states explicitly at `:11` that **volume ratio < 1 does not by itself imply no lattice point in the
  box**, so no cycle exclusion follows — **[open]**. The dual-certificate non-degeneracy question is
  taken up in `dual_nondegeneracy_transference.md` (see Q6).

### Inferences
- The rounding layer is an *exactness* layer, not a size layer: `closed_iff_exact` says the
  integer obstruction is "one unit of cost", and `overshoot_gap` quantises the failure at `2^S·M`.
  That is why small moduli can be passed by a non-closing word (word D) while a slightly larger
  modulus kills it.
- `all_one` + the semigroup fact `max non-representable = 2c − 3^R` is the cleanest purely
  integer restatement of the closure equation found in the repo: closure is a statement about
  where `2c − 3^R` sits relative to the numerical semigroup generated by `{2^i 3^(R−a_{i+1})}`.
  Nothing in the repo exploits this beyond word-by-word certificates.

### Gaps
- The semigroup/Frobenius statement (`max non-representable = 2c − 3^R`) is asserted and
  verified for `S ≤ 7` only; no proof and no Lean statement.
- No general theorem that some admissible `M` always exists for a given candidate — that is
  exactly `PhaseExclusion` = `G22'`.

---

## Q3. Divisibility and gcd constraints, file by file

### Takeaway
The repo's gcd layer is a chain of *partial* rigidity results plus a clearly delimited
graveyard of false conjectures. The core rotation-invariance facts (`G ∣ every rotation
remainder`, `q = |D|/G` rotation-invariant, `q = 1 ⟺ D ∣ c`, `D ∤ c ⟺ 5G ≤ D`) are **[Lean]**.
Every attempt to turn "G is small" into a uniform inequality has failed on **cyclotomic block
words** and, decisively, on **Aurifeuillean (Sophie-Germain) block words**, because the integer
factor `Λ` that divides `c` is a *proper* factor of `Φ₄(a,b)` and is invisible to any
polynomial/cyclotomic definition of the algebraic factor.

### Cited findings — core Lean facts (`CollatzLean/CollatzLean/GcdBound.lean`)
- **[Lean]** `G_rotN` (`:42`): `G(w)` is invariant under every rotation; `G_dvd_rotN` (`:53`):
  `G` divides every rotation remainder `c_i`; `G_dvd_D` (`:58`).
- **[Lean]** `G_coprime` (`:61`): for `R ≥ 1`, `G` is coprime to `2^a·3^b` (because `G ∣ D` and
  `D` is coprime to 6).
- **[Lean]** `G_le_of_dvd` (`:159`), `not_dvd_of_G_lt` (`:166`), `G_le_of_pair` (`:175`),
  **`not_cycle_of_pair`** (`:183`), `G_le_of_combo` (`:190`), **`not_cycle_of_combo`** (`:198`).
  The last is the main integer-combination criterion: if
  `Σ_{i<N} λ_i·c_i = 2^a·3^b·z` with `0 < |z| < D`, then `¬ D ∣ c` — an unconditional exclusion.
- **[Lean]** `den_eq` (`:212`), `den_rotN` (`:217`), **`den_eq_one_iff`** (`:225`):
  `(c/D).den = 1 ↔ D ∣ c`. So the rational denominator `q` is a rotation invariant of the word
  and `q = 1` is exactly the integer-cycle condition.
- **[Lean]** adjacent-swap rigidity: `gcd_D_wRem_adjacent_swap` (`:71`),
  `G_coprime_adjacent_swap` (`:93`), `swap_of_integer_G_one` (`:116`) — if either of a
  `10 ↔ 01`-swapped pair satisfies `D ∣ c`, the other has `G = 1`;
  `G_eq_one_of_adjacent_swap_rot` (`:137`) — if one adjacent swap gives a rotation of the word,
  then `G = 1`.
- **[Lean]** `five_gcd_iff_not_dvd` (`CollatzLean/CollatzLean/G2Constant.lean:13`):
  for `0 < D` coprime to 6, `5·gcd(c,D) ≤ D ↔ ¬ D ∣ c`. And
  `G2_iff_five_gcd` (`:53`): `G2` is equivalent to the *fixed-ratio* statement
  "`3D ≤ c ⇒ 5·gcd(c,D) ≤ D`". `five_gcd_sharp` (`:78`): the word `11100` gives
  `(D,c,G) = (5,19,1)` with `5G = D`, so the constant 5 cannot be increased
  (`CollatzLean/G2-K.md:28`).
- **[Lean]** `block_gcd_bound` (`G2Constant.lean:93`) and `block_K_one` (`:104`):
  after dividing out the block factor `J`, `gcd(JT, JM) ≤ Jδ`, and under `δ^(k+1) < M`,
  `G^(k+1) < J^k·D` — the integer form of "`K = 1`, `A* = J^(1−ε)`, `ε = 1/(k+1)`".

### Cited findings — per-document verdicts

| file | constraint | verdict |
|---|---|---|
| `CollatzLean/G2-GCD.md` | **Conjecture U**: `G ≤ K_ε·A*(w)·N_τ(w)·D^ε` with `K_ε` independent of `S,R,w` (`:28`) | **[open]** globally; **[paper]** for fixed `R` via Levin 2019 (`:147`); `A*` and `N_τ` both indispensable (`:9`) |
| `CollatzLean/G2-K.md` | `gcd(a,b) ≤ K_{ε,R}·A*·|a|^ε`; exact minimal constant `K^min_{ε,R} = max T_ε/q` (`:40`); block substitution giving `gcd(M,T) ≤ δ < M^{1/3}` (`:107`) | block bound **[paper]**+**[Lean]**; the *shared constant* fails: two words of equal `S,R,G` need `K` ratio `> 2^651` (`:198`) — **[FALSE]** for `A* = J_X` |
| `CollatzLean/G2-Levin.md` | `A*` = homogenised monic gcd of block numerators `Σ C_i Z^i` with `Z^g − 1` (`:22`) | **[FALSE]**: at critical length, even with `N_τ = C(S,R)` and `ε = 1/200`, `K_{1/200,R} > 2^{0.003S}` (`:190`); exact `limsup log₂K^min/S = 1 − H₂(ρ) − ε = 0.05004447… − ε` (`:202`) |
| `CollatzLean/G2-fixed-divisor.md` | konan108 v3 §6 entropy conjecture `log₂ g*_S ≤ log₂ C(S,R) + o(S)` | **[FALSE]**: `limsup log₂g*_S/S = 1` and the excess is `1 − H = 0.050044…` (`:47`); counterexample family at `:53`–`:96`. Positive results: the relaxed exclusion `1 < B_n ∣ q` (`:69`), the zero-sum linear-combination bound `q·min(W₊,W₋) ≥ a·u`, `G ≤ D·min(W₊,W₋)/(au)` (`:132`, **[paper]**), the exception count `A_d ≤ Σ_{j≥⌊γt⌋} C(t,j) ≤ 2^{Ht+O(log t)}` (`:155`, **[paper]**), and the fixed-modulus equidistribution `|Pr(c ≡ z mod d) − 1/d| ≤ (S+1)ρ^{⌊S/2J⌋}` (`:203`, **[paper]**) |
| `CollatzLean/G2-prefix-lcm.md` | `K = lcm_i K_i = gcd(V, lcm_i X_i)`; if `G = D` then `DK ∣ B` and `B > 0`, so **`B < DK ⇒ 5G ≤ D`** (`:37`); strengthened with `t₀ = (B/K)D^{-1} mod 24` (`:38`) | **[paper]**; **[num]** 23747 primitive `110`-words, `4 ≤ S ≤ 18`: lcm alone excludes 16221, mod-24 alone 20441, together 21817 — **not a full cover** (`:51`–`:54`) |
| `CollatzLean/G2-prefix-multiplicity.md` | multiplicity loss `P/H = gcd_i ∂_i A(0)`; `gcd(h_i,h_j) = gcd(h_i, F(c_ij))` with `c_ij = c(w[i:j])`; adjacent retained positions have coprime `h_i`, two odd steps apart give `c_ij = 3 + 2^a` (`:26`–`:33`) | **[paper]**; **[num]** same 23747 words, 2347 with repeated odd factors, 35 where the ordinary derivative overshoots (`:53`). No general stage-4 conclusion (`:55`) |
| `CollatzLean/G2-coprime-prefix.md` | For `gcd(S,R) = 1`: canonical cut is unique (`Sj_i > Ri`, `:17`); `x = c/D < B := R·2^S/(3D)` (`:22`); **prefix criterion (3)** (`:54`): a counterexample needs `q ∣ D, 1 ≤ q ≤ Q, 0 < y < Bq, y ≡ aq mod 2^t, (y,3q) = 1` — if no such pair exists, *all* canonical completions of that prefix satisfy `G ≤ F`, with `K = 1` and no `D^ε` | **[paper]** + **[num]**. **Finite full cover**: all 134 coprime critical-length pairs with `2 ≤ R ≤ 220`, plus `(485,306)`, verified to satisfy `G ≤ N` and to have no `q = 1` (`:11`, `:191`). **But** §4 proves `P_{t₀} = B^{H+o(1)}` survivors of the three-test prefilter even at unique-recovery length (`:122`) — **[paper]**, so prefix screening alone cannot close it |
| `CollatzLean/G2-mirror-gcd.md` | Three-block normalisation: `h₊h₋ = gcd(H²,Ha,Hb,E) = t²·gcd(H/t, E/t²)` (`:14`); stage-4 bound `G ≤ D·(A/d)·(t/h₋)` (`:30`); if `h₋ > t` then `h₋/t ≥ 7` (every `p ∣ H` has `p ≡ 1 mod 3`), if `B < H/t` then `7G ≤ D`, if `A < d` then `5G ≤ D` (`:33`) | product formula **[Lean]** (`CollatzLean/CollatzLean/G2MirrorGcd.lean`, README `:288`) + **[num]** 65472 cuts; **[open]**: the unresolved case is exactly `A = d ∧ h₋ = t ∧ B = H/t`, i.e. the divisibility hypothesis itself (`:33`). A counterexample to the mod-13 shortcut is given at `:39` |
| `CollatzLean/G2-tail-factor.md` | `110`-suffix cut: `B = 3C − J`, `D = 8J + 5·3^{R−1}`, `K = g/f`, `gcd(V,X) = K`; if `G = D` then `K ∣ 3n+1` and `B ≥ ρKD`, so **`B < KD ⇒ 5G ≤ D`**; also `5∣D ∧ 5∤C ⇒ G ≠ D` (`:18`–`:21`) | **[paper]** + **[num]** 41158 directed `110`-cuts, `3 ≤ S ≤ 15`; 1465 of them satisfy `D ≤ B < KD`; for `K = 1, B ≥ D` the lower bound alone fails (`:26`–`:30`) |
| `CollatzLean/G-integrality.md` | Taxonomy of *all* uses of integrality in the project; thesis: **"all integrality is one sentence: `D ∣ c(w)`"** (`:5`) | survey. Six classes (`:7`, `:16`, `:29`, `:41`, `:54`, `:66`) plus two null classes: "mere rewritings" (`:77`) and "looks like integrality but also holds for the rational cycle `c/D`" (`:83`). Coverage table at `:91`: near-balanced/structured words covered, extremely unbalanced (few blocks) only by Baker/abc, and **"words with many blocks and unbalanced" have no mechanism at all** (`:96`) |

### Why the naive and polynomial-`A` gcd conjectures are FALSE
- **Cyclotomic block words** (`CollatzLean/G2-GCD.md:48`–`:54`): take distinct odd primes `m,n`,
  `g = mn`; move one `1` right in block `i` when `m ∣ i` and another when `n ∣ i`. The block
  numerators become `C_i = C + u·[m∣i] + v·[n∣i]`; sequences of period `m` or `n` sum to zero at a
  primitive `g`-th root of unity, so `Φ_g ∣ C(Z)`, hence `Φ_g(a,b)` divides both `c` and `D` and
  `gcd ≈ |D|^{φ(g)/g}`. With balanced blocks `φ(g)/g` exceeds `H₂(1/log₂3) = 0.94996`, i.e. it eats
  exactly the 0.05 margin G2 needs. This kills the version excluding only non-primitive words,
  for every `ε < 1`.
- **Aurifeuillean / Sophie-Germain block words** (`CollatzLean/G2-GCD.md:56`–`:84`) — the decisive
  one. Take `s` odd, `h = (s−1)/2`, four blocks of length `s` and weight 2 with `1`-positions
  `{0,h+1}, {1,h+1}, {0,h}, {0,h}`; then `S = 4s, R = 8, g = 4, a = 2^s, b = 9`. In `ℤ[i]`,
  `2 = −i(1+i)²`, so Sophie Germain's identity `x⁴+4y⁴ = (x²+2xy+2y²)(x²−2xy+2y²)` with `x = 3,
  y = 2^h` gives
  ```
  Φ₄(a,b) = 2^{2s} + 81 = (2^s + 3·2^{h+1} + 9) · (2^s − 3·2^{h+1} + 9)
                        =        Λ            ·          M
  ```
  and **`Λ ∣ c` while `M ∤ c`**, so `gcd(c,D) ≥ Λ ≈ |D|^{1/4}`. The exact reason every
  polynomial/cyclotomic definition fails: **`Λ` is a proper factor of `Φ₄(a,b)` and the other half
  does not divide `c`**, so any `A*` defined as a product of `Φ_d(a,b)`'s can only produce
  `A* ∈ {1, Φ₂(a,b)}` (`:71`). Enumeration table at `:73`–`:80` (`s = 5,7,9,11,13,15`; all have
  `A* = 1` both without state and with state in `{−1,0,1}`); at `s = 5` the candidates are
  `Φ₁ = 23, Φ₂ = 41, Φ₄ = 1105` while the true gcd is `65 = 1105/17` (`:82`). Since `R = 8` is
  fixed, `N(S,R)` is polynomial in `S` while `gcd ≈ 2^{S/4}`, so this refutes (1) for every
  `ε < 1/4`. Caveat recorded at `:84`: the family is far from balanced (`R/S = 2/s`), but by the
  project's own global-statement rule, region restriction is not allowed.
- **Cross-block telescoping words** (`CollatzLean/G2-GCD.md:86`–`:99`, built in
  `CollatzLean/G2-Levin.md:69`–`:106`): `C_i = F_i + b·t_i − a·t_{i+1}` with a two-valued state
  passed between blocks; summing round the cycle telescopes, `c = b^{g−1}F(a/b) − t₀D`, so
  `Φ_g(a,b) ∣ c` and the integer gcd is large, **yet `C(Z)` itself does not vanish at primitive
  `g`-th roots of unity**, so `Φ_g` never appears in `gcd(C, Z^g − 1)`. `G2-Levin.md:118`–`:121`
  even proves `A*_{original cut} = 1` and `G ≥ J`; §3.2 (`:124`–`:156`) extends this to *every*
  shifted cut and every coarser equal division.
- The four candidate definitions and their fates — `CollatzLean/G2-GCD.md:103`–`:108`:
  **D1** (gcd in `ℤ[P,Q]` evaluated at `(2,3)`) absorbs 2.1, dies to 2.2 (`Λ` is not a two-variable
  common factor) and to the `G2-K.md` §3.3 pair; **D2** (block cyclotomic) absorbs 2.1, dies to 2.2
  and 2.3; **D3** (D2 + bounded state normalisation, `G2-Levin.md:240`) absorbs 2.1 and 2.3, still
  dies to 2.2 (enumerated); **D4** (the S-unit family definition, `:110`–`:126`) absorbs all three
  and is the only survivor.

### The surviving global form
- `G ≤ K_ε·A*(w)·N_τ(w)·D^ε` with `K_ε` independent of `S,R,w` and `A*` given by **D4**:
  assign each term's exponent vector `(s_j, R−1−j)` a decomposition `Σ_k n_{jk}·d_k + e_j` into
  finitely many fixed directions plus a constant offset, turn `2^{d_k}` into variables, and take the
  **lcm over all such families** of the resulting polynomial gcds evaluated at the actual point —
  `CollatzLean/G2-GCD.md:110`–`:118`. Crucially, the decomposition is **not unique** (`2^L` can be read
  either as a variable or as a constant), which is exactly what D2 missed (`:121`). For the
  Aurifeuillean family, `T = 2^h` gives
  `D = 16T⁸ − 6561 = (2T²−9)(2T²+9)(2T²+6T+9)(2T²−6T+9)` and
  `c = (2T²+6T+9)(4T⁵+54T²+243)`, so the common factor `2T²+6T+9` evaluates to exactly `Λ` (`:122`–`:126`).
  Well-definedness (`A* ∣ G`) is **[paper]**, verified for the three families only (`:128`).
  Two open problems: **sufficiency** (a fourth construction D4 cannot see) and **vacuity** (whether
  some family always yields `A* = D`, which would make the conjecture empty; excluded when
  `gcd(S,R) = 1`, general case unknown) (`:130`–`:133`).
- Status of the surviving form: **[paper]** for fixed `R` (Levin 2019, applied recursively on the
  exceptional translates; constant not computable; Levin's text paywalled, statement cross-checked
  against Grieve–Wang arXiv:1902.09109 and Huang–Levin arXiv:2207.14432) —
  `CollatzLean/G2-GCD.md:147`–`:159`. **[open]** uniformly in `R` (`:229`).
- `A* = 1` whenever `gcd(S,R) = 1` — **for D1 only** (Capelli irreducibility plus positivity of all
  terms of `c`) — `CollatzLean/G2-GCD.md:137`–`:139`; **not verified for D4's general families** (`:141`).
  This branch then gives G2's finiteness directly and needs no type count (`:143`–`:145`) — the
  closest gap to G2.
- `N_τ` cannot be dropped: **[num]** on 1995 whole-cycle samples with `gcd(S,R) = 1` out of 5660
  `3x+q` cycles (`q < 2000`, min element `< 6000`), at `ε = 0.05`, the required `log₂K` without the
  count grows like `2.2R` and monotonically, while with the count it is bounded and decreasing;
  the extreme case is `3n+1699`, `x₀ = 23`, `(S,R) = (737,387)`, `G ≈ D^{0.985}` —
  `CollatzLean/G2-GCD.md:161`–`:175`.
- Literature position: no gcd conjecture uniform in the number of terms exists —
  `CollatzLean/G2-GCD.md:195`–`:209` (table at `:197`). abc does not apply: Rozier
  (Exp. Math. 2025, arXiv:2306.15284) studied exactly this and concluded abc is very unlikely to
  imply Collatz, because Collatz's expression has unbounded term count while abc is a three-term
  statement (`:209`).

### Inferences
- The gcd route has a sharp structural diagnosis: the obstruction is always an **algebraic factor
  of `D` that is visible to the integers but not to the polynomial ring** (Aurifeuillean) or **not
  to the block-constant polynomial** (telescoping). Any new `A*` must therefore be tested against
  these three families before anything else.
- The `0.05004447…` number appears three independent times — as the entropy margin
  `1 − H₂(1/log₂3)` in `G2-GCD.md:36`, as the exact `limsup` in `G2-Levin.md:202`, and as the prefix
  length `(1−H)S` in `G2-coprime-prefix.md:98`. It is the single quantitative budget of the whole
  integer side.

### Gaps
- None of the gcd material is formalised (`G2-GCD.md:231`, `G2-Levin.md:254`, `G2-fixed-divisor.md:105`,
  `G2-coprime-prefix.md:160`) except the small Lean lemmas in `G2Constant.lean` and `G2MirrorGcd.lean`.
- The scripts referenced (`g2_gcd.py`, `g2_k_family.py`, `g2_levin.py`, `g2_fixed_divisor.py`,
  `g2_coprime_prefix.py`, `g2_prefix_lcm.py`, `g2_prefix_multiplicity.py`, `g2_tail_factor.py`,
  `g2_mirror_gcd.py`) are **not present in this working copy** — only the
  `research_notes/纯对数动力学/verify_*.py` scripts exist. Their reported counts could not be re-run.

---

## Q4. The K / Levin layer — "fixed K", `c(w) = Q₁`, the 7 sporadic `c = ±1` cycles, the F3 family

### Takeaway
Two different "K"s are in play and must not be confused. (a) The `K_{ε,R}` of `G2-K.md` is the
*constant* in the gcd inequality; its "fixed K" result is the block substitution giving
`gcd(M,T) ≤ δ < M^{1/3}`, i.e. `K = 1, A* = 1, ε = 1/2` after changing the base variables.
(b) The "fixed K" of the task's second sense — fixing the number of odd steps `K` in the mixed
divisibility condition `(2^S − a^K) ∣ c·C_a(w)` for `ax+c` maps — is recorded in project memory
as **trivial over `c`**, and the supporting report is **absent from this working copy**.

### Cited findings — the `G2-K.md` "fixed K" result (present in repo)
- Minimal feasible constant and exclusion window: `K^min_{ε,R} = max_w T_ε(w)/q(w)` and
  `K^min_{ε,R} ≤ K_{ε,R} < min_w T_ε(w)`; **when the interval is empty the uniform estimate simply
  cannot exclude the family** — `CollatzLean/G2-K.md:38`–`:44`. Fixing `R` leaves only finitely many
  words (because every cycle point `> 1` forces `2^S < 4^R`, `:46`), so "there exists some finite
  `K_{ε,R}`" has no exclusion power at all.
- **The fixed-constant result** (`CollatzLean/G2-K.md:65`–`:109`): with `d ≥ 2` pairwise coprime
  `p_j ≥ 2`, `N = Πp_j`, blocks of equal length `L` and weight `r`, `a₀ = 2^L, b₀ = 3^r, δ = a₀−b₀`,
  block numerators of form (5) `C_i = C + Σ u_j[p_j ∣ i]` with `|u_j| = 2^{e_j}3^{f_j}`:
  `B_j = (a₀^{p_j} − b₀^{p_j})/δ` are pairwise coprime, `D = JM`, `c = JT`, and then
  `gcd(T,P) = 1`, `G = J·gcd(T,δ) ≤ Jδ`, `P ∣ q ∣ M` (`:96`), with the even cheaper
  `G = J·gcd(δ, CN + Σ u_j N/p_j)` (`:100`). With `H = Σ(p_j−1) ≥ 3`:
  `gcd(M,T) ≤ δ < M^{1/H} ≤ M^{1/3} < √M < M` (`:107`) — so on this family one may take
  `K = 1, A*_new = 1, ε = 1/2`. **[paper]**, with the integer core **[Lean]** as
  `block_gcd_bound`/`block_K_one` (`G2Constant.lean:93`, `:104`).
- Uniqueness of the exponent: among `A* = J^β`, the *only* `β` that both satisfies (1) and still
  excludes divisibility is `β = 1 − ε` — `CollatzLean/G2-K.md:113`–`:129`.
- The limiting growth rate: `limsup_{R→∞} log₂K^min_{ε,R}/R = 2(1−ε)` (`:218`), and at critical
  length only, exactly `(1−ε)·log₂3` (`:222`).
- An unconditional per-word bound not requiring `G`: with `m` = number of maximal runs of 1s,
  `B = 1 + 1/(3(e^{Δ/R} − 1))`, `U_m = (λ^m − 1)/(λ − 1)`, `λ = log₂3`:
  `K_req ≤ T_ε·min{1, B·2^{−R/U_m}}` (`:240`), strictly below the word's exclusion threshold when
  `R > U_m·log₂B`; valid for rational cycles too (`:258`). **[paper]**
- The `A* = 2^W` variant (`W = s_{R−1} − s₀`): unconditionally,
  `ε ≥ ε₀ := 1 − log₃2 = 0.36907… ⇒ G ≤ 2^W·D^ε` with `K = 1`, equality at `10` (`:265`).
  **[paper]**; only excludes when `W < (1−ε)log₂D`, so wide-span words remain (`:267`).
- The **term-count closed form** — the single most important "fixed-K-like" structural fact in the
  repo: with `m` maximal runs of 1s,
  `c = Σ_{i<m} 3^{R−j_i−k_i}·2^{p_i}·(3^{k_i} − 2^{k_i})`, i.e. **`c` is exactly a sum of `2m` terms
  `±2^α3^β`, the term count depending only on `m` and not on `R`** —
  `CollatzLean/G2-GCD.md:181`, verified on all 5660 whole-cycle samples (`:183`, `:217`).
  Consequences: Levin 2019 gives "finitely many cycles for each fixed `m`" (non-effective);
  Simons–de Weger `m ≤ 76` is safe, Hercher 2023 `m ≤ 91` pending a 2026-06-14 erratum to its
  Theorem 21 that the note's author had not read (`:188`). Counting position: at `S = 1000, R = 630`
  all primitive words number `≈ 2^{935}` while `m ≤ 91` words number `≈ 2^{663}`, a fraction
  `2^{−272}` (`:189`).
- `CollatzLean/G2-Levin.md` type-counting theorems (the `N_τ` side): by-time grouping
  `N_τ ≤ min{C(S,R), g·Σ_{j=tr}^{tL} C(tL,j)}` (`:222`), by-odd-index grouping
  `N_τ ≤ min{C(S,R), S·C(tL−1, tr−1)}` (`:228`), and for equal length/weight with fixed start
  `N_τ ≤ C(L,r)^t` (`:230`). Under `R/S > 1/2` both give `log₂N_τ ≤ tL·H₂(R/S) + O(log S)` (`:234`).
  **But** the note states explicitly that **controlling the count alone does not yield the
  corresponding gcd upper bound**, and in §4 the missed `Φ_g` has `t ≥ (m−1)(n−1)`, leaving almost
  no compression room (`:236`). **[paper]**

### Cited findings — the second "fixed K" (NOT in this working copy)
The following four items are recorded in the user's project memory file
`C:\Users\gengy\.claude\projects\C--Users-gengy-Desktop------\memory\fixed-k-mixed-divisibility.md`
(Dec 2026), which names the report as `reports/固定奇步数的混合整除条件.md` and a copy at
`CollatzLean/research_notes/固定奇步数的混合整除条件/`. **Neither path exists in this repository
copy** (`reports/` holds only `3n加1动力学内生约束.md`, `二次型JA统一框架.md`,
`动力学对数层约束.md`; `CollatzLean/research_notes/` holds only `G22 相位向量高阶矩整数刚性/`
and `纯对数动力学/`). I report them as memory-sourced, unverified against repo files:
- **Why fixing `K` is trivial over `c`.** Each word gives exactly one primitive
  `c(w) = D/gcd(D,C)`, which equals the `Q₁` of the scaling-obstruction note. So the problem
  "fix `K`, solve all `(a,c)`" is trivial; the real question is which `a` work for a **fixed `c`**.
  The condition is the `c`-level integrality itself, not a new cross-layer structure.
- **The 7 sporadic `c = ±1` cycles.** For `c = ±1` with `K ≥ 2`, only 7 cycles exist with
  `a < 2^1000` (`K ≤ 6`) or `a < 2^128` (`K ≤ 40`): `5x+1`: `{1,3}`, `{13,33,83}`, `{17,43,27}`;
  `181x+1`: `{27,611}`, `{35,99}`; `3x−1`: `{5,7}` and the 17-cycle. Finiteness in `a` is
  **[open]**. Literature already covers `K = 2` (Franco 1990, `|q| < 10^{11}`) and Steiner 1981.
- **The F3 family**: `c = 9`, `a = 2^m − 3` gives the cycle `1 → 2^{m−1}+3 → 2^m+3 → 1`
  (**verified**). It is an algebraic-factor family with fixed `c` and unbounded `a` — the same
  lesson as the cyclotomic/Aurifeuillean families of Q3.

### Inferences
- The two layers agree: in both senses, "fixing `K`" (the constant, or the odd-step count) removes
  the difficulty entirely, because it makes the sample set finite or the problem a `c`-level
  identity. Uniformity in `R`/`a` is the whole content.
- The `2m`-term closed form is the hinge between the gcd layer and the Baker layer: it is exactly
  why Baker/Levin methods work for bounded `m` and fail uniformly.

### Gaps
- The fixed-`K` mixed-divisibility report is missing from this working copy, so the 7 cycles and
  the F3 identity could not be re-derived or re-verified from repo sources. The `c(w) = Q₁`
  identification likewise depends on a `scaling-obstruction` note not present here.

---

## Q5. Diophantine input — the Baker-type bound and the size of `S` it forces

### Takeaway
The repo uses a **conservative explicit Rhin-type bound with the constants 484 and 13.3**:
`|A·ln2 − k·ln3| > 1/(484·k^{13.3})` for all integers `A` and positive integers `k`. Applied to
the cycle it gives `m < (484/3)·R^{14.3}`, i.e. the minimum odd element is at most polynomial in
`R`. Turned around (threshold `X` on the minimum), it forces `S`/`R` to be enormous: `X = 2^{68}`
already forces `R ≥ 72,057,431,991` and `S ≥ 114,208,327,604`.

### Cited findings
- The external input, verbatim (`CollatzLean/research_notes/纯对数动力学/baker_diophantine.md:20`):
  ```
  |A·L − k·N| > 1/(484·k^{13.3}),   L = ln2, N = ln3
  ```
  for any integer `A` and positive integer `k`. Source checked against
  Lagarias, *Ternary expansions of powers of 2*, Lemma 2.2 proof
  (arXiv:math/0512006 p.11) and Simons–de Weger §5 Lemma 12 (`:24`). The note explicitly does
  **not** claim 13.3 is optimal, nor treat asymptotic irrationality measures as explicit bounds (`:24`).
- Immediate consequence (`:28`): from `λ ≤ R·ln(1 + 1/(3m)) < R/(3m)`,
  `m < (484/3)·R^{14.3}` and `y_min < 14.3·ln R + ln(484/3)`. **[paper]**
- Window/complement-window form (`:49`–`:76`): with `D = y_{j+k} − y_j − nL` and
  `β = (A_j(k)+n)L − kN`: `β < 0 ⇒ D > 1/(484k^{13.3})`;
  `β > λ ⇒ −D > 1/(484(R−k)^{13.3})`; in the cancellation range `0 < β < λ`, `β` must lie in two
  explicit intervals simultaneously (`:66`), and near-return additionally needs (5) at `:74`.
- **Upper-record elimination of all cancellation windows** (`:88`–`:119`): if `S/R` is an
  *upper record* (`∃ a,b: 0 < b < R, a/b < θ < S/R, Sb − aR = 1`, `:92`), then with `γ = bN − aL > 0`
  and `bλ + Rγ = L`, the key lemma (`:102`) gives: every positive linear form `AL − kN` with
  `0 < k < R` strictly exceeds `λ`, and every negative one has absolute value `≥ γ`. Hence the exact
  formula `⌊(y_{j+k} − y_j)/L⌋ = ⌊kS/R⌋ − A_j(k) = ⌊b_j − b_{j+k}⌋` (`:116`) for **every
  arrangement and every proper window** — this is the paper's main result. **[paper]**;
  consequences at `:123`–`:125` (all `y_j` distinct, pairwise log-height distance to `L·ℤ` at least
  `γ + e_M`, so `W ≥ (R−1)(γ + e_M)`, and `γ > 1/(484·b^{13.3})`).
- Worked parameter: `(S,R) = (12079, 7621)` with `(a,b) = (1054,665)`,
  `γ ≈ 4.36541×10^{−5}`, `Rλ/L ≈ 5.96` — the second paper's sufficient condition `Rλ/L < 1` fails
  here while (8),(9) still hold (`:127`).
- **The size of `S` forced.** `ℓ(α) = (1/3)·Σ_{k≥1} 3^k·2^{−⌈kα⌉}` is the max over arrangements of
  the minimum pre-odd-step value (`:136`), strictly decreasing in `α`; the three-fraction
  Stern–Brocot certificate (11) at `:150` makes `R = b + d` the **smallest odd-step count** admitting
  a positive real period with `m ≥ X`; the enumeration-free estimate is
  `(1−λ)R/(6Lλ) ≤ ℓ(S/R) ≤ (1+λ)(1+L/R)R/(6Lλ)` (`:166`). The verified table (`:176`–`:187`):

  | `X` | previous denominator | smallest feasible `R` | corresponding `S` |
  |---|---:|---:|---:|
  | `2^{20}` | 2,966 | 3,631 | 5,755 |
  | `2^{30}` | 47,468 | 79,335 | 125,743 |
  | `2^{40}` | 190,537 | 10,781,274 | 17,087,915 |
  | `2^{60}` | 397,573,379 | 6,586,818,670 | 10,439,860,591 |
  | `2^{68}` | 6,586,818,670 | 72,057,431,991 | 114,208,327,604 |
  | `2^{71}` | 6,586,818,670 | 72,057,431,991 | 114,208,327,604 |
  | `2^{72}` | 72,057,431,991 | 137,528,045,312 | 217,976,794,617 |
  | `2^{75}` | 137,528,045,312 | 890,638,885,193 | 1,411,629,234,715 |
  | `2^{80}` | 2,396,860,564,955 | 3,149,971,404,836 | 4,992,586,555,009 |
  | `2^{100}` | 3,332,857,981,044,265 | 3,816,473,305,410,548 | 6,048,967,074,079,039 |

  `2^{68}` is the relevant row because that is Bařina's verified minimum
  (`reports/3n加1动力学内生约束.md:3`).
- **[num]** `verify_diophantine.py` was run here and reproduces the table; it computes `ln2, ln3`
  by rational interval arithmetic (`t = 1/3, 1/5`, `n = 65` terms, remainder bound at
  `baker_diophantine.md:204`) and all side-of-`θ`, determinant and (11) comparisons in exact
  integers/fractions (`:201`–`:208`). Output observed:
  ```
  2^20: previous 4701/2966, lower 1054/665, first 5755/3631, ratios <0.8032697125 and >1.0348115057, previous budget pass
  2^30: previous 75235/47468, lower 50508/31867, first 125743/79335, ratios <0.9725882225 and >4.8478120607, previous budget pass
  2^40: previous 301994/190537, lower 16785921/10590737, first 17087915/10781274, ratios <0.6459429509 and >193.1457731081, previous budget fail
  2^60: previous 630138897/397573379, lower 9809721694/6189245291, first 10439860591/6586818670, ratios <0.7833876152 and >135.7014984428, previous budget pass
  2^68: previous 10439860591/6586818670, lower 103768467013/65470613321, first 114208327604/72057431991, ratios <0.5300839784 and >10.6522319369, previous budget fail
  2^71: ... ratios <0.0662604973 and >1.3315289921, previous budget fail
  2^72: previous 114208327604/72057431991, lower 103768467013/65470613321, first 217976794617/137528045312, ratios <0.6657644961 and >7.7922331509, previous budget fail
  2^75: previous 217976794617/137528045312, lower 1193652440098/753110839881, first 1411629234715/890638885193, ratios <0.9740291439 and >7.2702789410, previous budget pass
  2^80: ... previous budget pass
  2^100: ... previous budget pass
  S <= 18, R >= 2: 2 records, 9 classes, 152 proper windows
  S=46, R=29: sample order and 1000 gap tests passed
  S=233, R=147: sample order and 1000 gap tests passed
  S=12079, R=7621: sample order and 1000 gap tests passed
  ```
- Interpretation boundary stated by the note itself (`:191`): these numbers are **not** integer
  verification records and do **not** mean a nontrivial integer period was found at those lengths;
  each row's feasibility is realised by a *balanced real* orbit, and a nontrivial integer period
  cannot be a balanced arrangement.
- Related explicit lower bound used elsewhere: Lagarias Lemma 2.2(1)
  `|γ − R/S| ≥ 1/(1200·S^{14.3})`, giving `Λ ≫ S^{−13.3}` and hence `B = O(S^{14.3})`,
  `t = O(log R) = o(R)` — `CollatzLean/G2-coprime-prefix.md:127`.
- In Lean, the Baker/Rhin input appears as `Logs23.lam_lower` and `rhin14_upTo_qBr`
  (`CollatzLean/Check.lean:86`, `CollatzLean/G-integrality.md:12`), used unconditionally in
  `NearMechanicalUncond.lean` and `SteinerFinal.lean`.

### Inferences
- Baker enters the integer side only through `D ≥ 1` + a lower bound on `|S·ln2 − R·ln3|`; it
  constrains `(S,R)` and the size of the minimum, never the arrangement. The note says this
  explicitly at `:43`: words with the same `(S,R)` have identical `λ`, so the global linear form
  alone cannot distinguish arrangements.
- The "number of logarithms = 2" is the only bounded quantity in the whole problem (see Q7),
  which is why this is the one tool that survives.

### Gaps
- 13.3 is not claimed optimal; no better explicit constant is used anywhere in the repo.
- For non-record denominators the cancellation range `0 < β < λ` persists, and the note warns the
  record-denominator ordering theorem cannot be extrapolated (`:210`).

---

## Q6. The "local–global collapse": a `w ⊗ X` cycle system is equivalent to `D ∣ c`

### Takeaway
The collapse theorem is recorded in the project's own summary reports and in project memory; the
primary note (`CollatzLean/research_notes/算术动力张量/report.md`) is **absent from this working
copy**. The statement is: for fixed `w` the tensor system is linear with `det M(w) = ±D` and a
unique solution point `P_w = (c(σ^i w)/D)`, which automatically satisfies every polynomial
identity, 2-adic parity condition, `p`-integrality for `p ∤ D` and positivity when `D > 0` —
so every algebraic / real / (`p ∤ D`)-local invariant collapses and **only `p ∣ D` integrality,
i.e. `D ∣ c`, remains**.

### Cited findings
- **Spectral-rigidity half of the collapse, from a repo report.** The rotation law
  `2ξ_{i+1} = 3^{w_i}ξ_i + w_i` is `M_w·x = D·w` with `M_w = 2P − diag(3^{w_i})`, and
  `det(λI − M_w) = (λ+1)^{S−R}(λ+3)^R − 2^S` **is independent of `w`**; the Smith normal form is
  `diag(1,…,1,|D|)`, so `ℤ^S/M_wℤ^S ≅ ℤ/D` is cyclic. "All algebraic invariants of `M_w` —
  characteristic polynomial, determinant, Smith normal form, index of `ℤ[M_w]` — are constant;
  only the particular solution `c(w)` varies with `w`. **This is the root reason every algebraic
  method degenerates into verifying `D ∣ c(w)`**" — `reports/3n加1动力学内生约束.md:11`.
- **Lattice form of the same statement**: `SNF(M_w) = diag(1,…,1,|D|)`, so membership `w ∈ L_w`
  in the `S`-dimensional lattice **degenerates to the one-dimensional scalar condition `D ∣ c(w)`**;
  all higher-dimensional geometry (Gram spectrum, Voronoi cells, covering radius) is compressed
  algebraically into one number — `reports/二次型JA统一框架.md:9`.
- **Tensor-power version (the `w ⊗ X` statement proper).** `D²·J_A = Cᵀ A_w C` is an integer, so
  `J_A ∈ ℤ ⟺ D² ∣ Cᵀ A_w C`; when `D ∣ c` every `C_i` is divisible by `D` and `J_A` is automatically
  integral; when `D ∤ c`, for `p ∣ D`, `p ∤ 6`, the **valuation is conserved along the orbit**
  (`v_p(C_i) = v_p(c(w))` for all `i`, cited to arXiv:2601.12772), so with `v_p(D) = e`,
  `v_p(c) = f < e` one gets `v_p(C_iC_j) = 2f` versus the required `2e` — the deficit merely doubles.
  "**A doubled valuation deficit means the quadratic condition is weaker than the linear one, not
  stronger**" — `reports/二次型JA统一框架.md:7`. The same source states the general
  `k`-th power version: "the `D^k`-divisibility condition on `C^{⊗k}` likewise does not go beyond
  `D ∣ c` — a direct corollary of the proven **Veronese integrality rigidity theorem**: `ξ^{⊗k} ∈ ℤ^{S^k}`
  iff `ξ ∈ ℤ^S`; tensor lifting introduces no new algebraic constraint" (`:9`).
- **Formal two-layer separation** (`reports/动力学对数层约束.md:67`): define LOG-constraints as
  everything derivable from the archimedean height vector `{|ξ_i|_∞}` and INT-constraints as
  everything derivable from the valuation vector `{v_p(ξ_i)}`. Then (a) LOG alone cannot exclude a
  nontrivial period (the rank-permutation model satisfies all LOG-constraints and has periods);
  (b) **INT alone cannot either — spectral rigidity makes all algebraic invariants word-independent,
  `D ∣ c(w)` is the only integer constraint, and for every `D > 0` there exists a word with
  `D ∣ c(w)`**; (c) the product formula `log|ξ_i| = Σ_p v_p(ξ_i)·log p` is the only equation
  belonging to both layers, but it is an identity, not an inequality, so it excludes nothing on its own.
- The surviving non-`D∣c` information is **archimedean × integral**: the product identity
  `Π(3x_i + 1) = 2^S·Π x_i` over odd `x_i`, together with `x ≥ X₀`, which is scale-invariant
  without `X₀` (project memory `adt-local-global-collapse.md`; echoed by
  `reports/3n加1动力学内生约束.md:3`, `:66`).
- Within the repo, `CollatzLean/G-integrality.md:79`–`:81` lists the Lean-level instances of the
  collapse as "mere rewritings, no new information": `AlgebraBridge.lean`
  (`ℤ[X]/(X^R−2, X^S−3) ≅ ℤ/D`), `BlockSum.lean` (`D ∣ N_w ⟺ Σ t^{RS+e_j} = 0` in `ℤ/D`),
  `OneSwapClosedForm.lean`, `gram_iff`, `ThetaZero`. And `:83`–`:87` lists the quantities that
  *look* like integrality but hold for the rational cycle `c/D` too: `tail_product`,
  `Π(1 + 1/z_m) = 2^S/3^R`, `U_t = k·3^{−H_t/S}`, `sec²φ`, `M_m`, all moments (the `k` cancels in
  any scale invariant), and the height relation of `G9.4-tails (2)`.

### The T1–T4 tests a new invariant must pass
These are recorded in project memory (`adt-local-global-collapse.md`), not in a repo file present
here:
- **T1** rational-cycle test — the invariant must distinguish integer cycles from rational cycles
  `c/D` with `q > 1` (otherwise it only re-expresses the rational fixed point).
- **T2** scaling test — it must not be satisfied by `3x + D` cycles (every word is a `3x + Q₁²`
  cycle, so a scale-invariant criterion is vacuous).
- **T3** `3x − 1` test — it must fail on the known negative cycles.
- **T4** locality test — it must not be a function of the cycle point set `X` alone: any such
  function has integer content only through `D ∣ c` (`p ∣ D`) and the 2-adic distance law
  `v_2(x_i − x_j) = LCP` (which is local in `w` and yields only Steiner-type `|x_i − x_j| ≥ 2^{LCP}`).
  To escape, an invariant must be cross-word or use global density.
  The preimage tree / mod 3 is **not** an escape: `P_w` is 3-adically integral with digits fixed
  by `w`, so tree branching is identical.
- A fifth test appears in the repo reports: **T5** — the invariant must not be reproducible by the
  **rank-permutation model**, which preserves every statistical/ergodic property of a cycle word
  (same entropy, same moments, same drift) yet has periods at rate `N/D`
  (`reports/3n加1动力学内生约束.md:25`, `reports/二次型JA统一框架.md:21`, `:25`). The lag-`k`
  autocorrelation family `A_w^{(k)} = diag(3^{W_k(i)})` is reported as the only tested form that
  passes T5, because for `k = 2` the coefficient `3^{w_i + w_{i+1}}` depends on the **bigram**, not
  just on `R` (`reports/二次型JA统一框架.md:25`) — but its quantitative strength is negligible
  against `x_i ~ 2^{0.63S}`.
- `reports/二次型JA统一框架.md:53` names the concrete next computations, including "the T2 test of
  the lag-`k` identities on known `3x+d` cycles".

### Inferences
- The collapse theorem is the reason the whole integer side of this project is organised around
  exactly one object (`D ∣ c`) and around *size* conditions (`x ≥ X₀`, `H < R²/2`, `2n < R²`):
  any new algebraic invariant will be provably equivalent to `D ∣ c` before it is even computed.
- Consequently the only place a contradiction can come from is a **coupling** between the
  `p ∣ D` integrality and an archimedean/size statement — which is precisely what `Candidate`
  (size `2n < R²` × 2-adic prefix) and the rounding layer (budget × exactness) are.

### Gaps
- `CollatzLean/research_notes/算术动力张量/report.md`, `coupled_tensor.md`, `expansion_packing.md`
  and `preprojection.md` — the primary sources of the collapse theorem and of T1–T4 — are **not in
  this working copy**; the statements above come from the three summary reports in `reports/` and
  from project memory. The exact theorem numbering and hypotheses of the collapse theorem could not
  be read off a repo file.
- `reports/二次型JA统一框架.md` cites
  `research_notes/二次型JA统一框架/collatz_matrix_quadratic_forms.md`, which is also absent.

---

## Q7. The pre-projection / adelic fixed point `c/D`

### Takeaway
The object before the log/integer split is the affine word map `A_w : x ↦ λx + μ` on `𝔸_ℚ` with
`λ = 3^R/2^S`, `μ = c(w)/2^S`, fixed point `ξ_w = c(w)/D`. Its two coordinates are
`δ(w) = log gcd(c,D)/log|D|` (cycle ⟺ `δ = 1`) and `a(w) = log₂(c/|D|)` (cycle needs some rotation
with `a > 68`); they are **statistically independent**, so there is no "missing bridge" to find.
The recorded requirement is that **every adelic tool needs some quantity to stay bounded, and here
every candidate quantity grows with `S` — the only bounded one is "2", the number of primes.**

### Cited findings
- The pre-projection object and its two coordinates are recorded in project memory
  `preprojection-adelic.md` (pointing to `CollatzLean/research_notes/算术动力张量/preprojection.md`,
  **absent here**): at `∞`, `|λ − 1|_∞ = |D|/2^S ≈ ε·ln2` (near-identity, defect `= ε`); at every
  `p ∣ D`, `λ ≡ 1` **exactly** (since `2^S ≡ 3^R mod D`), so the map degenerates to a pure
  translation. A cycle ⟺ `ξ_w` is integral at every finite place. **The same `D` is both the
  archimedean defect and the finite-place modulus** — that is the pre-projection object.
- Independence of the two coordinates, from the same memory note: an apparent frontier at `S = 20`
  (max `a` falling `8.03 → 3.93` as `δ` rises) is a sample-size artifact — conditional means barely
  move (`3.149 → 2.907`, all `|z| ≤ 1.7` while `N` drops `97400 → 10`), an equal-size random null
  reproduces the "frontier" (`gcd = 103427`: null `4.84 ± 0.64`, observed `3.93`), and
  `corr(δ, a) = −0.0110, −0.0000, −0.0004, +0.0008` at `S = 16, 18, 20, 24`.
- **Independently corroborated inside the repo**: "the two coordinates of the adelic fixed point
  `c(w)/D` — divisibility `δ` (finite places) and size `a` (archimedean place) — are
  **statistically independent** in measurements at `S = 16–24` (correlation coefficient `< 0.01`).
  This independence explains the difficulty: the divisibility condition `D ∣ c` and the size
  condition `x > 0` give each other no information" — `reports/3n加1动力学内生约束.md:21`.
- **The "every adelic tool needs a bounded quantity" table** (project memory
  `preprojection-adelic.md`):

  | tool | needs bounded | value here |
  |---|---|---|
  | subspace theorem / S-unit | term count `2ρ+2` | `ρ ≈ 0.23 S` |
  | Thue–Mahler / unit equation in `K` | field degree | `S` |
  | adelic equidistribution (Yuan, Chambert-Loir) | height `→ 0` | `h ≈ S·log 2` |
  | abc / Vojta | term count | same (Rozier) |
  | **linear forms in 2 logarithms (Baker, Rhin, LMN)** | **number of logs** | **2** ✓ |

  "The only quantity in this problem that does not grow with `S` is '2' — the two primes 2 and 3.
  Hence the only applicable tools are those depending solely on the number of primes, which is
  exactly why the state of the art is the Eliahou/Steiner/Simons–de Weger line. The direction is
  therefore not 'invent a new tool' but 'rewrite the problem so that some quantity is bounded'."
- The repo's own version of the same list: "the periodic equation is essentially a `{2,3}`-S-unit
  equation; Evertse's theorem guarantees finitely many non-degenerate solutions, but the term count
  `~0.46S + 2` grows with `S`, so the subspace theorem fails in uniformity … **the only tool not
  depending on a growth parameter is the Baker-type linear-form estimate** (for fixed `m`),
  `|S·ln2 − R·ln3| > exp(−C(log S)²)`, which is exactly the engine of the
  Steiner–Simons–Hercher chain" — `reports/3n加1动力学内生约束.md:19`.
- Repo restatement of the research direction: the three most promising directions for G2.4 are
  (1) find **a quantity that grows with `S`** that senses the coupling of 2-adic and 3-adic
  structure rather than their independent projections, (2) a spectral-silence window, (3) use the
  `ν`-field to turn entropy into degree — `reports/3n加1动力学内生约束.md:66`.
- Memory correction that matters for any adelic argument: `(I2) Σ_j v₂(3y_j + D_u) = S` is **not an
  independent identity** — it is the definition of `S` (each odd element is followed by `v_j − 1`
  zeros), so the "second unused identity" of the sandwich strategy is void; only `(I1)` exists on
  the intersection and is already used (`preprojection-adelic.md`).

### Inferences
- Independence of `δ` and `a` is the quantitative form of the local–global collapse of Q6: Q6 says
  the algebraic layer contains only `δ`; Q7 says the archimedean layer contains only `a`; and they
  are uncorrelated. A contradiction argument therefore cannot be assembled from "both coordinates
  are extreme" — it must use a *joint* quantity that is not a function of either alone.
- The rounding layer (Q2) is the clearest repo-internal example of such a joint quantity: the
  budget `nD/3^R` (archimedean) versus the cost lattice mod `2^f3^h` (finite places), coupled by
  `Path.budget`.

### Gaps
- `preprojection.md` itself is absent from this copy; the numbers above (correlation coefficients,
  the null-model values, the `a > 68` threshold) come from project memory and from
  `reports/3n加1动力学内生约束.md:21`, not from a verifiable repo file.

---

## Q8. Every statement of the form "if `D ∣ c` then …" and "`D ∤ c` implies …"

### Takeaway
There are two families. The *equivalences* make `D ∣ c` interchangeable with several other
conditions (rational denominator 1, window error zero, rank full, phase feasibility, exact
rounding). The *one-directional* ones are the actual exclusion engines: each produces a
contradiction from `D ∣ c`, or produces structure from `D ∤ c`.

### Cited findings — equivalences (all **[Lean]** unless noted)
- `boehm_sontacchi` — `CollatzLean/CollatzLean/WordCycles.lean:112`: if `D = 2^k − 3^j > 0` and
  `D ∣ c`, then `x = c/D` satisfies `T^[k] x = x` **and** the first `k` parity bits of `x` are
  exactly `w`. Docstring at `:110`: "`D ∣ c` ⟺ `w` is a genuine integer cycle".
- `periodic_iff_word` — `WordCycles.lean:129`: for `1 ≤ n`, `1 ≤ k`,
  `T^[k] n = n ↔ 3^(wOdd(trajWord n) k) < 2^k ∧ D ∣ wRem(trajWord n) k ∧ c/D = n`.
- `den_eq_one_iff` — `GcdBound.lean:225`: `(c/D).den = 1 ↔ D ∣ c`.
- `five_gcd_iff_not_dvd` — `G2Constant.lean:13`: `5·gcd(c,D) ≤ D ↔ ¬ D ∣ c` (for `0 < D` coprime
  to 6). Equivalently `D ∤ c ⟺ q ≥ 5` — the sharpest "if `D ∤ c` then …" quantitative statement in
  the repo. Paper form: `CollatzLean/G2-K.md:26`.
- `G2_iff_five_gcd` — `G2Constant.lean:53`: `G2 ↔ (3D ≤ c ⇒ 5·gcd(c,D) ≤ D)`.
- `full_iff` — `CollatzLean/CollatzLean/G8.lean:146`: `Full w S ↔ ¬ D ∣ wRem w S`
  (rank of the `B` matrix of the defect polynomial equals `R + 1` exactly when `D ∤ c`).
- `windowError_dvd_iff` — `CollatzLean/CollatzLean/WindowError.lean:156`:
  `wD w S ∣ windowError S L w ↔ D ∣ wRem w S`; and
  `exists_windowError_eq_zero_iff` — `:300`: `(∃ L, windowError S L w = 0) ↔ D ∣ wRem w S`.
- `fits_iff_closed` — `CollatzLean/CollatzLean/G2PhaseBand.lean:108`: when
  `∀ i < S, 2·radius w (i+1) < M`, `Fits w S n M ↔ wRem w S = D·n`.
- `closed_iff_exact` — `CollatzLean/CollatzLean/G2Rounding.lean:115`:
  `wRem w S = D·n ↔ x S = n ∧ cost w e S = 0`.
- `phaseExclusion_iff` — `G2PhaseBand.lean:119`: `PhaseExclusion ↔ G22'`; and
  `G2_iff_phaseExclusion_and_G24` — `:140`.

### Cited findings — "`D ∣ c` ⇒ contradiction / strong structure"
- `candidate_of_closed` — `G2Height.lean:169`: `D ∣ c` with `0 < n` and `Anchor` + `Large`
  ⇒ `Candidate w S n`, hence (with `candidate_unique`) `n` is *the* unique candidate.
- `closed_candidate_of_large_cycle` — `G2Reduction.lean:83` (full statement in Q1).
- `fits_of_closed` — `G2PhaseBand.lean:43`: any closed solution passes the phase filter for
  **every** modulus `M` — so a single infeasible phase is an exclusion certificate at any `M`.
- `walk_of_closed` — `G2PhaseBand.lean:147`: `D ∣ c` yields an explicit non-negative integer walk
  `x` with `x 0 = x S = n` and `2x(i+1) = 3^{w_i}x i + w_i`; this is what the two-cut certificates
  contradict via `Walk.lower` / `Walk.past` / `Walk.future` (`:175`, `:181`, `:188`).
- `swap_of_integer_G_one` — `GcdBound.lean:116`: if either of a `10 ↔ 01` adjacent-swap pair
  satisfies `D ∣ c`, then the *other* word has `G = 1`.
- `G_eq_one_of_adjacent_swap_rot` — `GcdBound.lean:137`: if one adjacent swap maps the word to a
  rotation of itself, then `G = 1` — hence (with `D > 1`) `D ∤ c`. Repo summary:
  `CollatzLean/G-integrality.md:47` (`DoubleSwapFinal.lean`, G2.E′ — "not a cycle").
- `G2-tail-factor.md:18`: if `G = D` then `K ∣ 3n+1`, `V/K` is a positive integer `≡ K mod 3`, so
  `B ≥ ρKD`; and `5 ∣ D ∧ 5 ∤ C ⇒ G ≠ D` (`:21`).
- `G2-prefix-lcm.md:37`: if `G = D` then `DK ∣ B` and `B > 0`.
- `G2-fixed-divisor.md:39`–`:49`: if `d ∣ D` and `d ∣ c`, the minimal rational point satisfies
  `y₀ ≤ B = ⌊R·2^S/(3d)⌋`, and the first `t = min{S, ⌈log₂(B+1)⌉}` bits determine `y₀` uniquely via
  `y₀ ≡ −P·c(v)·3^{−j} mod 2^t` — the exact-decoding mechanism behind the exception count (5).
- `MultiPeakBlockCount.lean:52`: if `D ∣ wRem (appendW m x suf) (m+n)` for two prefixes `x, y`
  sharing a suffix, then `x = y` on `[0,m)` — a prefix-uniqueness statement conditional on `D ∣ c`.
- `Steiner.lean:200`, `SteinerFinal.lean` (G2.A, Lean unconditional): the 1-cycle case; and G2.B.2
  (long ascending runs) — `CollatzLean/G-integrality.md:59`–`:60`.
- `boehm_sontacchi` is also used the other way: `G2-coprime-prefix.md:37` notes that for a rational
  cycle, `2y_{i+1} = 3^{w_i}y_i + q·w_i` with `w_i = y_i mod 2`, and **no `y_i` is divisible by 3**.

### Cited findings — "`D ∤ c` ⇒ …"
- `five_gcd_iff_not_dvd` (`G2Constant.lean:13`) / `G2-K.md:26`: `D ∤ c ⇒ 5G ≤ D`, i.e. `q ≥ 5`.
  This is the only unconditional quantitative consequence; everything else in the project is used
  contrapositively.
- `not_dvd_of_G_lt` (`GcdBound.lean:166`), `not_cycle_of_pair` (`:183`), `not_cycle_of_combo` (`:198`)
  are the contrapositive engines: `G ≤ |z| < D ⇒ ¬ D ∣ c`.
- `G7_1.lean:32`, `:70` and `G8.lean:113`: `Admissible S R → Peak S R w → ¬ (2^S − 3^R) ∣ wRem w S`
  — a whole admissible/peak class excluded unconditionally.
- `G2EllipseLift.lean:65`: a concrete 48-bit word with `3^30 < 2^48 ∧ ¬ (2^48 − 3^30) ∣ wRem word 48`,
  by `decide +kernel`.
- `G7_1Counterexample.lean:59`: `¬ (2^27 − 3^17) ∣ wRem w 27`.
- `G22Rounding.lean:40` (`not_closed`) and `G22TwoCuts.lean:43`/`:68` (`exclude`, `exclude_all`):
  the two `(54,34)` certificates.
- Mechanical words: `gcd(c,D) = 1` for Christoffel words, so they are never cycles (agrees with
  Knight) — `CollatzLean/G-integrality.md:48` (`ChristoffelClosedForm.lean`).
- Non-zero angle: `D ∣ c ⟺ the vectors are parallel`; when `D ∤ c`, `sin²θ ≥ 1/(200(S+1))`
  — `CollatzLean/G-integrality.md:35`.
- Valuation conservation under `D ∤ c`: for `p ∣ D`, `p ∤ 6`, `v_p(C_i) = v_p(c(w))` for every
  rotation `i` — `reports/二次型JA统一框架.md:7` (cited to arXiv:2601.12772). This is what makes
  every higher-degree condition weaker, not stronger (Q6).

### Inferences
- The hinge for an assembled contradiction is narrow and explicit: assume `D ∣ c`, use
  `closed_candidate_of_large_cycle` to pin `n`, use `walk_of_closed` to get the integer walk, and
  then contradict it with (i) one-sided arc inequalities `Walk.lower`, (ii) short-arc congruences
  `Walk.past`/`Walk.future`, (iii) the exactness requirement `cost = 0` of `closed_iff_exact`, or
  (iv) a small integer combination `Σλ_i c_i = 2^a3^b z` with `0 < |z| < D` via `not_cycle_of_combo`.
  All four are Lean-available; only (i)–(iii) have been driven to a general theorem for
  `S ≤ 256` (numerically) and to certificates for `S = 54` (in Lean).
- The *only* unconditional quantitative output of `D ∤ c` is `q ≥ 5`. Everything else runs the
  other way. So a contradiction argument must be a `D ∣ c ⇒ ⊥` argument, not a `D ∤ c ⇒ …` one.

### Gaps
- No general theorem of either direction; `G22'` / `PhaseExclusion` and `G24 3` remain the two
  open halves (`CollatzLean/README.md:125`, `G2Reduction.lean:159`).
- Hercher's `m ≤ 91` is pending an erratum the author of `G2-GCD.md` had not read; `m ≤ 76`
  (Simons–de Weger) is the safe figure (`CollatzLean/G2-GCD.md:188`), while
  `reports/3n加1动力学内生约束.md:3` quotes `m ≥ 92` as peer-reviewed. **Sources conflict** on
  whether `m ≤ 91` is currently usable; use `m ≤ 76` for anything load-bearing.

---

## Appendix: repository / verification state observed on 2026-12-27

- Lean sources present and relevant: `CollatzLean/CollatzLean/{G2Height, G2Reduction, G2PhaseBand,
  G2Rounding, GcdBound, G2Constant, G2MirrorGcd, WordCycles, OpenGoals, G8, WindowError,
  MultiPeakBlockCount, G7_1, SteinerFinal}.lean`; certificates in
  `CollatzLean/research_notes/纯对数动力学/{G22Rounding, G22TwoCuts, G22Counterexample}.lean`.
  **Not compiled** (no local toolchain, per the project's own constraint); axiom checks are listed
  in `CollatzLean/Check.lean:90`–`:110`.
- Scripts run here, read-only, and their output quoted above:
  `research_notes/纯对数动力学/verify_rounding_lattice.py` (passes; 254 words, 14336 splits; three
  infinite-family witnesses) and `verify_diophantine.py` (passes; reproduces the threshold table).
- **Missing from this working copy** (referenced by memory or by the reports):
  `reports/固定奇步数的混合整除条件.md`; `CollatzLean/research_notes/算术动力张量/` (report.md,
  coupled_tensor.md, expansion_packing.md, preprojection.md);
  `CollatzLean/research_notes/固定奇步数的混合整除条件/`;
  `research_notes/二次型JA统一框架/collatz_matrix_quadratic_forms.md`;
  and all `CollatzLean/g2_*.py` verification scripts cited by the `G2-*.md` notes.
  Claims sourced only from those are marked as memory-sourced above.
