# Phase-vector and higher-moment machinery already in the project (toolkit for a new G2.2 attempt)

Scope: everything quantitative in this repository that bears on (a) the per-phase interval /
"phase band" machinery, (b) the log-layer inequalities, (c) moment-type statements about the
phase vector. All citations are `path:line` inside
`C:\Users\gengy\Desktop\考拉兹猜想`. Status labels used throughout:

* **[Lean]** — written as a Lean theorem with no `sorry`/`admit` (verified by grep); per
  `CollatzLean/README.md` some files are still marked "待 CI 编译确认", and there is no local
  Lean toolchain, so "Lean" here means *written and sorry-free*, not *locally recompiled*.
* **[paper]** — a mathematical proof written out in a note, not formalized.
* **[num]** — numerically checked by a script in the repo (I re-ran four of them, §7).
* **[conj]** — explicitly conjectural / unproven in the note itself.

Two notation warnings that matter for a new attempt:

1. **There is no object in this repo literally called `phi_i = {rotated log profile}`.** The
   project uses three different "phase" objects and they are *not* interchangeable:
   (i) the real log-profile deviation `z_i = i·S/R − G_i` (equivalently `b_j`, `b_{j+1}−b_j = a_j−α`),
   which is a *signed real* number, never reduced mod 1
   (`CollatzLean/research_notes/纯对数动力学/g22_phase_bands.md:18`,
   `g22_common_height.md:72`, `log_theory.md:44`);
   (ii) the *integer* local residues `r_i mod M = 2^f 3^h`
   (`log_tensor_geometry.md:65`, `g22_phase_bands.md:53`);
   (iii) the *mod-D* multiplicative orbit phase `e_D(c(σ^i w))`
   (archived `算术动力张量/phase_layer.md:98`). Fractional parts `{kα}` appear only inside the
   extremal sums `ℓ, u` (`log_constraints.md:123`).
2. The repo's `D = 2^S − 3^R > 0`, `c = wRem w S`, closure is `wRem w S = D·n`, and
   `δ = S − R·log₂3`, `λ = δ·ln2 = S ln2 − R ln3`. Some notes write `ε` for `δ`
   (archived `entropy_and_integers.md:30`).

---

## Q1. What exactly is the "phase band" machinery? `PhaseExclusion` and `phaseExclusion_iff`

### Takeaway
The phase-band machinery replaces the whole-cycle closure equation by a per-step integer
interval `Band` of width `radius w i` plus one congruence per edge modulo an arbitrary
`M = 2^f 3^h`; `Fits` = existence of such a chain pinned at both ends to `n`.
`fits_iff_closed` says that once `M > 2·max_i radius w (i+1)` the modular chain *is* closure,
and `phaseExclusion_iff : PhaseExclusion ↔ G22'` makes "for every candidate some window has no
feasible chain" exactly equivalent to G2.2′. It is a **reduction, not a proof** — the ability to
exclude any fixed candidate still has to be supplied.

### Cited Findings
- **Radius recursion (integer, no floats).** `radius w 0 = 0`, `radius w (i+1) = (3^{bit w i}·radius w i + bit(w i) + 1)/2` — `CollatzLean/CollatzLean/G2PhaseBand.lean:13-15`. Two consequences **[Lean]**: `3^{bit w i}·radius w i + bit(w i) ≤ 2·radius w (i+1)` (`:17-20`) and `wRem w i ≤ 2^i · radius w i` (`:22-30`). In the note this is `B_0=0, B_{i+1}=⌈(3^{w_i}B_i+w_i)/2⌉` with `0 ≤ c_i/2^i ≤ B_i` (`research_notes/纯对数动力学/g22_phase_bands.md:26-29`).
- **`Band` (the basic band).** `Band w n i y := 3^{wOdd w i}·n ≤ 2^i·y ∧ 2^i·y ≤ 3^{wOdd w i}·n + 2^i·radius w i` — `G2PhaseBand.lean:33-35`. Real-number form, with the complementary-arc upper bound: `ρ_i n ≤ x_i ≤ min(ρ_i n + B_i, 2^{S−i} n / 3^{R−a_i})`, `ρ_i = 3^{a_i}/2^i`, `z_i = S a_i/R − i ≥ 0` — `g22_phase_bands.md:32-34` (eq. 1). Hypotheses: anchored word (`Anchor`, lowest log profile), closure assumed, `x_0 = x_S = n`.
- **`Fits`.** `Fits w S n M := ∃ x : ℕ → ℕ, x 0 = n ∧ x S = n ∧ (∀ i ≤ S, Band w n i (x i)) ∧ ∀ i < S, 2·x(i+1) ≡ 3^{bit(w i)}·x i + bit(w i) [MOD M]` — `G2PhaseBand.lean:38-40`.
- **Soundness (any modulus).** `fits_of_closed (M) (hd : 3^{wOdd w S} < 2^S) (hc : wRem w S = (2^S − 3^{wOdd w S})·n) : Fits w S n M` — `G2PhaseBand.lean:43-61` **[Lean]**. So a missing feasible phase is an unconditional exclusion certificate at *any* `M`.
- **Edge lifting.** `lift_edge`: if `Band w n i x`, `Band w n (i+1) y`, `2·radius w (i+1) < M` and the edge congruence holds, then `2y = 3^{bit(w i)}x + bit(w i)` **over ℕ** — `G2PhaseBand.lean:73-90` **[Lean]**. Reason: both sides lie in `[2ρ_{i+1}n, 2ρ_{i+1}n + 2B_{i+1}]`, of width `< M` (`g22_phase_bands.md:121-125`).
- **Modulus-lifting theorem.** `closed_of_fits (hm : ∀ i < S, 2·radius w (i+1) < M) : Fits → closure` — `G2PhaseBand.lean:92-106`; `fits_iff_closed (hd) (hm) : Fits w S n M ↔ wRem w S = (2^S − 3^{wOdd w S})·n` — `:108-111` **[Lean]**. Note form of the threshold: `M > 2 max_{1≤i≤S} B_i` (`g22_phase_bands.md:117`, eq. 7).
- **`PhaseExclusion` (verbatim).** `G2PhaseBand.lean:114-117`:
  `∀ (w : ℕ → Bool) (S : ℕ), 1 ≤ S → WordPrimitive w S → Anchor w S → 3^{wOdd w S} < 2^S → Large S (wOdd w S) → ∀ n : ℕ, Candidate w S n → ∃ f h : ℕ, 0 < f ∧ 0 < h ∧ ¬ Fits w S n (2^f * 3^h)`.
- **`phaseExclusion_iff : PhaseExclusion ↔ G22'`** — `G2PhaseBand.lean:119-138` **[Lean]**. The `←` direction constructs `f = Nat.clog 2 (2·radius w (j+1) + 1) + 1`, `h = 1` at the argmax `j` of `2·radius w (i+1)`. Corollary `G2_iff_phaseExclusion_and_G24 : G2 ↔ PhaseExclusion ∧ G24 3` — `:140-141`.
- **Hypotheses spelled out.** `WordPrimitive u S := ∀ q, 0 < q → q < S → ∃ t < S, u((t+q)%S) ≠ u t` (`CollatzLean/CollatzLean/G2Reduction.lean:15-16`); `Anchor w S := ∀ k ≤ S, k·wOdd w S ≤ S·wOdd w k` (`G2Height.lean:16-17`); `Large S R := 3 ≤ (R:ℝ)·(S − R·logb 2 3)`, i.e. `Rδ ≥ 3` (`G2Height.lean:57`); `Candidate w S n := 0 < n ∧ 2n < (wOdd w S)^2 ∧ 2^{window R} ∣ wAff w n (window R)`, `window R = Nat.clog 2 (R^2)` (`G2Height.lean:153-156, 138`); `G22'` itself at `G2Reduction.lean:37-40`, `G2 ↔ G22' ∧ G24 3` at `:159`.
- **Candidate uniqueness** `candidate_unique : Candidate w S n → Candidate w S m → n = m` — `G2Height.lean:158` **[Lean]**; and every positive closed solution is a candidate, `candidate_of_closed` — `G2Height.lean:171` **[Lean]**. So under `Rδ ≥ 3` there is **at most one** integer height to exclude, read off from the first `f_0 = ⌈log₂ R²⌉` bits.
- **Walk toolkit (no full numerator needed)** — `G2PhaseBand.lean:144-190` **[Lean]**: `Walk w S x := ∀ i < S, 2x(i+1) = 3^{bit(w i)}x i + bit(w i)`; `walk_of_closed`; `Walk.arc : 2^l·x(i+l) = 3^{wOdd (segment w i) l}·x i + wRem (segment w i) l`; `Walk.lower : 3^q·x_i ≤ 2^l·x_{i+l}` (this is eq. (2) of the note, `g22_phase_bands.md:38-40`); `Walk.past : 2^l x(i+l) ≡ wRem(segment w i) l [MOD 3^{...}]`; `Walk.future : 2^l ∣ wAff (segment w i) (x i) l`.
- **Two-cut exclusion criterion.** `3^{a_j−a_i} p_i > 2^{j−i} q_j ⟹ exclude n`, where `p_i = L_i + ((r_i−L_i) mod M)`, `q_i = U_i − ((U_i−r_i) mod M)` — `g22_phase_bands.md:55-60` (eqs. 3). Concrete certificate: word `111110101101111111011110010111111100010100011001010010`, `(S,R)=(54,34)`, `n=31`, `x_44 ≥ 371`, `x_49 ≤ 103`, `32·103 = 3296 < 3339 = 9·371` — `g22_phase_bands.md:89-105`; formalized in `research_notes/纯对数动力学/G22TwoCuts.lean:43-71` **[Lean]** (uses `h.lower 0 44`, `h.lower 49 5`, `h.past 39 5`, `h.past 44 5`, two `future` parity facts, then `omega`).
- **One-sided Diophantine form of the sieve.** Greedy rounding `v' = v + (M/ρ_i)·{(r_i − ρ_i v)/M}`, with total rounding budget `K = n(2^S/3^R − 1) = nD/3^R` — `g22_phase_bands.md:66, 72` (eqs. 4, 5). The note explicitly says a homogeneous lower bound on `q ln3 − l ln2` **cannot** bound this shift, because it depends on `n`, the residue, and the budget already spent (`:74`).
- **Rounding-cost layer (exact over/under-payment accounting).** `cost w e 0 = 0`, `cost w e (i+1) = 3^{bit(w i)}·cost w e i + 2^i·e i`; `Path w S M x e := ∀ i < S, 2x(i+1) = 3^{bit(w i)}x i + bit(w i) + M·e i` — `CollatzLean/CollatzLean/G2Rounding.lean:12-14, 62-63`. **[Lean]**: `Path.total : 2^S·x S = 3^{wOdd w S}·n + wRem w S + M·cost w e S` (`:65-73`); `binary_min` (binary digit vectors are cheapest in their mod-`2^S` fibre, `:26-45`); `endpoint_min` (`:84-91`); `Path.budget` (`:94-100`); `overshoot_gap : n < x S ⟹ D·n + 2^S·M ≤ wRem w S + M·cost w e S` (`:103-112`); `closed_iff_exact : closure ↔ x S = n ∧ cost w e S = 0` (`:115-134`). Note version: `Dn − c_S = M·Σ_{i<S} e_i 2^i 3^{R−a_{i+1}}`, `e_i ≥ 0` under monotonicity — `g22_phase_bands.md:152` (eq. 8), with sufficient threshold `M·min_{0≤i<S} 2^i 3^{R−a_{i+1}} ≥ Dn` (`:156`).

### Inferences
- The machinery is *two-sided*: exclusion needs no lower bound on `M` (`fits_of_closed`), but
  "all phases hit" certifies closure only above the radius threshold. A new attempt may therefore
  use arbitrarily small `M` for exclusion, but must not read a full pass as progress.
- The useful atomic objects for a moment argument are `radius w i` (an explicit integer, bounded
  by `B_i ≤ i·2^{z_i} ≤ S 2^W`, `g22_phase_bands.md:185-188`, eq. 9) and the rounding digits
  `e_i ≥ 0` with the exact budget identity (8). The budget identity is the only place in the
  project where the closure defect is written as a **non-negative** weighted sum.

### Gaps
- `g22_phase_bands.md:221` states the open problem precisely: with no pair violating (3), can one
  show every ordered local representative chain must take at least one rounding increment
  exceeding the remaining budget? For a true cycle all `e_i = 0`, so non-negativity alone gives
  no contradiction.
- Word D (`111110101101110111101001110110111101101010010101010010`, `n=31`) passes *all*
  mod-6 bands and the monotone chain yet has `Dn − c_S = 6·2^{33}3^9 > 0`
  (`g22_phase_bands.md:140-144`; Lean certificate `research_notes/纯对数动力学/G22Rounding.lean:32-46`:
  `cost word digit 54 = 2^{33}3^9`, `not_closed`). Any new criterion must kill word D.

---

## Q2. The available log-layer constraints, with constants

### Takeaway
The log layer gives (i) an amplitude dictionary `|W − B ln2| ≤ C ≤ λ tanh(W/4)`, (ii) exact
extremal bounds `m ≤ ℓ`, `M ≥ u` for fixed `(S,R)`, (iii) a majorization/entropy theory of the
correction shares `p_j`, (iv) a **spread lower bound** `Var(y) ≥ (L/(1+c_max))² Var(a)`, (v) the
absolute-height interval `H ≤ R²/2` with at most one integer candidate, and (vi) the
λ-cancellation that makes relative per-phase windows `O(ρ_j R)` instead of `O(R/λ)`. Everything
here is permutation/real-dynamics level: it cannot see `D | c`.

### Cited Findings — `log_constraints.md` (I, real two-branch model)
Setting: `R ≥ 1` odd steps, `S` steps, gaps `a_j ≥ 1` between consecutive odd steps,
`Σa_j = S`, `x_{j+1} = (3x_j+1)/2^{a_j}`, `λ = S ln2 − R ln3 > 0`, `α = S/R`, `δ = λ/R`,
`L = ln2`, `ε_j = φ(y_j) = ln(1+e^{-y_j}/3)`, `Σε_j = λ`, `b_0 = 0`, `b_{j+1}−b_j = a_j−α`,
`B = osc b`, `W = osc y = ln(M/m)`, `K = 3(e^λ−1)`.
- **Existence of a real cycle ⟺ `R > 0` and `λ > 0`** (nothing else is excluded at real level) — `research_notes/纯对数动力学/log_constraints.md:44`. Hence every real-layer criterion is blind to integrality by construction.
- **Exact back-substitution** `K x_j = Σ_{k=0}^{R−1} 2^{A_j(k)}/3^k`, `A_j(k)=Σ_{i<k}a_{j+i}` — `log_constraints.md:91` (eq. 1); log form `y_{j+k}−y_j = −L(b_{j+k}−b_j) + Σ_{i<k}ε_{j+i} − kδ` — `:97-98` (eq. 2).
- **Amplitude from the word alone:** `|W − B ln2| ≤ (1 − 1/R)λ` — `log_constraints.md:104` (eq. 3). **[paper]**
- **Extremal theorem (fixed counts):** with `ℓ = K^{-1}Σ_{k<R}2^{⌊kα⌋}3^{-k}`, `u = K^{-1}Σ_{k<R}2^{⌈kα⌉}3^{-k}`, every real cycle has `m ≤ ℓ` and `M ≥ u`; equality in either ⟺ balanced (`B < 1`) — `log_constraints.md:123-134` (eq. 4). **[paper]**, cross-referenced to Halbeisen–Hungerbühler Lemma 5 (`:144`).
- **Exact balanced difference:** `α = p_0/q` in lowest terms, `d = R/q`, `z = 2^{p_0}/3^q > 1`: `2m − M = 2ℓ − u = (1+z+⋯+z^{d−1})/K = 1/(3(z−1)) > 0` — `log_constraints.md:149-150` (eq. 5). **[paper]**
- **Balance dichotomy:** `B < 1 ⟺ W < ln2`, `B ≥ 1 ⟺ W > ln2`, and `W = ln2` is impossible — `log_constraints.md:177` (eq. 6); equivalently `M < 2m ⟺ balanced`. Proof uses only strict contraction `0 < F' < 1` and integrality of gap differences (`:155-174`). **[paper]**
- **Distance to the threshold when unbalanced:** if `q = R`, `M − 2m ≥ (2e^{λ/2}−1)/(3(e^λ−1))` — `log_constraints.md:211` (eq. 7); in the critical case `B = 1`, `M − 2m ≥ (C_+−C_-)/K ≥ 1/(3(z+1))` — `:239` (eq. 8). **[paper]**
- **Lowest-point chain:** `1/(3(e^λ−1)) ≤ m ≤ ℓ ≤ 1/(3(e^{λ/R}−1)) ≤ exp(R^{-1}Σ_j y_j)` (last step Jensen) — `log_constraints.md:248-252`. Mean-height lower bound main term `ln(R/(3λ))` (`:254`). **[paper]**
- **Non-negativity of the whole orbit ⟺ `R > 0, log₂3 < S/R ≤ 2`**; `S/R = 2` forces the word `(10)^R` — `log_constraints.md:259, 262`. **[paper]**
- **Integer corollary:** a balanced integer cycle forces `2m − M = 3^{q−1}/(2^{p_0}−3^q) ∈ ℤ_{>0}`, hence `= 1`, hence only `(p_0,q)=(2,1)`, i.e. `1→2→1`. So **any nontrivial positive integer cycle is unbalanced**, with `M ≥ 2m+1` and `x_{max,all} ≥ 3m+2` — `log_constraints.md:286-294`. **[paper]** This is the only place in paper I where integrality is used.
- Near-critical limit: `3λ ℓ /R → ∫_0^1 2^{-v}dv = 1/(2 ln 2) ≈ 0.72135` — `log_constraints.md:267-269`. Table of `ℓ, u` for `(5,3),(8,5),(27,17),(65,41),(485,306)` at `:273-279`.

### Cited Findings — `concavity_structure.md` (structure of `T_w`)
- `φ(h) = ln(1+e^{-h}/3)`: `φ > 0`, `φ' = −e^{-h}/(3+e^{-h}) < 0`, `φ'' = 3e^{-h}/(3+e^{-h})² > 0`, `|φ'| < 1/3` for `h>0`, `φ(0) = ln(4/3) ≈ 0.288`, `φ^{-1}(y) = −ln(3(e^y−1))` — `research_notes/纯对数动力学/concavity_structure.md:20-30`.
- **Theorem 1**: `R ≥ 1 ⟹ T_w` strictly concave and strictly increasing — `:36-56`. **Theorem 2**: `λ > 0 ⟹` unique real fixed point `h_0^*` — `:60-68`. **Theorem 3 (multiplier duality)**: `T_w'(h_0^*) = 3^R/2^S = e^{-λ}` and `λ = Σ ε_i = −ln T_w'(h_0^*)` — `:74-95`. **[paper]**
- **Jensen on the odd positions:** `λ/R = R^{-1}Σφ(h_i) ≥ φ(h̄) ⟹ h̄ ≥ φ^{-1}(λ/R) ≈ ln(3R/λ)`; for `λ ≈ 1/R` this is `h̄ ≥ 2 ln R + ln 3`, i.e. geometric mean of odd elements `≳ 3R²` — `concavity_structure.md:138-142`. **[paper]**
- **Spectral rigidity in `V = e^{-h}` coordinates:** `M_0 = [[2,0],[0,1]]`, `M_1 = [[2,0],[1,3]]`, product `M_w = [[2^S,0],[c(w),3^R]]`; eigenvalues `2^S, 3^R` independent of `w`; only `c(w)` varies, and it fixes `V^* = D/c(w)` — `concavity_structure.md:144-157`. This is the structural reason every algebraic invariant collapses to `D | c`.
- *Caveat recorded in the repo itself*: `log_constraints.md:58-62` corrects several claims of `concavity_structure.md` (the pointwise min of convex prefixes need not be convex; the "single-bit perturbation ⇒ `Δh_0^* ∼ R`" and "integer scarcity" conclusions of `concavity_structure.md:167-174` are said to **lack justification**). Treat `concavity_structure.md`'s closing heuristic as unsupported.

### Cited Findings — `log_theory.md` (II)
- **Shared window error `C = osc z`, `z_j = y_j + L b_j`:** `|y_{j+k}−y_j+L(A_j(k)−kα)| ≤ C` and `|W − LB| ≤ C` — `research_notes/纯对数动力学/log_theory.md:66-67` (eq. 3); **ratio lemma** `osc ln(P/Q) ≤ h ⟹ TV ≤ tanh(h/4)` (`:72`), giving `|W−LB| ≤ C ≤ λT ≤ λ tanh(W/4)` — `:77` (eq. 4), `T = ½Σ|p_j−1/R|`. Consequence for `λ < 4`: `LB/(1+λ/4) ≤ W ≤ LB/(1−λ/4)` (`:83`). **[paper]**
- **Window recovery:** `⌈kα − (W+C_0)/L⌉ ≤ A_j(k) ≤ ⌊kα + (W+C_0)/L⌋`, `C_0 = λ tanh(W/4)` — `log_theory.md:91-92`. If `q = R` and `qλ < L`, the height order is exactly the reverse order of `b`, and `M/m < 2^n ⟺ B < n`, with `M/m = 2^n` impossible — `:98` (eq. 5). **[paper]**
- **Full two-sided endpoint bounds:** `m_∘ = (1−(2/3)^R)/(e^λ−1) ≤ m ≤ ℓ`, `v ≤ M ≤ M_∘ = (3/2)^{R−1}(m_∘+1) − 1` — `log_theory.md:117-118` (eq. 6). **[paper]**
- **Sorted neighbour constraint:** `X_{k+1} ≤ (3X_k+1)/2` and `e_{k+1} ≥ G(e_k)`, `G(t) = ln(1+⅔(1−e^{-t}))` — `log_theory.md:130-132` (eq. 7); iterate: `X_{k+t}+1 ≤ (3/2)^t(X_k+1)`, so reaching threshold `H` needs `≥ ⌈ln((H+1)/(m+1))/ln(3/2)⌉` phases strictly below `H` (`:137`). **[paper]**
- **Majorization (one side proven):** `Σ_{i≤k} e_i ≤ Σ_{i≤k} e_i^∘` for `1 ≤ k ≤ R` (packed arrangement majorizes) — `log_theory.md:144` (eq. 8); hence packed maximizes max share and `Σp²`, minimizes Shannon entropy (`:149`). **[paper]**
- **Entropy bounds.** `κ = φ(ln ℓ)/φ(ln v) ≥ 1`: `H(p) ≤ ln(R−2+(1+κ)κ^{-κ/(1+κ)})` — `log_theory.md:161` (eq. 9). Word-only proxy `r_j = 2^{b_j}/Σ2^{b_i}`: `osc ln(p/r) ≤ C`, `½Σ|p_j−r_j| ≤ tanh(C/4)` — `:171-172` (eq. 10); `|D(p)−D(r)| ≤ ¼ C max(W,LB)` — `:186` (eq. 11); amplitude-free bound `D(p) ≥ D_q − L(1−1/q) tanh(C/4) ≥ D_q − L(1−1/q)tanh(λ/4)` — `:203-204` (eq. 12), with `D_q → 2ln2 − 1 + ln(ln2) = 0.019781440538…` (`:221-223`). **[paper]**
- **Counting under an amplitude threshold:** transfer matrix `(T_h)_{ij} = 1{j−i = qa−u, a ≥ 1}`, `N(h) = tr(T_h^R) − tr(T_{h−1}^R)` — `log_theory.md:255` (eq. 13); squeeze `N(h_-) ≤ N_W(w) ≤ N(h_+)`, `h_± = ⌊q(w ± λ tanh(w/4))/L⌋` — `:265` (eq. 14). Table: `(27,17)`: 5,311,735 words, 17 with `M/m<2`; `(65,41)`: 2.5·10^17 words, 41 with `M/m<2` (`:274-277`). **[paper + num]**
- **Lag-`k` difference theory.** `D_j = y_{j+k}−y_j`, `J_j = a_{j+k}−a_j`, `c_j = ∫_0^1 F'(y_j+tD_j)dt = e^{-φ}`-average: `D_{j+1} = c_j D_j − L J_j`, `(1−c_j)D_j = ε_j − ε_{j+k}` — `log_theory.md:315` (eq. 15), `0 < c_j < 1`. One-cycle product `e^{-λ} ≤ Q_k ≤ e^{-Rφ(ln M)} < 1` — `:341` (eq. 16). **Energy identity** `−2LΣ_j J_j D_{j+1} = L²Σ_j J_j² + Σ_j (1−c_j²)D_j²` — `:358-359` (eq. 17); hence `J ≢ 0 ⟹ Σ_j J_j D_{j+1} < −(L/2)Σ J_j²` and `‖D‖₂ > (L/2)‖J‖₂`, sharpened to `L‖J‖₂/(1+c_max) ≤ ‖D‖₂ ≤ L‖J‖₂/(1−c_max)`, `c_max = 3M/(3M+1)` (`:365-366`). **[paper]**
- **Spread lower bound (the second-moment statement of the log layer):** summing the squared bound over all `k`, `Var(y) ≥ (L/(1+c_max))² Var(a)` and `W ≥ (2L/(1+c_max))·√Var(a)` — `log_theory.md:372-374` (eq. 18); plus `Var(ε) ≥ Var(y)/(3M+1)²` and `D(p) ≥ Var(ε)/(2δ ε_max) ≥ L²Var(a)/(2δ ε_max(6M+1)²)` — `:380-381` (eq. 19). Variances are `1/R`-weighted. **[paper]**
- **Local word surgery:** `L(min P − P_j) ≤ y'_j − y_j ≤ L(max P − P_j)`, `P_{j+1}−P_j = a'_j − a_j` — `log_theory.md:395` (eq. 20); moving one even step from gap `a_i ≥ 2` to `a_t` raises every `x_j` on arc `(i,t]` strictly but by less than a factor 2, lowers the complement by more than a factor ½ (`:400`). Stability: `max_j|y'_j−y_j| ≤ L osc P`, with **no** `1/λ` factor (`:402`). **[paper]**

### Cited Findings — `log_theory_iv.md` (IV)
- **Theorem 1 (finite two-sided majorization).** `R>1`, `gcd(S,R)=1`, `v ∈ [1,R−1]` the inverse of `S` mod `R`; `A = e^{-2λ}(1 − vλ/L)`, `C = e^{λ}(1 + (R−v)λ/L)`. If `A>0` and `Ξ = e^{λ}(C/A − 1) < 1`, then for all arrangements and all `1 ≤ k < R`: `P_k(a^*) ≤ P_k(a) ≤ P_k(a^∘)` — `research_notes/纯对数动力学/log_theory_iv.md:39-51` (eq. 1). Left side strict for every unbalanced word. Easy sufficient version: `Rλ/L ≤ 1/4` and `R ≥ 5`, e.g. `λ ≤ L/20` (`:53`). Verified pass/fail: `(8,5)` 0.7233 pass, `(27,17)` 3.4481 **not covered**, `(65,41)` 0.9210 pass, `(485,306)` 0.4946 pass, `(24727,15601)` 0.4169 pass, `(301994,190537)` 0.0179 pass — `:55-62`. **[paper + num]**
- **Asymptotic counting entropy under an amplitude threshold.** `h(w) = lim R^{-1}ln N_W(w)`: `−∞` for `0 ≤ w < L`; `w − L` for `L ≤ w ≤ ln3`; `w − L + (w−ln3)ln(3/4)/L` for `ln3 ≤ w ≤ 2L` — `log_theory_iv.md:153-159` (eq. 4). Threshold 4 rate `= 0.573748332622…` (`:162`). Closed form `F_h = q·2^{d(h−q+1)}(3/4)^{d(h−u+1)_+}` for `3/2<α<2`, `q−1 ≤ h < 2q` — `:176` (eq. 5); exact instance `N_W(2L) = R·2^{2S−3R}3^{2R−S−1}` when `q=R`, `Rλ<L` (`:191`). Wide-band limit `lim_{w→∞} h(w) = θ ln θ − (θ−1)ln(θ−1)` (`:235`). **[paper + num]**
- **Multi-lag prediction error ⇒ conditional entropy.** With `V_k = E(y_j−y_{j−k})²`, `U_j = y_{j+1}−y_j`, `Q = E(Σ_i u_i U_{j−i})²`, `E = (3m+1)^{-1}Σ_k|w_k|√V_k`: `(√Q − E)_+/L ≤ ‖a_j − Σ_k w_k a_{j−k}‖₂ ≤ (√Q+E)/L =: σ(w)` — `log_theory_iv.md:271-275` (eq. 7); and `h_l ≤ t σ(w)² + ln(1 + 2e^{-t}/(1−e^{-3t}))` for every `t>0` — `:285-288` (eq. 8). **[paper]** Reverse use (`:310`) is a necessary condition on multi-lag energies. Worked example `R=28,S=45`: `H_18 = ln 28` (maximal block entropy) yet `h_18 < 0.01554` (`:318-331`). Counterexample showing gap second moments do **not** determine block entropy (`:336-342`).

### Cited Findings — `multiscale_descents.md` (VI)
Residue-descent counter `D_M = #{1 ≤ i < k : r_{i+1}(M) ≤ r_i(M)}` on the lowest `k` phases sorted by height — `research_notes/纯对数动力学/multiscale_descents.md:17-19`.
- **Digit-change lemma:** `K − 1 ≤ #{i : B_{i+1} ≠ B_i} ≤ Σ_{j=1}^s (c_j D_j + c_j − 1)`, moduli chain `M_j = c_j M_{j−1}`, `c_j ∈ {2,3}` — `:47-49` (eq. 1); the right side also dominates the minimum spanning tree weight `T` in Hamming distance (`:51`). **[paper]**
- **Entropy ⇒ some layer descends:** `max_j D_j ≥ (exp H(Y | r(M_0)) − 1 − Σ_j(c_j−1))/Σ_j c_j` — `:66-67` (eq. 2). If `H(Y|r(M_0)) ≥ ln k − C` and `s = O(ln k)`, some layer has `Ω_C(k/ln k)` descents. **[paper]**
- **Entropy-free floor:** `max_j D_j ≥ (k/s_0 − 1 − Σ_j(c_j−1))/(1+Σ_j c_j)`, and from modulus 6, `s_0 ≤ 2` — `:92-93, 96` (eq. 3). **[paper]**
- **Merged test with a span bound `U`:** `T ≤ Σ_j (c_j⌊(U + r_1(M_j) − r_k(M_j))/M_j⌋ + c_j − 1)` — `:103-105` (eq. 4). **[paper]**
- **The counterexample that bounds this route.** There exist infinitely many coprime `(S,R)`, `R→∞`, `0 < λ < L/R`, `k = ⌊ln R/(4 ln3)⌋`, with asymptotically maximal gap block entropy for the whole word *and* for the lowest-`k` segment, **zero descents simultaneously for all `(k+1)(3k+1)` moduli `2^f3^h`, `3k ≤ f ≤ 4k`, `2k ≤ h ≤ 5k`**, a genuine local positive-integer orbit realizing those residues, and `Σ_{i≤k}p_{(i)} → 1` with `1 − Σ_{i≤k} p_{(i)} = O(2^{-⌊√k⌋})` — `multiscale_descents.md:114-121, 211`. Maximal per-symbol gap entropy `H_* = θ ln θ − (θ−1)ln(θ−1) = 1.0436328159…` (`:220-222, 274`). **[paper + num]** Verdict at `:280-282`: high symbolic complexity does **not** force descents at the important low points.

### Cited Findings — `common_height_intervals.md` (VII) and `g22_common_height.md` (IX)
- **Common height parameter.** `ρ_j = 3^{k_j}/2^{G_j}`, `E_j = Σ_{t<k_j}ε_t ∈ [0,λ]`, `x_j = ρ_j e^{E_j}x_0 ∈ [ρ_j x_0, e^λ ρ_j x_0]` — `research_notes/纯对数动力学/common_height_intervals.md:20, 26` (eqs. 1, 2). Reference point interval `x_0 ∈ [m_∘, ℓ(S/R)]`, `m_∘ = (1−(2/3)^R)/(e^λ−1)` (`:32`, eq. 3). **[paper]**
- **λ-cancellation lemma (the key scale separation).** `Δ_j(x_0) = (e^λ−1)ρ_j x_0 ≤ ((e^λ−1)/λ)·((1+λ)(1+L/R)/(6L))·ρ_j R ≈ ρ_j R/(6L) ≈ 0.2404 ρ_j R` — `common_height_intervals.md:38-40` (eq. 4). So although `ℓ − m_∘ ≍ R/λ = O(R^{14.3})`, the *conditional* window of any other phase is `O(ρ_j R)`: for low points, `M_j = O(R)` (window length `O(ln R)`) already gives duty cycle `< 1`. **[paper]**
- **Comb-interval intersection and the monotone chain.** `𝓘_r = ⋃_{m_r≥0}[e^{-λ}(r_r+m_rM_r)/ρ_r, (r_r+m_rM_r)/ρ_r]`, duty cycle `η_r(x_0) = (1−e^{-λ})ρ_r x_0/M_r ≲ ρ_r R/(6LM_r)` — `:79-81, 86` (eq. 6); necessary condition `[x_0^-,x_0^+] ∩ (r_0+M_0ℤ) ∩ ⋂𝓘_r ≠ ∅` (`:92`, eq. 7); strengthened chain `x_0 ≤ (r_1+m_1M_1)/ρ_1 ≤ ⋯ ≤ e^λ x_0` (`:99`, eq. 8). **[paper]**
- **Inhomogeneous lattice form.** `α_r = ρ_r M_0/M_r`, `γ_r = (ρ_r r_0 − r_r)/M_r`, `ε_r = (e^λ−1)ρ_r x_0^+/M_r`; `|m_0 − m̄_0| ≤ B_0`, `0 ≤ m_r − α_r m_0 − γ_r ≤ ε_r` — `:120-122, 128-129` (eqs. 10, 11); box/covolume ratio `= ((x_0^+−x_0^-)/M_0)·Π_r ε_r ≲ (R/(6LλM_0))Π_r(ρ_rR/(6LM_r))` — `:146-148` (eq. 12). With Rhin `λ > 1/(484 R^{13.3})`, taking `d ≳ 14.3 log₂R` separated low points and `M_r ≥ 0.5ρ_rR` drops the ratio below 1 exponentially (`:151`). **[paper]**
- **One-line dual certificate** `I_c` and the Minkowski `ℓ₁` existence threshold `2B_0Π_rε_r < 1/(d+1)!`, satisfied once `M ≳ R ln(R/λ) = O(R ln R)` (window length still `O(ln R)`) — `:158-160, 170, 176` (eqs. 13, 14). **[paper]** Two practical caveats recorded: adjacent phases give `δ_c = 0` trivial vectors (enforce a minimum cyclic separation), and `ε_r` is really affine in `m_0` (`:182-183`).
- **Numerics on the same benchmark.** `(65,41)`, 300 ordered gap samples, seed 2765: at `(f,h)=(4,2)`, `M=144`, paper V excluded 0/300 while the common-height sieve with the 10 lowest points excludes 300/300 (paper V needed `M=10368`) — `common_height_intervals.md:195-200`. LLL dual certificates with `sep ≥ 3`, `d=6`, `M=432`: 300/300, median `len(I_c)=0.1490` (`:207-216`). **[num]**
- **Paper IX, general theorem (no two-valued gap restriction, `R ≥ 1`, `Rδ ≥ 3`, primitivity not needed):** at the reference phase minimizing `z_i`, `H ≤ sup I = U/(3(1−e^{-λ})) ≤ R/3 + R²/(9 ln2) < R²/2`; reading `f_0 = ⌈2 log₂R⌉` future bits pins `H` to one residue class mod `2^{f_0}`, hence **at most one positive integer candidate** — `research_notes/纯对数动力学/g22_common_height.md:287-291` (eq. 15). **[paper]**, formalized as `height_bound` (`CollatzLean/CollatzLean/G2Height.lean:130-132`) with `numerator_bound : 3·wRem w S ≤ wOdd w S·2^S` (`:112-114`) **[Lean]**.
- **Rational height interval (fully rational):** `H = (Σ_{i<R}2^{-z_i}e^{iλ/R})/(3(e^λ−1))`, `X_i = H 2^{z_i}exp(B_i − iλ/R)`, `B_i ∈ [0,λ]`; with `U = Σ_{i<R}2^{-⌊z_i⌋}`, `H ∈ I = [3^R U/(6D), 2^S U/(3D)]` — `g22_common_height.md:77-79, 85` (eqs. 1, 2). Lift to a phase: `3^{a_k}H ≡ 2^k r_k − C_k (mod 2^{k+f_k}3^{h_k})` (`:93`, eq. 3), feasibility test `t + M⌈(A−t)/M⌉ ≤ B` (`:99`, eq. 4). **[paper]**
- **Uniform short-window counting:** for `θ < S/R < 2`, `Rδ ≥ 3`, `f = ⌈K ln R⌉`, the probability that some profile-minimal phase admits a positive integer start in `I` is `≤ (SR²/2)(R/(S−f+1))^f ≤ R³(2/3)^f`; `K = 10` gives `O(R^{-1.05})` — `g22_common_height.md:296, 302` (eq. 16). **[paper]** For `S ≥ 2R` the only possibility is `(10)^R`, incompatible with primitivity and `Rδ ≥ 3` (`:304-308`).
- **Negative result that constrains the design space:** G2.2 (the old pairing condition `E(w) < D`) is **false for every fixed constant `C`**: there is a family with `δ→0⁺`, `Rδ→∞`, `E(w)/D ≫ R^{1/3}/(ln R)^{34}` — `g22_common_height.md:5-12`, proof §§3–7, nine explicit `(S,R)` counterexamples from `(54,34)` up to `(279,176)` in the table at `:51-61`, plus `(14187,8951)` and `(21397,13500)` (the latter refutes all `C ≤ 84`) at `:273-276`. Only external input is `|a ln3 − b ln2| ≥ c a^{-14}`, `c = 1/484` (`:220`, eq. 12). **[paper + num + partial Lean]** (`research_notes/纯对数动力学/G22Counterexample.lean` formalizes the length-157 word via `native_decide`, `g22_common_height.md:20`.)

### Cited Findings — `baker_diophantine.md` (III)
- **External input (conservative Rhin form):** `|AL − kN| > 1/(484 k^{13.3})` for all integers `A`, `k ≥ 1` — `research_notes/纯对数动力学/baker_diophantine.md:20-22` (eq. 1). Immediate: `m < (484/3)R^{14.3}`, `y_min < 14.3 ln R + ln(484/3)` (`:29-30`, eq. 2). **[paper, external]**
- Given `m ≥ X`, with `e_X = ln(1+1/(3X))`: `0 < α−θ ≤ e_X/L`, `p_max ≤ e_X/λ`, `H(p) ≥ max{0, ln(λ/e_X)}` — `:36-38` (eq. 3). **[paper]**
- **Windowed linear form.** `D = y_{j+k}−y_j−nL`, `β = (A_j(k)+n)L − kN`, `D = E_j(k) − β`, `0 < E_j(k) < λ` — `:56-57` (eq. 4). Cancellation only possible for `0<β<λ`; then two interval conditions plus `1/(484k^{13.3}) < k e_X + t` — `:67-75` (eq. 5). Entropy price of a near return: `ln R − H(p) ≥ s ln(s/v) + (1−s)ln((1−s)/(1−v))`, `v=k/R` — `:82-83` (eq. 6). **[paper]**
- **Upper-record parameters kill all cancellation windows.** If `∃ a,b`: `0<b<R`, `a/b < θ < S/R`, `Sb−aR=1`, then with `γ = bN−aL>0`, `bλ+Rγ = L`: `γ + E_j(k) ≤ y_{j+k}−y_j−nL ≤ L − γ − (λ − E_j(k))` — `:109-110` (eq. 8), and the **exact** formula `⌊(y_{j+k}−y_j)/L⌋ = ⌊kS/R⌋ − A_j(k) = ⌊b_j − b_{j+k}⌋` — `:116-118` (eq. 9). Three corollaries at `:123-125`: all `y_j` distinct and reverse-ordered to `b_j`; every pairwise log-height difference is `≥ γ+e_M` away from `Lℤ`, so `W ≥ (R−1)(γ+e_M)`; sorted correction shares majorize a geometric distribution with ratio `e^{-c(γ+e_M)}`, `c = (1−e^{-e_m})/e_m`. **[paper]**
- **Optimal lowest point as a function of slope:** `ℓ(α) = (1/3)Σ_{k≥1}3^k2^{-⌈kα⌉}`, strictly decreasing in `α` — `:136` (eq. 10); rational enclosure `(1−λ)R/(6Lλ) ≤ ℓ(S/R) ≤ (1+λ)(1+L/R)R/(6Lλ)` — `:166-167` (eq. 12). Stern–Brocot certificate `ℓ(c/d) < X ≤ ℓ(S/R)` gives the minimal feasible `R` for a prescribed `m ≥ X` (`:147-153`); table of thresholds `X = 2^{20}…2^{100}` at `:176-187` (e.g. `X = 2^{68}` ⟹ minimal `R = 72{,}057{,}431{,}991`, `S = 114{,}208{,}327{,}604`). **[paper + num]**

### Inferences
- The only log-layer inequality that is a genuine *lower* bound on spread is `log_theory.md:372-374`
  (eq. 18), and it is driven by `Var(a)` — a word statistic. Combined with
  `baker_diophantine.md:124` (`W ≥ (R−1)(γ+e_M)` at upper records) these are the two places a
  higher-moment argument can get a nonzero floor without assuming integrality.
- The λ-cancellation (`common_height_intervals.md:38-40`) is the structural reason windows of
  length `O(ln R)` suffice at low points: a new moment argument should be phrased in the
  *conditional* variables `x_j/ρ_j = e^{E_j}x_0`, not in absolute heights.

### Gaps
- `log_theory.md:417` and `log_theory_iv.md:356`: the general finite-length two-sided
  majorization conjecture (`log_theory.md:236` **[conj]**) is open outside the `Ξ<1` region;
  `(27,17)` is an explicit uncovered case.
- `common_height_intervals.md:230-234`: three stated gaps — short dual vector `len(I_c)<1` does
  not imply `I_c ∩ ℤ = ∅`; no uniform "clustered vs. separated low points" dichotomy; no adaptive
  per-phase modulus for high-amplitude words. Paper VIII reduces the first to two standard
  problems (`dual_nondegeneracy_transference.md:170-173`) but does not solve them.

---

## Q3. Where each moment-type statement is written down, stated precisely

### Takeaway
All six requested statements exist, but **four of them live in notes that were deleted from the
working tree** when the author reorganized research notes; they are recoverable from git
(`CollatzLean` repo, commit `050b435`, path `research_notes/算术动力张量/`). Two of the six
(`moment method`, `Parseval/L1`) also have condensed restatements in
`reports/3n加1动力学内生约束.md`. `MomentClosure.lean` is a *different* (mixed-modulus) object and
should not be confused with the moment method.

### Cited Findings
- **Archive location.** `research_notes/算术动力张量/` is absent from HEAD; `git -c core.quotepath=false ls-tree -r 050b435` lists `complexity_vs_cmodD.md, control_experiment.md, coupled_tensor.md, entropy_and_integers.md, expansion_packing.md, forcing_single.md, orbit_dwell.md, orbit_product.md, phase_layer.md, preprojection.md, report.md, rotation_rigidity.md, sandwich_strategy.md, swap_sunit_crossprime.md`. Line numbers below are for the blobs at `050b435`.
- **Moment method (on the phase alignment `A(w)`).** `A(w) := (1/S)|Σ_{i=0}^{S−1} e_D(c(σ^i w))| ∈ [0,1]` — `算术动力张量/phase_layer.md:97-98`. **Theorem 4.1** `R < S ⟹ (A(w) = 1 ⟺ D | c(w))` — `phase_layer.md:100-103` **[paper]** (proof: `A=1` forces all `c(σ^i w) ≡ r`; pick `i` with `w_i = 0`, rotation law gives `r ≡ 2^{-1}r`, so `r ≡ 0`). Second-moment bound, **free of the triangle inequality**: with `C(d) = Σ_w e_D(c(σ^d w) − c(w))`, `Σ_w S²A(w)² = S Σ_{d<S} C(d)`, hence `N₀ ≤ (1/S)Σ_{d<S}C(d) = N/S + (1/S)Σ_{d≠0}C(d)` — `phase_layer.md:109-113` **[paper]**. `2m`-th moment: `N₀ ≤ S^{-2m}Σ_w|Σ_i e_D(c(σ^i w))|^{2m}` — `:117`. Only `O(S²)` "dynamical frequencies" `t = 3^k 2^{-d} − 1` enter the second moment (`:119-121`); the `2m`-th uses `O(S^{2m})`.
- **Measured moment-method barrier.** `m*(S) := min{m : Σ_w A(w)^{2m} < 1}` equals `0.29…0.36 × S` for `S = 12…25`, ratio to the diagonal/random-phase prediction `0.80–1.00`; affordable `m < S/(2 log₂S)` (else the frequency count `S^{2m}` exceeds `D`); shortfall factor `0.64 log₂S`; `max A = 0.58–0.72`, flat in `S` — `算术动力张量/orbit_product.md:17-22, 95-114`. **[num, exact enumeration of `W_{S,R}` for `S ≤ 25`]** Second-moment diagnosis: `mean|Σ_i e_D(c(σ^i w))|²/S = 0.96–1.06` for `S = 13…85`, i.e. *independent random phases*, and `corr(LZ complexity, |Σ_i|²) = 0.00–0.03` — `phase_layer.md:141-143, 193-201`. **[num]** Condensed in `reports/3n加1动力学内生约束.md:60`.
- **Orbit-product statistic.** `f_L(x) = |Σ_{j<L}e(jx/D)|²/L² = (sin(Lπx/D)/(L sin(πx/D)))²` (Fejér kernel: `f_L ≥ 0`, `f_L(0)=1`, `f_L = 1` only at `0`, mean `1/L`, which is optimal among `L`-term kernels with `f(0)=1, f≥0`); `𝒫_L(w) := Π_{i<S} f_L(c(σ^i w) mod D)`; **`N₀ ≤ Σ_w 𝒫_L(w)`** — `算术动力张量/orbit_product.md:144-148`. **[paper]** Random model `N·L^{-S} = 2^{(0.95−log₂L)S}`. Measured `log₂ Σ_w 𝒫_L` (`:154-162`): `L=2` ≈ `−8.8` at `S=25` with slope `−0.320/S` (random model `−0.050`), `L=3` ≈ `−15`, `L=4` ≈ `−28…−30`. Exact multiplicativity `𝒫(u^k) = 𝒫(u)^k` (`:187`). Passes T1–T4 (`:182-189`), the first statistic to do so.
- **Parseval / L1 lemma (Theorem A).** `Z(t) = Σ_{w∈𝒲}e_D(t·c(w))`, `n_r = #{w : c(w) ≡ r}`, `E = Σ_r n_r²` (additive energy), `𝔈 = (1/D)Σ_{t≠0}|Z(t)|`. Then (1) `N₀ = N/D + (1/D)Σ_{t≠0}Z(t)`, so the triangle route needs `𝔈 < 1 − N/D`; (2) **Parseval** `Σ_t|Z(t)|² = D·E`, hence `Σ_{t≠0}|Z|² = D·E − N²`; (3) `𝔈 ≥ (E − N²/D)/M`, `M = max_{t≠0}|Z(t)|`; (4) square-root cancellation `M ≤ N^{1/2+o(1)}` gives `𝔈 ≥ N^{1/2−o(1)}(1−N/D)` — `算术动力张量/entropy_and_integers.md:70-76`. **[paper]** Corollary A.1 (self-defeating) at `:78`; Corollary A.2 (every majorant/Selberg method reduces to the same `𝔈`, and needs `‖ψ‖₁ < D/N`, i.e. a "spectral quiet window" of `≳ N` frequencies with `avg|Z| < 1`) at `:80-85`. Measured `𝔈/√N = 0.565–0.692` and `E/Poisson = 0.92–1.01` for `S ≤ 27` — `:89-97`. **[num]**
- **Orbit-gap lemma.** `X_i ∈ (−|D|/2, |D|/2]` the representative of `c(σ^i w) mod D`, `X_{i+1} ≡ 2^{-1}3^{w_i}X_i`. *If `|X_i| < |D|/5` for all `i`, then `D | c(w)`*; equivalently **`D ∤ c(w) ⟹ max_i dist(c(σ^i w), 0) ≥ |D|/5`** — `算术动力张量/orbit_product.md:121-127`. **[paper, 3 lines]** Proof: `Y = 3^{w_i}X_i` has `|Y| < 3|D|/5`; if `Y` odd then `|2^{-1}Y|`'s representative is `≥ (|D|−|Y|)/2 > |D|/5`; so all `Y` even and `X_{i+1} = 3^{w_i}X_i/2` holds **over ℤ**; going round, `X_0·3^R = X_0·2^S`, i.e. `X_0·D = 0`. Measured `min_w max_i dist/|D| = 0.354…0.402` (median `0.476–0.487`) for `S = 12…25` (`:129-135`). **[num]**
- **Dwell bound.** *Let `θ ≤ 1/5`, `|D| ≥ 5`. If `|X_{s+t}| < θ|D|` for `t = 0,…,k−1` (cyclically), then either `D | c(w)` or `k ≤ 1 + log₂(θ|D|)`* — `算术动力张量/orbit_dwell.md:55-64`. **[paper]** Proof: oddness of some `X_{s+t}` would throw `|X_{s+t+1}| > |D|/5`, so all are even, `X_{s+t+1} = 3^{w_{s+t}}X_{s+t}/2` over ℤ, giving `2^{k−1} | X_s` and `2^{k−1} ≤ |X_s| < θ|D|`. The `|D|/5` lemma is the case `k = S`. **Measured tight**: at `θ = 0.1` the longest dwell is `0.50–0.71` of the period and the ratio to the bound is `0.69–0.90` (`:70-77`). Mechanism at `S=21`: `X = 64, 96, 48, 24, 36, 18, 27` with `v₂ = 6,5,4,3,2,1,0`, then odd → thrown to `−D/2` (`:34-51`) — a pure 2-adic ladder.
- **"`Λ ≤ βS` is false."** `Λ(w) := Σ_i log₂(1/d_i)`, `d_i = dist(x_i,0)/|D|` (`= +∞ ⟺ D|c(w)`). Measured `max_w Λ/S` rises from `4.13` (`S=12`) to `7.21` (`S=24`), fit `max_w Λ/log₂|D| = 0.271·S + 1.24`, i.e. `Λ ≈ 0.27·S·log₂|D|` — **quadratic**, so `Λ(w) ≤ βS` with absolute `β` is **false**; the median is `2.37S`, exactly the uniform model — `算术动力张量/orbit_dwell.md:13-15, 84-95`. **[num + fit]** A provable quadratic 2-adic ledger `Λ(w) ≤ S log₂|D| − Σ_j g_j(g_j−1)/2` (`g_j` = gaps between parity jumps) overshoots by only `1.87–2.25×` (`:149-161`) **[paper + num]**. A uniform constant *does* exist at coarse scale: `θ = 0.2`, `min_w #far/S ∈ [0.167, 0.235]`, mean `0.197`, no trend over `S = 12…24`; `θ=0.1` declines `0.42→0.29`; `θ=0.4` is identically 0 (`:99-111`). **[num]**
- **Not the moment method:** `CollatzLean/CollatzLean/MomentClosure.lean:7-16` (`mixed_iff`) and `:18-26` (`budget_iff`) are the *centred-moment closure test*: under `3R·|Dn − c| < 2^S` and `2^S ≤ 3R·2^h3^k`, `c = Dn ↔ c ≡ Dn [MOD 2^h] ∧ c ≡ Dn [MOD 3^k]` **[Lean]**. This is a CRT width argument, the integer half of a mixed-modulus certificate — the analytic error bound is a hypothesis, not proved there.

### Inferences
- The orbit-gap and dwell lemmas are the two statements in the whole project that are
  *simultaneously* (a) short, (b) unconditional in form, and (c) about the mod-`D` phase vector.
  Both are flagged in the notes as worth formalizing (`orbit_product.md:221`,
  `orbit_dwell.md:188`) and neither is in Lean yet.
- Because `𝒫_L` is multiplicative over repetitions and `A(w)=1 ⟺ D|c`, any new higher-moment
  statistic should be tested against T1–T5 before use (T1–T4: `orbit_product.md:182-189`; T5:
  memory note `forcing-single-problem`, "must not be derivable from rank-permutation-invariant
  data `(S,R,D,N`, position multiset, run/block statistics, the grid `{2^a3^b}`)").

### Gaps
- The archived notes reference scripts (`scripts/orbit_product.py`, `orbit_spread.py`,
  `phase_layer.py`, `entropy_integrality2.py`) and outputs under
  `research_notes/算术动力张量/scripts/out/`; these are likewise only in git history, and I did not
  re-run them. All numbers above are as recorded in the notes.

---

## Q4. Why the project records the moment method as weaker than `Π_i f_L`

### Takeaway
Two reasons, both quantitative: (1) the moment method needs `m ≈ 0.32S` but can only afford
`m < S/(2 log₂S)` — a `0.64 log₂S` shortfall — whereas `𝒫_L` has **no moment parameter**;
(2) the expansion that must be estimated shrinks from `S^{2m*} = S^{0.64S}` terms to `L^{2S}`
terms, which is exactly where the `log S` leaves the exponent. The *kind* of obstruction is
unchanged: both need factor-`N` (not `√N`) off-diagonal cancellation.

### Cited Findings
- Side-by-side table — `算术动力张量/orbit_product.md:169-176`: parameter `m ≈ 0.32S` vs. none; expansion terms `S^{0.64S}` vs. `L^{2S}`; at `S=100` that is `2^{425}` vs. `2^{200}` (`L=2`); margin "just crosses 1" vs. `2^{-7.5}` (`L=2`) / `2^{-30}` (`L=4`); behaviour on repetitions: `—` vs. `𝒫(u^k) = 𝒫(u)^k` exactly.
- Explanation in words (`orbit_product.md:177-178`): the `log S` "comes from adding up the `S` rotations and then taking the `2m`-th power; the orbit product uses the `S` factors directly, with no need to turn `S` into an `m`-th moment".
- The moment barrier is *measured, not estimated*: at `m*` the diagonal alone saturates the bound (`N·m!/S^m ≈ 1`), and the diagonal is only `1/N` of the `S^{2m}` tuples, so the off-diagonal must contribute `O(1)` in total — i.e. `N = 2^{0.95S}`-fold cancellation, not `√N` — `orbit_product.md:109-112`.
- Unchanged obstruction for `𝒫_L`: `Σ_w 𝒫_L = L^{-2S}Σ_{J,J'∈[L]^S}Σ_w e_D(Σ_i(j_i−j'_i)x_i)`; diagonal `J=J'` gives `N·L^{-S}`, so the `L^{2S}` off-diagonal terms must again average `O(1)` — `orbit_product.md:201-204`.
- **The per-word route is logically circular** (2026-12-25 correction): even where `log₂(1/max_w 𝒫_L) > log₂N` numerically (`L=3,4` at `S=24`: `25.6 / 35.2` vs. `20.3`), `max_w` ranges over all `w`, including the hypothetical cycle word where `𝒫 = 1`. Visible at `(11,7)`, `D = −139`: `max_w Π f₂ = 1` exactly, `min_w #far = 0` — `orbit_product.md:193-198`, `算术动力张量/orbit_dwell.md:115-144`. Measured per-word ratio `log₂(1/max_w 𝒫_2) ÷ log₂N` degrades `0.928 → 0.699` over `S = 12…24` (`orbit_product.md:208-210`).
- **Why a conditional spread theorem buys nothing (structural, not quantitative):** every statement of the form "orbit hugs 0 ⟹ `D|c`" is satisfied by a cycle word on *both* sides; `Σ_w 𝒫 = N₀ + Σ_{D∤c}𝒫` turns a conditional bound into `N₀ ≤ N₀ + ε`. The unconditional version ("every `w` has ≥1 far point") **is** "no cycle", not a step toward it — `orbit_dwell.md:117-129`.
- Condensed verdict in the report: "the orbit product statistic `Π_L` removes the `log(S)` factor but the per-word bound gets worse" — `reports/3n加1动力学内生约束.md:60`.

### Inferences
- The only non-circular route the project leaves open on this side is a Fourier/cancellation
  estimate for `Σ_w 𝒫_L` itself (`orbit_product.md:198`, `orbit_dwell.md:187`), or the one
  "formally non-self-consuming" idea: apply the conditional lemma to residues *known* to be
  nonzero, e.g. swap neighbours of a hypothetical cycle word, where `c(w') ≡ 3^b2^i` is an
  explicit nonzero S-unit (`orbit_dwell.md:182-186`). No contradiction has been derived there.

### Gaps
- No bound on `Σ_{d≠0}C(d)` (the only non-circular reduction in the phase-alignment route) is
  proved anywhere in the repo — `phase_layer.md:251` lists it as the single remaining worthwhile
  item on that route.

---

## Q5. Second and higher moments of the phase vector: `Σφ_i`, `Σφ_i²`, spread around 0

### Takeaway
There is **no first/second-moment theory of a fractional-part phase vector `φ_i`** in this
project. What exists, and is usable, is three separate things: (i) the exact first moment of the
*correction* shares, `Σ_j ε_j = λ` (and hence `Σ p_j = 1`) — this is the project's `Σφ_i`
analogue and it is an **identity**, not an inequality; (ii) proved **lower** bounds on spread —
`Var(y) ≥ (L/(1+c_max))²Var(a)` in the log layer and `min_w #far/S ≈ 0.197` at `θ=0.2`
(numerical) in the mod-`D` layer; (iii) proved **upper** bounds on concentration from closure —
`Σ_{i≤k}e_i ≤ Σ_{i≤k}e_i^∘` and the second-moment inequality (6) of paper V. The
*unconditional* "every word has a far point" direction is exactly the theorem and is **not**
proved; `Λ ≤ βS` is refuted.

### Cited Findings
**First moment (exact identities, no inequality content):**
- `Σ_j ε_j = λ = S ln2 − R ln3`, `p_j = ε_j/λ`, `Σp_j = 1` — `log_constraints.md:78`, `log_theory.md:39`, `concavity_structure.md:102`. Also equals `−ln T_w'(h_0^*)` (`concavity_structure.md:74-95`). **[paper]**
- For the `b`/`z` profile: `b_R = b_0`, `z_R = 0`, i.e. the profile sums to zero around the cycle — `log_constraints.md:94`, `multiscale_descents.md:128-130`. Hence the first moment of the deviation vector carries **zero** information; everything is in higher moments. **[paper]**
- Bound on the per-phase share: `p_max ≤ e_X/λ` given `m ≥ X` — `baker_diophantine.md:36-38`. **[paper]**

**Second moment / spread, lower bounds (proved):**
- `Var(y) ≥ (L/(1+c_max))²Var(a)`, `W ≥ (2L/(1+c_max))√Var(a)`, `c_max = 3M/(3M+1)` — `log_theory.md:372-374` (eq. 18); and `Var(ε) ≥ Var(y)/(3M+1)²`, `D(p) ≥ Var(ε)/(2δ ε_max)` — `:380-381` (eq. 19). **[paper]** Hypotheses: real cycle, `R ≥ 1`, `λ > 0`; variances `1/R`-weighted; `M` the max odd-step input (replaceable by `M_∘`, `:384`).
- Energy identity behind it: `−2LΣ_j J_jD_{j+1} = L²Σ_jJ_j² + Σ_j(1−c_j²)D_j²`, so `J ≢ 0 ⟹ ‖D‖₂ > (L/2)‖J‖₂` — `log_theory.md:358-366` (eq. 17). **[paper]**
- At upper-record slopes: all `y_j` distinct, every pairwise difference `≥ γ + e_M` from `Lℤ`, `W ≥ (R−1)(γ+e_M)`, `γ > 1/(484 b^{13.3})` — `baker_diophantine.md:123-124`. **[paper + external]**
- Unbalancedness forced by integrality: `M ≥ 2m+1`, `x_{max,all} ≥ 3m+2` — `log_constraints.md:294`; quantitative distance from the threshold `M − 2m ≥ (2e^{λ/2}−1)/(3(e^λ−1))` (`q=R`) or `≥ 1/(3(z+1))` (`B=1`) — `log_constraints.md:211, 239`. **[paper]**
- Mod-`D` layer: orbit-gap `max_i dist ≥ |D|/5` (`orbit_product.md:121-127`, **[paper]**) and the far-point proportion `min_w #far/S`, mean `0.197` at `θ=0.2` with no trend (`orbit_dwell.md:99-111`, **[num only]**).

**Second moment / concentration, upper bounds from closure (proved):**
- Majorization by the packed word: `Σ_{i=1}^k e_i ≤ Σ_{i=1}^k e_i^∘` for all `k`, hence `Σ_j Ψ(p_j) ≤ Σ_jΨ(p_j^∘)` for convex `Ψ` — in particular the packed word maximizes `Σ p_j²` and minimizes `H(p)` — `log_theory.md:144-149` (eq. 8). **[paper]** With `log_theory_iv.md:39-51` (Theorem 1, under `Ξ<1`) this becomes two-sided: the balanced word minimizes every partial sum, so `Σp_j²` is *bounded below* too.
- **Explicit second-moment inequality coupling spread to local arithmetic distance** (paper V, under `Q=1`): for all `k ≥ 2`,
  `k Σ_{i≤k} p_i² − (Σ_{i≤k}p_i)² > 9λ² Σ_{i<j≤k} d_{ij}² p_i² p_j²`,
  where `d_{ij} = ⟨r_j − r_i⟩_M^+` are the directed residue differences — `research_notes/纯对数动力学/log_tensor_geometry.md:88-89` (eq. 6). **[paper]** Left side is `‖1 ∧ p‖²` on the first `k` coordinates; at `k = R` it is bounded above by `R Σ(p_i^∘)² − 1` (`:92`). Higher-order (Vandermonde) version: `Π_{i<j≤k}d_{ij} ≤ |det(z(x_1),…,z(x_k))| = Π_{i<j≤k}(t_i−t_j)/(3t_it_j)` — `:96-100` (eq. 7). Base identity: `t_i = 1/(3x_i) = e^{λp_i}−1`, `t_i − t_j = 3Ω_{ij}t_it_j`, `p_i − p_j > 3λΩ_{ij}p_ip_j` — `:47, 52-53` (eqs. 2, 3).
- Strongest chain form, after sorting by real height: `L_1 = X + ((r_1−X) mod M)`, `L_{i+1} = L_i + d_{i,i+1}`, `x_i ≥ L_i`, and `x_j − x_i ≥ L_j − L_i = r_j − r_i + M D_{ij}` — `log_tensor_geometry.md:118-119` (eq. 8), giving the budget inequality `λ Σ_{i≤k}p_i^* ≤ Σ_{i≤k}ε_i ≤ Σ_{i≤k}ln(1+1/(3L_i))` — `:137-139` (eq. 10), exponentiated at `k=R` to `Π_{i≤R}(3L_i+1)/(3L_i) ≥ 2^S/3^R` (`:147`, eq. 11). **[paper]** Worked `(8,5)` example: using all directed residue differences gives product bound `1.052668 < 256/243 = 1.053498`, excluding the word without computing its numerator (`:199-207`).
- Related `Σφ²`-style discrete gaps in the three-cut layer: `x² − xy + y² = q²tk ≥ 3` (equality only for an arithmetic progression) and `≥ 7` otherwise, giving `G² ≤ D²E/(3H)` (or `/7H`) — `CollatzLean/G2-norm-dot.md:28-36` **[Lean for the identities, paper for the `G` corollary]**; energy identity `E(U) = H·E(X)` and `P²E(U) = L[P(u−w)−(P+Q)(v−w)] + H(v−w)²` — `CollatzLean/G2-triple-dot.md:40-44` **[Lean]**. Explicit demonstration that the *signed* inner product is strictly stronger than sum + energy: word `111|1001|11001010` has `M=375`, `E=7851=3H`, `L=−3047` — sum and energy pass, signed product fails (`G2-triple-dot.md:44`).

**Direction that is conditional or unproven:**
- `Λ(w) ≤ βS` with absolute `β`: **false**, `Λ ≈ 0.27·S·log₂|D|` — `orbit_dwell.md:13-15, 90`.
- "Every `w` has `≥ cS` far points" (unconditional spread): **equivalent to** "no cycle at this `(S,R)`", so it is the theorem, not a step toward it — `orbit_dwell.md:128-129`.
- Any conditional spread theorem ("orbit hugs 0 ⟹ `D|c`"): consistent with cycles existing; yields `N₀ ≤ N₀ + ε` — `orbit_dwell.md:117-126`.
- The two-sided majorization needed to make `Σp_i²` bounded below for *all* `(S,R)`: **[conj]**, `log_theory.md:236`; proved only under `Ξ < 1` (`log_theory_iv.md:39-51`), with `(27,17)` uncovered.

### Inferences
- The project's "second moment of the phase vector" is effectively `Σ_i p_i²` (a concentration
  measure of the correction budget) coupled to `Σ_{i<j}d_{ij}²` (local arithmetic distances) by
  `log_tensor_geometry.md:88-89`. That inequality is the single most directly reusable
  higher-moment object: its left side is bounded above by the packed word (log layer, proved) and
  its right side is bounded below by residue data (integer layer, computable from a short window).
- A new G2.2 attempt that wants a second-moment contradiction therefore needs a **lower** bound on
  `Σ_{i<j≤k}d_{ij}²p_i²p_j²` that is not conditional on the orbit avoiding 0 — i.e. precisely the
  missing descent-count lower bound of `multiscale_descents.md:280-282` and
  `log_tensor_geometry.md:241`.

### Gaps
- No statement anywhere about `Σ_i {z_i}` or `Σ_i {z_i}²` (literal fractional parts of the
  rotated log profile). The closest objects are `U = Σ_i 2^{-⌊z_i⌋}` (`g22_common_height.md:82`)
  and `ℓ, u` built from `⌊kα⌋, ⌈kα⌉` (`log_constraints.md:123`). If the new attempt genuinely
  needs `Σ{z_i}²`, it is new work.

---

## Q6. "Fourier counting is self-defeating" and "entropy's three arithmetic channels"

### Takeaway
*Self-defeating* is a precise corollary of Parseval: with `Σ_t|Z(t)|²` pinned at `D·E`,
improving the per-frequency cancellation bound `M = max_{t≠0}|Z|` **raises** the lower bound
`𝔈 ≥ (E − N²/D)/M` on the L1 error. *Three channels* says high-entropy information about `w` can
reach arithmetic only via single-word invariants (closed by the local–global theorem), counting
over `W_{S,R}` (closed by the L1 barrier), or the archimedean size bound (open — and the right
statistic there is `Λ(w) = Σ_k 2^{δ_k−δ_max}`, **not** the run count `m`).

### Cited Findings
- **Self-defeating, as stated.** Corollary A.1: "Parseval pins `Σ|Z|²` at `D·E ≥ D·N`. Pushing the per-frequency bound `M` lower only raises the right-hand side of (3). So this route is not 'improve the cancellation a bit more', it is directionally impossible: with the `L²` norm fixed, the `L¹` norm grows as the spectrum flattens. To succeed one must use **sign** cancellation in `t`, but `Σ_t Z(t) = D·N₀` is the quantity being asked for — circular." — `算术动力张量/entropy_and_integers.md:78`. **[paper]**
- Majorant equivalence (A.2): any `ψ ≥ 1_{\{0\}}` gives `N₀ ≤ Σ_wψ(c(w)) = Σ_tψ̂(t)Z(t)` with `ψ̂(0) = ‖ψ‖₁/D ≥ 1/D`, so a useful bound needs `‖ψ‖₁ < D/N`, which forces a **spectral quiet window**: `avg_{t∈T}|Z(t)| < 1` on some `|T| ≳ N` — `entropy_and_integers.md:80-85`. **[paper]** Echoed as "the only known exit from the L1 barrier" in `reports/3n加1动力学内生约束.md:60, 66`.
- Measured constants: `𝔈 ≈ 0.57√N` (`S ≤ 27`), `E/Poisson ≈ 0.92–1.01`, `max_{t≠0}|Z|/N ∈ [0.04, 0.18]` — **no** `N^{-1/2}` decay, so the "square-root cancellation" premise is itself false, in an unhelpful direction — `entropy_and_integers.md:89-103`. **[num]** A scale problem recorded at `:105-107`: in the Diophantine critical region `D ≈ 2^S ε ln2`, so `N/D ≈ 2^{-0.0456S}/(ε ln2)` and under worst-case Rhin `N/D < 1` needs `S ≳ 2.9·10³` — the first moment itself has no margin below that.
- **L1 distance to the target, measured on the real object:** to force `N₀=0` one needs `|Σ_{t≠0}Re Z(t)| < D − N`; the triangle inequality gives `Σ_{t≠0}|Z(t)|`, whose ratio to `D−N` grows from `14.2` (`S=10`) to `524.8` (`S=22`), `log₂` slope `+0.434/S` — i.e. the L1 route must beat the triangle inequality by `2^{0.43S}` — `算术动力张量/orbit_product.md:14-16, 78-86`. **[num]**
- **Three channels, verbatim structure** — `算术动力张量/entropy_and_integers.md:207-211` (table) and `:24`:
  1. *Single-`w` invariants (algebraic, p-adic, real semi-algebraic)*: **closed** by the local–global theorem — `w` **is** the 2-adic data, so every rational point `P_w` satisfies them. Group-theoretic form: `D | c(w) ⟺ G_w = id` in `Aff(ℤ/D)`, and the linear part `3^R2^{-S} ≡ 1` is forced by the *definition* of `D`, so all information sits in the abelian quotient `ℤ/D`, i.e. `c mod D` — `:36-42`. Extra obstruction: `Aff(ℤ/D)` is metabelian, so by Lubotzky–Weiss no expansion / spectral gap is available (`:44`).
  2. *Counting over `W_{S,R}`*: entropy **can** enter (it can weight the count), but the bottleneck is Theorem A.
  3. *Archimedean size bound*: **open — this is the real blend**, bottleneck is the uniform lower bound on `ε = S − R log₂3`, i.e. the irrationality measure of `log₂3`.
- **Why `Λ`, not the run count.** `δ_k := j_k − k log₂3`, `c(w) = 3^RΣ_k2^{δ_k}`, `Λ(w) := Σ_k 2^{δ_k−δ_max}`, `L(w) := min_i c(σ^iw)/3^R`. **Theorem B** — `entropy_and_integers.md:136-143` **[paper + num, 0/1871 exceptions]**: (1) `x_min = L(w)/(2^ε−1)` exactly; (2) the rotation minimum sits at a `1`; (3) `1/3 ≤ L(w) ≤ (1/3)2^εΛ(w)`, hence `L ≤ (2/3)Λ` when `ε < 1`; (4) `Λ(w) ≤ min(R, 3m(w))`. Lemma 4.1: `Λ(w) ≥ λ ⟹ #{k : δ_max − δ_k ≤ log₂(2R/λ)} ≥ λ/2` (`:145-148`). The directions are **opposite**: random words have `Λ ≍ 0.85 ln R` (best bound) but `m ≈ R/2` (worst); Christoffel words have `Λ ≍ R` (worst) but are handled by Knight's gcd result — `:152-160`, table `:164-174`. Christoffel words experimentally maximize `L(w)` (4000 random + 3000 hill-climbing steps never beat them, `:182-184`), matching Fernández arXiv 2607.24844.
- **Exchange rate.** Exclusion needs `Λ(w) < 1.5·X₀(2^ε−1) ≈ 1.04·X₀·ε`; with `ε ≥ 1.44R^{-13.3}` and `X₀ = 2^{68}`: `Λ ≤ R` reaches `R ≤ 27`, `Λ ≈ 0.85 ln R` reaches `R ≤ 32`, idealized `Λ = 1` reaches `R ≤ 35` — `entropy_and_integers.md:191-203`. So entropy buys `R/log R` against a deficit of `R^{13.3}`. **[paper + num]**
- **Do-not-pursue list** (same note, `:236`): sum–product rigidity mod `D` (Prop 3.1: `3^R ≡ 2^S` forces `[⟨2,3⟩:⟨2⟩] | R`, so the two multiplicative structures are dependent **by construction**, `:113-117`); spectral gap in `Aff(ℤ/D)`; any "entropy ⇒ single-`w` contradiction" invariant.
- Related refutations recorded in the same archive: the "big spectral peaks are negative-real" finding has **no** proof value (sign tracks `ε`, not `N₀`; `corr(residual, N₀) = −0.03` after the max-entropy tilt) — `算术动力张量/phase_layer.md:222-226, 244`; and the hole at 0 has radius **0** (`n_{±1} ≠ 0` always), so no Fejér/LP "no near-cycle ⇒ negative mass in a band" argument exists.

### Inferences
- The two findings are the same obstruction seen from two sides: channel 2 is closed *because* of
  the Parseval pinning, and channel 1 is closed *because* `D` is defined so that the multiplicative
  part is trivial mod `D`. A new G2.2 attempt that routes through either will reproduce a known
  dead end; the only live channel is the archimedean one, and there the currency is `Λ` plus `X₀`.

### Gaps
- No scan for a spectral quiet window has been done — `entropy_and_integers.md:233` proposes
  scanning `λ·[−U,U]` windows for `S ≤ 20` but reports only the global average.

---

## Q7. The four verification scripts: what they check, what they print (re-run 2026-12-27)

### Takeaway
All four ran to completion under Python 3.14.3 (`python -B`, from their own directory, unmodified)
and reproduced exactly the tables printed in the notes. They check *formulas and finite scans*,
never general theorems; `verify_phase_bands.py` is the only one that asserts a hard finite result
(`S ≤ 256`, zero survivors).

### Cited Findings
- **`verify_phase_bands.py`** — `research_notes/纯对数动力学/verify_phase_bands.py`. Checks: (a) for each of four explicit `(54,34)` words it re-derives `affine` (`a=3^R`, `c`), the CRT local residue `residue(w,i,f,h)` from `f` future binary steps and `h` past odd steps (`:11-28`), the dyadic height interval of paper IX (`height_ok`, `:39-48`), primitivity (`w not in (w+w)[1:-1]`), the anchor condition `∀i, S·#1(w[:i]) ≥ R·i`, `f_0 = 11`, `0 < 2n < R²`, `bits(n,f_0) == w[:f_0]`, and cross-checks residues against the rational rotations `c(σ^i w) ≡ D·r_i (mod 2^f3^h)` for `(f,h) ∈ {(1,1),(1,2),(2,2),(4,3)}` (`:95-105`); (b) `bands(w,n,tighten)` builds the integer band per phase, with the complementary-arc tightening (`:52-66`); `first_miss` finds the first phase whose band contains no point of the residue class (`:69-79`); (c) the two-cut contradiction at phases 44 and 49; (d) word D's monotone mod-6 chain with one `+3` error at step 33 and `n·D − c = 6·2^{33}3^9`; (e) `scan` / `finite(256)`: a deterministic state-machine over-approximation with `M = 2·3^{min(9,R)}`, keeping only the two lifts `t` and `t+3^h` and pruning with both upper bounds from (1), asserting `(pairs, starts, visited, peak) == (4229, 3799, 334912, 1)` (`:200-203`). **Printed output (verbatim):**
  ```
  A: empty phase (19, 143, 154, 13, 18, 139, 157)
  B: empty with reverse bound (32, 115, 123, 17, 18, 107, 125)
  C: all points pass, incompatible cuts 44 and 49 371 103
  D: monotone mod 6 survives with one error, mod 432 fails at 31
  S <= 256 pairs, starts, visited, peak 4229 3799 334912 1
  ```
  matching `g22_phase_bands.md:80-85, 170-177` exactly. **Claim:** no survivor of this sieve for any `(S,R,n)` with `S ≤ 256`, `log₂3 < S/R < 2`, `Rδ ≥ 3`; the note is explicit that this is a property of the sieve, not a new cycle-length record, and is **not** formalized as a Lean universal statement (`g22_phase_bands.md:178`).
- **`verify_multiscale.py`** — checks the paper VI counterexample construction: `ladder_tests()` (4,024 checks on small cycles of digit-change counts, support sizes and the segment bounds of eq. 1), then for each `(S,R,k)` it builds the core `A`, the integer proxy window (`proxy`, prescribing the future and choosing `H` admissible past gaps), verifies the height order agrees with the `z`-order **by integer comparison**, counts the moduli `2^f3^h` in the rectangle `3k ≤ f ≤ 4k`, `2k ≤ h ≤ 5k` with zero descents, and computes block entropies and a rational lower bound on the core's correction share. **Printed output:** `(485,306) k=8`: 225 zero-descent moduli, `H2(core)/2 = 0.73754`, `H3(full)/3 = 0.65030`, core share lower bound `0.80443020`; `(24727,15601) k=48`: 7,105 moduli, `0.90034 / 1.02418`, `0.98961955`; `(301994,190537) k=72`: 15,841 moduli, `0.91204 / 1.04205`, `0.99994444`; plus the asymptotic certificate `(9115015689657667, 5750934602875680)`, `k=8`, 225 moduli, "middle certified by endpoints". Matches `multiscale_descents.md:268-276`. **Claim:** zero residue descent over an entire `O(ln R)`-scale modulus rectangle coexists with asymptotically maximal block entropy and `≥ 99.99%` correction concentration.
- **`verify_log_constraints.py --limit 18`** — enumerates cyclic gap words with `R>0, 3^R<2^S`, one per rotation class, allowing repetitions of shorter words; recovers the odd-step inputs over a common denominator and checks, by integer cross-multiplication: the full-orbit endpoints `min(full) = min(before_ones)`, `2max(full) = 3max(before_ones)+den` (`:39-40`), the equivalences `balanced ⟺ width < r ⟺ M < 2m`, `M ≠ 2m`, `m ≤ ℓ`, `M ≥ u`, `balanced ⟺ m=ℓ ⟺ M=u` (`:62-65`), eqs. (5), (7), (8) (`:71, 77, 82`), and that balance is independently confirmed by all window sums. **Printed output:** `S <= 18: 26911 cyclic classes, {'balanced': 99, 'width=1': 190, 'coprime': 14142, 'other': 12480}` plus the reference table (`(5,3) λ=0.169899037, ℓ=4.600000, u=7.400000, budget 5.720755`; `(485,306) λ=0.001022239, ℓ=72058.065109, u=143790.215293, budget 99780.791446`). Matches `log_constraints.md:273-279, 309`.
- **`verify_log_theory.py --limit 20`** — exact part: 122 count groups, 95,125 cyclic classes, 366 band-count comparisons; asserts the endpoint bounds, the rank bounds `2t ≤ 3x+den` (eq. 7), `min(num)=min(high) ⟺ packed`, the binary threshold `(max/min).bit_length()−1 == width//q` (eq. 5), the majorization `dominates(cc,c)` (eq. 8) by integer products, the amplitude/entropy inequalities (eqs. 3,4,10,11,12), **the variance bound (18)** (`verify_log_theory.py:151`: `variance(y)+TOL >= (L/(1+cm))**2*variance(a)`) and (19) (`:153-154`), the height ordering under `qλ<L`, the lag product bound (16) (`:169`), the energy identity (17) (`:170`), the one-step surgery bounds (20) (`:181`), and `band_count(s,r,h)` against the enumerated histogram (`:185`). **Printed output:** `S <= 20, groups=122, cyclic classes=95125, band checks=366, max local residual=3.55e-15`; `Balanced majorization counterexamples (exact): 0`; `(27,17) total 5311735 M/m < 2,4,8: [17, 99144, 1270053]`; `(65,41) total 250649105469666120 M/m < 2,4,8: [41, 225909191808, 379032978856293]`; entropy rows `(8,5) 0.011756667 0.018977731 0.018981070 0.155931249` … `(485,306) 0.019604665 0.019781226 0.019781227 3.814291296`. Matches `log_theory.md:227-232, 274-277, 415`. **Claim:** the §3.4 majorization conjecture has **no counterexample** for `S ≤ 20` — a non-proof.

### Inferences
- `verify_log_theory.py:151` is the only script line that numerically certifies the spread lower
  bound (18); it is therefore the cheapest existing regression test for any new second-moment
  inequality added to the log layer.

### Gaps
- None of the four scripts touches the mod-`D` phase vector (`A(w)`, `𝒫_L`, dwell); those live in
  the archived `算术动力张量/scripts/` tree, recoverable from commit `050b435` but not present in
  the working tree and not re-run here.

---

## Cross-cutting: what each tool can and cannot see (one-line audit)

| Tool | Sees | Blind to |
|---|---|---|
| `Band` / `Fits` / `PhaseExclusion` (`G2PhaseBand.lean`) | integer position of each phase relative to `ρ_i n`, modulo any `2^f3^h` | nothing *if* `M` passes the radius threshold — but then it *is* closure; below it, a full pass means nothing (word D) |
| `radius`/rounding cost (`G2Rounding.lean`) | the exact non-negative budget overpayment `M·Σe_i2^i3^{R−a_{i+1}}` | cannot distinguish `e ≡ 0` (closure) from "no feasible chain at all" without extra input |
| Amplitude dictionary `|W−LB| ≤ λ tanh(W/4)` | the word's gap profile | `D | c`; any permutation with `λ>0` has a real cycle |
| Extremal `m ≤ ℓ`, `M ≥ u` | fixed-`(S,R)` optimum | which arrangement occurs; same `λ` for all |
| Majorization / entropy (`log_theory` §2–3, `log_theory_iv` §1) | concentration of the correction budget | integrality (real model), and is unproven outside `Ξ<1` |
| `Var(y) ≥ (L/(1+c_max))²Var(a)` | gap variance ⇒ height spread | sign/`c`; it is a real-layer statement |
| `H ≤ R²/2` + `window R` (`G2Height.lean`) | at most one integer candidate under `Rδ≥3` | whether that candidate closes |
| λ-cancellation + comb intervals (paper VII) | per-phase windows of size `O(ρ_jR)` | needs separated low points; degenerates to a 1-D merged modulus when they cluster |
| Dual certificate `I_c` (papers VII–VIII) | a one-line rational exclusion | `len(I_c)<1 ↛ I_c∩ℤ=∅`; trivial `δ_c=0` vectors from adjacent phases |
| Descent counter `D_M` (paper VI) | multi-scale residue monotonicity | defeated by the zero-descent counterexample at maximal block entropy |
| `A(w)`, moment method | exactly `D|c` (T1) | short by `0.64 log₂S`; entropy has zero leverage (`corr ≈ 0.02`) |
| `𝒫_L = Π_i f_L` | exactly `D|c`, passes T1–T5, no moment parameter | per-word route is circular; still needs factor-`N` off-diagonal cancellation |
| Orbit-gap `|D|/5`, dwell `1+log₂(θ|D|)` | genuine "no near-cycle" over the multiplicative orbit | conditional form: a cycle word satisfies hypothesis and conclusion |
| `Λ(w) = Σ2^{δ_k−δ_max}` + `X₀` | archimedean size, sharper than run count `m` | needs `X₀`; fails T1/T2 alone; buys only `R/log R` against `R^{13.3}` |
| Parseval/L1, majorants | the whole linear-method family at once | self-defeating; only exit is a spectral quiet window of `≳N` frequencies |
