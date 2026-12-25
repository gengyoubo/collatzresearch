# Auxiliary quantities and squeeze arguments in the literature on Collatz (3x+1) cycles

Notation used throughout (as given in the assignment): a cycle with `S` total steps of the
accelerated map `T` and `R` odd steps ↔ binary word `w ∈ {0,1}^S` with `R` ones;
`c(w) = Σ_{i: w_i=1} 3^{o(i)} 2^i`; `D = 2^S − 3^R`; a nontrivial positive cycle exists iff `D | c(w)`,
cycle elements `c(σ^i w)/D`. In the literature the same objects appear under many names — Lagarias'
`ϕ(s)` / Halbeisen–Hungerbühler's `ϕ(s)` / Fernández–Ibáñez's `C(d)` are all `c(w)`; Belaga–Mignotte
call `2^l − 3^k` the *Collatz number*; `K` = number of odd terms (= `R`), `L` = number of even terms,
`K + L` = period (= `S`); `δ = log 3 / log 2 = 1.58496…`; `m` = number of local minima (= number of
maximal increasing runs).

---

## Q1. Current best lower bound on the period and on the number of odd elements, and the verification bound it assumes

### Takeaway
The headline figure most often quoted, Eliahou's period ≥ 17 087 915, is from 1993 and rests on
verification only to `2^40`. The genuinely current record is Hercher's `K > 7.2·10^10` odd elements
(all `m`), and Hercher's Corollary 29 shows `K > 1.375·10^11` follows once verification reaches
`3·2^69`; Barina's 2025 computation reached `2^71 > 3·2^69`, so that stronger bound now appears to be
unconditional — but I found no paper that states this combination explicitly.

### Cited Findings
- Eliahou (1993): any nontrivial cycle of `T` on `Z+` has period `p = 301994A + 17087915B + 85137581C`
  with `A,B,C ≥ 0`, `B ≥ 1`, and at least one of `A` or `C` equal to zero; hence minimal possible
  period ≥ **17 087 915**. Method: continued fraction expansion of `log_2 3`, plus truth of the
  conjecture for all `n < 2^40`. The paper includes a table of partial quotients and convergents of
  `log_2 3` — [Lagarias, Annotated Bibliography I, entry 53](https://arxiv.org/pdf/math/0309224)
- Hercher (JIS 2023) states in the introduction that for **all** `m` one has `K > 7.2·10^10` odd
  members, attributed to Hercher and Hercher–Puchert; the paper's final section asks what is needed
  to raise this to the next threshold `K ≥ 1.375·10^11` —
  [JIS 26 (2023) Article 23.3.5 abstract](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)
- Hercher's Corollary 29: it suffices to verify that every integer up to `X0 = 1536·2^60 = 3·2^69`
  reaches the trivial cycle in order to conclude `K > 1.375·10^11`; the paper notes this "reduces the
  range of numbers to be checked by nearly 60%" relative to earlier criteria —
  [ar5iv of arXiv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- Hercher's own working value was `X0 = 704·2^60 ≈ 8.1·10^20`, citing Barina —
  [ar5iv of arXiv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- Barina (2025): "we introduce a new result that pushes the limit for which the conjecture is verified
  up to 2^71"; "At the time of writing this article, all starting values up to 2^68 were
  computer-checked." Distributed GPU/CPU computation on several European supercomputers, total
  speed-up 1 335× over his first CPU algorithm; four new path records found —
  [J. Supercomputing 81:810 (2025), author PDF](https://www.fit.vut.cz/research/publication-file/c197809/298514/s11227-025-07337-0.pdf)
- A 2026 arXiv preprint calls Barina's `2^71` the most recent progress and estimates its own algorithm
  could reach `2^77` with comparable resources —
  [arXiv:2602.10466](https://arxiv.org/html/2602.10466v1)
- Hercher's Theorem 16 gives `δ < (K+L)/K`, so period `> δ·K` —
  [ar5iv of arXiv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- Intermediate historical record: Oliveira e Silva's method with `D = 2^40 + 1` gives `n ≥ 1 078 215`
  odd integers; the authors' later computations give `n = 6 586 818 670` odd integers for
  `D = 2^61 + 1 ≈ 2.306·10^18`, which Lagarias notes became unconditional once verification passed
  `19·2^58 ≈ 5.476·10^18` — [Annotated Bibliography II, entry 137](https://arxiv.org/pdf/math/0608208)
- Chisala (1994): for any `m`-cycle of the Collatz map on positive **rationals**, the least element is
  at least `(2^{⌊mθ⌋/m} − 3)^{-1}`, `θ = log_2 3`; with `N = 2^40` he concludes at least
  `q_15 = 10 787 915` odd terms in any `Z+` cycle — [Annotated Bibliography I, entry 36](https://arxiv.org/pdf/math/0309224)

### Inferences
- `3·2^69 ≈ 1.77·10^21 < 2^71 ≈ 2.36·10^21`, so Barina's 2025 verification satisfies the hypothesis of
  Hercher's Corollary 29. The current unconditional record therefore appears to be
  **`K > 1.375·10^11` odd elements**, hence period `> δ·K ≈ 2.18·10^11`. I did not find this stated in
  any published source, so it should be treated as my arithmetic, not a citation.
- The "17 087 915" figure is therefore badly out of date as a *record*; its continuing currency in
  secondary sources is a citation artefact. It remains the best-known *statement of the Eliahou
  criterion's output at `X0 = 2^40`*.

### Gaps
- No source states the post-`2^71` cycle bound explicitly. Whether a paper has appeared in 2026
  recomputing the Eliahou/Hercher criteria at `X0 = 2^71` I could not determine.
- Eric Roosendaal's cycles page (ericr.nl/wondrous/cycles.html), which search snippets say asserts
  "at least about 9.88 billion elements", could not be fetched (TLS certificate mismatch), so its
  numbers are unverified here.
- The relation between Hercher's `K > 7.2·10^10` and the Hercher–Puchert reference ([4],[5],[9] in his
  bibliography) could not be pinned to a specific published paper and year.

---

## Q2. Eliahou (1993): the actual theorem and mechanism; the refinement chain

### Takeaway
Eliahou's mechanism is a squeeze between (i) a Crandall-type upper bound on the cycle minimum in terms
of `2^S − 3^R` and (ii) the continued fraction of `log_2 3` forcing `S/R` to be a very good rational
approximation; the refinements (Halbeisen–Hungerbühler, Chisala, Simons, Simons–de Weger, Hercher) all
tighten the *same* two inequalities rather than introducing a new contradiction device.

### Cited Findings
- **Crandall's criterion (1978)**, the ancestor: if `m > 1` is the minimum of a cycle from `s ∈ S_{l,n}`
  with `n ≤ n(l)`, then `m < n(3 + 1/m)^{n−1} / (2^l − 3^n)`. Crandall's theorem: with `p_k/q_k` the
  convergents of `log_2 3`, for `k > 4`, `n > min{q_k, 2m/(q_k + q_{k+1})}`. Lagarias (1985) got
  `l ≥ 301 994` from verification to `2^40` —
  [Halbeisen–Hungerbühler, Acta Arith. 78 (1997) 227–239, §4.1](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- **Eliahou's criterion (Theorem 2 in H–H's numbering)**: "If `k(m)` denotes the smallest integer `k`
  such that `k / n(k) ≤ log_2(3 + 1/m)`, then for every Collatz cycle `C` in `N`, `|C| ≥ k(min C)`."
  Here `n(k) = ⌊k log_3 2⌋`. "Using the theory of continued fractions Eliahou showed that
  `k(2^40) = 17 087 915`." —
  [Halbeisen–Hungerbühler §4.2](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- **Halbeisen–Hungerbühler (Acta Arith. 78 (1997) 227–239)** define
  `M_{l,n} := max_{s ∈ S_{l,n}} { min_{t ∈ σ(s)} ϕ(t) }` — the max over words, of the min over
  rotations, of `c`. Their Lemma 5 identifies the maximizer explicitly as the *balanced* word
  `s̃_i = ⌈in/l⌉ − ⌈(i−1)n/l⌉` (i.e. the Christoffel word), giving
  `M_{l,n} = Σ_{j=1}^{l} (⌈jn/l⌉ − ⌈(j−1)n/l⌉) 2^{j−1} 3^{n − ⌈jn/l⌉}` (Corollary 1). Their criterion
  (5): if `∀ n, l < L: M_{l,n}/(2^l − 3^n) ≤ m` where the conjecture is verified up to `m`, then the
  length of a nontrivial cycle is at least `L` —
  [H–H §2–3](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- **H–H Theorem 3** (improved Eliahou): `|C| ≥ k(min C / α)` with `α = 0.9` for `|C| > 160`; i.e.
  Eliahou's conclusions hold under a verification bound 10% smaller. **H–H Theorem 4** (optimal
  criterion, exact, with equality attained by the Christoffel word): if verification reaches
  `m = 212 366 032 807 211 (≈2.1·10^14)` then the length of a nontrivial Collatz cycle is at least
  `L = 102 225 496`; Eliahou's original criterion would have needed `m = 2.9·10^14`. The convergent
  denominators used are `p_14 = 301 994`, `p_16 = 17 087 915`, `p_18 = 102 225 496`, and `p_17` "is not
  dangerous... simply [because] `2^{p_17} − 3^{q_17}` is negative" —
  [H–H §4.3–4.4](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- **H–H Remark 1**: `1/20 ≤ M_{l,n} / (n·3^n) ≤ 7/10` for `n = n(l)`, improvable to `1/2` for `l > 103`.
  **H–H Lemma 7**: `M_{l,n}` is increasing in `n` for fixed `l`. —
  [H–H §3](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- **Lagarias' verdict on H–H**: their estimates "improve on Eliahou (1993) but currently do not lead to
  a better linear bound for nontrivial cycle length than the value 17,087,915 obtained by Eliahou" —
  [Annotated Bibliography I, entry 80](https://arxiv.org/pdf/math/0309224)
- **Steiner (1977/78)** on 1-cycles — see Q3.
- **Simons (2005)** 2-cycles, **Simons–de Weger (2005)** `m ≤ 68` — see Q3.
- **Hercher (2023)** `m ≤ 91` — see Q3.

### Inferences
- The "mechanism" is uniform: an upper bound `x_min ≤ (max over rotations-min) c / D` forces `D` to be
  tiny relative to `3^R`, i.e. `S/R` to approximate `log_2 3` to accuracy `~ 1/(R · x_min)`; continued
  fractions then say the smallest `R` achieving that accuracy is a convergent denominator. Every
  subsequent paper improves the *constant* in the upper bound (Crandall → Eliahou → H–H's optimal
  `M_{l,n}`, Chisala, Hercher's `T(n_i)` sums), never the logical shape.
- H–H's `M_{l,n}` is *provably optimal* (equality is attained by an actual rational cycle), so this
  family of arguments is now closed: no further improvement is possible from the minimum alone.

### Gaps
- I could not retrieve Eliahou's 1993 paper itself (Discrete Math. 118, 45–56), so the exact internal
  labelling — in particular whether Eliahou uses a quantity he calls "**J**" — is unverified. No source
  I read mentions an Eliahou "J". The assignment's reference to it could not be confirmed.

---

## Q3. Hercher's m-cycle result, Steiner's 1-cycles, Simons' 2-cycles, and the "2m monomials" structure

### Takeaway
The `m`-cycle chain is Steiner 1977 (`m = 1`, exponential Diophantine equation + Baker) → Simons 2005
(`m = 2`) → Simons–de Weger 2005 (`m ≤ 68`, Rhin's transcendence measure) → 2010 (`m ≤ 75`) → Hercher
2018 (`m ≤ 76`) → Hercher 2023 (`m ≤ 91`). The obstruction to larger `m` is that the transcendence
upper bound `K < 1.4784 m δ^m` grows like `δ^m` while the lower bound on `K` grows only with the
verification limit `X0`, which grows logarithmically in compute.

### Cited Findings
- **Steiner (1977/78)**, "A theorem on the Syracuse problem", Proc. 7th Manitoba Conf. Num. Math.
  (1977), 553–559. Davison's formulation, which Steiner solved: "There exists a circuit that is a
  cycle if and only if there exist positive integers `(k,l,h)` satisfying `(2^{k+l} − 3^k) h = 2^l − 1`.
  (Here there are `k` odd numbers and `l` even numbers in the cycle, and `h = (n+1)/2^k` where `n` is
  the smallest odd number in the cycle.)" The trivial cycle is `(k,l,h) = (1,1,1)`; "Steiner (1978)
  subsequently showed that `(1,1,1)` is the only positive solution" —
  [Annotated Bibliography I, entry 48 (Davison)](https://arxiv.org/pdf/math/0309224)
- **Rozier (1990)**, "Démonstration de l'absence de cycles d'une certaine forme pour le problème de
  Syracuse", Singularité 1 no. 3, 9–12: re-proves Steiner's circuit result; "Rozier's proof uses
  effective transcendence bounds similar to Steiner's, but is simpler since he can quote the recent
  bound `|log 3/log 2 − p/q| > q^{−15}`" (Waldschmidt 1987). **Rozier (1991)**, Singularité 2 no. 5,
  8–11: for any `k` only finitely many cycles with `≤ k` blocks, same `q^{−15}` input —
  [Annotated Bibliography I, entries 151–152](https://arxiv.org/pdf/math/0309224)
- **Simons (2005)**, "On the non-existence of 2-cycles for the 3x+1 problem", Math. Comp. 74 (2005),
  1565–1572: defines an `m`-cycle as a periodic orbit containing `m` local minima, i.e. `m` blocks of
  consecutive odd integers (= Brox's "descents"); proves no nontrivial 2-cycles. Method per its
  abstract: lower bound on cycle length from approximating ratios between cycle members, upper bound
  from Laurent–Mignotte–Nesterenko linear forms in logarithms, then a numerical check of convergents
  of `log_2 3` —
  [AMS abstract](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/);
  [Annotated Bibliography II, entry 94](https://arxiv.org/pdf/math/0608208)
- **Simons (2007)**, J. Number Theory 123, 10–17: inductive re-proof of the 2-cycle result; "The last
  section sketches a proof that the 3x − 1 function on the positive integers has a single 2-cycle with
  minimal element `n_0 = 17`... The author's method applies to the `3x±q` problem, with fixed `q`,
  `gcd(6,q) = 1`, to find a finite list of 2-cycles; however it does not extend to classify `m`-cycles
  with `m ≥ 3`" — [Annotated Bibliography II, entry 95](https://arxiv.org/pdf/math/0608208)
- **Simons–de Weger (2005)**, Acta Arith. 117, 51–70: "for each fixed `m` there are only finitely many
  `m`-cycles, there are no non-trivial such cycles on the positive integers for `1 ≤ m ≤ 68`, and
  strong constraints are put on any such cycle of length at most 72." Finiteness for fixed `m` was
  earlier due to **Brox (2000)**. They use "a transcendence result of G. Rhin [Progress in Math. 71
  (1987), 155–164] as well as other methods, and extensive computations"; subsequently they extended
  to `69 ≤ m ≤ 74` — [Annotated Bibliography II, entry 101](https://arxiv.org/pdf/math/0608208)
- **Simons–de Weger upper bound**, as quoted by Hercher: `K < 1.4784 · m · δ^m < 2.2·10^20` —
  [ar5iv of arXiv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- **Hercher (2023)**, JIS 26, Article 23.3.5 (received 23 Jan 2022, published 15 Mar 2023): "Simons and
  de Weger proved that `m ≥ 76`. With newer bounds on the range of starting values for which the
  Collatz conjecture has been checked, one gets `m ≥ 83`. In this paper, we prove `m ≥ 92`." —
  [JIS page](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html)
- **Hercher's method** is *not* Baker: his tools are continued-fraction diophantine approximation
  (Lemma 22) plus explicit bounds on `T(n_i) = Σ_{t=0}^{k_i−1} 1/C^t(n_i)`, the sums of reciprocals of
  odd terms after each local minimum. Core inequality (Theorem 16):
  `δ < (K+L)/K < δ + (1/(K·3·log 2)) · Σ_i T(n_i)`. Auxiliary bounds: `T(n_i) < 3/n_i < 3/X0`
  (Remark 7); `Σ T(n_i) < (97/54)·m/X0` (Corollary 17); `Σ T(n_i) ≤ K·(3/4)/X0` (Theorem 27);
  `n_{i+1} < n_i^δ` (Lemma 20); `n ≡ −1 (mod 2^k)` when the first `k` steps are odd (Lemma 8).
  Computations: a Sage worksheet and a C++ program, the latter ≈5 weeks on an 8-core i9 —
  [ar5iv of arXiv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- **Hercher's `(m, K)` table (Corollary 24)**, excerpt: `m ≤ 98 ⟹ K > 7.76·10^19`;
  `m ≤ 117 ⟹ K > 2.74·10^19`; `m ≤ 369 ⟹ K > 4.64·10^18`; `m ≤ 4366 ⟹ K > 3.97·10^17`;
  `m ≤ 17096 ⟹ K > 1.30·10^17`; `m ≤ 1.07·10^6 ⟹ K > 4.78·10^15`; `m ≤ 1.89·10^9 ⟹ K > 1.64·10^12`;
  `m ≤ 1.34·10^10 ⟹ K > 1.37·10^11`. The `m ≥ 92` conclusion comes from reaching `K > 7.94·10^21`,
  which exceeds the Simons–de Weger upper bound `≈2.2·10^20` —
  [ar5iv of arXiv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- **Corrigendum (14 June 2026)**: "The derivation of the inequalities `T(n_{m−m2+1+ℓ}) < 3/(2^v−1)^δ`
  in the proof of Theorem 21 at the bottom of page 14 contains an error." The corrigendum supplies a
  replacement argument (convexity of `S(x_{m−m2+1},…,x_m) = Σ 3/(2^{x_i} − 1)` over the polytope
  `x_i ≥ 1`, `x_{i+1} ≤ δ x_i`, `Σ x_i ≥ (m2/m)·K`, maximum at a vertex) reaching exactly the same
  inequality. The author thanks Xinjun Wang for pointing out the mistake. **The main result `m ≥ 92`
  is unaffected.** —
  [Corrigendum PDF](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf)
- **Stated obstruction to larger `m`** (Hercher's Remarks 28–31): each step's `K` lower bound must
  exceed the Simons–de Weger upper bound `~m δ^m`; the case analysis grows with the number of
  consecutive summands considered (up to 60 in Corollary 19); Corollaries 19, 24, 29 depend on the
  specific `X0`; and "the `X0` bound in Corollary 29 cannot be lowered much before the computation
  becomes less effective than Barina's search" (Remark 30 notes the `2^69` search took Barina over
  27 months) — [ar5iv of arXiv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- **Simons–de Weger's own forecast**: based on the 2005 growth rate of `X0`, they estimated bounds like
  `m ≥ 77` were "unlikely to be obtained before the year 2419" (search summary of their paper; the
  forecast was beaten by Hercher's sharper minimum bounds rather than by compute) —
  [search result summarising Simons–de Weger 2005](https://arxiv.org/abs/2201.00406v3)
- **Related finiteness results on the same structural parameter**: Brox (2000, Acta Arith. 92, 181–188)
  — the number of cycles `C` with `d(C) < 2 log|C|` descents is finite, proof via a Baker–Feldman
  bound, in principle effective; Mimuro (2001) — finitely many cycles with symbol sequence
  `1^i (10^j)^k`; Luca (2005, SUT J. Math. 41, 31–41) — there are at least `C_1 log n` *ascents* in any
  cycle, improving Mimuro, proof via linear forms in logarithms —
  [Annotated Bibliography II, entries 18, 68, 74](https://arxiv.org/pdf/math/0608208)

### Inferences
- Two distinct engines coexist: **Baker/transcendence** (Steiner, Brox, Belaga–Mignotte, Simons,
  Simons–de Weger, Luca) supplies *upper* bounds on `K` for fixed `m`; **continued fractions +
  minimum-element bounds** (Crandall, Eliahou, Chisala, H–H, Hercher) supplies *lower* bounds on `K`
  from `X0`. The `m`-cycle results are exactly the place where the two meet, and `m ≤ 91` is where
  `δ^m` overtakes what `X0 ≈ 2^70` can supply. Since the lower bound grows like `log X0` and the upper
  like `δ^m`, each further unit of `m` costs a constant factor `δ` in verified range — i.e. roughly
  `log_2 δ ≈ 0.665` extra bits of `X0` per unit `m`. This is the quantitative form of the obstruction.
- Hercher's 2023 advance came from replacing the crude `T(n_i) < 3/X0` with the aggregate bounds
  `Σ T(n_i) < (97/54) m / X0` and `≤ (3/4) K / X0`, i.e. from amortising the minimum bound across all
  `m` local minima rather than applying it `m` times. That trick is now also spent.

### Gaps
- **The "2m monomials" structure.** I could not source the statement that `c` for an `m`-cycle is
  expressible with exactly `2m` monomials in 2 and 3. Neither Lagarias bibliography, Hercher, nor
  H–H states it in those terms. Simons–de Weger's Acta Arith. 117 paper (which I could not retrieve
  in full) is the most likely home for it; it is where the `m`-block parametrisation
  `(k_1,ℓ_1,…,k_m,ℓ_m)` lives, which has `2m` exponent parameters — plausibly the same fact, but I
  did not verify the monomial-count claim.
- Steiner's own paper and Simons–de Weger's Acta Arith. paper were not retrievable; their exact
  theorem text is quoted here only at second hand (via Lagarias' bibliography and Hercher).

---

## Q4. Catalogue of auxiliary quantities: upper bound, lower bound, and the gap

### Takeaway
Seven families of auxiliary quantity appear; six of them are different packagings of the same squeeze
on `S/R` against `log_2 3`, and the seventh — `gcd(c, D)` — is the only one that is *equivalent* to the
cycle condition rather than a relaxation of it, which is exactly why it yields no bound.

### Cited Findings
| Quantity | Upper bound obtained | Lower bound obtained | Where it stops |
|---|---|---|---|
| `x_min` (cycle minimum / "perigee") | `x_min ≤ M_{l,n}/(2^l − 3^n)`, optimal (H–H Cor. 1 + Lemma 5); `x_min ≤ 1/(2^{N/r} − 3)` for `d = 1`; `prg(C) ≤ d/(2^{l/k} − 3)` for `3x+d` (Belaga 2003), sharp | `x_min > X0` (verification) | H–H's closing remark: "the minimum of rational cycles grows at least linearly in terms of their length... such an approach **cannot** be successful to prove (A)" |
| `D = 2^S − 3^R` (the "Collatz number") | `0 < D` needed for positive cycles; `D < 3^R/(x_min·stuff)` | — | Belaga–Mignotte tabulate known divisors of `2^l − 3^k` for `l ≤ 114`; "Numbers `D` of this form give `3x+D` problems having many primitive cycles" |
| `S log 2 − R log 3` (linear form) | from the cycle identity, `= Σ_j log(1 + 1/(3 y_j))`, hence `O(R/x_min)` | Baker/Rhin/Waldschmidt: `|log 3/log 2 − p/q| > q^{−15}` (Waldschmidt 1987); Rhin's measure (Simons–de Weger); Laurent–Mignotte–Nesterenko (Simons 2005); Baker–Wüstholz (Belaga–Mignotte 1999) | effective but with constants that make `K < 1.4784 m δ^m` — exponential in `m` |
| `Σ_j log(1 + 1/(3 y_j))` ("defect") | Hercher's `T(n_i)` sums: `< (97/54) m/X0`, `≤ (3/4) K/X0` | `> 0`, and `> 3^{-1}Σ 1/y_j` trivially | the bound is linear in `1/X0`, so each new bit of verification buys a constant factor only |
| `gcd(c, D)` | — | — | Halbeisen–Hungerbühler Lemma 9 (see below) makes it *equivalent* to the cycle condition |
| `m` (local minima / blocks) | `m ≥ 92` (Hercher 2023) | — | `δ^m` growth |
| descents / ascents | `d(C) < 2 log|C|` ⟹ finitely many (Brox 2000); `≥ C_1 log n` ascents (Luca 2005) | — | ineffective constants / `log` growth only |

- **The gcd result, stated precisely.** Halbeisen–Hungerbühler Lemma 9: for `s ∈ S_l`, `s ≠ (0,…,0)`,
  `s̄1 ∈ σ(s)` and `2^{l(s)} − 3^{n(s)} > 0`,
  `gcd(ϕ(s̄1), ϕ(ρ_l(s̄1))) = gcd(ϕ(s̄1), 2^{l(s)} − 3^{n(s)})`, and in particular
  **`gcd{ϕ(t) : t ∈ σ(s)} = gcd(ϕ(s), 2^{l(s)} − 3^{n(s)})`**. Consequently the negation of
  "(A) (1,2) is the only Collatz cycle in `N`" is *equivalent* to:
  **(A′) There exists a non-periodic `s ∈ S_l`, `l > 3`, such that `gcd{ϕ(t) : t ∈ σ(s)} = 2^{l(s)} − 3^{n(s)}`.** —
  [H–H §5](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- **The product identity** underlying the "defect": Hercher's Theorem 16 proof uses
  `2^{K+L} = ∏ (3 + 1/n)` over the odd `n` in the cycle —
  [ar5iv of arXiv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- **Extremal-word structure (2026).** Fernández–Ibáñez prove that Christoffel words are, up to
  rotation, the **unique maximizers** of `C_min(d) = min over rotations of c` on `D_{N,r}` (binary words
  of length `N` with `r` ones), and derive `x ≤ 1/(2^{N/r} − 3)` for the minimum of a cycle of length
  `N` with `r` odd iterates (valid when `N/r > log_2 3`), plus **"no nontrivial cycle can satisfy
  `N ≥ 2r`"** — [arXiv:2607.24844, abstract and §8](https://arxiv.org/pdf/2607.24844)
- **Knight (2026), "Collatz high cycles do not exist"**, Discrete Mathematics 349(3), 114812
  (DOI 10.1016/j.disc.2025.114812): per Fernández–Ibáñez's description, "Knight considers the case of
  rational Collatz cycles with odd denominators, showing that upper Christoffel words parametrize the
  high cycles of prescribed length and odd density, and proving that none of these high cycles can
  consist entirely of integers." Combined with Fernández–Ibáñez: "whenever `N/r ∈ (log_2 3, 2]`, the
  unique extremal parity pattern cannot correspond to an entirely integer cycle. Consequently, any
  hypothetical integer cycle must arise from a strictly suboptimal parity pattern" —
  [arXiv:2607.24844, §9](https://arxiv.org/pdf/2607.24844)
- **Böhm–Sontacchi (1978)**, "On the existence of cycles of given length in integer sequences" — the
  origin of the cycle equation `x = c(w)/D`; listed as *formalised* on the Collatz Conjecture
  Challenge index — [ccchallenge.org](https://ccchallenge.org/)

### Inferences
- The gcd is the right invariant but carries no inequality: (A′) converts the cycle question into a
  pure gcd-maximality statement with no analytic handle, which is precisely why H–H conclude the
  minimum-based approach is exhausted and "the only chance to achieve further progress... would hence
  involve number theoretical arguments".
- Knight + Fernández–Ibáñez 2026 is a genuinely new kind of result: it rules out the *extremal*
  (Christoffel) word rather than bounding a parameter, and it does so in the rational setting where the
  minimum bound is tight. It does not, however, constrain the suboptimal words, which is where any
  integer cycle must live.

### Gaps
- **Determinant / resultant constructions:** I found none in either Lagarias bibliography or in any
  search. No paper appears to build a determinant, resultant, or Padé/Hermite-type auxiliary matrix for
  the Collatz cycle equation.
- **Direct use of Baker's theorem:** confirmed for Steiner, Brox (Baker–Feldman), Belaga–Mignotte
  (Baker–Wüstholz), Simons (Laurent–Mignotte–Nesterenko), Simons–de Weger (Rhin), Rozier
  (Waldschmidt's `q^{−15}`), Luca. I did not find a paper applying Baker's bound to the full `2m`-term
  cycle equation rather than to the two-term form `S log 2 − R log 3`.
- Knight's precise definition of "high cycle" is unverified: neither the journal page, HAL
  (bot-blocked) nor a preprint was retrievable; only Fernández–Ibáñez's one-sentence description.

---

## Q5. Has anyone constructed "an integer F with 0 < |F| < 1" for Collatz cycles? (Siegel's lemma, auxiliary integer, integrality contradiction)

### Takeaway
**No.** I found no paper in the Collatz cycle literature that constructs an auxiliary integer and
derives a contradiction from `0 < |F| < 1`, and no application of Siegel's lemma to the 3x+1 problem.
The integrality contradiction that *is* used is of a different shape: `D | c(w)` versus `x_min > X0`.

### Cited Findings
- Searches for Siegel's lemma / auxiliary function in the Collatz context return nothing on point; the
  only "Siegel" hit in Lagarias' bibliography I is *Siegel disks* in the holomorphic-dynamics paper of
  Letherman–Schleicher–Wood (Experimental Math. 8 (1999) 241–251), an unrelated use of the name —
  [Annotated Bibliography I](https://arxiv.org/pdf/math/0309224)
- Neither Lagarias bibliography (1963–1999 and 2000–2009) contains any entry mentioning Siegel's lemma,
  the subspace theorem, Thue–Mahler equations, or Vojta's conjecture in connection with cycles —
  [Bibliography I](https://arxiv.org/pdf/math/0309224);
  [Bibliography II](https://arxiv.org/pdf/math/0608208)
- The nearest structural analogue in the literature is the 2-adic/integrality framing: a 2026 preprint
  observes that the Collatz cycle equation "admits a unique solution in the 2-adic integers, which the
  authors term a *ghost cycle*", and argues that "Strategies relying solely on Presburger arithmetic or
  finite automata to define the integrality constraint cannot capture the distinction between ghost
  cycles and genuine integer cycles" — [arXiv:2601.12772](https://www.arxiv.org/abs/2601.12772)
  *(preprint, not peer-reviewed; I read only the search-returned summary)*
- Knight's non-integrality theorem for rational high cycles is the one published result whose logical
  form is "this candidate solves the equation over `Q` but cannot be an integer" —
  [arXiv:2607.24844, §9](https://arxiv.org/pdf/2607.24844)

### Inferences
- The absence is structural, not accidental. A Siegel's-lemma argument needs a linear system with more
  unknowns than equations in which to find a small integer vector; the Collatz cycle condition is a
  *single* divisibility `D | c(w)` in which `w` itself is the unknown, and `c` is already the small
  integer (`c/D = x_min`). The existing literature's contradiction `x_min ≤ bound < X0 ≤ x_min` is
  arguably already the "`0 < F < 1`" argument in disguise, with `F = D·x_min/3^R`-type normalisations.
  Nobody appears to have written it in that form.

### Gaps
- Several self-published claims in this space (a Sept 2025 Zenodo preprint combining a "Skeleton
  inequality" with Baker–Matveev, arXiv:1208.2556 on "min-normal cycles", arXiv:2112.12962 on "cycle
  numbers") were returned by search but are unverified and not peer-reviewed. I did not evaluate them
  and would not rely on any of them.

---

## Q6. Rozier and the abc conjecture; subspace theorem / Vojta / Thue–Mahler

### Takeaway
**The assignment's premise appears to be mistaken.** Rozier's paper does not show that abc "does not
apply" to Collatz cycles — it does not discuss cycles at all beyond mentioning the trivial cycle. The
"abc does not apply" claim traces instead to **Kaneda (2015)**, who reports an *unsuccessful* attempt
to apply the `n`-term generalization of abc to the Collatz cycle conjecture.

### Cited Findings
- Rozier, "Are the Collatz and abc conjectures related?", arXiv:2306.15284v2 (v1 27 Jun 2023, v2
  21 Oct 2025), published in *Experimental Mathematics* (2025). Abstract: "We show that assuming the
  abc conjecture true is helpful to improve the lower bound of integers initiating a particular type of
  Collatz sequences, namely finite sequences of a given length where all terms but one are odd with the
  usual 'shortcut' form. To obtain sharper bounds in this context, we are led to consider a small
  subset of the abc-hits. Then, it turns out that Collatz iterations as well as Wieferich primes may be
  used to find large triples in this subset." —
  [arXiv:2306.15284](https://arxiv.org/abs/2306.15284)
- Rozier's framing of prior work: "Apparently, no direct relationship is mentioned in the literature,
  despite a previous attempt by M. Kaneda briefly related at the end of [8]", with footnote: "In fact,
  Kaneda tried to apply the `n`-conjecture, which is a generalization of abc with `n` terms, first
  introduced in [Browkin–Brzeziński]." He also notes both conjectures "are nevertheless connected to
  linear forms in logarithms and, thus, to Baker theorem", citing Simons–de Weger and Steiner as the
  cycle-side references — [arXiv:2306.15284v2, §1](https://arxiv.org/abs/2306.15284)
- Rozier's target is the **Lower Bound Hypothesis (LBH)**: there is a real constant `C ≥ 0` such that
  for all positive integers `j, n` not both 1, `n ≥ j^{−C} 2^{(1 − H(q/j)) j}`, where `q` is the number
  of odd integers among the first `j` iterates and `H` is binary entropy. "If proved true, such a
  statement is strong enough to settle the Collatz conjecture (Lemma 3.1 in [Rozier 2017])"; it is
  known to hold when `2q ≤ j` and when `q = j` — [arXiv:2306.15284v2, Hypothesis 1.2](https://arxiv.org/abs/2306.15284)
- **Kaneda (2015)**, "Two remarks on the Collatz cycle conjecture", Fibonacci Quart. 53 (2015),
  168–174 (also arXiv:1010.6206): gives a short proof of Belaga's perigee bound and reformulates the
  Collatz cycle conjecture "which is rather an algorithmic problem into a purely arithmetic problem";
  "This reformulation may give a way to reduce the problem to well-known solved problems or conjectures
  such as the abc conjecture. The author attempted to see if there is any implication from a
  generalized abc conjecture (the `n`-terms abc conjecture for integers) proposed by J. Browkin and
  J. Brzeziński without success." —
  [arXiv:1010.6206](https://arxiv.org/pdf/1010.6206);
  [FQ abstract](https://www.mathstat.dal.ca/FQ/Abstracts/53-2/kaneda.pdf)
- Search summary of Rozier's paper reports it says "the validity of the abc conjecture is very unlikely
  to imply that of the Collatz conjecture", adding that "a generalization of abc might be needed, since
  the Collatz formulas involve many terms" — [search result on arXiv:2306.15284](https://arxiv.org/pdf/2306.15284)

### Inferences
- The real obstruction is the **term count**: `c(w)` is a sum of `R` (or `2m`) powers, so the cycle
  identity is an `n`-term equation, not a 3-term one; abc in its standard form simply has nothing to
  say. That is why both Kaneda and Rozier are driven to the Browkin–Brzeziński `n`-term conjecture, and
  why Kaneda's attempt failed. This is a *term-count* obstruction, not a *radical-size* obstruction —
  worth distinguishing from the assignment's framing.

### Gaps
- **Subspace theorem, Vojta's conjecture, Thue–Mahler equations applied to Collatz cycles: I found no
  source at all.** Neither Lagarias bibliography lists any such attempt, and targeted searches returned
  nothing. If someone has tried, it is not in the indexed literature through 2026. This is a clean
  negative finding but, being a negative, it cannot be proved by search alone.
- The precise statement in Rozier's paper about *why* abc is unlikely to imply Collatz (which my
  extraction of v2 did not reach in full text) is paraphrased from a search summary and should be
  checked against the Experimental Mathematics version before quoting.

---

## Q7. Generalized 3x+d / qx+r cycles — and which auxiliary quantity distinguishes d = 1

### Takeaway
The quantity that distinguishes `d = 1` is the **admissible window for the step ratio**: Belaga's
sharp inequality `log_2 3 < length(C)/oddlength(C) ≤ log_2(d + 3)`. For `d = 1` this window is
`(log_2 3, 2]`, so narrow that the perigee bound `x_min ≤ 1/(2^{S/R} − 3)` plus verification closes it;
for larger `|d|` the window is wide and cycles genuinely exist.

### Cited Findings
- **Belaga (2003)**, Acta Arith. 106(2), 197–206: for any cycle `C` of `T_d(x) = (3x+d)/2` (`x` odd),
  `x/2` (`x` even), of length `l` with `k` odd elements, the smallest element satisfies
  **`prg(C) ≤ d/(2^{l/k} − 3)`**, from which **`log_2 3 < length(C)/oddlength(C) ≤ log_2(d + 3)`**.
  "The author shows that the upper bound is sharp." Using linear forms in logarithms he bounds the
  total number of cycles of odd-length `k` by `U_{d,k} ≤ d k^{c_0}` with `c_0 = 32` admissible, and the
  largest element by `S < d k^{c_0} (3/2)^k` —
  [Annotated Bibliography II, entry 11](https://arxiv.org/pdf/math/0608208)
- **Belaga–Mignotte (1999)**, Experimental Math. 7(2), 145–151, "Embedding the 3x+1 Conjecture in a
  3x+d Context": for `d ≥ −1`, `d ≡ ±1 (mod 6)`, "there are at most `d k^c` periodic orbits which
  contain at most `k` odd integers", `c` effectively computable, via Baker–Wüstholz —
  [Annotated Bibliography I, entry 18](https://arxiv.org/pdf/math/0309224)
- **Belaga–Mignotte (2006b)**: tables of primitive cycles of `3x+d` for `1 < d < 20000`, conjectured
  complete; **(2006c)**: tables of known divisors of `D = 2^l − 3^k` for `l ≤ 114`, with the remark that
  such `D` give `3x+D` problems having many primitive cycles —
  [Annotated Bibliography II, entries 13–14](https://arxiv.org/pdf/math/0608208)
- **The known negative-side cycles.** Lagarias' note on Mimuro: "There are two known integer orbits on
  the negative integers of the author's form. They are `n = −1` with symbol sequence `(1)`, where
  `(i,j,k) = (1,*,0)`, and `3^d/2^p = 3/2`, and `n = −5` with symbol sequence `(110)`, where
  `(i,j,k) = (1,1,1)`, and `3^d/2^p = 9/8`. The author's finiteness result might conceivably be
  extended to the range `3/2 ≥ 3^d/2^p ≥ 1` and so cover them." —
  [Annotated Bibliography II, entry 74](https://arxiv.org/pdf/math/0608208)
- **Simons (2007)** sketches that `3x − 1` on `Z+` has a single 2-cycle with minimal element
  `n_0 = 17`, equivalently `3x+1` on `Z−` has a single 2-cycle from `n_0 = −17`; his method handles
  `3x±q`, `gcd(6,q) = 1`, for 2-cycles but "does not extend to classify `m`-cycles with `m ≥ 3`" —
  [Annotated Bibliography II, entry 95](https://arxiv.org/pdf/math/0608208)
- **Simons (2008)**, Acta Arith. 131(3), 217–254: generalizes the Simons–de Weger proof to criteria for
  non-existence of `m`-cycles for `3x+q`, `px+1`, and the inverse Collatz problem, with Lagarias'
  parenthetical caveat: "(Note that such problems may have `m`-cycles for various small values of `m`.)"
  **Simons (2008)**, "Exotic Collatz Cycles", Acta Arith. 134, 201–209: for `px+q`, `gcd(p,q) = 1`,
  `p ≥ 5` odd, shows modulo a conjecture that for each `p` there is a `q` with arbitrarily many cycles —
  [Annotated Bibliography II, entries 96–97](https://arxiv.org/pdf/math/0608208)
- **The `S(q)` invariant.** Simons–de Weger (2004, Dutch) define `S(q)` as the sum of the lengths of the
  cycles of the `3x+q` map on `Z+`. "The invariant `S(q)` is not known to be finite for even a single
  value of `q`, though the 3x+1 conjecture implies that `S(1) = 2`." `S(3^t) = S(1)` for `t ≥ 1`;
  for Mersenne `M_k = 2^k − 1`, `S(M_3) = 6`, `S(M_3^2) = 44` —
  [Annotated Bibliography II, entry 100](https://arxiv.org/pdf/math/0608208)
- **Brent (2002)** reports computer experiments on `3x+k` cycles with `gcd = 1`, suggesting that for
  `k = 7, 19, 31` there is only one such cycle on the positive integers —
  [Annotated Bibliography II, entry 17](https://arxiv.org/pdf/math/0608208)
- **Seifert (1988)**, Discrete Math. 68, 293–298: criteria for existence of `3x+1` cycles, and shows
  that if the 3x+1 conjecture is true then `2^l − 3^r = 1` has only the solution `l = 2, r = 1` —
  [Annotated Bibliography I, entry 154](https://arxiv.org/pdf/math/0309224)
- The `d = 1` specialisation of the window appears independently in 2026 as "no nontrivial cycle can
  satisfy `N ≥ 2r`" — [arXiv:2607.24844](https://arxiv.org/pdf/2607.24844)

### Inferences
- **This answers the "what distinguishes `d = 1`" question directly.** No criterion that is blind to
  `d` can work, because the existing methods are *not* blind to it: `d` enters linearly in the perigee
  bound `prg(C) ≤ d/(2^{l/k} − 3)` and logarithmically in the admissible-ratio window
  `l/k ≤ log_2(d+3)`. For `d = 1` the window is `(1.58496…, 2]`; the `−5` and `−17` cycles sit at
  ratios `3^d/2^p = 9/8` etc., i.e. at `l/k` values that `d = 1` cannot reach once the minimum exceeds
  `X0`. A criterion for `d = 1` that passes the `−5` / `−17` cycles is therefore failing to use the
  only lever that is known to work — the size of `d` relative to `2^{S/R} − 3`.
- Equivalently: the known methods distinguish `d = 1` *only* through `x_min > X0`, i.e. through the
  verification computation. Nothing in the algebra alone separates `d = 1` from `d = −1`; Simons 2007
  needs a separate argument for `3x − 1`, and the answer there is "one 2-cycle", not "none".

### Gaps
- Belaga's `d` is positive odd; the exact form of the perigee bound for negative `d` (hence for the
  `−5`, `−17` cycles) is not stated in the sources I read.
- Whether `S(q)` has since been proved finite for any `q` I did not check beyond 2009.

---

## Q8. Lagarias' annotated bibliographies — items a plain search would miss

### Takeaway
The bibliographies surface four things worth flagging: Davison's exponential-Diophantine form of the
circuit problem, Chisala's independent rational-minimum bound, the two Rozier *Singularité* notes
(1990, 1991) that re-prove Steiner with Waldschmidt's `q^{−15}`, and the explicit statement that the
Collatz cycle condition is a gcd-maximality statement.

### Cited Findings
- **Davison's equation** `(2^{k+l} − 3^k) h = 2^l − 1` with `h = (n+1)/2^k`, solved by Steiner — see Q3 —
  [Bibliography I, entry 48](https://arxiv.org/pdf/math/0309224)
- **Chisala (1994)**, Publ. Math. Debrecen 45, 35–39 — see Q1; uses *intermediate* convergent
  denominators `q^i_n = i q_{n+1} + q_n` for `0 ≤ i < a_{n+1}`, not just the principal convergents —
  [Bibliography I, entry 36](https://arxiv.org/pdf/math/0309224)
- **Rozier (1990, 1991)** in *Singularité* — see Q3; these are essentially unfindable by web search —
  [Bibliography I, entries 151–152](https://arxiv.org/pdf/math/0309224)
- **Guy (1986)** on Isbell's "Beanstalk" game: if there are positions from which neither player can
  force a win, then the 3x+1 problem must have a nontrivial cycle or a divergent trajectory —
  [Bibliography I, entry 79](https://arxiv.org/pdf/math/0309224)
- **Lagarias (1990)**, "The set of rational cycles for the 3x+1 problem", Acta Arith. 56, 33–53 — the
  structural reference for rational cycles that H–H and Knight both build on —
  [H–H references](https://math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf)
- **Applegate–Lagarias (2006)**, "The 3x+1 semigroup", J. Number Theory 177, 146–159: proves Farkas'
  weak 3x+1 conjecture; the semigroup generated by `{(2n+1)/(3n+2) : n ≥ 0} ∪ {2}` is exactly the
  positive rationals `a/b` with `3 ∤ b` — [Bibliography II, entry 9](https://arxiv.org/pdf/math/0608208)
- The **Collatz Conjecture Challenge** index lists formalisation status per paper: Eliahou 1993,
  Lagarias 1990, Hercher 2023, Halbeisen–Hungerbühler 1997 and Brox 2000 are each "Ready to be audited,
  one formalisation"; Böhm–Sontacchi 1978 is "Formalised"; Knight 2026 is "Being formalised";
  Simons–de Weger 2005 and Belaga 2003 have **no formalisation yet** —
  [ccchallenge.org](https://ccchallenge.org/)

### Inferences
- Simons–de Weger (2005) is the one load-bearing input to the current `m ≥ 92` record that has not been
  formalised, and it is also the paper I could not retrieve. Any Lean-side work that depends on the
  `K < 1.4784 m δ^m` upper bound is resting on an unformalised, hard-to-obtain source.

### Gaps
- Lagarias' bibliographies cover 1963–2009 only; there is no comparable annotated survey for 2010–2026,
  so results in that window (Hercher, Rozier, Barina, Knight, Fernández–Ibáñez) had to be assembled
  individually and the coverage is necessarily less complete.
- *The Ultimate Challenge: The 3x+1 Problem* (AMS 2010) itself was not consulted; its survey chapters
  may contain cycle material absent from the arXiv bibliographies.

---

## Cross-cutting summary: proved / conditional / computational

**Proved (unconditional, peer-reviewed):**
- No 1-cycles (Steiner 1977/78); no 2-cycles (Simons 2005, 2007).
- No `m`-cycles for `m ≤ 91` (Hercher, JIS 2023, with a June 2026 corrigendum that repairs a step in
  Theorem 21 without changing the result) — conditional on the verification limit it cites.
- For fixed `m`, finitely many `m`-cycles (Brox 2000; Simons–de Weger 2005).
- `gcd{c(σ^i w)} = gcd(c(w), D)`, hence the cycle condition ⟺ `gcd{c(σ^i w)} = D`
  (Halbeisen–Hungerbühler 1997, Lemma 9 / (A′)).
- Christoffel words are the unique maximizers of the rotation-minimised `c`; no cycle with `S ≥ 2R`
  (Fernández–Ibáñez 2026, preprint); no rational "high cycle" is all-integer (Knight, Discrete Math.
  349 (2026) 114812).
- Belaga's sharp window `log_2 3 < S/R ≤ log_2(d+3)` and perigee bound for `3x+d`.

**Conditional on a verification limit (i.e. on computation):**
- Period ≥ 17 087 915 (Eliahou 1993, needs `X0 = 2^40`).
- Period ≥ 102 225 496 (Halbeisen–Hungerbühler 1997, needs `X0 ≈ 2.12·10^14`; made unconditional by
  Oliveira e Silva's `3·2^50` per their note added in proof).
- `K > 7.2·10^10` for all `m` (Hercher, needs `X0 = 704·2^60`).
- `K > 1.375·10^11` (Hercher Cor. 29, needs `X0 = 3·2^69`) — satisfied by Barina's `2^71`, per my
  arithmetic, but not asserted in print.

**Computational only:**
- Barina 2025: all `n < 2^71` converge. Previous limit `2^68`.
- Belaga–Mignotte 2006: conjecturally complete tables of `3x+d` primitive cycles for `d < 20000`.
- Brent 2002: `3x+k` cycle counts for small `k`.

**Flagged as unverified in this research:** Eliahou's internal "J" quantity; the "`2m` monomials"
structure; Knight's definition of "high cycle"; any post-2025 paper recomputing cycle bounds at
`X0 = 2^71`; the existence of any determinant/resultant, Siegel's-lemma, subspace-theorem,
Vojta or Thue–Mahler attempt on Collatz cycles (none found); several non-peer-reviewed preprints
claiming cycle non-existence (not evaluated).
