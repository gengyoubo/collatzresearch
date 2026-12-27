# Published literature on excluding nontrivial Collatz cycles (state of the art, late 2026)

Scope note: all statements below were gathered from web sources on 2026-12-27. Peer-reviewed results, preprints and
unverified claims are labelled separately. Two of the assignment's premises turned out **not** to be supported by the
sources (the "Rozier: abc does not apply to cycles" result, and any Collatz consequence of the Dec-2026 abc/Vojta
announcements); this is recorded explicitly rather than smoothed over.

---

## Q1. Current record on m-cycles: Hercher's theorem

### Takeaway
The record is Christian Hercher's `m >= 92` (i.e. no Collatz m-cycle with m <= 91), peer-reviewed in the Journal of
Integer Sequences in 2023. Crucially for anyone designing a new attempt: **Hercher's proof uses no Baker-type
machinery at all** — it is a bootstrapped two-sided bound on `(K+L)/K` versus `log 3 / log 2` plus a classical
continued-fraction denominator lemma, run against Simons–de Weger's upper bound on `K`.

### Cited Findings
- Christian Hercher, "There are no Collatz m-Cycles with m <= 91", *Journal of Integer Sequences* **26** (2023),
  Article 23.3.5; preprint arXiv:2201.00406 (v1 Jan 2022, titled for m <= 90; later versions m <= 91) —
  [JIS article](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html);
  [arXiv:2201.00406](https://arxiv.org/abs/2201.00406)
- **Definition 5**: a nontrivial cycle `n, C(n), ..., C^i(n) = n` with `n > 2` is an *m-cycle* if it has exactly `m`
  local minima, hence exactly `m` local maxima (equivalently `m` maximal blocks of consecutive odd elements) —
  [ar5iv full text of arXiv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- **Theorem 23**: "There is no m-cycle with m <= 91." —
  [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- Proof architecture: with `delta = log 3 / log 2`, **Theorem 16** derives
  `3^K < 2^(K+L) <= (3+mu)^K`, hence `delta < (K+L)/K < delta + (1/(K*3*log 2)) * sum_i T(n_i)`;
  **Lemma 20** gives `n_{i+1} < n_i^delta`; **Theorem 21** makes this explicit (first run:
  `delta < (K+L)/K < delta + 6.9e-32`); **Lemma 22** is the standard continued-fraction fact that every fraction in an
  open interval `(alpha, beta)` has denominator no smaller than that of the "simplest" fraction `gamma` in it, which
  converts the interval bound into a lower bound on `K` —
  [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- The paper **does not** use linear forms in logarithms, Baker-type bounds, Rhin's bound, or
  Laurent–Mignotte–Nesterenko — [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- Bootstrap chain in the proof of Theorem 23 on the number `K` of odd ("o-step") elements:
  `K > 5.2e15`, then `3.97e17`, `4.64e18`, `2.74e19`, `7.76e19`, `2.05e20`, finally **`K > 7.94e21`** — which exceeds
  Simons–de Weger's upper bound `K < 1.4784 * m * delta^m` (evaluated as `K < 2.2e20` for the relevant `m`), giving the
  contradiction — [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- Verification input used: `X0 = 704 * 2^60 ~ 8.1e20` (`~ 2^69.46`), attributed to Barina; **Definition 4** defines `X0`
  as the largest number such that every `n <= X0` is known to reach the trivial cycle —
  [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- **Corollary 29**: `X0 >= 1536 * 2^60 = 3 * 2^69` would suffice for `K > 1.375e11`, described as reducing the range
  still to be checked by nearly 60% — [arXiv:2201.00406 abstract](https://arxiv.org/abs/2201.00406)
- **Table 1** of the paper records `K > 7.20e10` valid for all `m` (from earlier work, incl. Eliahou) —
  [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)

### Inferences
- Because `2^71 = 2048 * 2^60 > 1536 * 2^60`, Barina's January-2025 verification limit (Q3) now **satisfies the
  hypothesis of Hercher's Corollary 29**, so the unconditional all-`m` bound `K > 1.375e11` should now hold. I did not
  find a paper stating this consequence; it is my arithmetic from Corollary 29 plus Barina 2025 and should be checked.
- Hercher's method is a *rational-approximation rigidity* argument, not a transcendence argument. A new attempt that
  reproduces "the ratio `(K+L)/K` must approximate `log_2 3` extremely well, therefore `K` is huge" is reproducing
  Hercher/Eliahou, not adding to them.

### Gaps
- I found no post-2023 improvement past `m <= 91`. A "Hercher and Puchert" improvement to the all-`m` bound
  `K > 7.2e10` is referenced inside the paper's own Table 1 discussion, but I could not locate a separate published
  Hercher–Puchert paper or confirm its bibliographic details.
- Sources disagree on what Simons–de Weger themselves proved (see Q2); Hercher's abstract says `m >= 76` while his
  body text attributes `m >= 68` to the 2005 paper and `m >= 76` to a later updated version.

---

## Q2. Simons–de Weger, Steiner, and Eliahou — precise statements

### Takeaway
Steiner (1977) killed 1-cycles ("circuits") with Baker's method; Simons (2005) killed 2-cycles with
Laurent–Mignotte–Nesterenko plus continued fractions; Simons–de Weger (2005, updated) gave both the `m >= 68`/`m >= 76`
lower bounds and the key *upper* bound `K < 1.4784 m delta^m` that Hercher later contradicts; Eliahou (1993) proved the
period of a nontrivial cycle with minimum `> 2^40` lies in an explicit numerical semigroup, giving length `>= 17,087,915`.

### Cited Findings
- **Steiner 1977.** R. P. Steiner, "A theorem on the Syracuse problem", *Proceedings of the 7th Manitoba Conference on
  Numerical Mathematics and Computing* (1977), 553–559. The result: the only cycle that is a *circuit* (a single block
  of consecutive odd steps followed by a single block of halvings) is the trivial cycle. Method: reduce to an
  exponential Diophantine equation and apply Baker's effective lower bound for linear forms in logarithms, together
  with continued fractions — [Steiner scan, Dalhousie/Fibonacci Quarterly archive](https://www.mathstat.dal.ca/FQ/Scanned/19-3/steiner.pdf);
  [Lagarias survey summary, "theorem J"](https://www.cecm.sfu.ca/organics/papers/lagarias/paper/html/theorem-J.html)
- **Simons 2005 (2-cycles).** J. L. Simons, "On the nonexistence of 2-cycles for the 3x+1 problem",
  *Mathematics of Computation* **74** (2005), no. 251, 1565–1572. Extends Steiner's method to rule out nontrivial
  2-cycles, using a Laurent–Mignotte–Nesterenko bound for the upper bound and convergents of `log_2 3` for the final
  check — [AMS listing](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/) (page returns HTTP 403 to
  automated fetch; details from search metadata and from Hercher's bibliography)
- Related, from Lagarias's annotated bibliography: Simons (2004) showed that if a nontrivial 2-cycle exists then
  `(K+L, K)` must be a convergent in the continued-fraction expansion of `log_2 3` —
  [Lagarias, 3x+1 annotated bibliography II (2000–2009), arXiv:math/0608208](https://arxiv.org/pdf/math/0608208)
- **Simons–de Weger 2005.** J. Simons and B. de Weger, "Theoretical and computational bounds for m-cycles of the
  3n+1 problem", *Acta Arithmetica* **117** (2005), 51–70. Proved `m >= 68` for every nontrivial cycle; an updated
  version using a newer verification bound `X0` gives `m >= 76`; Hercher reports (citing private email) that with the
  then-current `X0` their methods would reach `m >= 83` —
  [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406);
  [arXiv:2201.00406 abstract](https://arxiv.org/abs/2201.00406)
- Simons–de Weger quantitative content used downstream: **Theorem 3** gives `K > 7e11`; and for a given `m` the
  **upper** bound `K < 1.4784 * m * delta^m` — [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- **Eliahou 1993.** S. Eliahou, "The 3x+1 problem: new lower bounds on nontrivial cycle lengths",
  *Discrete Mathematics* **118** (1993), no. 1, 45–56, doi:[10.1016/0012-365X(93)90052-U](https://doi.org/10.1016/0012-365X(93)90052-U).
  Statement as consistently reported: if a nontrivial cycle has minimum element above `2^40`, its period `p` has the
  form `p = 301994 a + 17087915 b + 85137581 c` with `a, b, c` non-negative integers, `b >= 1`, and `a c = 0`.
  Corollary: any such cycle has length at least **17,087,915**. Method: the simple continued-fraction expansion of
  `log 3 / log 2` (a denominator/approximation argument, conditional on the verification range known in 1993) —
  [search-aggregated statements, incl. Wikipedia's Collatz page and Hercher](https://wiki2.org/en/Collatz_conjecture)
- Hercher cites Eliahou as having shown a nontrivial cycle must have "at least `K > 1e7` o-steps", and says his own
  Theorem 16 is similar in spirit to Eliahou's — [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- A third-party **Lean 4 formalization** of Eliahou's theorem exists: it assumes an injective (exact) compressed cycle
  with `min Omega > 2^40` and concludes length `>= 17,087,915` —
  [github.com/tangentproofs/eliahou-collatz-bounds](https://github.com/tangentproofs/eliahou-collatz-bounds)
  (unrefereed; authorship/provenance not checked)
- A sharpened Eliahou-type statement with constants `630138877, 10439860591, 103768467013`, hypothesis
  `min > 1.08 * 2^60`, and conditions `b > 0`, `a c = 0`, is presented in a graduate talk by Martiny —
  [Martiny, 20-min grad talk slides, Univ. of Pittsburgh](https://www.mathematics.pitt.edu/sites/default/files/Martiny%2020-min-grad.pdf)
  (slides, not a refereed paper; treat the constants as needing verification)

### Inferences
- What Eliahou's continued-fraction method *actually proves* is a congruence/semigroup restriction on the period,
  derived from how well `(K+L)/K` must approximate `log_2 3`. It is not a non-existence proof and it is conditional on
  a verification bound; sharpening the verification bound sharpens the constants (as Martiny's variant shows).
- Steiner → Simons → Simons–de Weger → Hercher is one continuous method family (approximation to `log_2 3` + bounds on
  the cycle's structure). The only genuinely transcendence-theoretic ingredient sits in the Steiner/Simons
  small-`m` cases and in Simons–de Weger's upper bound on `K`.

### Gaps
- I could not obtain the Acta Arithmetica text of Simons–de Weger directly (no open-access copy found), so the exact
  theorem numbering and the `m >= 68` vs `m >= 76` attribution rest on Hercher's citations and on arXiv abstracts.
- I could not retrieve Eliahou's original 1993 text (paywalled); the theorem's wording is from secondary sources that
  nevertheless agree exactly on the three constants and on the conditions `b >= 1`, `ac = 0`, `min > 2^40`.

---

## Q3. Verification limit and the resulting lower bound on cycle length

### Takeaway
The current verification limit is `n < 2^71` (Barina, Journal of Supercomputing, 2025). Combined with the cycle-length
machinery this is what drives all the numerical records above; the all-`m` lower bound on the number of odd elements is
of order `1e11`, and on the total period of order `1.7e7` (Eliahou) up to the much larger `m`-dependent bounds.

### Cited Findings
- David Barina, "Improved verification limit for the convergence of the Collatz conjecture", *The Journal of
  Supercomputing* **81** (2025), doi:[10.1007/s11227-025-07337-0](https://doi.org/10.1007/s11227-025-07337-0). Verified
  convergence for all starting values below **`2^71`** (`~ 2.36e21`), up from the earlier `2^68`; ran on thousands of
  parallel workers on several European supercomputers; found four new path records; reported GPU-vs-CPU speedup 1335x —
  [Springer](https://link.springer.com/article/10.1007/s11227-025-07337-0);
  [author's copy, VUT FIT](https://www.fit.vut.cz/research/publication-file/c197809/298514/s11227-025-07337-0.pdf)
- Milestone timeline: 2020-05-07 `2^68`; 2021-12-10 `2^69`; 2023-09-07 `2^70`; 2023-11-03 `1.5 * 2^70`;
  2025-01-15 `2^71` — [Heidelberg Laureate Forum blog, "A Collatz Conundrum"](https://scilogs.spektrum.de/hlf/a-collatz-conundrum/)
- Earlier Barina paper: D. Barina, "Convergence verification of the Collatz problem", *The Journal of Supercomputing*
  (2021) — cited as reference [1] by Hercher — [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- **Preprint, unrefereed:** Vigleik Angeltveit, "An improved algorithm for checking the Collatz Conjecture for all
  n < 2^N", arXiv:2602.10466 (Feb 2026) — estimates that `n < 2^77` is reachable with resources comparable to Barina's
  `2^71` run — [arXiv:2602.10466](https://arxiv.org/html/2602.10466v1)
- Resulting cycle bounds (see Q1/Q2 for provenance): total period `>= 17,087,915` (Eliahou, conditional on
  `min > 2^40`); number of odd elements `K > 7.20e10` for all `m` (Hercher Table 1); `K > 7e11` (Simons–de Weger
  Theorem 3); and for `m <= 91` the contradiction-producing `K > 7.94e21` —
  [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)

### Inferences
- With `X0 = 2^71`, Hercher's `X0 = 704 * 2^60 ~ 2^69.46` input is now superseded, and (per Corollary 29) the
  `K > 1.375e11` threshold is met. The published `m <= 91` record was *not* recomputed with `2^71` in any source I
  found, so a modest free improvement beyond `m = 91` is plausibly available but is not in the literature.

### Gaps
- No source states a current *total period* lower bound updated past Eliahou/Martiny with `X0 = 2^71`. The
  often-quoted "cycle length at least 17 million" therefore remains the citable figure, with Martiny's sharper
  constants unverified.
- Eric Roosendaal's and Oliveira e Silva's pages were not fetched directly in this pass; the milestone table above
  comes from a secondary blog.

---

## Q4. Baker-type linear forms in logarithms applied to the Collatz cycle equation

### Takeaway
Baker's method enters the Collatz cycle literature only at the *small-m* end (Steiner's 1-cycles, Simons's 2-cycles) and
in Simons–de Weger's upper bound on `K`; the relevant sharp two-logarithm tools are Rhin's special bound for
`x log 2 + y log 3` and the Laurent–Mignotte–Nesterenko bound. The current record (Hercher) deliberately does not use
them. I could not verify the explicit numerical constants from primary sources.

### Cited Findings
- Rhin derived a sharper lower bound for linear forms `x log 2 + y log 3` specifically — the exact shape arising in
  `3x+1` cycle analysis; the Laurent–Mignotte–Nesterenko bound covers the general two-logarithm case —
  [search summary of Hercher/Simons bibliographies](https://www.ams.org/mcom/2005-74-251/S0025-5718-04-01728-4/)
- Simons–de Weger use a Laurent–Mignotte–Nesterenko bound for the upper bound on cycle parameters, and convergents of
  `log_2 3` for the final check — [ibid.]; see also Hercher's citation list —
  [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)
- Steiner reduces the circuit case to an exponential Diophantine equation (reported in one form as
  `(2^(k+l) - 5^k) h = 2^l - 1`) and applies Baker's effective bound to bound its solutions —
  [Steiner scan](https://www.mathstat.dal.ca/FQ/Scanned/19-3/steiner.pdf)
- Rozier's 2023/2025 paper calls Baker's theorem on `|2^j - 3^k|` "central when studying the existence of non-trivial
  Collatz cycles" — [arXiv:2306.15284v2 full text](https://arxiv.org/html/2306.15284v2)
- Hercher's paper explicitly proceeds *without* Baker/Rhin/LMN —
  [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406)

### Inferences
- The reason Baker-type bounds stall: an effective lower bound of the form `|S log 2 - R log 3| > H^{-C}` with
  `C` around 13–14 (the order of magnitude of Rhin-type exponents) is far weaker than the `H^{-1-eps}` quality that a
  cycle's own combinatorics forces, so Baker gives an *upper* bound on admissible cycle sizes only in the small-`m`
  regime, while the lower bound on `K` must come from the elementary/continued-fraction side. This is my reading of
  the division of labour in Steiner/Simons/Hercher, not a quoted statement.

### Gaps
- **I could not verify the explicit constants** in Rhin ("Approximants de Padé et mesures effectives d'irrationalité",
  Progress in Mathematics 71, 1987) or in Laurent–Mignotte–Nesterenko (*J. Number Theory* **55** (1995), 285–321).
  Search results explicitly said no source directly stating the sharpened Rhin bound or its constants was found. Any
  numerical exponent should be taken from those primary papers before use.
- No source found gives a *current best explicit* `|S - R log_2 3|` bound specialized to Collatz, post-1995.

---

## Q5. Moment / variance / equidistribution / discrepancy arguments on Collatz cycles

### Takeaway
**I found no peer-reviewed paper that uses second moments, variance of a phase/fractional-part distribution, or
discrepancy of `{R log_2 3}` to exclude Collatz cycles.** The classical cycle literature uses the *denominator* side of
Diophantine approximation (continued fractions), not the *equidistribution/moment* side. The nearest explicit statement
of why frequency/equidistribution statistics cannot by themselves exclude cycles is a December-2026 preprint
(Beale) constructing maps with *exactly uniform* parity-word frequencies and density-one descent that nevertheless have
arbitrarily many arbitrarily large cycles.

### Cited Findings
- What the cycle literature actually uses: continued fractions and denominators of convergents of `log_2 3`
  (Eliahou, Steiner, Simons, Simons–de Weger, Hercher) — see Q1/Q2 sources, esp.
  [ar5iv:2201.00406](https://ar5iv.labs.arxiv.org/html/2201.00406) and
  [Lagarias bibliography II](https://arxiv.org/pdf/math/0608208)
- **Preprint, unrefereed (most directly relevant negative evidence):** Russell Beale, "Resonance and instability in
  divisor-perturbed Collatz maps: cycles, parity statistics and denominator escape", arXiv:2612.31378 [math.NT],
  v1 submitted 18 Dec 2026. Claims: for divisors `d = 3^(k/l)` there are positive integer cycles of least period `l`
  with arbitrarily large minimum, persisting under small parameter changes; for rational `d = p/q` the parity-word
  frequencies are **exactly uniform**; for `d > sqrt(3)` almost every integer eventually falls below its start (natural
  density); and divisors arbitrarily close to `2` can have **arbitrarily many large cycles while keeping ordinary parity
  frequencies and density-one descent**. The abstract states that "Neither deformation establishes or disproves the
  original conjecture." Principal arithmetic and resonance existence proofs reportedly checked in Lean 4 —
  [arXiv:2612.31378](https://arxiv.org/abs/2612.31378)
- **Preprint, unrefereed:** "Emergence of Gamma-Type Upward-Phase Statistics in the Collatz Map: An Effective Poisson
  Process Mechanism", arXiv:2606.26811 — models orbits as upward/downward phases and derives a Gamma approximation for
  the number of upward phases. This is the closest thing found to a "phase distribution" paper, but it concerns orbits,
  not cycles, and is heuristic/statistical — [arXiv:2606.26811](https://arxiv.org/pdf/2606.26811)
- **Preprint, unrefereed:** "Exploring Collatz Dynamics with Human-LLM Collaboration", arXiv:2603.11066 — reports an
  empirical per-cycle variance `Var = 2.69` and splits episodes by trailing ones; empirical heuristic, no proof —
  [arXiv:2603.11066](https://arxiv.org/pdf/2603.11066)
- Standard Weyl fact repeatedly invoked in this area: since `log_2 3` is irrational, `{t log_2 3 mod 1}` is
  equidistributed on `[0,1)` — used descriptively in several preprints, with no cycle-exclusion consequence drawn —
  [search summary across preprints](https://arxiv.org/pdf/2603.11066)
- On the probabilistic heuristic generally: it suggests hailstone sequences should decrease in the long run, but it is
  "not evidence against other cycles, only against divergence", and it is not a proof because it assumes the parity
  events are uncorrelated — [Wikipedia, Collatz conjecture](https://wiki2.org/en/Collatz_conjecture)
- Tao's almost-all theorem (the strongest analytic result on the map) explicitly does not touch cycles: T. Tao,
  "Almost all orbits of the Collatz map attain almost bounded values", *Forum of Mathematics, Pi* **10** (2022), e12;
  arXiv:1909.03562. Tao states the full question is likely almost as hard as the full conjecture and out of reach of
  those methods — [arXiv:1909.03562](https://arxiv.org/abs/1909.03562);
  [Forum of Math Pi](https://cambridge.org/core/services/aop-cambridge-core/content/view/1008CC2DF91AF87F66D190C5E01C907F/S2050508622000087a.pdf/almost-all-orbits-of-the-collatz-map-attain-almost-bounded-values.pdf)
- Two further preprints on "effective equidistribution and path laws for long Collatz excursions" and "polynomial
  source equidistribution for conditioned Collatz excursions" appear on a non-standard aggregator site
  (rstation.ai) and could not be matched to arXiv or a journal; **treat as unverified and possibly machine-generated** —
  [rstation.ai listing](https://rstation.ai/problems/collatz/papers/87)

### Inferences
- The literature's silence is itself informative: a moment/discrepancy argument on the phase vector has, as far as the
  published record goes, **never been made to work** for cycle exclusion. The classical route extracts information
  from how *well* `(K+L)/K` approximates `log_2 3` (a single, extremal approximation statement), not from the
  *distribution* of the partial phases.
- Beale's construction (if it survives refereeing) is the sharpest available formal articulation of the obstruction the
  assignment asks about: *exact* uniformity of parity statistics is compatible with arbitrarily many arbitrarily large
  cycles. Any new criterion built on moments of the phase distribution must therefore be tested against that family.
- The complementary obstruction (Q6) is cleaner and fully classical: a statistic that depends only on the parity word
  `w` is blind to the additive constant `d`, and `3x+d` provably has cycles for many `d`.

### Gaps
- No paper found that *states in print* "a moment/Fourier/equidistribution argument cannot exclude Collatz cycles
  because it would also exclude the known `3x+d` or negative cycles." The nearest explicit statements are (a) the
  Wikipedia remark that the probabilistic heuristic is not evidence against cycles, and (b) Beale's preprint. If the
  report needs this as a *cited* obstruction, the honest framing is: the obstruction is folklore/structural, anchored by
  Belaga–Mignotte and Kaneda (Q6), not by a dedicated paper.
- Several 2026 arXiv preprints surfaced in this area are of uncertain quality (some are explicitly LLM-assisted). I did
  not assess their correctness.

---

## Q6. The 3x+d generalization and the "must distinguish d = 1" requirement

### Takeaway
`3x+d` has nontrivial cycles for a large proportion of small odd `d`, and for `d = 1` itself there are nontrivial
cycles once negative integers are allowed (`-5` and `-17`). Belaga–Mignotte, Kaneda and Cox are the citable sources;
the standard consequence is that no argument depending only on the parity word can work.

### Cited Findings
- E. G. Belaga and M. Mignotte, "Embedding the 3x+1 conjecture in a 3x+d context", *Experimental Mathematics* **7**
  (1998), no. 2, 145–151. Proposes a `3x+d` conjecture splitting into a no-divergent-trajectories part and a
  finitely-many-cycles part, and tabulates known primitive `3n+d` cycles for `|d| < 100` (including `3n-1`) —
  [Project Euclid PDF](https://projecteuclid.org/journals/experimental-mathematics/volume-7/issue-2/Embedding-the-3x1-conjecture-in-a-3xd-context/em/1048515662.pdf)
- M. Kaneda, "Two remarks on the Collatz cycle conjecture", arXiv:1010.6206. Defines `C_d(a) = a/2` for `a` even,
  `3a + d` for `a` odd; gives a short proof of Belaga's bound on the smallest element of a positive `(3x+d)`-cycle in
  terms of its odd length `k` (roughly `|d|^k * 3^k`, with Belaga's sharper version `|d|^k` times an effectively
  computable constant); and lists the known `d = 1` cycles when negative values are allowed: `1`, `-1`, the 2-cycle
  containing `(-5, -7)`, and the 7-term cycle starting at `-17`. The generalized cycle conjecture asserts these are
  the only ones — [arXiv:1010.6206](https://arxiv.org/pdf/1010.6206); [ar5iv](https://ar5iv.org/html/1010.6206)
- D. Cox, *Journal of Integer Sequences* **15** (2012): models the number of cycles per `d` by a Poisson distribution;
  for `d < 100` there are 14 values of `d` with exactly one cycle, 12 with two, 6 with three, and 1 with four; also
  notes cycles missing from the Belaga–Mignotte table —
  [JIS 15, Cox](https://cs.uwaterloo.ca/journals/JIS/VOL15/Cox/cox10.pdf)
- Holden extends the Belaga–Mignotte framework using "Collatz numbers" `2^j - 3^k` to find primitive cycles for
  positive `d` — [Fibonacci Quarterly 49-2](https://www.mathstat.dal.ca/FQ/Papers1/49-2/HoldenD.pdf)
- Beale's Dec-2026 preprint constructs an analogous phenomenon on the *divisor* side (`d = 3^(k/l)` resonance cycles
  with arbitrarily large minimum) — [arXiv:2612.31378](https://arxiv.org/abs/2612.31378) (unrefereed)

### Inferences
- The cycle equation for `3x+d` is the `d = 1` equation scaled: the same parity word `w` yields the same
  `2^S - 3^R` and the same "numerator" `c(w)`, with `d` entering only as a multiplicative factor on the solution. Hence
  any invariant computed from `w` alone (entropy, moments of the phase vector, parity-frequency statistics, discrepancy
  of the partial sums) is literally identical for `3x+1` and `3x+d`, and cannot distinguish a `d` with cycles from
  `d = 1`. This is the standard observation; I am stating it as an inference from the Belaga–Mignotte/Kaneda setup
  rather than quoting it from a source.
- The `d = 1` negative cycles `-5` and `-17` make the obstruction even tighter: they satisfy exactly the same
  parity-word arithmetic with the same `d`, differing only in the sign/size of the starting value. A criterion must
  therefore use either a positivity/size hypothesis (`x >= X0`) or a genuinely `d`-sensitive valuation.

### Gaps
- Belaga–Mignotte and Cox were not fetched in full; the counts and table scope come from search snippets of those PDFs.
  The figures should be re-checked against the PDFs before being quoted in a final report.

---

## Q7. Late-2026 status: abc, Vojta, RH — and any Collatz consequence

### Takeaway
As of late December 2026 there are **Lean-formalized claimed proofs of both abc and Vojta's conjecture** (two
independent efforts, OpenAI and Alpöge + anonymous collaborator + Claude), machine-checked by Andrew Sutherland —
but, per Wikipedia's own caveat, both "await validation that they capture the problem's statement." **Neither abc nor
Vojta is listed anywhere as implying anything about Collatz cycles.** I found no source confirming a recent RH proof.

### Cited Findings
- **abc.** "a Lean-formalized proof of the conjecture was published by OpenAI" (dated 11 December 2026) and was
  "verified the same day by Andrew Sutherland"; a separate Lean-formalized proof by Anthropic mathematician Levent
  Alpöge, an anonymous collaborator, and Claude "was announced on December 7"; Alpöge sent an obfuscated version of the
  Lean proofs to Sutherland on 12 December, who verified them between 13 and 16 December and published them with a more
  readable version on GitHub on 16 December. "Both formalizations as of December 2026 await validation that they
  capture the problem's statement." — [Wikipedia, abc conjecture](https://en.wikipedia.org/wiki/Abc_conjecture)
- **Vojta.** "On 12 December, 2026, a Lean-formalized proof of the conjecture was released by OpenAI", described as
  "based on arithmetic tensor geometry"; verified 15 December by Sutherland; a separate Lean-formalized proof by
  Alpöge, an anonymous collaborator and Claude is dated 13–16 December, supported by RFC 3161 timestamps, and "was also
  verified by Andrew Sutherland"; "As of December 2026 both formalizations await validation that they capture the
  problem's statement." — [Wikipedia, Vojta's conjecture](https://en.wikipedia.org/wiki/Vojta%27s_conjecture)
- Primary artefacts cited by those pages: Sutherland's verification-status pages
  [math.mit.edu/~drew/abc/](https://math.mit.edu/~drew/abc/) and
  [math.mit.edu/~drew/vojta/](https://math.mit.edu/~drew/vojta/); the OpenAI Lean docs
  [openai/math lean/docs/383.md](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/383.md)
  and OpenAI preprint
  [The-abc-conjecture-December-11-2026/paper.pdf](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf);
  the Alpöge–Anonymous–Claude Lean repository
  [AndrewVSutherland/alpoge-anon-claude](https://github.com/AndrewVSutherland/alpoge-anon-claude);
  RFC 3161 timestamp indices [math.mit.edu/~drew/alpoge-anon-claude/timestamps/](https://math.mit.edu/~drew/alpoge-anon-claude/timestamps/index.html)
- Press coverage: Scientific American, 14 Dec 2026, on independent verification —
  [article](https://www.scientificamerican.com/article/anthropics-game-changing-math-results-verified-by-independent-mathematician/);
  Quanta, 17 Dec 2026, on evidence of intentional obfuscation in the submitted proofs —
  [update](https://www.quantamagazine.org/updates/transformation/among-a-new-set-of-huge-ai-generated-proofs-evidence-of-intentional-obfuscation/)
- Earlier-stage reporting (before the verification claims) said Alpöge posted 41 Lean *statements* with every proof
  marked `sorry`, with no paper or preprint at that point —
  [MACCUS summary](https://maccus.fr/en/abc-conjecture-claude/); [DataCamp summary](https://www.datacamp.com/blog/abc-and-vojta-conjectures-claudes-new-proof-claims)
- **Consequences lists contain no Collatz item.** Vojta's listed consequences: abc, Bombieri–Lang, Beal,
  Erdős–Ulam, Faltings, FLT, Fermat–Catalan, Roth, Tijdeman —
  [Wikipedia, Vojta](https://en.wikipedia.org/wiki/Vojta%27s_conjecture). abc's listed consequences: Roth, Mordell,
  Vojta in dimension 1, Erdős–Woods, non-Wieferich primes, weak Hall, FLT for `n >= 6`, Fermat–Catalan, Pillai,
  no Siegel zeros (Granville–Stark), Granville–Langevin, modified Szpiro, Brocard, Beal, Lang's height lower bound,
  Erdős–Ulam, effective Siegel — [Wikipedia, abc](https://en.wikipedia.org/wiki/Abc_conjecture)

### Inferences
- The correct epistemic label right now is: *Lean-checked formalizations exist and type-check; faithfulness of the
  formal statements to the mathematical conjectures is not yet community-validated.* Writing "abc is proven" in a paper
  would be premature; writing "no longer safe to call open without checking" is accurate. The Quanta obfuscation report
  is a reason for extra caution.
- Even granting abc/Vojta in full, nothing in the published consequence lists touches Collatz cycles, and the only
  paper that assumes abc for Collatz (Rozier, Q8) gets bounds on finite sequences, not cycle exclusion. So the
  late-2026 developments do **not** change the cycle-exclusion state of the art.

### Gaps
- **Riemann Hypothesis: I found no source** confirming a 2026 proof or Lean verification of RH or ERH. The searches run
  here were about abc/Vojta; I am not asserting anything about RH either way, and any claim to that effect needs its own
  verification before use.
- The assignment mentions "an Alpöge claim on Vojta (Dec 7)". Sources place the Dec 7 announcement on *abc*, with the
  Vojta formalizations dated 12–16 December. Worth double-checking against the primary timestamps.

---

## Q8. Does abc apply to the Collatz cycle equation? (the claimed "Rozier" result)

### Takeaway
**I could not confirm the premise.** There is no statement in Rozier's paper — the obvious candidate — that the abc
conjecture does not apply to the Collatz cycle equation. Rozier applies abc to *finite* Collatz sequences, not cycles,
and mentions cycles only to say that *Baker's* theorem is the central tool there. The only "abc implies no Collatz
cycles" argument I found is an informal Reddit thread, challenged on coprimality grounds and not peer-reviewed.

### Cited Findings
- Olivier Rozier, "Are the Collatz and abc conjectures related?", arXiv:2306.15284 [math.NT] (v1 27 Jun 2023,
  v2 21 Oct 2025); published in *Experimental Mathematics* (2025), pp. 1–10 —
  [arXiv:2306.15284](https://arxiv.org/abs/2306.15284)
- Content: assuming abc improves the lower bound on integers initiating a particular type of Collatz sequence — finite
  sequences of a given length in which all terms but one are odd, in the shortcut form. Sharper bounds require a small
  subset of the abc-hits; Collatz iterations and Wieferich primes may be used to find large triples in that subset —
  [arXiv abstract](https://arxiv.org/abs/2306.15284)
- Explicit results: **Theorem 2.1** (assuming abc): for every `eps > 0` there is `K(eps) > 0` with
  `n >= K(eps) * 2^((1-eps) j)` for all `j >= 2` and `n` in `N(j)`, the set of integers below `2^j` whose length-`j`
  sequences have exactly one even term (no explicit `K(eps)` given). **Lemma 2.2** (assuming abc, `j` large):
  `n >= (1/6) * 2^((1 - rho eps) j) - 1` with `rho = log_2 3`. **Theorem 4.1** (no abc): for such `n`, either
  `n > 2^(j+1)/(3 j^2) - 1`, or there is a `mu`-hit `(1, b, b+1)` with `b = T^k(n) + 1`; the paper argues the second
  case is rare and reports the bound held computationally for `j <= 5000` and selected larger `j` —
  [arXiv:2306.15284v2 HTML](https://arxiv.org/html/2306.15284v2)
- Where abc is applied, it is to the equation `1 + 3^k A = 2^(j-k) B` with `3^k A` and `2^(j-k) B` relatively prime —
  [arXiv:2306.15284v2 HTML](https://arxiv.org/html/2306.15284v2)
- The paper's **only** mention of cycles: "This number theoretic result is central when studying the existence of
  non-trivial Collatz cycles" — referring to Baker's theorem, not abc —
  [arXiv:2306.15284v2 HTML](https://arxiv.org/html/2306.15284v2)
- An informal r/Collatz thread argues abc implies no nontrivial Collatz cycles; commenters object that the relevant
  triple is not coprime, so the radical bound does not apply as written. Not peer-reviewed —
  [r/Collatz thread mirror](https://reddit.zackpollard.pro/r/Collatz/comments/1n0m7yb/the_implication_of_the_abc_conjecture_for_the)
- Rozier's earlier preprint, "The 3x+1 problem: a lower bound hypothesis", arXiv:1510.01610, states the absence of
  nontrivial cycles as an open conjecture, not a theorem — [arXiv:1510.01610](https://arxiv.org/pdf/1510.01610)
- Rozier and Terracol, "Paradoxical behavior in Collatz sequences", arXiv:2502.00948 (2025): notes that Terras'
  conjecture implies the absence of nontrivial cycles and that the Collatz conjecture follows if paradoxical sequences
  starting above 2 are finite; does not invoke abc — [arXiv:2502.00948](https://arxiv.org/html/2502.00948v1)

### Inferences
- The *mathematical* reason abc gives nothing for the cycle equation is visible from Rozier's own setup: abc applied to
  `a + b = c` needs the triple coprime and gains only when `rad(abc)` is much smaller than `c`. For the cycle equation
  `(2^S - 3^R) x_0 = c(w)`, the controlling quantity `2^S - 3^R` has an unconstrained radical (`c(w)` is a sum of `2^R`
  monomials with no forced small prime structure), so the abc inequality is satisfied with room to spare and yields no
  contradiction. This is my reconstruction, consistent with the Reddit coprimality objection, and **is not a cited
  result**.
- The assignment's "recorded result attributed to Rozier" is most likely a conflation of (a) Rozier's genuine
  abc-for-finite-sequences paper and (b) the folklore observation that abc does not bite on the cycle equation. The
  report should not attribute the negative result to Rozier.

### Gaps
- No peer-reviewed source found that states "abc does not imply the nonexistence of Collatz cycles." If the final
  report needs this, it should be stated as an observation with the structural reason given, not as a citation.
- I did not obtain the *Experimental Mathematics* version of Rozier's paper (only arXiv v2); a journal DOI was not
  visible on the arXiv page (only the arXiv DOI 10.48550/arXiv.2306.15284).

---

## Cross-cutting notes for the report writer

- **What is already classical** (do not re-derive): "the ratio of even steps to odd steps must be an extremely good
  rational approximation to `log_2 3`, hence the cycle is huge" — Eliahou 1993, Simons–de Weger 2005, Hercher 2023.
  Likewise "if a 2-cycle exists then `(K+L, K)` is a CF convergent of `log_2 3`" — Simons 2004.
- **What is known to be insufficient**: any statistic computed from the parity word alone (it is `d`-blind; `3x+d` has
  cycles for many `d`, and `3x+1` has the negative cycles at `-5` and `-17`); probabilistic/heuristic descent arguments
  (they bear on divergence, not cycles); and — per Beale's Dec-2026 preprint — exact uniformity of parity-word
  frequencies, which coexists with arbitrarily many arbitrarily large cycles in nearby maps.
- **Current record bounds to quote**: `m >= 92` (Hercher, JIS 2023); period `>= 17,087,915` conditional on
  `min > 2^40` (Eliahou 1993); verification `n < 2^71` (Barina, J. Supercomput. 2025); all-`m` odd-element bound
  `K > 7.2e10` (Hercher Table 1), with `K > 1.375e11` now reachable from Corollary 29 given `2^71`.
- **Source-quality warning**: the 2026 Collatz arXiv stream contains a large number of LLM-assisted or
  LLM-generated preprints (e.g. arXiv:2603.11066 self-describes as human-LLM collaboration). The aggregator
  `rstation.ai` surfaced two "effective equidistribution" Collatz papers that I could not match to arXiv or any
  journal; they should not be cited.
