# Invariants of Collatz parity vectors under rotation, concatenation and local swaps: literature notes

Notation (the user's project): a parity word w has length S and R ones at positions s_0<…<s_{R-1} (0-indexed). D = 2^S − 3^R, c(w) = Σ_j 2^{s_j}·3^{R−1−j}, x = c/D. Here T(x) = x/2 or (3x+1)/2. The literature uses the same object under other names: HH write ϕ(s) with l = S and n = R. The Christoffel paper writes C(d) with N = S and r = R. Lagarias and Böhm–Sontacchi use "m" or "n" for the number of odd steps.

Status labels used below: **[PROVED]** means a published or preprint theorem. **[VERIFIED-HERE]** means an identity checked by brute force in this session for every word with S ≤ 10, with no literature citation. **[HEURISTIC/SUGGESTED]** means an opinion or extrapolation.

## Q1. How do the classical cycle papers (Böhm–Sontacchi, Steiner, Simons–de Weger, Hercher) use the structure of the parity word, and what is rotation-invariant?

### Takeaway
The classical exclusion results use the parity word only through **coarse, rotation-invariant data**:
- (S, R), and the closeness of S/R to log₂3 (continued fractions);
- the run-length or "block" decomposition (k_i odd steps, then ℓ_i even steps), with m = number of blocks;
- 2-adic congruences forced by a run of k ones (n ≡ −1 mod 2^k).

These are combined with analytic size bounds: Baker-type linear forms in logarithms (Steiner, Simons–de Weger) and computational verification of the conjecture up to about 2^68–2^71 (Eliahou, Hercher). None of them uses an arithmetic invariant of c modulo D. The fixed point is excluded by size plus Diophantine approximation, not by a divisibility obstruction.

### Cited Findings
- **Böhm & Sontacchi (1978) [PROVED].**
  - By linearity alone there are at most 2^n candidate cycles of period n, one per true/false (parity) pattern, and each candidate rational is effectively computable.
  - A rational x in a 3x+1 cycle of period n has the form x = Σ_{k=0}^{m−1} 3^{m−k−1} 2^{v_k} / (2^n − 3^m) with 0 ≤ v_0 < … < v_m = n. This is exactly the user's c/D.
  - They deduce |x| < 3^n for integer cycle elements.
  - Source: [Lagarias, annotated bibliography I, entry 26 (arXiv math/0309224)](https://arxiv.org/abs/math/0309224)
- **Davison (1977) and Steiner (1978) [PROVED].**
  - Davison calls a word of the form 1^k 0^l a "circuit".
  - A circuit is a cycle iff (2^{k+l} − 3^k)·h = 2^l − 1 has a positive solution, with h = (n+1)/2^k for the minimal odd n.
  - Steiner proved via Baker's linear forms in logarithms that (k,l,h) = (1,1,1) is the only positive solution. The trivial cycle is therefore the only 1-cycle.
  - Lagarias notes that the same method gives exactly three circuit-cycles on the non-positive integers.
  - Source: [Lagarias bibliography I, entries 48 and 158](https://arxiv.org/abs/math/0309224)
- **Steiner (1981) on the Qx+1 map [PROVED].**
  - For Q = 5 the only circuit that is a cycle is {13, 208}. For Q = 7 there is no circuit-cycle.
  - This is the same Baker method applied to a different multiplier. It shows the method is not specific to 3x+1.
  - Source: [Lagarias bibliography I, entries 159–160](https://arxiv.org/abs/math/0309224)
- **Rozier (1990) [PROVED].** He reproved Steiner's 1-cycle result (no nontrivial cycle whose parity pattern is 1^m 0^{m'}) more simply, using the effective irrationality measure |log3/log2 − p/q| > q^{−15}. Source: [Lagarias bibliography I, entry 151](https://arxiv.org/abs/math/0309224)
- **Eliahou (1993) [PROVED].**
  - Any nontrivial positive cycle has period p = 301994A + 17087915B + 85137581C with A, B, C ≥ 0, B ≥ 1, and A·C = 0. Hence the period is at least 17,087,915.
  - The method uses only the continued fraction of log₂3 and verification of the conjecture below 2^40.
  - Source: [Lagarias bibliography I, entry 53](https://arxiv.org/abs/math/0309224)
- **Hercher (2023), "There are no Collatz-m-Cycles with m ≤ 91", J. Integer Seq. 26, Art. 23.3.5 [PROVED].**
  - **Block variables:** for local minima n_1…n_m, k_i is the number of consecutive o-steps after n_i and ℓ_i the number of e-steps after them. Then K = Σk_i and n_{i+1} = C^{k_i+ℓ_i}(n_i).
  - **Cycle product:** 2^{K+L} = ∏_{odd n}(3 + 1/n).
  - **Lemma 8:** k consecutive odd steps force n ≡ −1 (mod 2^k).
  - **Lemma 20 (growth):** n_{i+1} < n_i^δ, with δ = log₂3.
  - **Theorem 16:** δ < (K+L)/K < δ + (1/(3K log 2))·Σ_i T(n_i), where T(n_i) is the sum of reciprocals of the odd elements in block i.
  - **Rotation:** an averaging argument over all m cyclic windows of m₂ consecutive blocks (Theorem 21). Each k_i lies in exactly m₂ windows, so some window carries at least (m₂/m)·K odd steps.
  - **Explicit rotation invariance:** "every cyclic permutation of these minima yields to the same results" (Definition 6).
  - **Continued-fraction step:** Lemma 22 (a denominator bound for fractions in an interval) raises K from 7·10^11 to about 7.94·10^21.
  - It takes K > 7·10^11 and K < 1.4784·m·δ^m from Simons–de Weger as input.
  - There are no linear forms in logarithms and no congruence invariant of c mod D.
  - Sources: [arXiv 2201.00406 (ar5iv)](https://ar5iv.labs.arxiv.org/html/2201.00406); [JIS article page](https://www.cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.html). A corrigendum to the Theorem 21 inequality is posted at [JIS corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf).
- **Simons–de Weger m ≥ 76 bound.**
  - Simons–de Weger (Acta Arith. 2005) proved m ≥ 76.
  - Newer verification bounds give m ≥ 83. Hercher pushes this to m ≥ 92.
  - Source: [Hercher arXiv 2201.00406](https://arxiv.org/abs/2201.00406)
- **Belaga–Mignotte (1999), "Embedding the 3x+1 conjecture in a 3x+d context", Exp. Math. 7 [PROVED].**
  - For T_d(x) = (3x+d)/2 or x/2 with d ≡ ±1 (mod 6), there are at most d·k^c periodic orbits with at most k odd elements, where c is absolute and effective. The proof uses Baker–Wüstholz.
  - The Baker-type cycle machinery is thus formulated uniformly in d.
  - Source: [Lagarias bibliography I, entry 18](https://arxiv.org/abs/math/0309224)

### Inferences
- [VERIFIED-HERE] Let c_i be the numerator of the i-th rotation of w (the rotated word's c). Then:
  - c_{i+1} = (3c_i + D)/2 if the leading letter is 1, and c_{i+1} = c_i/2 if it is 0. This is just x_{i+1} = T(x_i) with a common denominator D.
  - Since D is odd and coprime to 3, **gcd(c_i, D) is constant along the rotation class**. So q = D/gcd(c,D) is a rotation invariant: the whole cycle is a cycle of T_q.
  - This was checked for all words with S ≤ 10. It is elementary and implicit in Lagarias (1990) and Cox–Ghosh–Sultanow (below), but I found no paper that states it as a named "invariant".
- Hercher's and Simons–de Weger's rotation invariants are (S, R, m, cyclic block sequence, Σ 1/n). These are size and combinatorial quantities, not residues.

### Gaps
- Could not retrieve the Simons–de Weger full text: the TU/e PDF URL returned 404 after the redirect. Its exact use of the linear form Λ = K log 3 − (K+L) log 2 + Σ log(1 + 1/(3n_i)) and the Laurent bound is not quoted here.
- Could not read the Böhm–Sontacchi original. The annotation above is Lagarias's.

## Q2. What do the 2-adic conjugacy map (Lagarias Q∞, Bernstein Φ) and the periodicity conjecture say about concatenation and shifts of parity vectors?

### Takeaway
The parity-vector map Q∞ : Z₂ → Z₂ is a measure-preserving 2-adic isometry (a solenoidal homeomorphism). It conjugates T to the one-sided shift. So **rotation or shift of the parity word is literally the dynamics**, and concatenation corresponds to composing the affine branches.

The periodicity conjecture says Q∞ maps Q ∩ Z₂ onto itself, i.e. eventually periodic words ↔ rationals. It is open.

None of this distinguishes integer from non-integer periodic points. The integer condition D | c is invisible to Q∞, which treats every periodic word identically.

### Cited Findings
- **Bernstein (1994) and Lagarias (1985) [PROVED].**
  - For x = Σ 2^{d_i} with 0 ≤ d_0 < d_1 < …, the map Φ(x) = −Σ_j 2^{d_j}/3^{j+1} is a homeomorphism of Z₂.
  - It is the inverse of Lagarias's Q∞, and Φ^{-1}∘T∘Φ = S (shift).
  - Source: [Lagarias bibliography I, entry 22](https://arxiv.org/abs/math/0309224)
- **Bernstein–Lagarias, "The 3x+1 conjugacy map" (Canad. J. Math. 1996) [PROVED].**
  - Q∞ is a solenoidal bijection that induces permutations of Z/2^n.
  - The induced permutation has order 2^{n−4} for n ≥ 6.
  - Periodicity conjecture: Q∞ maps the rationals in Z₂ onto themselves. This would imply that T has no divergent integer trajectories.
  - They also conjectured that −1 and 1/3 are the only odd fixed points of the conjugacy map.
  - Sources: [Bernstein–Lagarias PDF](https://dept.math.lsa.umich.edu/~lagarias/doc/bernstein.pdf); search summary of [Rozier arXiv 1805.00133](https://arxiv.org/abs/1805.00133)
- **Rozier, "Parity sequences of the 3x+1 map on the 2-adic integers and Euclidean embedding" (arXiv 1805.00133, v6 2025) [PROVED].**
  - **Lemma 1:** V_j(n) = S iff n ≡ −Σ_{k<j} s_k 2^k 3^{−σ_k(S)} (mod 2^j).
  - **Theorem 1:** an equivalent "complement" form n ≡ −1 − Σ (1−s_k) 2^k 3^{−σ_k} (mod 2^j).
  - **Corollary 1:** Σ_{k<j} (−1)^{s_k} 2^k 3^{−σ_k(S)} ≡ −1 (mod 2^j).
  - **Functional equations:** Q^{-1}(2x) = 2Q^{-1}(x), Q^{-1}(2x+1) = (2Q^{-1}(x) − 1)/3, Q(3x+1) = Q(x) − 1 for x odd, Q(4x+1) = 4Q(x) − 3 for x odd.
  - **Conjectures:** Periodicity conjecture (Conj. 1), and "3x+1 conjecture ⇔ Q(Z⁺) ⊂ (1/3)Z" (Conj. 2).
  - **Known odd cycles of Q:** fixed points −1 and 1/3; period-2 cycles (−1/3, 1) and (−1/5, 5/7) (Conj. 4).
  - The paper does **not** discuss gcd(c, 2^S − 3^R) or 3x+d.
  - Source: [arXiv 1805.00133v6 (HTML)](https://arxiv.org/html/1805.00133v6)

### Inferences
- In the Q∞ picture a purely periodic word w^∞ corresponds to the 2-adic point c(w)/D (the rational cycle point). Concatenation w = uv corresponds to composing affine maps.
  - Since Q∞ is an isometry of Z₂ and D is odd, the 2-adic picture "sees" c/D only modulo powers of 2.
  - The condition D | c is a condition at the odd primes dividing D. It is invisible to any purely 2-adic or shift-conjugacy invariant.
  - [HEURISTIC/SUGGESTED; my inference, no source states it this way]

### Gaps
- I did not retrieve the full Bernstein–Lagarias text. Statements about Q∞ mod 2^n come from the bibliography annotation and the Rozier summary.

## Q3. Explicit formulas for how c changes under rotation, concatenation and a single swap 10↔01: are they in the literature?

### Takeaway
Yes, they are explicit in two places:
- **Concatenation** is the Halbeisen–Hungerbühler decomposition formula ϕ(s s̄) = 3^{n(s̄)}ϕ(s) + 2^{l(s)}ϕ(s̄) (1997). It is restated in Cox–Ghosh–Sultanow (2021) and as Prop. 5.1 of Fernández–Ibáñez (2026).
- **Swap monotonicity** (10→01 strictly increases c) is Prop. 5.2 of Fernández–Ibáñez (2026).

The rotation recursion is the trivial c' = (3c+D)/2 or c/2.

### Cited Findings
- **Halbeisen–Hungerbühler (1997), Acta Arith. 78, 227–239 [PROVED].** As restated by Cox–Ghosh–Sultanow:
  - **Definition:** ϕ(∅) = 0, ϕ(s0) = ϕ(s), ϕ(s1) = 3ϕ(s) + 2^{l(s)}. Explicitly ϕ(s) = Σ_j s_j 3^{s_{j+1}+…+s_l} 2^{j−1}, which is the user's c(w).
  - **Decomposition formula:** ϕ(s s̄) = 3^{n(s̄)}ϕ(s) + 2^{l(s)}ϕ(s̄).
  - **Lemma 2 (attributed to Lagarias):** φ_s(x) = (3^{n(s)}x + ϕ(s))/2^{l(s)}, and the unique rational cycle point is x_0 = ϕ(s)/(2^{l(s)} − 3^{n(s)}).
  - **Lemma 1:** cycles in Q_(2) (rationals with odd denominator) coincide with "pseudo-cycles", i.e. every 0-1 word gives exactly one rational cycle.
  - Sources: [Cox, Ghosh, Sultanow, arXiv 2101.04067](https://arxiv.org/abs/2101.04067v3); [EuDML record of HH 1997](https://eudml.org/doc/206944)
- **Fernández & Ibáñez, "Christoffel words as extremal structures in Collatz dynamics", arXiv 2607.24844 (24 Jul 2026) [PROVED, preprint].**
  - C(d) = Σ_{i=1}^N 2^{i−1} 3^{r_i(d)} d_i, where r_i is the number of ones after position i. A periodic orbit has x = C(d)/(2^N − 3^{r_0}).
  - **Prop. 5.1:** C([d₁,d₂]) = 3^{r₀(d₂)} C(d₁) + 2^{N₁} C(d₂).
  - **Prop. 5.2:** a 10→01 transposition (moving a one one step to the right) strictly increases C.
  - **Rotation action:** τ(d₁…d_N) = (d₂…d_N, d₁), with C_min(d) = min_j C(τ^j d).
  - Source: [arXiv 2607.24844 (HTML v1)](https://arxiv.org/html/2607.24844v1)

### Inferences
- [VERIFIED-HERE, all words with S ≤ 10] The exact swap increment in the user's convention: if the j-th one (0-indexed) at position p moves to p+1, then **Δc = 2^p · 3^{R−1−j}**. Consequences:
  - **Mod D:** c changes by a unit (D is odd and coprime to 3). The residue of c mod D can move to many values under swaps. There is no swap-invariant residue class mod D except trivially.
  - **Divisibility of D:** gcd(c, D) is generally **not** swap-invariant. Example with S = 7, R = 3, D = 101: c(1110000) = 19, and c(1011000) = 29 is obtained by one swap. Both are coprime to 101, so q = 101 for both, but nothing forces this in general.
- The three operations behave differently:
  - **Rotation** preserves gcd(c, D), hence q.
  - **Concatenation** changes D to D(uv) = 2^{|u|+|v|} − 3^{R_u+R_v}, which is not a function of D(u), D(v) alone. So no multiplicative invariant of D passes through concatenation. The one exception is powers w^k, where D(w) | D(w^k) and c(w^k) = c(w)·D(w^k)/D(w); see the Cox–Ghosh–Sultanow remark on geometric progressions under Q5.
  - **Swaps** move c by ± 2^p 3^{R−1−j}, i.e. by S-unit amounts.

### Gaps
- I could not access the HH original (EuDML returned 403). The formula statements are as quoted by Cox–Ghosh–Sultanow.
- I did not find explicit swap formulas in Eliahou 1993, Wirsching's LNM 1681, or Belaga–Mignotte. These were not retrieved, so this is not a claim of absence.

## Q4. Rearrangement and extremal results: which parity word gives extremal x? (Halbeisen–Hungerbühler, Christoffel words, Knight 2026)

### Takeaway
It is **proved** that, among words of length l with n ones, the max over rotation classes of the min over rotations of c is attained by the ceiling/balanced word s̃_i = ⌈in/l⌉ − ⌈(i−1)n/l⌉, i.e. a Christoffel (mechanical, Sturmian) word. This gives optimal bounds on the minimal element of a rational cycle (HH 1997), and a 2026 preprint gives an explicit 10→01 swap-path proof.

Knight (Discrete Math. 2026) reportedly proves that the "high cycles" parametrized by Christoffel words never consist entirely of integers. This is the only result found that excludes D | c for a **structurally defined infinite family** of words, rather than by size bounds.

### Cited Findings
- **HH 1997, Lemma 3 and Corollary 1 [PROVED].**
  - With s̃_i := ⌈in/l⌉ − ⌈(i−1)n/l⌉, one has ϕ(s̃) = min_{t∈σ(s̃)} ϕ(t) = M_{l,n} := max_{s∈S_{l,n}} min_{t∈σ(s)} ϕ(t), where σ is the orbit under cyclic shift.
  - **Explicit value:** M_{l,n} = Σ_{j=1}^l (⌈jn/l⌉ − ⌈(j−1)n/l⌉) 2^{j−1} 3^{n−⌈jn/l⌉}.
  - **Application:** if the conjecture is verified up to m and M_{l,n}/(2^l − 3^n) ≤ m for all n, l < L, then every nontrivial positive cycle has length ≥ L.
  - Sources: [Cox–Ghosh–Sultanow restating HH, arXiv 2101.04067](https://arxiv.org/abs/2101.04067v3); [EuDML](https://eudml.org/doc/206944)
- **Lagarias's annotation of HH [PROVED].**
  - HH's bounds improve Eliahou's estimates but do not yet improve the 17,087,915 cycle-length bound.
  - Verification to about 2.1·10^14 would push it to 102,225,496.
  - Source: [Lagarias bibliography I, entry 80](https://arxiv.org/abs/math/0309224)
- **Fernández & Ibáñez 2026, Theorem 7.3 [PROVED, preprint].**
  - max_{d∈D_{N,r}} C_min(d) = C(d^chr_{N,r}), attained uniquely up to rotation by the Christoffel word d_i = ⌈ir/N⌉ − ⌈(i−1)r/N⌉.
  - **Proof structure:**
    1. Take the rotation that minimizes the mean position of the ones. Its k-th one is at or before the k-th one of the Christoffel word (Lemma 6.1, Thm 6.3).
    2. Move ones rightward by 10→01 swaps, each strictly increasing C (Thm 6.4, Prop 5.2).
  - **Corollaries:**
    - Thm 8.1: no positive periodic orbit with N > 2r except that N = 2r gives only {1, 2}.
    - Thm 8.2: some orbit element satisfies x ≤ 1/(2^{N/r} − 3).
  - The paper does **not** discuss gcd(C, 2^N − 3^r) or any divisibility invariant.
  - Some proofs are loosely written: the end of Thm 6.3, uniqueness in Thm 7.3, and strict versus non-strict inequality in Prop 7.1.
  - Source: [arXiv 2607.24844v1](https://arxiv.org/html/2607.24844v1)
- **Cox, Ghosh, Sultanow, "Collatz cycles and 3n+c cycles" (arXiv 2101.04067; J. Math. Comput. Sci. 2022).**
  - They extend HH to 3n+c with c = 2^l − 3^n.
  - **Corollary 2:** M_{l,n} ≥ min elements of all 3n+c cycles in S_{l,n}, and the floor-word N_{l,n} ≤ the maximal odd elements.
  - **Observation:** the floor word rotated by d matches the ceiling word, with n·d ≡ −1 (mod l) when gcd(l, n) = 1. This is stated as empirical ("appears to satisfy").
  - Source: [arXiv 2101.04067](https://arxiv.org/abs/2101.04067v3)
- **Knight, "Collatz high cycles do not exist", Discrete Math. 349(3) (2026) 114812, doi:10.1016/j.disc.2025.114812 [PROVED, per secondary descriptions].**
  - Upper Christoffel words parametrize the "high cycles" (rational cycles with odd denominator) of prescribed length and odd density.
  - Per the secondary descriptions, none of these high cycles consists entirely of integers.
  - Sources: [researchr bib record](https://researchr.org/publication/Knight26/bibtex); description in [arXiv 2607.24844](https://arxiv.org/pdf/2607.24844) and [arXiv 2607.01718](https://arxiv.org/pdf/2607.01718)

### Inferences
- The rearrangement inequality is **size-only**: it bounds min x over the cycle. Combined with verification bounds, it excludes cycles of bounded length. It gives no arithmetic (mod D) information.
- Knight's result is the closest literature analogue to "using the generating rule of a word family to prove D ∤ c". It works for one specific rule (Christoffel/balanced words), where c has a closed form.
  - [HEURISTIC/SUGGESTED] A natural program is to extend Knight-type exclusions along swap paths away from the Christoffel word.
  - Prop 5.2's increment 2^p 3^{R−1−j} is the step size along such a path, but no paper found does this.

### Gaps
- I could not read Knight's paper directly. Exactly what "high cycle" means, and whether the proof uses gcd/cyclotomic structure or size, is unconfirmed. The project memory says "Christoffel gcd=1 is known (Knight 2026, MechanicalWord.lean)", which would mean gcd(c, D) = 1 for Christoffel words, i.e. q = D. This could not be verified from the sources fetched here.

## Q5. Algebraic invariants (Z/D, cyclotomic fields, semigroup of affine maps), and whether any invariant separates q = 1 from q = 5, 7, 13

### Takeaway
The literature contains no invariant of parity words under rotation, concatenation or swap that separates the 3x+1 case (q = 1) from 3x+q.

The structural fact that every word gives a cycle of some 3x+q is proved and classical:
- Lagarias 1990: rational cycles of T ↔ integer cycles of T_k;
- HH 1997 Lemma 1: every 0-1 word gives exactly one rational cycle.

The only algebraic structure noted is the cyclotomic or geometric-progression factorisation for **periodic powers** w^k, which makes such cycles non-primitive.

### Cited Findings
- **Lagarias (1990), "The set of rational cycles for the 3x+1 problem", Acta Arith. 56, 33–53 [PROVED, plus a conjecture].**
  - Integer cycles of T_k(x) = (3x+k)/2 or x/2, for k ≡ ±1 (mod 6) and gcd(x, k) = 1, correspond exactly to rational cycles x/k of the 3x+1 map T.
  - **Conjecture:** every T_k has such a cycle.
  - **Proved:** infinitely many k have ≥ k^{1−ε} such cycles of period ≤ log k; infinitely many k have none of period < k^{1/3}; and C(k, 1.01k) ≤ 5k(log k)^5.
  - Sources: [Lagarias bibliography I, entry 108](https://arxiv.org/abs/math/0309224); [Acta Arith. page](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/56/1/106574/the-set-of-rational-cycles-for-the-3x-1-problem)
- **Cox–Ghosh–Sultanow 2021.**
  - "All the parity vectors in S are used up by the 3n+c cycles where c = 2^l − 3^n", and "Two 3n+c cycles with different c values can't have the same parity vector". The second claim is argued informally, by an example.
  - **Example:** the 3n+5 cycle (19, 31, 49, 76, 38) has word 11100, with D = 32 − 27 = 5 and c = 19.
  - **Powers:** when gcd(l, n) > 1 the ceiling word consists of r identical sub-vectors, and the cycle is not primitive. The repetition forms the geometric progression of (a^x − b^x)/(a − b).
    - Example: M_{6,4} with c = −17 reduces to the c = −1 cycle (5, 7).
  - Source: [arXiv 2101.04067](https://arxiv.org/abs/2101.04067v3)
- **Steiner (1981) [PROVED].** For the 5x+1 map, {13, 208} is a 1-cycle (circuit). This is a nontrivial cycle detected by the same Baker framework, showing the framework is not 3x+1-specific. Source: [Lagarias bibliography I, entry 159](https://arxiv.org/abs/math/0309224)
- **Belaga–Mignotte (1998/1999).**
  - Experimental tables of primitive positive cycles of 3x+d for 1 < d < 20000.
  - Finiteness bound d·k^c, uniform in d.
  - Sources: [Lagarias bibliography I, entry 18](https://arxiv.org/abs/math/0309224); mentioned in [Wegner, "The Collatz problem generalized to 3x+k", arXiv 2101.08060](https://ar5iv.labs.arxiv.org/html/2101.08060)
- **Semigroup work.** Applegate–Lagarias's "3x+1 semigroup", Farkas's "wild semigroup" and the semigroup generated by x ↦ x/2 and x ↦ (3x+1)/2 were **not retrieved** in this session. There are no findings to report.

### Inferences
- [VERIFIED-HERE] q(w) = D/gcd(c(w), D) is constant on rotation classes. So q is a well-defined invariant of a **cycle**, and the 3x+1 question for cycles is "does q(w) = 1 for some nontrivial primitive w?".
- Concatenation and swaps do not preserve q. In the user's own data, q ranges over the values D/gcd.
- [HEURISTIC/SUGGESTED] **Barrier.**
  - Every quantity built only from the word, i.e. from (S, R, positions, rotations, concatenation structure) and the affine maps g_0, g_1 over Q, is "the same" for all T_q.
  - The reason is that the map x ↦ qx conjugates T_1 on Q_(2) to T_q, and the parity word is unchanged.
  - Hence any argument that would prove "no word has D | c" by word structure alone must also prove "no word has (D/q) | c" for any q. But q = 5 (word 11100), and the 5x+1 or 3x+d examples, show such statements are false for other parameters.
  - So a successful invariant must use the specific number 1 (e.g. through size: x ≥ 1 integer and x < 3^n bounds, or through the specific residue c ≡ 0 mod D rather than mod D/q).
  - The classical exclusion proofs do exactly this: they use the size of the minimal element plus verification up to 2^68-ish, which is where "1" enters. This explicit "relativisation barrier" formulation was **not found stated in any source** retrieved; it is my synthesis.
- The Lagarias 1990 correspondence makes the barrier precise in one direction: rational cycles of 3x+1 with denominator k are exactly integer cycles of T_k. Any invariant defined on rational cycles of T and unable to "see" the denominator cannot exclude integer ones.

### Gaps
- No source was found giving an invariant in Z/D, an ideal class in Z[θ], or a cyclotomic invariant that is preserved under swaps or concatenation. The literature search was limited (about 15 tool calls), so absence of evidence is weak evidence.
- Wirsching's LNM 1681 and Eliahou 1993 full texts were not consulted.
- Applegate–Lagarias / Farkas semigroup papers were not consulted.
- Other 2024–2026 work surfaced but was not examined: Zenodo preprints on "parity-pattern constraints" and arXiv 2607.01718 "A coordinate system for Collatz dynamics". Several are non-peer-reviewed; treat with caution.
