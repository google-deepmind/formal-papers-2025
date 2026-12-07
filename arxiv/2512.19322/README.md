# A New Approach to Defining Cochain Complexes for Tri-dendriform Algebra (`arXiv:2512.19322v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hassan Alhussein**, *A New Approach to Defining Cochain Complexes for Tri-dendriform algebra*, `arXiv:2512.19322v1`.

## Formalization Notes

**Source**: Hassan Alhussein, *A New Approach to Defining Cochain Complexes for Tri-dendriform algebra*, `arXiv:2512.19322v1` (`main__2_.tex`).

All main definitions, examples, theorems, and corollaries of `arXiv:2512.19322v1`—including the associative tensor product on $A \otimes B$ (Section III, Theorem 5, lines 199–205), the cochain-complex embedding $\Psi : C^\bullet_{\mathrm{tri}}(B, N) \hookrightarrow C^\bullet_{\mathrm{Hoch}}(A \otimes B, A \otimes N)$ and induced map on cocycle classes (Section III, Theorem 6, lines 354–366), the quotient complex and long exact sequence in cohomology (Section III, Corollary 7, lines 1045–1064), and the vanishing $H^2_{\mathrm{tri}}(B, B) = 0$ for the $1$-dimensional example (Section III, Example 8, lines 1065–1278)—hold as stated under standard Lean axioms.

During formalization of the illustrative subset-by-subset displays of $\delta_{\mathrm{tri}}$ inside the proof of Theorem 6 (Section III, *Associative and tri-dendriform algebra*), four minor typographical slips in intermediate display equations were identified and repaired, with concrete counterexamples verified over the field $\mathbb{Q}$ on the paper's $1$-dimensional tri-dendriform algebra $B = \mathbb{Q} e$ (`oneDimExample ℚ`, Section II, Example 3):

### 1. Subset indexing and sign in the $I = \{1\}$ display (`main__2_.tex`, lines 854, 905, and 912)

- **Source location**: Section III (*Associative and tri-dendriform algebra*), proof of Theorem 6, `main__2_.tex` lines 854, 905, and 912 (`arXiv:2512.19322v1`), displaying $(\delta_{\mathrm{tri}} g)(1, b_1, \dots, b_{n+1})$:
  - Line 854 writes $b_1 \prec \bigl(\sum_{k=1}^n \sum_{2 \le i_1 < \dots < i_k \le n} g((i_1, \dots, i_k), b_2, \dots, b_{n+1})\bigr)$, starting at $2$ rather than $1$ (contradicting lines 844 and 850, and omitting all $2^{n-1}$ subsets $I'$ containing $1$).
  - Line 905 omits the sign $(-1)^{n+1}$ on $g(1, b_1, \dots, b_n) \prec b_{n+1}$ (present in line 913).
  - Line 912 (the summary display for $(\delta_{\mathrm{tri}} g)(1, b_1, \dots, b_{n+1})$) writes $\sum_{i=1}^n a_1 \prec f(i, b_2, \dots, b_{n+1})$, summing only over the $n$ singletons $\{i\}$ ($1 \le i \le n$) instead of all $2^n - 1$ nonempty subsets $I' \subseteq \{1, \dots, n\}$ (alongside $a_1$ for $b_1$ and $f$ for $g$).
- **Mathematical analysis**: In $T_0 = x_1 \cdot (\Psi g)(x_2, \dots, x_{n+1})$, every nonempty subset $I' \subseteq \{1, \dots, n\}$ produces $(a_1 \ast P(a_2, \dots, a_{n+1}; I')) \otimes (b_1 \prec g(I'; b_2, \dots, b_{n+1}))$ with $a_1 \ast P' = P(a_1, \dots, a_{n+1}; \{1\})$, so the full $T_0$ contribution is $\sum_{\emptyset \ne I' \subseteq \{1, \dots, n\}} b_1 \prec g(I'; b_2, \dots, b_{n+1})$, and in $T_{n+1}$ the $(P'' \ast a_{n+1}) \otimes (g(1, b_1, \dots, b_n) \prec b_{n+1})$ term carries the outer Hochschild sign $(-1)^{n+1}$.
- **Counterexamples (`Papers/arxiv_2512_19322/TriDendriformCoboundaryCases.lean`)**: Let $B = \mathrm{oneDimExample}\,\mathbb{Q}$ over $\mathbb{Q}$ with regular bimodule $M = \mathrm{Bimodule.regular}\,B$ and take $n = 2$ ($I = \{0\}$ in `Fin 3`):
  - For $g_1 = \mathrm{singletonDotSupportCounterexampleCochain} \in C^2_{\mathrm{tri}}(B, B)$ supported on $\{0, 1\}$ (`idxDot`) with $g_1(\{0, 1\}; e, e) = e$, `Papers.arxiv_2512_19322.coboundary_singletonZeroDotSupportCounterexample` proves $(\delta_{\mathrm{tri}}^2 g_1)(\{0\}; e, e, e) = e$, while `coboundary_singletonZeroCounterexample_ne_unrepaired_line854` and `coboundary_singletonZeroCounterexample_ne_unrepaired_line912` prove that both literal displays on lines 854 and 912 evaluate to $0 \neq e$.
  - For $g_0 = \mathrm{singletonPrecSupportCounterexampleCochain} \in C^2_{\mathrm{tri}}(B, B)$ supported on $\{0\}$ (`idxPrec`) with $g_0(\{0\}; e, e) = e$, `Papers.arxiv_2512_19322.coboundary_singletonZeroPrecSupportCounterexample` proves $(\delta_{\mathrm{tri}}^2 g_0)(\{0\}; e, e, e) = 0$, while `coboundary_singletonZeroCounterexample_ne_unrepaired_line905` proves that omitting $(-1)^{n+1} = -1$ yields $2e \neq 0$.
- **Amended Lean theorem**: `Papers.arxiv_2512_19322.coboundary_singleton_zero` proves the sharp $I = \{0\}$ formula summing over all `I' : NonemptyFinset (n + 1)` and carrying the $(-1)^{n+2}$ sign in 0-based notation.

### 2. Extraneous outer summation signs in the interior-singleton display (`main__2_.tex`, lines 946–955)

- **Source location**: Section III (*Associative and tri-dendriform algebra*), proof of Theorem 6, `main__2_.tex` lines 946–955 (`arXiv:2512.19322v1`), displaying $(\delta_{\mathrm{tri}} g)(r, b_1, \dots, b_{n+1})$ for $r = 3, \dots, n$:
  - Line 947 writes $\sum_{i=1}^{r-1} b_1 \succ g(r - 1, b_2, \dots, b_{n+1})$ for the left boundary term, where the summand is independent of $i$ (multiplying the term by $r - 1$).
  - Line 952 writes $\sum_{i=r+1}^{n} (-1)^{n+1} g(r, b_1, \dots, b_n) \prec b_{n+1}$ for the right boundary term, where the summand is likewise independent of $i$ (multiplying the term by $n - r$, and in particular dropping it at $r = n$).
  - Lines 948 and 951 also switch notation from $g$ to $f$ in the interior $\circ$-contraction sums.
- **Mathematical analysis**: In $T_0 = x_1 \cdot (\Psi g)(x_2, \dots, x_{n+1})$, the normal-form monomial $P(a_1, \dots, a_{n+1}; \{r\}) = a_r \ast a_1 \ast \cdots$ with $2 \le r \le n$ arises solely from the single subset $I' = \{r - 1\} \subseteq \{1, \dots, n\}$ via $(P' \ast a_1) \otimes (b_1 \succ g(I'; b_2, \dots, b_{n+1}))$, contributing a single term $b_1 \succ g(r - 1, b_2, \dots, b_{n+1})$ (matching the $r = 2$ case on line 932). Similarly, in $T_{n+1} = (-1)^{n+1} (\Psi g)(x_1, \dots, x_n) \cdot x_{n+1}$ for $r \le n$, only $I'' = \{r\} \subseteq \{1, \dots, n\}$ produces $P'' \ast a_{n+1} = P(a_1, \dots, a_{n+1}; \{r\})$, contributing the single term $(-1)^{n+1} g(r, b_1, \dots, b_n) \prec b_{n+1}$ (matching line 936).
- **Counterexample (`Papers/arxiv_2512_19322/TriDendriformCoboundaryCases.lean`)**: Let $B = \mathrm{oneDimExample}\,\mathbb{Q}$ (Example 3) over the field $\mathbb{Q}$ with regular bimodule $M = \mathrm{Bimodule.regular}\,B$, take $n = 3$ and $r = 3$ ($0$-indexed `idxFourTwo = {2}` in `Fin 4`), and let $g = \mathrm{singletonInteriorCounterexampleCochain} \in C^3_{\mathrm{tri}}(B, B)$ be supported on $\{2\}$ (`idxThreeOne = {1}`) with $g(\{2\}; e, e, e) = e$. Then:
  - `Papers.arxiv_2512_19322.coboundary_singletonInteriorCounterexample` proves $(\delta_{\mathrm{tri}}^3 g)(\{3\}; e, e, e, e) = e$.
  - `Papers.arxiv_2512_19322.coboundary_singletonInteriorCounterexample_ne_unrepaired` proves that the literal display with the $\sum_{i=1}^{r-1}$ and $\sum_{i=r+1}^n$ sums evaluates at $(e, e, e, e)$ to $2e \neq e$.
- **Amended Lean theorem**: `Papers.arxiv_2512_19322.coboundary_singleton_interior` proves the sharp interior-singleton formula without the extraneous outer sums.

### 3. Singleton-restricted sum in the $I = \{n + 1\}$ display (`main__2_.tex`, lines 962–968)

- **Source location**: Section III (*Associative and tri-dendriform algebra*), proof of Theorem 6, `main__2_.tex` line 966 (`arXiv:2512.19322v1`), displaying $(\delta_{\mathrm{tri}} g)(n + 1, b_1, \dots, b_{n+1})$:
  - Line 966 writes $+\sum_{i=1}^n (-1)^{n+1} g(i, b_1, b_2, \dots, b_n) \succ b_{n+1}$, summing only over the $n$ singletons $\{i\}$ ($1 \le i \le n$) instead of all $2^n - 1$ nonempty subsets $I'' \subseteq \{1, \dots, n\}$.
- **Mathematical analysis**: In $T_{n+1} = (-1)^{n+1} (\Psi g)(x_1, \dots, x_n) \cdot x_{n+1}$, multiplying on the right by $a_{n+1} \otimes b_{n+1}$ pairs $(a_{n+1} \ast P(a_1, \dots, a_n; I'')) = P(a_1, \dots, a_{n+1}; \{n + 1\})$ with $g(I''; b_1, \dots, b_n) \succ b_{n+1}$ for *every* nonempty subset $I'' \subseteq \{1, \dots, n\}$.
- **Counterexample (`Papers/arxiv_2512_19322/TriDendriformCoboundaryCases.lean`)**: On $B = \mathrm{oneDimExample}\,\mathbb{Q}$ with $M = \mathrm{Bimodule.regular}\,B$, take $n = 2$ ($I = \{2\}$ in `Fin 3`, i.e., `idxThreeTwo`) and $g_1 = \mathrm{singletonDotSupportCounterexampleCochain} \in C^2_{\mathrm{tri}}(B, B)$ supported on $\{0, 1\}$ (`idxDot`). Then:
  - `Papers.arxiv_2512_19322.coboundary_singletonLastDotSupportCounterexample` proves $(\delta_{\mathrm{tri}}^2 g_1)(\{2\}; e, e, e) = -e$.
  - `Papers.arxiv_2512_19322.coboundary_singletonLastCounterexample_ne_unrepaired_line966` proves that the literal singleton-only sum of line 966 evaluates at $(e, e, e)$ to $0 \neq -e$.
- **Amended Lean theorem**: `Papers.arxiv_2512_19322.coboundary_singleton_last` proves the sharp $I = \{n + 1\}$ formula summing the right $\succ$-action over all nonempty subsets `I'' : NonemptyFinset (n + 1)`.

### 4. Subset index in the boundary $\prec$-contraction of the initial-segment displays (`main__2_.tex`, lines 988–994 and 1005–1012)

- **Source location**: Section III (*Associative and tri-dendriform algebra*), proof of Theorem 6, `main__2_.tex` lines 988–994 and lines 1000–1012 (`arXiv:2512.19322v1`):
  - On line 990 ($I = (1, 2, 3)$), the $i = 3$ contraction term is written as $-g((1, 2), b_1, b_2, b_3 \prec b_4, b_5, \dots, b_{n+1})$ instead of $-g((1, 2, 3), b_1, b_2, b_3 \prec b_4, b_5, \dots, b_{n+1})$.
  - On lines 1005–1011 (announced on lines 1000–1002 for the contiguous initial segment $I = (1, \dots, k)$ corresponding to $(a_1 \bullet \cdots \bullet a_k) \ast a_{k+1} \ast \cdots \ast a_{n+1}$, $1 \le k \le n$), line 1006 writes the general symbol $(i_1, \dots, i_k)$ on the left-hand side of a formula specific to the contiguous initial segment $(1, \dots, k)$, and line 1008 writes $+(-1)^k g((i_1, \dots, i_{k-1}), b_1, \dots, b_k \prec b_{k+1}, \dots, b_{n+1})$, evaluating $g$ at the $(k - 1)$-element prefix rather than $(1, \dots, k)$ (and at $k = 1$, which is already covered by Note 1, $(i_1, \dots, i_{k-1})$ would be empty).
- **Mathematical analysis**: In the middle term $T_k = (-1)^k (\Psi g)(x_1, \dots, x_k x_{k+1}, \dots, x_{n+1})$, the factor $(a_k \ast a_{k+1}) \otimes (b_k \prec b_{k+1})$ of $x_k x_{k+1}$ lies in slot $k$ of the contracted $n$-tuple. To obtain the $k$-element $\bullet$-head $\{a_1, \dots, a_k\}$ in $((a_1 \bullet \cdots \bullet a_k) \ast a_{k+1} \ast \cdots \ast a_{n+1})$ via $((a_1 \bullet \cdots \bullet a_{k-1}) \bullet (a_k \ast a_{k+1})) = (a_1 \bullet \cdots \bullet a_k) \ast a_{k+1}$, slot $k$ must belong to the subset $I' \subseteq \{1, \dots, n\}$, so $I' = (1, \dots, k)$ (as already written for $k = 2$ on line 977: $+g((1, 2), b_1, b_2 \prec b_3, \dots, b_{n+1})$).
- **Counterexample (`Papers/arxiv_2512_19322/TriDendriformCoboundaryCases.lean`)**: Let $B = \mathrm{oneDimExample}\,\mathbb{Q}$ over $\mathbb{Q}$ with regular bimodule $M = \mathrm{Bimodule.regular}\,B$, take $n = 3$ and $I = (1, 2, 3)$ ($0$-indexed `idxFourZeroOneTwo = {0, 1, 2}` in `Fin 4`), and let $g = \mathrm{initialSegmentCounterexampleCochain} \in C^3_{\mathrm{tri}}(B, B)$ be supported on $\{1, 2, 3\}$ (`idxThreeUniv = {0, 1, 2}`) with $g(\{1, 2, 3\}; e, e, e) = e$ and $g(\{1, 2\}; -) = 0$. Then:
  - `Papers.arxiv_2512_19322.coboundary_initialSegmentCounterexample` proves $(\delta_{\mathrm{tri}}^3 g)((1, 2, 3); e, e, e, e) = 0$.
  - `Papers.arxiv_2512_19322.coboundary_initialSegmentCounterexample_ne_unrepaired` proves that replacing $(1, 2, 3)$ by $(1, 2)$ in the $k = 3$ $\prec$-contraction term yields $e \neq 0$ at $(e, e, e, e)$.
- **Amended Lean theorems**: `Papers.arxiv_2512_19322.coboundary_initial_segment` and `Papers.arxiv_2512_19322.coboundary_triple_zero_one_two` establish the contiguous initial-segment specializations for `initSeg (n + 1) k` ($I = \{0, \dots, k\}$) with the boundary $\prec$-contraction evaluated at `initSeg n k`.

## Source & Attribution

- **Title**: *A New Approach to Defining Cochain Complexes for Tri-dendriform algebra*
- **Author(s)**: Hassan Alhussein
- **Copyright**: Copyright © 2025 Hassan Alhussein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.19322 (`arXiv:2512.19322v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, example, theorem, corollary, and proof in `arXiv:2512.19322v1` (`main__2_.tex`) is formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero unproved hypotheses. Where natural, algebraic constructions and theorems over a field $\Bbbk$ are generalized to arbitrary commutative semirings or commutative rings $R$ without flatness or characteristic assumptions. Four minor typographical slips in illustrative subset displays inside the proof of Theorem 6 (Section III) are repaired and accompanied by compiling counterexamples over $\mathbb{Q}$ in `## Formalization Notes`.

## Summary of Main Formalized Results

1. **Section II — Commutative Triassociative Algebras, Tri-dendriform Algebras, and Low-Dimensional Examples (`Examples.lean`)**:
   - Commutative triassociative algebras (`RotaBaxter.ComTriAlgebra R A`, built over `RotaBaxter.PermAlgebra R A`) and Loday–Ronco tri-dendriform algebras (`TridendriformAlgebra R B`) with associative total product $x \circ y = x \prec y + x \succ y + x \cdot y$.
   - The coordinatewise signed-idempotent family `Papers.arxiv_2512_19322.signedCoord` on `ι → R` and its specializations to the $1$-dimensional example `Papers.arxiv_2512_19322.oneDimExample` (Example 3, lines 171–177) and $2$-dimensional example `Papers.arxiv_2512_19322.twoDimExample` (Example 4, lines 179–196), complete with `Module.Basis` structures, `Module.finrank` formulas, all basis multiplication tables, and `[Nontrivial R]` non-degeneracy proofs.
2. **Section III — Associative Tensor Product $A \otimes_R B$ and Tensor Bimodule (`TensorEnvelope.lean`)**:
   - **Theorem 5** (lines 199–352): For any commutative triassociative $R$-algebra $(A, \ast, \bullet)$ and tri-dendriform $R$-algebra $(B, \prec, \succ, \cdot)$, the $R$-bilinear product
     $$(a_1 \otimes b_1) \cdot (a_2 \otimes b_2) = (a_1 \ast a_2) \otimes (b_1 \prec b_2) + (a_2 \ast a_1) \otimes (b_1 \succ b_2) + (a_1 \bullet a_2) \otimes (b_1 \cdot b_2)$$
     is associative (`Papers.arxiv_2512_19322.tensorEnvelopeMul_tmul_assoc`, `Papers.arxiv_2512_19322.tensorEnvelopeMul_assoc`), equipping `Papers.arxiv_2512_19322.TensorEnvelope C T` with `NonUnitalSemiring` and `NonUnitalRing` instances.
   - For any $21$-identity tri-dendriform $B$-bimodule `M : Bimodule T N` (`TriDendriformBimodule.lean`), $A \otimes_R N$ carries an associative `TensorEnvelope C T`-bimodule structure `Papers.arxiv_2512_19322.tensorBimodule C M` deduced via the split-null extension `M.splitExtension`.
3. **Section III — Cochain-Complex Embedding $\Psi$, Square-Zero Law, and Cohomology Map (`TriDendriformCoboundary.lean`, `TriDendriformCoboundaryCases.lean`, `CochainEmbedding.lean`, `CohomologySequence.lean`)**:
   - **Theorem 6** (lines 354–1044): Explicit construction of the Loday–Ronco tri-dendriform coboundary $\delta_{\mathrm{tri}}^n$ (`Papers.arxiv_2512_19322.coboundary`) and the combinatorial subset-monomial cochain map $\Psi^n : C^n_{\mathrm{tri}}(B, N) \to_R C^n_{\mathrm{Hoch}}(A \otimes_R B, A \otimes_R N)$ (`Papers.arxiv_2512_19322.cochainEmbed`), proving:
     - Differential intertwining $\delta_{\mathrm{HH}}^n(\Psi^n g) = \Psi^{n+1}(\delta_{\mathrm{tri}}^n g)$ (`Papers.arxiv_2512_19322.hochschildCoboundary_cochainEmbed`) across all boundary and interior contractions, plus all degree-$1$, degree-$2$, and general-$n$ subset specializations;
     - Injectivity of $\Psi^n$ on `RotaBaxter.FreeComTriAlgebra R X` without module-flatness hypotheses whenever `Fin n ↪ X` (`Papers.arxiv_2512_19322.cochainEmbed_free_injective_of_embedding`) or `[Nonempty X]` (`Papers.arxiv_2512_19322.cochainEmbed_free_injective`, via dyadic $\bullet$-powers of a single generator);
     - Square-zero identity $\delta_{\mathrm{tri}}^{n+1} \circ \delta_{\mathrm{tri}}^n = 0$ (`Papers.arxiv_2512_19322.coboundary_coboundary`), assembling the categorical complex `Papers.arxiv_2512_19322.triCochainComplex M` and cohomology `Papers.arxiv_2512_19322.triCohomology M n`;
     - Categorical cochain-complex monomorphism `Papers.arxiv_2512_19322.cochainEmbedComplexHom` (`instMonoFreeCochainEmbedComplexHom`) and induced cohomology morphism `Papers.arxiv_2512_19322.cochainEmbedCohomologyMap` mapping tri-dendriform cocycle classes to Hochschild cocycle classes (`Papers.arxiv_2512_19322.cochainEmbedCohomologyMap_triCohomologyMk`).
4. **Section III — Quotient Complex and Long Exact Sequence in Cohomology (`CohomologySequence.lean`)**:
   - **Corollary 7** (lines 1045–1064): Construction of the quotient cochain complex $Q^\bullet = C^\bullet_{\mathrm{Hoch}}(A \otimes_R B, A \otimes_R N) / \mathrm{im}\,\Psi^\bullet$ (`Papers.arxiv_2512_19322.quotientCochainComplex`), proof that $0 \to C^\bullet_{\mathrm{tri}}(B, N) \to C^\bullet_{\mathrm{Hoch}}(A \otimes_R B, A \otimes_R N) \to Q^\bullet \to 0$ is short exact in `CochainComplex (ModuleCat R) ℕ` (`Papers.arxiv_2512_19322.freeCochainShortComplex_shortExact`), connecting homomorphisms $\delta^n : H^n(Q^\bullet) \to H^{n+1}_{\mathrm{tri}}(B, N)$ (`Papers.arxiv_2512_19322.freeConnectingCohomologyMap`), and exactness at every joint of the long exact cohomology sequence (`freeCochainShortComplex_homology_exact₁`, `freeCochainShortComplex_homology_exact₂`, `freeCochainShortComplex_homology_exact₃`, `freeCochainShortComplex_composableArrows₅_exact`).
5. **Section III — Vanishing of $H^2_{\mathrm{tri}}(B, B)$ for the $1$-Dimensional Example (`SecondCohomologyExample.lean`)**:
   - **Example 8** (lines 1065–1278): Over any commutative ring $R$, for $A = \mathrm{FreeComTriAlgebra}\,R\,(\mathrm{Fin}\,3)$ and $B = \mathrm{oneDimExample}\,R$, evaluating $\delta_{\mathrm{HH}}^2(\Psi^2 g)(x_1 \otimes e, x_2 \otimes e, x_3 \otimes e)$ gives
     $$(\beta + \gamma)(x_1 \ast x_2 \ast x_3) \otimes e - (\alpha + \gamma)(x_3 \ast x_2 \ast x_1) \otimes e + (\alpha - \beta)((x_1 \bullet x_3) \ast x_2) \otimes e$$
     (`Papers.arxiv_2512_19322.hochschildCoboundary_two_cochainEmbed_oneDimExample_basis`), characterizing $2$-cocycles by $\alpha = \beta = -\gamma$ (`Papers.arxiv_2512_19322.mem_triCocycles_two_oneDimExample_iff`); comparing with $\delta_{\mathrm{HH}}^1(\Psi^1 f_\lambda)$ and applying injectivity of $\Psi^2$ yields $Z^2_{\mathrm{tri}}(B, B) = B^2_{\mathrm{tri}}(B, B) \simeq_R R$ (`triCoboundaries_two_oneDimExample_eq_triCocycles`, `triCocyclesTwoOneDimExampleEquiv`) and $H^2_{\mathrm{tri}}(B, B) = 0$ (`Papers.arxiv_2512_19322.isZero_triCohomology_two_oneDimExample`).

## Module Layout

### Shared Foundation Modules (`PaperLib/RingTheory/RotaBaxter/`)
- `PaperLib/RingTheory/RotaBaxter/PermAlgebra.lean`: Chapoton Perm operations, Perm algebras, morphisms, and non-commutative product witnesses.
- `PaperLib/RingTheory/RotaBaxter/ComTriAlgebra.lean`: Loday–Vallette commutative triassociative (`ComTriAs`) algebras, morphisms, and derived cross-identities.
- `PaperLib/RingTheory/RotaBaxter/SubsetMonomial.lean`: Unordered head-and-tail multiset evaluation, multilinear subset monomials $P_C(I)$, and boundary/contraction identities.
- `PaperLib/RingTheory/RotaBaxter/FreeComTri.lean`: Normal-form monomials `ComTriMonomial X`, free commutative triassociative algebras `FreeComTriAlgebra R X`, universal lift, and basis separation of subset monomials.
- `PaperLib/RingTheory/RotaBaxter/BimoduleHochschild.lean`: Non-unital associative bimodule Hochschild cofaces, coboundary, cocycles, coboundaries, and categorical complex/cohomology in `ModuleCat R`.

### Paper Modules (`Papers/arxiv_2512_19322/`)
- `Papers/arxiv_2512_19322.lean`: Top-level umbrella re-exporting all modules of the paper.
- `Papers/arxiv_2512_19322/Examples.lean`: Section II `signedCoord` family and Examples 3 & 4 (`oneDimExample`, `twoDimExample`).
- `Papers/arxiv_2512_19322/TriDendriformBimodule.lean`: $21$-identity tri-dendriform bimodules, split-null extension, and cochain spaces `Cochain R B N n`.
- `Papers/arxiv_2512_19322/TriDendriformCoboundary.lean`: Loday–Ronco tri-dendriform coboundary operator `coboundary` and degree-$0$/$1$ formulas.
- `Papers/arxiv_2512_19322/TriDendriformCoboundaryCases.lean`: Degree-$2$ and general-degree subset specializations of `coboundary` and $\mathbb{Q}$-counterexamples for `## Formalization Notes`.
- `Papers/arxiv_2512_19322/TensorEnvelope.lean`: Section III Theorem 5 associative tensor product `TensorEnvelope C T` and `tensorBimodule C M`.
- `Papers/arxiv_2512_19322/CochainEmbedding.lean`: Section III Theorem 6 cochain map `cochainEmbed`, differential intertwining, injectivity on free algebras, $\delta_{\mathrm{tri}}^2 = 0$, and `triCochainComplex`.
- `Papers/arxiv_2512_19322/CohomologySequence.lean`: Section III Theorem 6 cohomology map and Corollary 7 quotient complex `quotientCochainComplex` and long exact sequence.
- `Papers/arxiv_2512_19322/SecondCohomologyExample.lean`: Section III Example 8 computation of $H^2_{\mathrm{tri}}(B, B) = 0$ on `oneDimExample R`.
