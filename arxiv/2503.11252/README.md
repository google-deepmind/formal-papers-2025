# Constrained Polynomial Roots and a Modulated Approach to Schur Stability (`arXiv:2503.11252v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ziyad AlSharawi, Jose S. Cánovas, and Sadok Kallel, *"Constrained polynomial roots and a modulated approach to Schur stability"* (`arXiv:2503.11252v1`, compiled source `RevisedV4.tex`).

## Formalization Notes

Statement discrepancies noted while formalizing `RevisedV4.tex` (`arXiv:2503.11252v1`: Ziyad AlSharawi, Jose S. Cánovas, and Sadok Kallel, *"Constrained polynomial roots and a modulated approach to Schur stability"*). Every item below is accompanied by a compiling counterexample witness proved under standard Lean axioms in `Papers/arxiv_2503_11252/Errata.lean`.

### 1. Omitted Continuity Hypothesis in Mixed-Monotone Global Attraction

- **Source location (`arXiv:2503.11252v1`, `RevisedV4.tex`)**: Section 3, Theorem 3.3 (lines 371–377).
- **Note**: Theorem 3.3 states that if $F : \mathbb{R}^k \to \mathbb{R}$ is $\tau$-monotone, has a unique fixed point and no pseudo-fixed points, and admits for every initial vector $X_0 \in \mathbb{R}^k$ a box corner $P_\tau(x, y)$ ($x \le y$, $P_\tau \le_\tau X_0 \le_\tau P_\tau^t$) with $x < F(P_\tau)$ and $F(P_\tau^t) < y$, then the fixed point is a global attractor — omitting continuity of $F$ (which is assumed in the cited Corollary 2.12 of AlSharawi–Cánovas–Kallel 2023).
- **Counterexample witness**: `Papers.arxiv_2503_11252.discontinuousStepScalar` and `Papers.arxiv_2503_11252.discontinuousStepMap` (`Papers/arxiv_2503_11252/Errata.lean`) define, for every $k \ge 1$, the discontinuous non-decreasing map depending on $u_0$ via $f(u) = (u - 1/2)/2$ for $u < -1/2$, $0$ for $-1/2 \le u \le 1/2$, and $(u + 1/2)/2$ for $u > 1/2$. `discontinuousStepMap_counterexample` proves that all written hypotheses of Theorem 3.3 hold for $\tau = (1, \dots, 1)$ with unique fixed point $\bar{x} = 0$, yet the orbit from $(-1, \dots, -1)$ remains strictly below $-1/2$ for all $n$ and fails to converge to $0$.
- **Formalization**: `isGlobalAttractor_of_tauMonotone_box` (`Papers/arxiv_2503_11252/Embedding.lean`) adds `Continuous F` explicitly.

### 2. Non-Strict Linear Feasibility and Opposite-Sign Branch

- **Source location (`arXiv:2503.11252v1`, `RevisedV4.tex`)**: Section 4, Display `(I)` (Eq. (4.7), lines 576–580) and Lemma 4.2 (lines 584–591).
- **Discrepancies**:
  1. System `(I)` is written with non-strict inequalities $x \le s x + t y$ and $t x + s y \le y$ under $x \le y$, which are always solved by $(x, y) = (0, 0)$ for arbitrary $(s, t) \in \mathbb{R}^2$ and, even with $x < y$, by $(-1, 1)$ at $(s, t) = (0, -1)$ (violating $t > -1$) and $(s, t) = (1, 0)$ (violating $s < 1$).
  2. Even with strict inequalities $x < s x + t y$ and $t x + s y < y$ (Eq. (3.5)), item (iii) imposes $s t < 0$ without specifying $s > 0 > t$: in the opposite sign branch $s < 0 < t$, $(s, t) = (-2, 2)$ satisfies $s t = -4 < 0$ and admits strict solutions $(x, y) = (-M, M)$ for every $M > 0$ despite $|s| + |t| = 4 \not< 1$.
- **Counterexample witnesses**: `Papers.arxiv_2503_11252.nonstrictFeasiblePair_zero_zero`, `nonstrictFeasiblePair_zero_neg_one`, `nonstrictFeasiblePair_one_zero`, and `strictFeasible_neg_two_two_counterexample` (`Papers/arxiv_2503_11252/Errata.lean`).
- **Formalization**: `StrictFeasiblePair` and `exists_strictFeasiblePair_iff` (`Papers/arxiv_2503_11252/Embedding.lean`) use the strict inequalities `x < s * x + t * y` and `t * x + s * y < y` (with `(0 ≤ s ∧ t ≤ 0)` / `(0 < s ∧ t < 0)` for item (iii), noting the general master equivalence `s - t < 1` under `0 ≤ s` and `t ≤ 0`).

### 3. Coordinate Transposition and Boundary Points in Degree-Two Root Strata

- **Source location (`arXiv:2503.11252v1`, `RevisedV4.tex`)**: Section 2, Example 2.5 (lines 300–316).
- **Discrepancies**:
  1. Matching $(-\alpha_1 - \alpha_2, \alpha_1 \alpha_2 - \beta_1 \beta_2)$ in Eq. (2.5) against $p(z) = z^2 + a_1 z + a_0$ writes $(a_0, a_1)$ in place of $(a_1, a_0)$ throughout the explicit formulas for $C_{0,1}$ and $C_{2,0}$, giving $a_0^2 / 4 < a_1 < 1$ and $|a_0| - 1 \le a_1 \le a_0^2 / 4$ rather than $a_1^2 / 4 < a_0 < 1$ and $|a_1| - 1 < a_0 \le a_1^2 / 4$ ($a_0 < 1$).
  2. Writing the lower bound of $C_{2,0}$ non-strictly (`|a_1| - 1 ≤ a_0`) admits boundary polynomials with roots on $|z| = 1$, and omitting the upper cap $a_0 < 1$ admits unbounded points with $|a_1| > 2$.
- **Counterexample witnesses**: `Papers.arxiv_2503_11252.sadokSwapped_ineq_and_notMem_coeffLocus` (`(3/2, 3/4)` satisfies `(3/2)^2 / 4 < 3/4 < 1` while $z^2 + \frac{3}{4}z + \frac{3}{2}$ has roots of modulus $\sqrt{3/2} > 1$), `sadokBoundary_counterexample` (`(-1, 0)` and `(0, -1)` have root $z = 1 \notin \mathbb{D}$), and `unboundedTailC20_notMem_coeffLocus` (`(7/2, 4)` in `Papers/arxiv_2503_11252/AlgebraicExamples.lean`).
- **Formalization**: `c01Stratum`, `c20Stratum`, and `coeffLocus_two_openUnitDisk_eq_c01Stratum_union_c20Stratum` (`Papers/arxiv_2503_11252/AlgebraicExamples.lean`) formalize the exact partition in $(a_0, a_1)$ coordinates with strict lower bound and $a_0 < 1$.

### 4. Cournot Oligopoly Competitor Sum Typo

- **Source location (`arXiv:2503.11252v1`, `RevisedV4.tex`)**: Section 6, Example 6.2 (Eqs. (6.2)–(6.3), lines 937 and 941).
- **Note**: The inner competitor interaction sum is printed as $\sum_{j=1}^N (x_n^j - x_n^i)$ (resp. $\sum_{j=1}^N (x_{n-k}^j - x_{n-k}^i)$), which vanishes identically at every symmetric vector $x^1 = \dots = x^N = \bar{x}$ and fails to keep the interior Cournot equilibrium $\bar{x} = (a - c_0)/(b(N + 1))$ as a fixed point for $N \ge 2$, $\lambda > 0$ (whereas Cánovas's delayed Cournot model sums competitor outputs $\sum_{j \ne i} x^j_{n-k}$).
- **Counterexample witness**: `Papers.arxiv_2503_11252.cournotLiteralMap_not_fixedPt_equilibrium` (`Papers/arxiv_2503_11252/Errata.lean`) proves that for every $N \ge 2$, $k \ge 0$, $\lambda > 0$, $b \ne 0$, and positive equilibrium level $\bar{x} > 0$, `cournotLiteralMap` does not fix `fun _ _ ↦ xbar`.
- **Formalization**: `cournotDelayedMap` and `cournotDelayedMap_fixedPt` (`Papers/arxiv_2503_11252/Applications.lean`) use $\sum_{j \ne i} x^j_{n-k}$, matching the Jacobian `cournotJacobian` and characteristic polynomials $p_1, p_2, p_3$.

### 5. Ricker Jacobian Off-Diagonal Sign, Cubic Linear Factor, and Delimiter Typo

- **Source location (`arXiv:2503.11252v1`, `RevisedV4.tex`)**: Section 6, Example 6.3 (lines 1022–1030, line 1041, and line 1047).
- **Discrepancies**:
  1. The displayed Jacobian matrix $J$ (lines 1022–1030) writes $+t a_{ji}$ on off-diagonal entries instead of $-t a_{ji}$, whereas the proof on line 1036 writes $J = I - t A$ and relies on $J V = (1 - r) V$.
  2. Line 1041 writes $(x - r + 1)$ (missing a closing parenthesis) instead of $(x - (1 - r)) = (x + r - 1)$ for the eigenvalue $\lambda_1 = 1 - r$.
  3. Line 1047 omits the closing vertical bar in $|(r + 2 - 3t)^2 - (1 + (a - 3)t + bt^2)| + |r + 2 - 3t|\,|1 + (a - 3)t + bt^2| < 1$.
- **Counterexample witnesses**: `Papers.arxiv_2503_11252.rickerLiteralJacobian_counterexample` (showing that for $N = 2$, $t = 1$, $r = 2$, and $A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, `rickerLiteralJacobian 1 A` does not satisfy $J V = (1 - r) V$) and `rickerLiteralCubicFactor_counterexample` (showing $(X - r + 1)$ fails to vanish at $1 - r = -1$ when $r = 2$).
- **Formalization**: `hasFDerivAt_rickerCompetitionMap`, `rickerJacobian_eigenvector_and_isRoot`, `charpoly_rickerJacobian_three`, and `isDiscreteLocallyAsymptoticallyStable_rickerCompetitionMap_three` (`Papers/arxiv_2503_11252/RickerApplications.lean`) use $J = I - t A$, $(X - (1 - r))$, and the closed absolute value in Proposition 6.5 (ii).

### 6. Degree-Zero Index Offset in the Semialgebraic Taylor Filtration

- **Source location (`arXiv:2503.11252v1`, `RevisedV4.tex`)**: Section 7, Definition 7.1 and lines 1143–1149.
- **Note**: Definition 7.1 requires $F_k$ to be defined by polynomials of degree at most $k$, while lines 1148–1154 define $F_0 = S_0 = \{a \in \mathbb{R}^n \mid \|p_a\|_1 < 2\}$ (and successively $F_k = \bigcup_{m \le k} S_m$). Every real polynomial of total degree $\le 0$ is constant, so the degree-$\le 0$ set algebra contains only $\emptyset$ and $\mathbb{R}^n$, whereas $F_0$ is defined by degree-$1$ linear inequalities and is nontrivial whenever $n \ge 1$. Each $F_k$ is genuinely defined by polynomials of total degree at most $k + 1$.
- **Counterexample witness**: `Papers.arxiv_2503_11252.l1Stratum_not_isBoundedDegreeSemialgebraic_zero` (`Papers/arxiv_2503_11252/Errata.lean`) proves that for every $n \ge 1$, $F_0$ is neither $\emptyset$ nor $\mathbb{R}^n$ and therefore `¬ IsBoundedDegreeSemialgebraic n 0 F₀`.
- **Formalization**: `isBoundedDegreeSemialgebraic_l1Stratum` and `isBoundedDegreeSemialgebraic_taylorFiltration` (`Papers/arxiv_2503_11252/Stratification.lean`) prove bounded-degree semialgebraicity of total degree $\le k + 1$ for every $n, k \ge 0$, alongside `iUnion_taylorFiltration_eq_coeffLocus` ($\bigcup_{k \in \mathbb{N}} F_k = \mathcal{C}_n(\mathbb{D})$).

## Source & Attribution

- **Title**: *Constrained polynomial roots and a modulated approach to Schur stability*
- **Author(s)**: Ziyad AlSharawi, Jose S. Cánovas, Sadok Kallel
- **Copyright**: Copyright © 2025 Ziyad AlSharawi, Jose S. Cánovas, Sadok Kallel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11252 (`arXiv:2503.11252v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, and examples across Sections 1–7 of `RevisedV4.tex` (`arXiv:2503.11252v1`), together with counterexample witnesses for six statement discrepancies and a proof of the Section 7 exhaustion question ($\bigcup_{k \in \mathbb{N}} F_k = \mathcal{C}_n(\mathbb{D})$), are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Auxiliary figures, Jury's Table 2 benchmark comparison rows, and purely discursive conclusion prose are non-theorem explanatory artifacts and are outside theorem scope (though the Table 3 iterates and polynomial Jury conditions in Example 6.1 are proved formally).

## Module Map

- `Papers/arxiv_2503_11252.lean` — Root umbrella importing and exporting all modules below.
- `Papers/arxiv_2503_11252/Defs.lean` — Core carriers (`openUnitDisk`, `hurwitzHalfPlane`, `IsSchurStablePoly`, `polyL1Norm`), root/coefficient loci (`realRootLocus`, `coeffLocus`), mixed-monotonicity orderings (`LeTau`, `IsTauMonotone`, `pTau`, `pTauDual`, `IsPseudoFixedPt`), and Schur stability equivalences via companion matrices (`Matrix.companion`) and linear difference equations (`isGlobalAttractor_linearDiffMap_zero_iff`).
- `Papers/arxiv_2503_11252/AlgebraicTheory.lean` — Section 2: signed elementary symmetric polynomials (`signedEsymm`), symmetric-power chart commuting identity (`image_coeffEquiv_comp_ofFn_realRootLocus`), conjugate-involution decomposition (`setOf_coeff_prod_im_eq_zero_eq_iUnion_conjInvolutionStratum`), and Tarski–Seidenberg semialgebraicity (`isComplexTupleSemialgebraic_realRootLocus`, `isSemialgebraic_coeffLocus`).
- `Papers/arxiv_2503_11252/AlgebraicExamples.lean` — Section 2 examples: semialgebraicity of Hurwitz and Schur loci, Jury's degree-two triangle (`coeffLocus_two_openUnitDisk_eq`), Farebrother's cubic characterization (`coeffLocus_three_openUnitDisk_eq`), and the disjoint degree-two partition $C_{0,1} \cup C_{2,0}$.
- `Papers/arxiv_2503_11252/Embedding.lean` — Section 3 and Lemma 4.2: order API for `LeTau`, planar south-east/north-east equivalences, box-squeezing global attraction theorem (`isGlobalAttractor_of_tauMonotone_box`) via the monotone embedded system (`embeddedSystem`), and strict $2 \times 2$ feasible-pair lemmas.
- `Papers/arxiv_2503_11252/DegreeTwo.lean` — Section 4: degree-two linear system quadrant analysis (`isGlobalAttractor_degTwoMap_case1`–`case4`), $\ell_1$-stability (`isSchurStablePoly_degTwoPoly_of_abs_add_lt_one`), exact necessary-and-sufficient characterization for $\beta \le 0$, one-step delay expansion (Eq. (4.11)), coupled recurrence sequences `degTwoSeqS`/`degTwoSeqT`, $S_0 \subseteq S_j$, non-inclusions $S_1 \not\subseteq S_2$ and $S_2 \not\subseteq S_1$, and persistence of boundary pseudo-fixed points.
- `Papers/arxiv_2503_11252/Algorithm.lean` — Section 5: general degree-$n$ $\ell_1$ stability criterion (`isSchurStablePoly_of_monic_of_polyL1Norm_lt_two`), Smithies/Jury necessary conditions, exact $\ell_1$ orthants (negative, sign-alternating, and degree-$3$ with $a_1 < 0, a_2 a_0 > 0$), companion-power iterates (`iterCoeffs`, `iterPoly`), multi-step $\ell_1$ criterion (`isSchurStablePoly_of_iterCoeffs_sum_lt_one`), first-nonzero single-step expansion (`firstStepCoeffs`), and arbitrary-variable substitution (`substAtVarCoeffs`).
- `Papers/arxiv_2503_11252/Applications.lean` — Section 6 (Examples 6.1–6.2): quintic benchmark `exampleOnePoly` (real root in $(0, 1)$, Jury conditions, Table 3 iterates, and 5-step Schur stability), delayed $N$-firm Cournot oligopoly map (`cournotDelayedMap`), Jacobian characteristic-polynomial factorizations for $N = 2, 3$, and closed-form $k$-step Schur stability for $p_1, p_2, p_3$.
- `Papers/arxiv_2503_11252/RickerApplications.lean` — Section 6 (Examples 6.2–6.3): Fréchet differentiability (`hasFDerivAt_cournotDelayedMap`, `hasFDerivAt_rickerCompetitionMap`), coexistence uniqueness (`rickerCompetitionMap_coexistence_unique`), and local asymptotic stability for the delayed Cournot model ($N = 2, 3$) and $3$-species Ricker competition model (`charpoly_rickerJacobian_three`, `isDiscreteLocallyAsymptoticallyStable_rickerCompetitionMap_three`).
- `Papers/arxiv_2503_11252/Stratification.lean` — Section 7: bounded-degree semialgebraic closure API, non-uniqueness example (`square_lt_one_eq_Ioo_fin_one`), multivariate polynomial representation `iterCoeffMvPoly` of total degree $\le k + 1$, bounded-degree semialgebraicity of `l1Stratum` and `taylorFiltration`, degree-two formulas for $S_0, S_1, S_2$, and exhaustion $\bigcup_{k \in \mathbb{N}} F_k = \mathcal{C}_n(\mathbb{D})$ (`iUnion_taylorFiltration_eq_coeffLocus`).
- `Papers/arxiv_2503_11252/Errata.lean` — Compiling counterexamples for all mathematical statement discrepancies identified in `## Formalization Notes`.

## Verification

Verified under Lean `v4.36.0` via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2503_11252`
- `lake exe axioms --module Papers.arxiv_2503_11252`
