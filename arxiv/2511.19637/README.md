# Extending Douglas–Rachford Splitting for Convex Optimization (`arXiv:2511.19637v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Extending Douglas–Rachford Splitting for Convex Optimization"* by Max
Nilsson, Anton Åkerman, and Pontus Giselsson (`arXiv:2511.19637v2`, 2025-12-12).

## Formalization Notes

Source paper: Max Nilsson, Anton Åkerman, and Pontus Giselsson, *"Extending Douglas–Rachford
Splitting for Convex Optimization"*, `arXiv:2511.19637v2` (2025-12-12),
https://arxiv.org/abs/2511.19637.

### 1. Fact 7.1(iii) & Conic Trichotomy — $\dim \mathcal{H} \ge 2$

- **Source location**: `sections/7_Operator_Interpretation.tex`, lines 7–16, Fact 7.1(iii), and
  lines 82–95 (three-way conic trichotomy, cases (ii)–(iii)) in the `v1` preprint (commented
  out in `main.tex` of `arXiv:2511.19637v2`).
- **Statement in source**: Under the standing assumption $\dim \mathcal{H} \ge 1$
  (`sections/2_Preliminaries.tex`, line 39), Fact 7.1(iii) states that for $\lambda_1, \lambda_2
  \ge 0$, if $\lambda_1 \lambda_2 > 1$, then there exist a $\lambda_1$-conic operator
  $\widetilde{R}_1 : \mathcal{H} \to \mathcal{H}$ and a $\lambda_2$-conic operator
  $\widetilde{R}_2 : \mathcal{H} \to \mathcal{H}$ whose composition $\widetilde{R}_2
  \widetilde{R}_1$ is not conic (citing Giselsson and Moursi, *Fixed Point Theory Algorithms Sci.
  Eng.* 2021:25, Proposition 4.5, which assumes $\dim \mathcal{H} \ge 2$). Applying Fact 7.1(iii),
  lines 82–95 further assert that whenever $\alpha < \beta$ or $\beta < \alpha$, there exist
  $(A, B) \in \mathcal{A} \times \mathcal{A}$ such that $R_B^{\beta, \alpha} R_A^{\alpha, \beta}$
  is not conic.
- **One-dimensional discrepancy**: When $\mathcal{H} = \mathbb{R}$ ($\dim \mathcal{H} = 1$), the
  parameters $(\lambda_1, \lambda_2) \in \{(2/3, 2), (2, 2/3)\}$ satisfy $\lambda_1, \lambda_2 \ge
  0$ and $\lambda_1 \lambda_2 = 4/3 > 1$, yet every $(2/3)$-conic map $R: \mathbb{R} \to
  \mathbb{R}$ satisfies $-\frac{1}{3}(a - b) \le R(a) - R(b) \le a - b$ for $b \le a$, and every
  $2$-conic map $R : \mathbb{R} \to \mathbb{R}$ satisfies $-3(u - v) \le R(u) - R(v) \le u - v$ for
  $v \le u$. In both orders, $-3(a - b) \le R_2(R_1(a)) - R_2(R_1(b)) \le a - b$ for all $b \le a$,
  so $\frac{1}{2}(R_2 \circ R_1 + \mathrm{Id})$ is $1$-Lipschitz and $R_2 \circ R_1$ is $2$-conic
  for every choice of $R_1$ and $R_2$. Taking $(\alpha, \beta) = (1, 3)$ and $(\alpha, \beta) =
  (3, 1)$ gives $\lambda_{1,3} = 2$ and $\lambda_{3,1} = 2/3$, so for all $(A, B) \in \mathcal{A}
  \times \mathcal{A}$ on $\mathbb{R}$, both $R_B^{3,1} \circ R_A^{1,3}$ and $R_B^{1,3} \circ
  R_A^{3,1}$ are $2$-conic (contradicting cases (ii) and (iii) of the trichotomy in 1D).
- **Formalization**:
  - One-dimensional counterexamples on $\mathcal{H} = \mathbb{R}$:
    `Papers.arxiv_2511_19637.isConic_two_comp_of_isConic_two_thirds_and_two`,
    `Papers.arxiv_2511_19637.isConic_two_comp_of_isConic_two_and_two_thirds`,
    `Papers.arxiv_2511_19637.not_fact_conic_composition_dim_one`, and
    `Papers.arxiv_2511_19637.not_three_way_conic_trichotomy_dim_one` in
    `Papers/arxiv_2511_19637/ConicComposition.lean`.
  - Repaired supercritical non-conic composition and trichotomy theorems under
    $(2 : \mathrm{Cardinal}) \le \mathrm{Module.rank}\,\mathbb{R}\,H$:
    `Papers.arxiv_2511_19637.exists_isConic_comp_not_isConic` and
    `Papers.arxiv_2511_19637.three_way_conic_trichotomy` in
    `Papers/arxiv_2511_19637/ConicComposition.lean`.

### 2. Algorithm 3 — $y$-Subproblem Evaluation at $\theta x^{k+1}$

- **Source location**: `sections/6_ADMM_and_CP.tex`, line 71, Algorithm 3, in `arXiv:2511.19637v2`.
- **Statement in source**: Line 71 writes the $y$-update literally using the augmented Lagrangian
  evaluated at $\theta x^{k+1}$:
  $$y^{k+1} \in \mathrm{Argmin}_{y \in \mathbb{R}^q}\, L_\alpha(\theta x^{k+1}, y, u^k)
    = \mathrm{Argmin}_{y \in \mathbb{R}^q}\Bigl(f(\theta x^{k+1}) + g(y)
      + \langle u^k, \theta A x^{k+1} + B y - c\rangle
      + \tfrac{\alpha}{2}\|\theta A x^{k+1} + B y - c\|^2\Bigr).$$
  By contrast, the derivation in `sections/6_ADMM_and_CP.tex` (lines 103 and 115) replaces
  $A x^{k+1}$ by $\theta A x^{k+1}$ in the linear/quadratic terms while omitting $f(\theta x^{k+1})$,
  so the intended subproblem is
  $$y^{k+1} \in \mathrm{Argmin}_{y \in \mathbb{R}^q}\Bigl(g(y) + \langle u^k, B y\rangle
    + \tfrac{\alpha}{2}\|\theta A x^{k+1} + B y - c\|^2\Bigr).$$
- **Note**: Under the paper's standing assumptions ($f, g$ closed, proper, convex, and
  solvable dual inclusion), whenever $\theta x^{k+1} \notin \mathrm{dom}\, f$, the literal
  objective $L_\alpha(\theta x^{k+1}, \cdot, u^k)$ evaluates identically to $+\infty$, making
  every $y \in \mathbb{R}^q$ a literal minimizer regardless of $g$ and allowing divergent
  sequences. For instance, on $\mathbb{R}$ with $f = \iota_{\{1\}}$, $g(y) = y^2 / 2$,
  $A = B = \mathrm{id}$, $c = 1$, $\alpha = \beta = 1$, and $\theta = 1/2$, the dual zero set
  contains $0$, yet $x^{k+1} = 1$, $y^{k+1} = k + 1$ satisfies the literal algorithm while failing
  residual convergence.
- **Formalization**:
  - Counterexample satisfying all standing assumptions and dual zero-set solvability:
    `Papers.arxiv_2511_19637.exists_literalExtADMM_vacuous_counterexample` in
    `Papers/arxiv_2511_19637/Applications.lean`.
  - Repaired step predicate matching the derivation and convergence theorems:
    `Papers.arxiv_2511_19637.IsExtADMMNext`, `admm_edr_equivalence`,
    `extendedADMM_convergence`, and `extendedADMM_convergence_finiteDimensional` in
    `Papers/arxiv_2511_19637/Applications.lean` (with
    `isLiteralExtADMMNext_iff_isExtADMMNext_of_ne_top` when $f(\theta x^{k+1}) < +\infty$ and
    `isSimpleExtADMMNext_iff_isExtADMMNext` for $\theta = 1$).
  - Domain-initialization guard: `admm_edr_equivalence`, `extendedADMM_convergence`, and
    `extendedADMM_convergence_finiteDimensional` also require the benign initialization guard
    `hy0 : g (ySeq 0) ≠ ⊤` ($y^0 \in \mathrm{dom}\, g$) so that the initial $x^1$-subproblem at
    $y^0$ does not evaluate identically to $+\infty$.

## Source & Attribution

- **Title**: *Extending Douglas–Rachford Splitting for Convex Optimization*
- **Author(s)**: Max Nilsson, Anton Åkerman, and Pontus Giselsson
- **Copyright**: Copyright © 2025 Max Nilsson, Anton Åkerman, and Pontus Giselsson (retained under
  CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.19637 (`arXiv:2511.19637v2`); arXiv math.OC (2025-12-12)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source version**: `arXiv:2511.19637v2` (together with the conic-composition and 2D
  feasibility material from `sections/7_Operator_Interpretation.tex` in the `v1` preprint, which
  is commented out in `main.tex` of `v2`).
- **Open conjecture**: Conjecture 7.1 (characterizing the unconditional convergence
  region $S(\mathcal{A} \times \partial\mathcal{F})$ when the subdifferential and general maximally
  monotone operators are swapped) is formalized as a `Prop` definition
  (`Papers.arxiv_2511_19637.ReversedMixedUnconditionalConvergenceConjecture`) in
  `Foundations.lean`; no proved theorem assumes it.
- **Statement notes (`## Formalization Notes`)**: Two statement-level notes are
  documented in `## Formalization Notes` with formal counterexamples and amended statements: the dimension
  assumption $\dim \mathcal{H} \ge 2$ in Fact 7.1(iii) and the three-way conic trichotomy
  (`ConicComposition.lean`, from `v1` Section 7), and the omission of $f(\theta x^{k+1})$ in the
  $y$-subproblem of Algorithm 3 (`Applications.lean`).

## Mathematical Overview & Module Mapping

All declarations live in `namespace Papers.arxiv_2511_19637` and are re-exported by the umbrella
module `Papers/arxiv_2511_19637/Umbrella.lean`.

| Paper Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Sections 2, 3, 7 | `Foundations.lean` | Classes $\mathcal{A}$, $\mathcal{F}$, $\partial\mathcal{F}$; subgradient Bregman-type distance $D_f$ and three-/two-point identities (Lemmas 2.1–2.3); Algorithm 1 (`edrStep`, `edrZSeq`, `edrX1Seq`, `edrX2Seq`), fixed-point characterization (Proposition 3.1), unconditional convergence regions $S(\mathcal{C})$, $S^{(1)}$, $S^{(2)}$, and Conjecture 7.1. |
| Section 3 | `RyuCharacterization.lean` | Theorem 3.1: frugal, no-lifting two-resolvent schemes satisfy fixed-point encoding iff equivalent up to nonzero scalar state rescaling to extended Douglas–Rachford (`frugalNoLifting_fixedPointEncoding_tfae`). Theorem 3.2: $S(\mathcal{A} \times \mathcal{A}) = \mathbb{R}_{++}\{(1, 1)\} \times (0, 2)$ for $\dim \mathcal{H} \ge 2$ (`uncondConvRegion_maximalMonotone_eq_ryuMonotoneRegion`). |
| Section 4.1 & Appendix A | `LyapunovIdentities.lean` | Auxiliary subgradients, Lyapunov and residual functionals $V_k^{(i)}, R_k^{(i)}, I_k$ (Lemmas 4.1–4.2), $5 \times 5$ Kronecker quadratic-form identities (`appendix_matrix_lyapunov_identity_one`, `appendix_matrix_lyapunov_identity_two`), and Proposition 4.1 (`lyapunov_equality_S1`, `lyapunov_equality_S2`). |
| Sections 3 & 4.2–4.4 | `LyapunovConvergence.lean` | Proposition 4.2 (summability of $R_k^{(i)}, I_k$, boundedness, convergence of $Q_k^{(i)}$), Proposition 4.3 (weak convergence over $\partial\mathcal{F} \times \mathcal{A}$ on $S^{(1)} \cup S^{(2)}$), Proposition 4.4 (divergence counterexamples outside $S^{(1)} \cup S^{(2)}$), Theorem 3.3 ($S(\partial\mathcal{F} \times \partial\mathcal{F}) = S^{(1)} \cup S^{(2)}$), and Corollary 3.1 ($S(\mathcal{A} \times \mathcal{A}) = S(\partial\mathcal{F} \times \partial\mathcal{F})$ when $\dim \mathcal{H} = 1$). |
| Section 5 | `ErgodicRates.lean` | Primal-dual optimality pairs, Fenchel Lagrangians and primal-dual gaps, Bregman–conjugate identity, ergodic iterates, and $\mathcal{O}(1/K)$ ergodic primal-dual gap convergence (Proposition 5.1; `ergodic_primalDualGap_isBigO_inv`, `tendsto_ergodic_primalDualGap_zero`). |
| Section 6.1 | `Applications.lean` | Extended ADMM: infimal postcomposition, augmented Lagrangians, dual proximal-argmin identity via `proximalOp_fenchelConjugate_comp_neg_adjoint_iff` and `proximalOp_fenchelConjugate_comp_neg_adjoint_iff_of_intrinsicInterior`, reduction `admm_edr_equivalence`, weak and finite-dimensional strong convergence `extendedADMM_convergence`. |
| Section 6.2 | `ChambollePock.lean` | Doubly Relaxed Chambolle–Pock: O'Connor–Vandenberghe operator lifting (`exists_cpLift_factor`, `cp_edr_equivalence`), weak and strong convergence (`doublyRelaxedCP_convergence`), and $2 \times 2$ spectral tightness outside $\rho \le \min(2, 2\theta)$ or $\tau\sigma \le 1/\theta$ (`exists_cpSeq_diverges_outside_bounds`). |
| Section 6.3 | `ParallelSplitting.lean` | Extended Parallel Splitting: product consensus space `ConsensusSpace`, `parallelSplit_eq_edr`, weak and finite-dimensional strong convergence (`extendedParallelSplitting_convergence`, `extendedParallelSplitting_convergence_finiteDimensional`). |
| Section 6.4 | `GeneralizedAlternatingProjections.lean` | Extended Generalized Alternating Projections (Algorithm 6): squared-distance penalty `distSqPenalty`, feasibility equivalence, proximal and relaxed-projection calculus (`proximalOp_distSqPenalty`, `relaxedResolvent_subdifferential_distSqPenalty`), reduction `gapSeq_eq_edrZSeq`, weak and finite-dimensional strong convergence (`extendedGAP_convergence`, `extendedGAP_convergence_finiteDimensional`), and super-reflection witness `exists_nontrivial_extendedGAP_witness`. |
| Section 7 (`v1`) | `ConicComposition.lean` | Conic and averaged operators (`IsConic`), Fact 7.1 (subcritical composition, nonexpansive boundary, supercritical $\dim \ge 2$ counterexamples, and 1D counterexample `not_fact_conic_composition_dim_one`), relaxed-resolvent representation (`extendedDROp_eq_algCompositionOp`), Proposition 7.1 (`three_way_conic_trichotomy`, 1D counterexample `not_three_way_conic_trichotomy_dim_one`), and averagedness characterization (`forall_isMaximalMonotone_exists_isAveraged_extendedDROp_iff`). |
| Section 7 (`v1`) | `FeasibilityExample.lean` | Two-dimensional feasibility problem on intersecting lines: explicit $2 \times 2$ iteration matrix, Friedrichs rate $2/\sqrt{5}$ for $\alpha = \beta$ (`dr_feasIterMatrix_optimal_rate`), optimal $\sigma = 9 - 4\sqrt{5}$ parameter families (`optParams₁`, `optParams₂`), unitary rotation conjugation, limiting spectral radius $< 2/\sqrt{5}$, largest singular value $> 1$, and convergent non-averaged subdifferential witness (`exists_subdifferential_not_isAveraged_extendedDROp`). |
