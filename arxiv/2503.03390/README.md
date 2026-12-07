# Infinity Branches and Asymptotic Analysis of Algebraic Space Curves: New Techniques and Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang, and R. Magdalena-Benedicto,
*Infinity Branches and Asymptotic Analysis of Algebraic Space Curves: New Techniques and
Applications* (`arXiv:2503.03390v1`, 2025).

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, remark, and worked example in
  `SpacialCurves-Method.tex` is formalized inside
  `namespace Papers.arxiv_2503_03390` across the modules under `Papers/arxiv_2503_03390/`.
- All proofs use **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with
  no external axioms or unproved hypotheses.
- Non-mathematical plot figures (`fig11`–`fig13`, `Fig11N`–`Fig32N`, which are visual plots not
  referenced in theorem statements or proofs) are outside the scope of formal proof.
- Several source statements (Theorem 3, Remark 6 item 1, Lemma 1, Corollary 2, and computational
  details in Examples 1, 4, and 5) contain mathematical or algebraic discrepancies as printed in
  `arXiv:2503.03390v1`; each discrepancy is documented in `## Formalization Notes` together with a
  compiling genuine-carrier counterexample and its sharp amended theorem.

## Module Map

- `Papers/arxiv_2503_03390/Defs.lean` — Core definitions and APIs (re-exporting the canonical
  `PaperLib.Topology.Algebra.PlaneInfinityBranch.Basic` carriers under `AlgebraicGeometry`
  together with paper-specific predicates): compatible `N`-th inverse root `invRoot`, Puiseux
  series evaluation and convergence on `TauCeti.puiseuxField ℂ`, `PlaneInfinityBranch`,
  `SpaceInfinityBranch`, ramification index and branch degree (Definition 1, Definition 6), branch
  convergence (Definition 2), approaching curves (Definition 3), projective closure and standard
  infinity points, geometric hyperplane degree `curveDegree`, perfect curves (Definition 4), and
  g-asymptotes (Definition 5).
- `Papers/arxiv_2503_03390/TriangularCore.lean` — Algebraic triangular-system core:
  `triangularPoly`, `lambdaCoeff`, `rhoLead`, `rhoRhs`, amended Lemma 1
  (`lemma_L_final`, `lemma_L_final_extended`, `lemma_L_final_exists`), unique formal quotient and
  triangular solution (`existsUnique_powerSeries_quotient`, `forall_lambdaCoeff_eq_zero_iff`,
  `existsUnique_triangular_solution`), Remark 5 (`remark_R_final_rational_numerator`,
  `remark_R_final_lambda0_invariant`), and Remark 6 item 2 (`remark_R_infpoint3_b0_iff`).
- `Papers/arxiv_2503_03390/PuiseuxEval.lean` — Analytic Puiseux branch evaluation:
  Remark 1, Remark 2 (`remark_R_distance0_iff`, `remark_R_distance0_same_infinityPoint`), conjugate
  branches (`spaceBranchConjugate`, `spaceBranchConjugate_injective`,
  `isSpaceInfinityBranchOf_conjugate`), right-half-plane Lipschitz estimate
  (`branchEval_lipschitz_rightHalfPlane`), and isolated-zeros dichotomy
  (`isSpaceInfinityBranchOf_or_eventually_not_mem`).
- `Papers/arxiv_2503_03390/ParamCurve.lean` — Polynomial parametric curves `paramMap` and
  `paramCurveIdeal`, exact Going-Up affine zero locus (`spaceCurveLocus_paramCurveIdeal`),
  `isAlgebraicSpaceCurve_paramCurveIdeal`, degree upper bound (`curveDegree_paramCurveIdeal_le`),
  reparametrization invariance (`paramCurveIdeal_comp_pow`), properness criteria
  (`isProperParam_paramMap_of_exponent_roots`), affine line degree (`curveDegree_line`),
  Remark 4 item 1 (`remark_R_algoritmo_resultant`), and Remark 7 linear coordinate shear
  (`remark_R_algoritmo2_linear_coord_change`).
- `Papers/arxiv_2503_03390/PuiseuxCovering.lean` — Analytic-to-`PowerSeries` bridge, bounded
  quotient convergence (`isConvergentAtZero_quotient_of_bounded`), finite plane Puiseux covering
  (`exists_puiseux_branches_plane_of_no_vertical_inf`), plane-to-space branch lifting
  (`planeBranch_lift_to_space_with_eval`, `planeBranch_lift_to_space`), and finite space Puiseux
  covering (`exists_puiseux_branches_space`).
- `Papers/arxiv_2503_03390/ApproachingCurves.lean` — General nonmonic Laurent-Puiseux covering for
  arbitrary algebraic space curves, Theorem 1 (`theorem_T_curvas_aprox`), symmetry of approaching
  curves (`curvesApproach_symm`), common infinity point
  (`exists_common_infinityPoint_of_curvesApproach`), Corollary 1 (`corollary_C_approaching_curves`),
  Theorem 2 (`theorem_T_space_projected_branches`, including the explicit rational lift identity
  `r₃(z) = h₁(z, r₂(z)) / h₂(z, r₂(z))`), and Remark 4 item 2
  (`remark_R_algoritmo_no_vertical_plane_inf`).
- `Papers/arxiv_2503_03390/TriangularMethod.lean` — Bridge from valid `x₃`-projections and plane
  infinity branches to the triangular system: `triangular_lift_powerSeries`, repaired Theorem 3
  (`theorem_T_final`, `theorem_T_final_of_ramification_eq_degree`), Remark 6 items 1–3
  (`remark_R_infpoint3_infinityPoint`), Corollary 2 (`corollary_C_final`), and joint-hypothesis
  instantiation on Example 1 (`ex1_triangular_method_instantiation`).
- `Papers/arxiv_2503_03390/Asymptotes.lean` — Degree bounds (`branchRamificationIndex_le_curveDegree`,
  `branchDegree_le_curveDegree`, `branchDegree_le_curveDegree_of_approachesAt`), Remark 3
  (`remark_R_minimal_degree`), perfection of affine lines (`isPerfectCurve_line`), explicit
  g-asymptote construction (equations (3.2) and (3.3), `isProperParam_asymptoteParam`,
  `curveDegree_asymptoteIdeal_eq`, `isPerfectCurve_asymptoteIdeal`, `isGAsymptote_asymptoteIdeal`,
  `exists_gAsymptote`), and the full g-asymptote conclusion for amended Theorem 3
  (`theorem_T_final_isGAsymptote`).
- `Papers/arxiv_2503_03390/Examples.lean` — Formal verification of all five worked examples
  (Examples 1–5).
- `Papers/arxiv_2503_03390/ErrataCounterexamples.lean` — Compiling genuine-carrier counterexample
  for Theorem 3 and Remark 6 item 1 (`ce1Ideal`, `ce1Branch`, `ce1_not_approachesAt_linear`,
  `ce1_triangular_solution_fails`).
- `Papers/arxiv_2503_03390/ErrataExamples.lean` — Compiling counterexamples for Lemma 1,
  Corollary 2, and Examples 1, 4, and 5.

## Formalization Notes

Source manuscript: Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang, and R. Magdalena-Benedicto,
*Infinity Branches and Asymptotic Analysis of Algebraic Space Curves: New Techniques and
Applications* (`arXiv:2503.03390v1`, `SpacialCurves-Method.tex`).

Every entry below records a statement or computational claim in the compiled manuscript that is
not valid under the stated hypotheses under the paper's standing assumptions, together with its compiling
counterexample and sharp amended theorem.

---

### 1. Theorem 3 and Remark 6 (Item 1) — Branch Degree Can Strictly Exceed Projected Branch Degree

- **Location**: `SpacialCurves-Method.tex`, Theorem 3 (lines 851–856) and
  Remark 6 item 1 (line 911).
- **Published statement**: Taking $(t^k, q_2(t))$ to be a plane asymptote of $\mathcal{C}_p$
  obtained from $B_p$ (so $k = \deg(B_p)$), the theorem asserts that the g-asymptote of
  $\mathcal{C}$ has parametrization $(t^k, q_2(t), q_3(t))$ with $\deg(q_3) \le k$ determined by
  $\Lambda_0 = \cdots = \Lambda_k = 0$, and Remark 6 item 1 asserts that the
  degree of the space asymptote is determined by the plane asymptote degree $k$.
- **Details**: Even when $\mathcal{C}$ is an irreducible real algebraic space curve with a valid
  $x_3$-projection and all points at infinity of standard form $(1 : m_2 : m_3 : 0)$, the lifted
  coordinate $r_3(z) = h_1(z, r_2(z)) / h_2(z, r_2(z))$ can multiply a negative fractional power of
  $z$ in $r_2(z)$ (which does not contribute to $\deg(B_p)$) by a positive power of $z$, creating a
  positive fractional power in $r_3(z)$ and causing $\deg(B) > \deg(B_p)$.
- **Counterexample (`Papers/arxiv_2503_03390/ErrataCounterexamples.lean`)**: Consider the
  irreducible space curve $\mathcal{C} = V(x_2^3 - x_1 x_2^2 - 1,\; x_3 - x_1 x_2 + x_2^2)$
  (`ce1Ideal`), which satisfies `ce1_isPrime`, `ce1_isAlgebraicSpaceCurve`,
  `ce1_isValidX3Projection`, and `ce1_hasAllInfinityPointsStandard`. It admits the convergent
  infinity branch `ce1Branch` (`ce1_branch_mem`, with projected plane branch `ce1_toPlane_mem`) with
  $r_2(z) = i z^{-1/2} - \frac{1}{2} z^{-2} + \cdots$ and
  $r_3(z) = i z^{1/2} + \cdots$, for which:
  - $\deg(B_p) = 1$ (`ce1_planeBranchDegree`, with `ce1_truncNonneg_phi2`: $\tilde{r}_2(z) = 0$),
    while $\nu(B_p) = 2$ and $\deg(B) = 2$ (`ce1_branchDegree`, `ce1_phi3_half_coeff`).
  - No parametric curve $(t, q_2(t), q_3(t))$ with $\deg(q_3) \le 1$ approaches `ce1Branch`
    (`ce1_not_approachesAt_linear`).
  - The $k = 1$ triangular system has unique solution $(b_0, b_1) = (0, 0)$, outputting the line
    $(t, 0, 0)$, which does not approach `ce1Branch` (`ce1_triangular_solution_fails`,
    `ce1_triangular_solution_fails_true_coeffs`).
- **Formalization**: Expand $r_2(z)$ at a ramification level $k \in \mathbb{N}^+$ divisible by the
  ramification index $\nu(B_p)$ (in particular $k = \nu(B_p)$, which coincides with $\deg(B_p)$
  whenever $\nu(B_p) = \deg(B_p)$). Proved in `Papers/arxiv_2503_03390/TriangularMethod.lean`
  (`theorem_T_final`, `theorem_T_final_of_ramification_eq_degree`) and upgraded to full
  `IsGAsymptote` perfection in `Papers/arxiv_2503_03390/Asymptotes.lean`
  (`theorem_T_final_isGAsymptote`).

---

### 2. Lemma 1 — Degree Formula $\mu$, $\deg(H_2) = 0$, $n_0$ Bound, and Dependence of $\rho_j$ on $b_0, \ldots, b_{j-1}$

- **Location**: `SpacialCurves-Method.tex`, Lemma 1 statement and proof (lines 799–821).
- **Published statement**:
  1. Line 815 and line 820 state $\mu = (k + n)\deg(H_2) - j_0$ and
     $n_0 = \max\{r,\, (k + j_0)/\deg(H_2) - k\}$.
  2. Line 805 states $\Lambda_j(b_0, \ldots, b_j) = b_j \rho(a_0, \ldots, a_r) - \rho_j(a_0, \ldots, a_{r+j})$,
     omitting the dependence of $\rho_j$ on $b_0, \ldots, b_{j-1}$ (which is noted in the proof on
     line 817).
  3. Requiring only $n \ge r$ (rather than $n \ge j_0$) allows $n < j_0$, in which case the
     truncation $a_0 t^{n+k} + \cdots + a_{n+k}$ drops coefficients of $r_2$ needed for $\Lambda_k$.
- **Details**: Because $F_3 = x_3 H_2 - H_1$ is homogeneous of degree $\deg(H_2) + 1$ and the
  first three arguments carry degree $n + k$ in $t$, the true leading exponent is
  $\mu = (n + k)(\deg(H_2) + 1) - j_0$, not $(n + k)\deg(H_2) - j_0$; moreover $\deg(H_2) = 0$
  (e.g. $h_2 = 1$) causes division by zero in $(k + j_0)/\deg(H_2) - k$.
- **Counterexamples (`Papers/arxiv_2503_03390/ErrataExamples.lean`)**:
  - `errata_L_final_deg_H2_zero`: $H_2 = 1$, $H_1 = x_1$, $k = 1, n = 0, j_0 = 0$ gives
    $\deg(H_2) = 0$ and true polynomial degree $1 \ne (0 + 1) \cdot 0 - 0 = 0$.
  - `errata_L_final_mu_formula_pos_deg`: $H_2 = x_4$, $H_1 = x_1 x_4$ ($\deg(H_2) = 1 > 0$),
    $k = 1, n = 1, j_0 = 1$ gives true polynomial degree $3 \ne (1 + 1) \cdot 1 - 1 = 1$.
  - `errata_L_final_rho_depends_on_b`: $H_2 = x_2$, $H_1 = x_2^2$ shows $\Lambda_1$ depends
    genuinely on $b_0$ ($\Lambda_1(0, 0) = -2 \ne -1 = \Lambda_1(1, 0)$).
  - `errata_L_final_n_lt_j0_truncation`: $H_2 = x_1 x_4$, $H_1 = x_2 x_1^2$ with $d_2 = 2$,
    $k = 2$, $j_0 = 2$, and $n = 1 < j_0$ fails to preserve $\Lambda_2$ against the untruncated
    series (since truncation at $n + k = 3$ drops $a_4$).
- **Formalization**: With $\mu = (n + k)(\deg(H_2) + 1) - j_0$ and $n \ge j_0$ (under the
  vanishing-order condition $\mathrm{ord}(h_1) \ge j_0 = \mathrm{ord}(h_2)$), $\mu \ge k$ holds
  unconditionally for all $\deg(H_2) \ge 0$, and
  $\Lambda_j = b_j \rho(a_0, \ldots, a_{j_0}) - \rho_j(a_0, \ldots, a_{j_0 + j}, b_0, \ldots, b_{j-1})$.
  Proved in `Papers/arxiv_2503_03390/TriangularCore.lean` (`lemma_L_final`,
  `lemma_L_final_extended`, `lemma_L_final_exists`).

---

### 3. Corollary 2 — Indexing and Expansion Typos

- **Location**: `SpacialCurves-Method.tex`, Corollary 2 (lines 928–933).
- **Published statement**:
  1. Line 931 writes $b_0 t^{k+m} + \cdots + b_k t^m + b_{k+1} t^{m-1} + b_{m+k}$, omitting the
     intermediate terms $b_{k+2} t^{m-2} + \cdots + b_{k+m-1} t$ for $m \ge 2$.
  2. Line 932 prints $\Lambda_k(b_0, b_1, \ldots, b_{m+k}) t^{\mu - m - k}$ instead of
     $\Lambda_{m+k}(b_0, b_1, \ldots, b_{m+k}) t^{\mu - m - k}$.
  3. Line 929 omits the dependence of $\rho_j$ on $b_0, \ldots, b_{j-1}$, and the same level
     condition $\nu(B_p) \mid k$ from Entry 1 is required.
- **Counterexamples (`Papers/arxiv_2503_03390/ErrataExamples.lean`)**:
  - `errata_C_final_lambda_index`: at $k = 1, m = 1$, $\Lambda_1 \ne \Lambda_2$.
  - `errata_C_final_missing_term`: at $k = 1, m = 3$, the full expansion includes the nonzero term
    $b_3 t^1$ missing from the printed formula.
- **Formalization**: Proved with the full sum $\sum_{i=0}^{k+m} b_i t^{k+m-i}$, index $j \le k + m$,
  and condition $n \ge j_0 + m$ in `Papers/arxiv_2503_03390/TriangularCore.lean`
  (`lemma_L_final_extended`) and `Papers/arxiv_2503_03390/TriangularMethod.lean`
  (`corollary_C_final`).

---

### 4. Example 1 — Truncation Shift in the $z^{-4}$ Coefficient of $r_{i,3}(z)$

- **Location**: `SpacialCurves-Method.tex`, Example 1 (lines 421–451).
- **Published statement**: Using $h(x_1, x_2) = x_1 x_2 - x_2^2$ on the four plane branches
  $r_{i,2}(z)$ truncated at $z^{-4}$, the paper reports the $z^{-4}$ coefficients of $r_{i,3}(z)$
  as $-1711603/2187$, $-22688/2187$, $-4$, and $-549$.
- **Details**: Multiplying $r_{i,2}(z)$ by $z$ shifts the $z^{-5}$ term of $r_{i,2}(z)$ into the
  $z^{-4}$ term of $r_{i,3}(z) = z r_{i,2}(z) - r_{i,2}(z)^2$. Because the printed $r_{i,2}(z)$
  series are truncated at $z^{-4}$, substituting the truncated polynomials produces the four printed
  numbers, whereas the true exact $z^{-5}$ coefficients of $r_{i,2}(z)$ uniquely determined by
  $f^p(z, r_{i,2}(z)) = 0$ shift the true $z^{-4}$ coefficients of $r_{i,3}(z)$ to
  $-2297014/19683$, $-64946/19683$, $0$, and $120$.
- **Verification (`Papers/arxiv_2503_03390/Examples.lean` and `ErrataExamples.lean`)**:
  - `ex1_branch1_trunc`–`ex1_branch4_trunc` verify that the paper's four printed numbers arise from
    substituting the $z^{-4}$-truncated series into $h$.
  - `errata_ex1_lift_shift` and `errata_ex1_branch1_discrepancy`–`errata_ex1_branch4_discrepancy`
    prove that every formal power series solving `ex1HomogAtInf` with the printed initial terms has
    uniquely forced $z^{-5}$ coefficient and exact $z^{-4}$ lift coefficient strictly unequal to the
    paper's printed value (`ex1_branch1_exact`–`ex1_branch4_exact`).

---

### 5. Example 4 — Branch 1 Solution and Branch 2 Printed $\Lambda_3, \Lambda_4$

- **Location**: `SpacialCurves-Method.tex`, Example 4 (lines 1075–1083).
- **Published statement**:
  1. For Branch 1, the paper prints $\Lambda_0 = b_0 + 1$, $\Lambda_1 = b_1 + 1$, and then states
     "Thus $b_0 = b_1 = 0$, and $\widetilde{\mathcal{Q}}_1(t) = (t, t, 0)$."
  2. For Branch 2, the paper prints $\Lambda_3 = -8 b_1 + 8 b_2$ and
     $\Lambda_4 = -8 b_2 + 8 b_{43} + 4 b_0$ (with a typo `b_43` for `b_4`, and missing terms).
- **Details**:
  1. Solving $\Lambda_0 = b_0 + 1 = 0$ and $\Lambda_1 = b_1 + 1 = 0$ yields $(b_0, b_1) = (-1, -1)$
     (giving $\widetilde{\mathcal{Q}}_1(t) = (t, t, -t - 1)$), whereas $(0, 0)$ gives
     $\Lambda_0 = \Lambda_1 = 1 \ne 0$.
  2. Expanding the numerator of
     $f_3(t^4, t^2 - \frac{1}{2} + t^{-1} + \frac{1}{8} t^{-2}, \sum_{i=0}^4 b_i t^{4-i})$ yields
     the true coefficients $\Lambda_3 = 8 b_3 - 8 b_1 + 8 b_0 + 4$ and
     $\Lambda_4 = 8 b_4 - 8 b_2 + 8 b_1 + 5 b_0 + \frac{1}{2}$ (which indeed yield the paper's stated
     solution $(b_0, b_1, b_2, b_3, b_4) = (-\frac{1}{2}, 0, -\frac{1}{4}, 0, 0)$).
- **Verification (`Papers/arxiv_2503_03390/Examples.lean` and `ErrataExamples.lean`)**:
  - `ex4_branch1_coeffs`, `ex4_branch1_unique`, `ex4_branch1_zero_ne`, and
    `errata_ex4_branch1_discrepancy` establish the unique solution $(-1, -1)$ and refute $(0, 0)$.
  - `ex4_branch2_coeffs`, `ex4_branch2_unique`, and `errata_ex4_branch2_discrepancy` establish the
    exact coefficients $\Lambda_0, \ldots, \Lambda_4$ and prove that the printed formulas for
    $\Lambda_3$ and $\Lambda_4$ disagree with the true coefficients.

---

### 6. Example 5 — Typo `4x_31` in $f_1$

- **Location**: `SpacialCurves-Method.tex`, Example 5 (line 1118).
- **Published statement**: Line 1118 prints
  $f_1(x_1, x_2, x_3) = 2x_1^3 + x_1 x_3^2 + x_3^3 + 4x_{31}$.
- **Details**: Interpreting `4x_31` as $4x_1$ or $4x_3 x_1$ is inconsistent with the paper's
  immediately stated projection $f^p$ and lift polynomial $f_3 = (-x_1^2 + x_2 + 4) x_3 + x_1^3 + x_1 x_2$
  on line 1120; the mathematically intended term is $4x_3$.
- **Verification (`Papers/arxiv_2503_03390/ErrataExamples.lean`)**:
  - `errata_ex5_intended_valid` proves `IsValidX3Projection` holds for $f_1$ with $+4x_3$.
  - `errata_ex5_typo_x1_invalid` and `errata_ex5_typo_x3x1_invalid` prove `¬ IsValidX3Projection`
    when $+4x_3$ is replaced by $+4x_1$ or $+4x_3 x_1$.

## Source & Attribution

- **Title**: *Infinity Branches and Asymptotic Analysis of Algebraic Space Curves: New Techniques and Applications*
- **Author(s)**: Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang, R. Magdalena-Benedicto
- **Copyright**: Copyright © 2025 Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang, R. Magdalena-Benedicto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.03390v1 (`arXiv:2503.03390v1`); arXiv math.AG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
