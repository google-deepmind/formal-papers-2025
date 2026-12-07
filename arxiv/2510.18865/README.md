# New flexible and inexact Golub-Kahan algorithms for inverse problems (`arXiv:2510.18865v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, factorizations, solver equivalences,
inexactness bounds, IRLS majorization theory, and flexible monotonicity results from
**Silvia Gazzola** and **Malena Sabaté Landman**, *"New flexible and inexact Golub-Kahan algorithms
for inverse problems"* (`arXiv:2510.18865v1`, 2025).

All declarations live strictly inside `namespace Papers.arxiv_2510_18865` and are verified under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using shared canonical
carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled paper
(`arXiv:2510.18865v1`, *"New flexible and
inexact Golub-Kahan algorithms for inverse problems"*, Silvia Gazzola and Malena Sabaté Landman),
together with executable Lean 4 counterexamples and sharp amended formulations. All claims below are
verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Preconditioned Golub-Kahan Bidiagonalization Requires $R^{-1}$-Orthonormal $U_{k+1}$

- **Compiled location**: Section 3.1, Eq. (3.5).
- **Note**: The paper obtains the fixed-preconditioner Golub-Kahan bidiagonalization
  relation
  $$A V_k = U_{k+1} B_{k+1,k}, \qquad A^\top R^{-1} U_{k+1} = V_{k+1} B_{k+1}^\top$$
  (with lower bidiagonal $B_{k+1}$) by setting $R_i^{-1} = R^{-1}$ in the flexible factorizations
  Eqs. (2.1) and (2.2). However, Eqs. (2.1) and (2.2)
  normalize the columns of $U_{k+1}$ in the Euclidean inner product ($U_{k+1}^\top U_{k+1} =
  I_{k+1}$), whereas exact bidiagonalization $A^\top R^{-1} U_{k+1} = V_{k+1} M_k^\top$ requires
  $U_{k+1}$ to be $R^{-1}$-orthonormal ($U_{k+1}^\top R^{-1} U_{k+1} = I_{k+1}$, or $R^{-1} = I$).
  Under Euclidean-orthonormal `IsFlexibleGK1` with constant SPD $R^{-1} \neq I$, $T_{k+1}$ need
  not be lower bidiagonal and $M_k$ need not equal $(T_{k+1}^\top)_{k+1,k}$.
- **Formal counterexample and repair** (`Papers/arxiv_2510_18865/ClassicalSolvers.lean`):
  - `exists_isFlexibleGK1_const_spd_ne_transpose_firstCols` constructs an explicit rational/radical
    $2 \times 2$ witness with $A = I_2$, constant SPD diagonal $R^{-1} = \mathrm{diag}(1, 4)$,
    and $\hat{u} = (3, 4)^\top$ satisfying `IsFlexibleGK1`, where $M_1 \neq (T_2^\top)_{2,1}$ and
    no matrix $B$ satisfies `IsPrecondGKBidiag`.
  - `isPrecondGKBidiag_of_isWeightedOrthonormalCols` and `IsFlexibleGK1.isPrecondGKBidiag_one`
    prove that $T_{k+1}^\top$ is lower bidiagonal with $M_k = (T_{k+1}^\top)_{k+1,k}$ and
    `IsPrecondGKBidiag` holds whenever $R^{-1}$ is symmetric and $U_{k+1}$ is $R^{-1}$-orthonormal
    (in particular when $R^{-1} = I$).

---

### 2. Omitted Right-Hand-Side Perturbation in Intermediate DPA and PDA Identities

- **Compiled location**: Section 3.2.1, unnumbered displayed normal
  equations in the DPA and PDA derivations (following Eqs. (3.13) and (3.14)).
- **Note**: In the DPA and PDA derivations, writing $A^\top R_{k+1}^{-1}(A V_k s_k - r_0)
  = 0$ after projecting onto $\mathcal{R}(V_k)$ produces both the left-hand-side perturbation
  $-\widehat{E}_{k+1} = -V_k^\top (\mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} A V_k$ AND the
  right-hand-side perturbation $-V_k^\top (\mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} r_0$:
  $$V_k^\top A^\top R_{k+1}^{-1} r_0 = \beta t_{1,1} e_1 -
    V_k^\top (\mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} r_0.$$
  In general (when $R_1^{-1} \neq R_{k+1}^{-1}$ or $r_0$ lies outside the invariant action),
  $V_k^\top A^\top R_{k+1}^{-1} r_0 \neq \beta t_{1,1} e_1 = V_k^\top A^\top R_1^{-1} r_0$ (a
  fact the paper itself emphasizes in Eq. (3.11) and at the end of the PDA discussion in
  Section 3.2.1). Thus the unperturbed right-hand side $\beta t_{1,1} e_1$ in those two
  intermediate DPA/PDA displayed equations omits the term
  $-V_k^\top (\mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} r_0$.
- **Formal counterexample and repair** (`Papers/arxiv_2510_18865/ClassicalSolvers.lean`):
  - `IsInexactGK.exactNormalEq_sub_eq` proves the exact identity including both left- and right-hand
    perturbation terms, and `IsFlexibleGK1.projectedRHS_eq_initialPrec` confirms $\beta t_{1,1} e_1
    = V_k^\top A^\top R_1^{-1} r_0$.
  - `exists_isInexactGK_rhs_ne_lastPrec` constructs an explicit rational $2 \times 2$ witness with
    diagonal SPD preconditioners $R_1^{-1} = I_2$ and $R_2^{-1} = \mathrm{diag}(1, 2)$ satisfying
    both `IsFlexibleGK1` and `IsInexactGK`, where $V_1^\top A^\top R_2^{-1} r_0 \neq \beta t_{1,1}
    e_1$ and a true solution of $V_1^\top A^\top R_2^{-1}(A V_1 s - r_0) = 0$ does not satisfy those
    unperturbed intermediate displayed equations.

---

### 3. Indefiniteness and Non-Convexity of $\bar{R}_{k+1}^{(S)}$ and $\bar{g}^{(k)}$

- **Compiled location**: Section 3.2.2, opening paragraph and
  discussion following Eq. (3.17), claiming that
  $\bar{g}^{(k)}(x)$ is an iteration-dependent convex functional and that $\|\cdot\|_{\bar{R}_{k+1}^{(S)}}$
  is a norm on $\mathcal{R}(U_{k+1})$.
- **Note**: Even when every $R_i^{-1}$ is diagonal SPD and $(U_{k+1}, V_{k+1}, M_k, T_{k+1})$
  satisfies `IsFlexibleGK1` and `IsFlexibleGK2`, the aggregated matrix $\bar{R}_{k+1}$ is nonsymmetric
  and its symmetric part $\bar{R}_{k+1}^{(S)} = \frac{1}{2}(\bar{R}_{k+1} + \bar{R}_{k+1}^\top)$
  need not be positive semidefinite even when restricted to $\mathcal{R}(U_{k+1})$. Consequently,
  $\bar{g}^{(k)}$ and $\bar{g}_k^{(k)}$ need not be convex functions.
- **Formal counterexample and repair** (`Papers/arxiv_2510_18865/FlexibleSolvers.lean`):
  - `fgkCex_posDef_rinv`, `fgkCex_isFlexibleGK`, `fgkCex_inner_neg`, and `fgkCex_not_convexOn`
    construct an explicit rational $2 \times 2$ witness with diagonal SPD $R_0^{-1} =
    \mathrm{diag}(1, 100)$, $R_1^{-1} = I_2$, and `IsFlexibleGK1`/`IsFlexibleGK2` data where a
    vector $w = A v_0 \in \mathcal{R}(U_2)$ satisfies $\langle w, \bar{R}_2^{(S)} w \rangle =
    -667 / 25 < 0$, giving a counterexample to `PosSemidef` on $\mathcal{R}(U_2)$ and proving neither
    $\bar{g}^{(1)}$ nor $\bar{g}_1^{(1)}$ is `ConvexOn ℝ Set.univ`.
  - `posDef_compressed_symmPart_aggPrecMatrix_of_drift_lt` proves definiteness on $\mathcal{R}(U_{k+1})$
    under a concrete small-drift bound $\sum_i \|E_i^{(k)}\|_2 < \mu$, and variational minimizer
    theorems (`IsFlexibleGK2.forall_restrictedQuadFunctional_le_iff`,
    `IsFlexibleGK2.existsUnique_minimizer_of_posDef`) state the exact symmetric positive
    semidefinite / positive definite Hessian hypotheses explicitly.

---

### 4. Proposition 1: Three Gaps in Flexible MM Monotonicity

- **Compiled location**: Section 3.2.2, Remark 7 (introducing Eq. (3.23)) and Proposition 1.
- **Discrepancies**:
  1. **Target objective $f(x)$ vs. smoothed $\ell_p$ objective $\Phi_{p,\tau}(x)$**: The proposition
     states monotonicity for the self-weighted quadratic functional
     $f(x) = \frac{1}{2} \|Ax - b\|_{R^{-1}(x)}^2$ (Eq. (3.23)), claiming $f(x_k) < g^{(k)}(x_k)
     \le g^{(k)}(x_{k-1}) = f(x_{k-1})$ because "$g^{(k)}(x)$ is a majorant of $f(x)$." In fact,
     by `smoothedLpObjective_eq_nonlinearWeightedObjective_add`,
     $$\Phi_{p,\tau}(x) = \frac{2}{p} f(x) + \frac{\tau^2}{p} \sum_{i=1}^m [R^{-1}(x)]_{i,i}.$$
     For $\tau > 0$ and $0 < p < 2$, $g^{(k)}$ is a shifted tangent majorant of $\Phi_{p,\tau}$
     (`irlsTangentMajorant`, `smoothedLpObjective_le_irlsTangentMajorant`), not of $f$. Even on the
     first iteration $k = 1$ with constant preconditioner $R_1^{-1} = R_2^{-1} = R^{-1}(0)$, where
     $g^{(1)}(x_1) < g^{(1)}(0)$ and $\Delta = 0$, both $f(x_1) > g^{(1)}(x_1)$ and $f(x_1) > f(0)$
     can hold strictly (`prop1Cex1_valid_fgk_and_apd`).
  2. **Wrong quadratic drift expression**: The proof rewrites $g^{(k)}(x_{k-1}) - g^{(k)}(x_k)$
     as $\bar{g}^{(k)}(x_{k-1}) - \bar{g}^{(k)}(x_k) - (r_{k-1} - r_k)^\top \Delta (r_{k-1} - r_k)$
     with $\Delta = \sum_i (R_i^{-1} - R_{k+1}^{-1}) u_i u_i^\top$, yielding the unpolarized bound
     $|\nu^\top \Delta \nu| < \bar{g}^{(k)}(x_{k-1}) - \bar{g}^{(k)}(x_k)$ for $\nu = r_k - r_{k-1}$.
     Because $\bar{g}^{(k)}(x) - g^{(k)}(x) = \frac{1}{2} r^\top \Delta r$, taking the difference at
     $x_{k-1}$ and $x_k$ yields
     $$g^{(k)}(x_{k-1}) - g^{(k)}(x_k) = (\bar{g}^{(k)}(x_{k-1}) - \bar{g}^{(k)}(x_k)) -
       \frac{1}{2}(r_{k-1}^\top \Delta r_{k-1} - r_k^\top \Delta r_k),$$
     whose polarized form (`weightedQuadFunctional_last_sub_eq_polarized`) pairs $r_{k-1} - r_k$
     with $\Delta^{(S)}(r_{k-1} + r_k)$, not $\Delta(r_{k-1} - r_k)$. When $\bar{g}^{(2)}(x_1) -
     \bar{g}^{(2)}(x_2) > |\nu^\top \Delta \nu|$ holds at $k = 2$ with valid step-1 and step-2 FGK
     and APD iterates and SPD projected Hessians, all three objectives $g^{(2)}$, $\Phi_{1,1}$, and
     $f$ can still strictly increase (`prop1Cex2_valid_fgk_and_apd`).
  3. **Index and dimension typos**: The statement of Proposition 1 writes
     $\nu = U_k (y_k - [y_{k-1}; 0])$ (should be $U_{k+1}$ since $y_k \in \mathbb{R}^{k+1}$), and
     the proof of Proposition 1 writes $\sum_{i=1}^{k-1} E_i^{-1} u_i u_i^\top$ (should be
     $\sum_{i=1}^k E_i^{(k)} u_i u_i^\top$, since $E_{k+1}^{(k)} = 0$,
     `precDriftMatrix_eq_sum_init`; note also that the $i = k$ term $E_k^{(k)}$ is nonzero in
     general when $R_k^{-1} \neq R_{k+1}^{-1}$).
- **Formal counterexamples and adjusted formulation**:
  - `Papers/arxiv_2510_18865/MonotonicityExamples.lean`:
    - `prop1Cex1_valid_fgk_and_apd` ($k = 1$, `Fin 3 × Fin 2`, $p = 1, \tau = 1, x_0 = 0$):
      valid MGS FGK + APD iterate with SPD projected Hessian, $\Delta = 0$, and $g^{(1)}(x_1) <
      g^{(1)}(0)$, yet $g^{(1)}(x_1) < f(x_1)$ and $f(0) < f(x_1)$.
    - `prop1Cex2_valid_fgk_and_apd` ($k = 2$, `Fin 3 × Fin 3`, $p = 1, \tau = 1, x_0 = 0$):
      valid step-1 and step-2 FGK + APD iterates with SPD projected Hessians and
      $|\nu^\top \Delta \nu| < \bar{g}^{(2)}(x_1) - \bar{g}^{(2)}(x_2)$, yet $g^{(2)}(x_1) <
      g^{(2)}(x_2)$, $\Phi_{1,1}(x_1) < \Phi_{1,1}(x_2)$, and $f(x_1) < f(x_2)$.
    - `prop1Joint_nonvacuity` ($k = 2$, `Fin 3 × Fin 3`, $p = 1, \tau = 1, x_0 = 0$):
      witness with nontrivial drift $\Delta \neq 0$, valid step-1/step-2 FGK and
      APD iterates, SPD projected Hessians, and $\Phi_{1,1}(x_2) < \Phi_{1,1}(x_1) < \Phi_{1,1}(0)$.
  - `Papers/arxiv_2510_18865/Monotonicity.lean`:
    - `residual_sub_eq_toEuclideanLin`, `precDriftMatrix_eq_sum_init`,
      `weightedQuadFunctional_last_sub_eq`, `weightedQuadFunctional_last_sub_eq_polarized`,
      `smoothedLpObjective_lt_of_aggPrecMatrix_drop`, and `smoothedLpObjective_lt_first_step`
      establish the sharp repaired flexible MM monotonicity theorem for $\Phi_{p,\tau}$ ($0 < p \le 2$,
      $\tau \neq 0$) under $\frac{1}{2}|r_{k-1}^\top \Delta r_{k-1} - r_k^\top \Delta r_k| <
      \bar{g}^{(k)}(x_{k-1}) - \bar{g}^{(k)}(x_k)$.

## Source & Attribution

- **Title**: *New flexible and inexact Golub-Kahan algorithms for inverse problems*
- **Author(s)**: Malena Sabaté Landman, Silvia Gazzola
- **Copyright**: Copyright © 2025 Malena Sabaté Landman, Silvia Gazzola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18865 (`arXiv:2510.18865v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2510_18865.lean`: Root export module importing all six component modules.
- `Papers/arxiv_2510_18865/Defs.lean`: Column/subspace primitives (`colVec`, `colRange`,
  `firstRows`, `precondCols`, `aggPrecMatrix`, `symmPart`), discrepancy/perturbation operators
  (`precErrorMatrix`, `inexactPerturbMatrix`, `lanczosHessenberg`, `arnoldiPerturbMatrix`),
  Golub-Kahan predicates (`IsFlexibleGK1`, `IsFlexibleGK2`, `IsInexactGK`, `IsPrecondGKBidiag`),
  weighted quadratic/IRLS functionals and their Fréchet gradients, Eiermann-Ernst residual
  projection predicates (`IsObliqueResUpdate`, `IsMinimalResUpdate`), and projected linear systems
  (`IsClassicalProjectedSol`, `IsDAPLSMRProjectedSol`, `IsFlexibleProjectedSol`).
- `Papers/arxiv_2510_18865/Factorizations.lean`: Section 2 theory—equivalence of `IsFlexibleGK1`,
  `IsFlexibleGK2`, and `IsInexactGK`; constructive Modified Gram-Schmidt realization of Algorithm 1
  (`fgk_realization`); flexible/inexact Lanczos relations and `Matrix.IsRectArnoldi` lifts;
  Krylov subspace coincidences (`colRange_firstCols_eq_krylovSubspace_aggPrecMatrix`,
  `colRange_firstCols_eq_krylovSubspace_inexact`); and inexact Arnoldi comparison (Remark 1).
- `Papers/arxiv_2510_18865/ClassicalSolvers.lean`: Section 1 and Section 3.1–3.2.1 theory—initial-guess
  shift and white-noise Gauss-Markov reductions; seven-way equivalence for preconditioned CGLS/LSQR;
  $R^{-1}$-orthonormal characterization of `IsPrecondGKBidiag` and counterexample for Euclidean
  `IsFlexibleGK1`; four-way equivalences for DAP, DPA, PDA, and DAP-LSMR; exact normal-equation
  perturbation decomposition; FOM-vs-GMRES norm separation (`exists_dap_lt_norm_inexactGrad_daplsmr`);
  spectral-norm gradient inexactness bounds; and conservativity criterion (Remark 2).
- `Papers/arxiv_2510_18865/FlexibleSolvers.lean`: Section 3.2.2 theory—asymmetric/symmetric expansions
  of $\bar{g}^{(k)}$; rank bounds ($\mathrm{rank}(\bar{R}_{k+1}) \le k+1$,
  $\mathrm{rank}(\bar{R}_{k+1}^{(S)}) \le 2k+2$) and singularity for $2k + 2 < m$; algebraic and
  Eiermann-Ernst/square-root characterizations of APD, ADP, and PAD; variational minimization
  theory and small-drift subspace definiteness; $2 \times 2$ indefiniteness/non-convexity
  counterexample (`fgkCex_inner_neg`, `fgkCex_not_convexOn`); and functional inexactness bounds.
- `Papers/arxiv_2510_18865/Monotonicity.lean`: IRLS majorization-minimization theory (`irlsWeightSqrt`,
  `smoothedLpObjective_eq_nonlinearWeightedObjective_add`, Fréchet gradient of $\Phi_{p,\tau}$,
  `irlsTangentMajorant` global/strict majorization for $0 < p \le 2$), repaired preconditioner-drift
  operator `precDriftMatrix`, exact polarized quadratic-difference identities, and sharp repaired
  flexible MM monotonicity (`smoothedLpObjective_lt_of_aggPrecMatrix_drop`,
  `smoothedLpObjective_lt_first_step`).
- `Papers/arxiv_2510_18865/MonotonicityExamples.lean`: Formal $k = 1$ and $k = 2$ counterexamples
  (`prop1Cex1_valid_fgk_and_apd`, `prop1Cex2_valid_fgk_and_apd`) witnessing the gaps in literal
  Proposition 1, and a $k = 2$ joint non-vacuity witness (`prop1Joint_nonvacuity`)
  with $\Delta \neq 0$, valid step-1/step-2 FGK and APD iterates, SPD projected Hessians, and strict
  monotonicity $\Phi_{1,1}(x_2) < \Phi_{1,1}(x_1) < \Phi_{1,1}(0)$.

## Scope & Mathematical Notes

- All mathematical definitions, factorizations, solver equivalences, inexactness bounds, and
  monotonicity theorems in Sections 1–3 of `arXiv:2510.18865v1` are formalized under **standard
  Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section 4 (`Numerical experiments`) and
  Appendix A (`Basis vectors`) report MATLAB imaging benchmarks and residual-history plots on
  $256 \times 256$ deblurring and tomography problems without new theorems.
- Formalization notes and amended hypotheses (notably in Section 3.1 equation `(3.5)`, Section 3.2.1
  intermediate DPA/PDA equations, Section 3.2.2 definiteness/convexity of $\bar{R}_{k+1}^{(S)}$,
  and Proposition 1) are documented in `## Formalization Notes`.
