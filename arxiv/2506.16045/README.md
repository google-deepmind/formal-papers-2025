# Preconditioning and Linearly Implicit Time Integration for the Serre-Green-Naghdi Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Linwan Feng, David Shirokoff, and Wooyoung Choi, *Preconditioning and
Linearly Implicit Time Integration for the Serre-Green-Naghdi Equations* (`arXiv:2506.16045v1`,
submitted 2025-06-19).

## Formalization Notes

The notes below record mathematical discrepancies observed when formalizing Linwan Feng, David
Shirokoff, and Wooyoung Choi, *Preconditioning and Linearly Implicit Time Integration for the
Serre-Green-Naghdi Equations* (`arXiv:2506.16045v1`, submitted 2025-06-19).

### 1. Lower Summation Index in Section 5.4 Zero-Stability Recurrences

- **Source location**: `MainBody.tex`, Section 5.4,
  Equations `(Eq:ZeroS2)` (lines 596–597) and `(Eq:ZeroS3)` (line 610).
- **Literal source equations**: In `(Eq:ZeroS2)` and `(Eq:ZeroS3)`, the explicit extrapolation
  sum on the right-hand side is written with lower summation limit $j = 1$:
  $$\sum_{j=0}^{s} c_j A p_{n+j} = \sum_{j=1}^{s-1} b_j (A p_{n+j} - G p_{n+j} + w_{n+j})$$
  (and similarly with $w_{n+j} \equiv 0$ in `(Eq:ZeroS3)`).
- **Note**: Earlier in the paper, the linearly implicit scheme `(Eq:IMEX_DAE)` (line 543)
  and its polynomial generator $b(z) = \sum_{j=0}^{s-1} b_j z^j$ in `(Eq:PolynomialCoeff)`
  (line 603) both begin the $b_j$-sum at $j = 0$. When the lower limit is taken literally as
  $j = 1$ (omitting the $j = 0$ term), the conclusion of Theorem 5.1 (*Sufficient conditions for
  zero-stability of DAEs with linear constraints*, `MainBody.tex:626–628`) fails under its stated
  hypotheses:
  - For **SBDF2** ($s = 2$, $a = (1/2, -2, 3/2)$, $b = (-1, 2)$, $c = (0, 0, 1)$), taking
    $m = 1$, $A = [1]$, $G = [1/4]$, $w_n = 0$, and $p_n = (3/2)^n$ gives a $1\times 1$ SPD pair
    whose generalized eigenvalue $\lambda = 1/4$ lies strictly inside the SBDF2 zero-stability
    region $\mathcal{D}$ (since the literal $j = 0$ characteristic roots of
    $z^2 - \frac{3}{2} z + \frac{3}{4} = 0$ satisfy $|z| = \sqrt{3}/2 < 1$), and $a(z)$
    satisfies the Dahlquist root condition; nevertheless $(w, p)$ satisfies the literal
    $j = 1$ recurrence $p_{n+2} = 2(1 - 1/4) p_{n+1} = \frac{3}{2} p_{n+1}$ and grows
    exponentially without bound.
  - For **SBDF1** ($s = 1$, $b = (1)$, $c = (0, 1)$), the literal range $j = 1, \dots, 0$ is
    empty, collapsing the constraint equation to $A p_{n+1} = 0$ independently of $G$ and $w_n$.
- **Formalized counterexample & repair**:
  - Literal `j = 1` recurrence predicate: `IsLiteralZeroS2Trajectory`
    (`Papers/arxiv_2506_16045/TimeSteppingSchemes.lean`).
  - Verified counterexample and SBDF1 degeneracy:
    `Papers.arxiv_2506_16045.exists_unbounded_literalZeroS2_sbdf2` and
    `Papers.arxiv_2506_16045.isLiteralZeroS2Trajectory_sbdf1_iff`
    (`Papers/arxiv_2506_16045/ZeroStability.lean`).
  - Repaired recurrence matching `(Eq:IMEX_DAE)` and `(Eq:PolynomialCoeff)` (lower limit $j = 0$):
    `IsZeroStabilityTrajectory` and `IsHomogeneousZeroS3Trajectory`
    (`Papers/arxiv_2506_16045/TimeSteppingSchemes.lean`), for which Theorem 5.1 holds unconditionally
    in `Papers.arxiv_2506_16045.zeroStability_of_rootCondition_and_mem_region`
    (`Papers/arxiv_2506_16045/ZeroStability.lean`).

## Source & Attribution

- **Title**: *Preconditioning and Linearly Implicit Time Integration for the Serre-Green-Naghdi Equations*
- **Author(s)**: Linwan Feng, David Shirokoff, Wooyoung Choi
- **Copyright**: Copyright © 2025 Linwan Feng, David Shirokoff, Wooyoung Choi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16045 (`arXiv:2506.16045v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage (Sections 2–5, Appendices A–B, Section 6.1–6.2 theory)**:
  - **Section 2 (SGN equations & conservation laws)**: 2D Serre-Green-Naghdi system, vertical
    depth averaging, index-1 elliptic-constraint reformulation and classical equivalence for $C^3$
    positive-depth fields, flat-bathymetry conservative momentum equation, and conservation of
    mass, momentum, and total energy on the doubly-periodic torus $\mathbb{T}^2_L$.
  - **Sections 3–4 & Appendix A (Preconditioner & spectral conditioning bounds)**: Weak bilinear
    forms $A[\cdot, \cdot]$ and $B[\cdot, \cdot]$ on both $H_0(\mathrm{div}; \Omega)$ and
    periodic $H(\mathrm{div}; \mathbb{T}^2_L)$, strong-to-weak Green identities, Lax–Milgram
    Riesz preconditioner $\mathcal{A}^{-1}\mathcal{G}_{\eta, h}$ and inverse
    $\mathcal{G}_{\eta, h}^{-1}\mathcal{A}$, reality and $[\kappa_{\mathrm{ub}}^{-1}, 1]$
    localization of weak and Galerkin generalized eigenvalues, Theorem 4.1 conditioning bound
    (plus Remarks 2–5 arbitrary positive coefficients, decoupled replacement coefficients
    $(\sigma^{\star\star}, \alpha^{\star\star}, \kappa_{\mathrm{ub}}^{\star\star})$, and Riesz
    interpretation), and mesh-independent Galerkin PCG Chebyshev convergence `(Eq:pcg_upperbound)`.
  - **Appendix B (Quasi-optimality)**: Convex LMI feasible set $\mathcal{S}$, flat-bathymetry
    exact optimality, outer and inner polyhedral approximations, global quasi-optimality bound
    $\kappa_{\mathrm{ub}} \le \frac{4+\sqrt{13}}{4-\sqrt{13}}\gamma^\star_P$, and sharpened
    alternative diagonal scaling with factor $(2 + \sqrt{3})^2$.
  - **Section 5 (Time integration & DAE zero-stability)**: Index-1 DAE framework, classical 4th-order
    `RK4` Butcher conditions and stage solvability, Adams–Bashforth `AB2`–`AB4` consistency orders
    and Dahlquist zero-stability, linearly implicit `SBDF1`–`SBDF3` schemes, single-solve
    constraint solvability, $\varepsilon \to 0$ singular-limit convergence, ImEx consistency orders,
    the Section 5.4 DAE zero-stability theorem (with the `j = 0` repair and `j = 1` counterexample
    documented in `## Formalization Notes`), and exact real stability intervals $(0, 2)$ (`SBDF1`),
    $(0, 4/3)$ (`SBDF2`), and $(1/2, 8/7)$ (`SBDF3`).
  - **Section 6.1 & Synthesis**: Exact 2D traveling solitary-wave solutions `(ExSleta)`–`(ExSlu)`,
    continuous smooth-field bridges for `RK4`/`AB`/`SBDF2`, end-to-end Galerkin stability theorems,
    and a concrete 2D non-flat variable-bathymetry periodic witness
    (`intendedDomain_variableBathymetry_joint_witness` and
    `intendedDomain_sample_sbdf2_solvable_and_zeroStable`).
- **Empirical experiments outside formal scope**: Sections 6.2–6.5 report MATLAB spectral-collocation
  simulations, wall-clock timing curves, Floquet monodromy diagnostics, and contour plots for 1D/2D
  solitary waves and manufactured solutions; these empirical computational benchmarks are not
  formalized beyond the analytical solitary-wave solution `(ExSleta)`–`(ExSlu)` and PCG
  Chebyshev convergence inequality `(Eq:pcg_upperbound)`.

## Module Map

### Paper Formalization (`Papers/arxiv_2506_16045/`)

- [Papers/arxiv_2506_16045.lean](Papers/arxiv_2506_16045/) — root export module importing all
  sections.
- [Defs.lean](Papers/arxiv_2506_16045/Defs.lean) — $2\times 2$ and $3\times 3$ block matrices, planar Householder
  alignment, essential extrema, preconditioner coefficient formulas, and pointwise Loewner bounds.
- [SGNModel.lean](Papers/arxiv_2506_16045/SGNModel.lean) — 2D SGN PDEs, index-1 constraint equivalence, periodic
  conservation laws, and exact solitary waves.
- [PreconditionerBounds.lean](Papers/arxiv_2506_16045/PreconditionerBounds.lean) — weak bilinear forms, Green identities,
  Lax–Milgram preconditioner operators, generalized eigenvalues, Theorem 4.1 conditioning bounds,
  Galerkin PCG convergence, and coefficient remarks.
- [QuasiOptimality.lean](Papers/arxiv_2506_16045/QuasiOptimality.lean) — convex optimization set $\mathcal{S}$,
  flat-bathymetry optimality, polyhedral bounds, Theorem B.1 quasi-optimality, and Remark 10
  diagonal scaling.
- [TimeSteppingSchemes.lean](Papers/arxiv_2506_16045/TimeSteppingSchemes.lean) — `RK4`, `AB2`–`AB4`, `SBDF1`–`SBDF3`,
  index-1 DAE solvability, singular-limit convergence, and ImEx consistency orders.
- [ZeroStability.lean](Papers/arxiv_2506_16045/ZeroStability.lean) — generating polynomials, Theorem 5.1 zero-stability,
  Section 5.4 `j = 1` counterexample, and exact real `SBDF1`/`SBDF2`/`SBDF3` stability intervals.
- [GalerkinStability.lean](Papers/arxiv_2506_16045/GalerkinStability.lean) — end-to-end Galerkin preconditioning and
  zero-stability theorems, continuous strong-operator/time-stepping bridges, and concrete 2D
  variable-bathymetry periodic witness.
- `## Formalization Notes` — Section 5.4 lower-summation-index discrepancy and verified repair.

### Supporting Reusable Sobolev Foundations (`PaperLib/`)

- [PaperLib/Analysis/Sobolev/ZeroNormalDiv.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/ZeroNormalDiv.lean) —
  real Hilbert graph space $H_0(\mathrm{div}; \Omega)$ on open $\Omega \subseteq E$, projections,
  Green identities, test-function embedding, and non-triviality.
- [PaperLib/Analysis/Sobolev/PeriodicHDiv.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Sobolev/PeriodicHDiv.lean) —
  rectangular torus $\mathbb{T}^d_L$ and periodic Sobolev space $H(\mathrm{div}; \mathbb{T}^d_L)$
  with Fourier/test embeddings and integration by parts.

## Verification

```bash
lake build \
  PaperLib.Analysis.Sobolev.ZeroNormalDiv PaperLib.Analysis.Sobolev.PeriodicHDiv
lake exe runLinter --no-build \
  PaperLib.Analysis.Sobolev.ZeroNormalDiv PaperLib.Analysis.Sobolev.PeriodicHDiv
lake exe module-system 'Papers.arxiv_2506_16045' \
  PaperLib.Analysis.Sobolev.ZeroNormalDiv PaperLib.Analysis.Sobolev.PeriodicHDiv
lake exe axioms --module 'Papers.arxiv_2506_16045'
```
