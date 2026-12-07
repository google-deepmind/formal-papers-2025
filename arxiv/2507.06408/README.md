# Lean 4 Formalization of `arXiv:2507.06408`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pascal Stiefenhofer, *A Spectral Contraction Framework for Periodic
Solutions in Nonsmooth Dynamical Systems* (`arXiv:2507.06408`, 2025-07-08; compiled source
`special_case_final_archive.tex`).

**Scope and Axiom Status**: Partial formalization with **refuted main results** (`Theorem 1` and
`Example 1`). All sound definitions, comparison and appendix lemmas, invariance/regularization
properties, non-vacuity witnesses, and formal refutations are proved strictly under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or `sorry`.
Strictly dependent downstream Remark 1 (`rem:basin_of_attraction`) is omitted.

## Source & Attribution

- **Title**: *A Spectral Contraction Framework for Periodic Solutions in Nonsmooth Dynamical Systems*
- **Author(s)**: Pascal Stiefenhofer
- **Copyright**: Copyright © 2025 Pascal Stiefenhofer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.06408v1 (`arXiv:2507.06408v1`); arXiv math.DS
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory and Formalized Content

All declarations are built on canonical shared carriers (`EuclideanSpace ℝ (Fin n)`,
`ODE.filippovSet`, `ODE.IsNonautDiffInclusionSolFrom`, `ODE.IsAbsolutelyContinuousOn`,
`ODE.leftLimAt`, `VariationalAnalysis.clarkeJacobian`, `Matrix.lpLogNorm`, `Matrix.weightedNorm`,
and `Matrix.condNum`) inside `namespace Papers.arxiv_2507_06408`:

- [`Papers/arxiv_2507_06408.lean`](Papers/arxiv_2507_06408/): umbrella module exporting all four
  submodules.
- [`Defs.lean`](Papers/arxiv_2507_06408/Defs.lean): codimension-one switching surface `switchingSurface`, `unitNormal`,
  directional Filippov map `filippovDirectionalMap` and its equivalence with `ODE.filippovSet`
  (`filippovDirectionalMap_eq_filippovSet`), `IsFilippovSetup`, `IsFilippovSolution`,
  `IsForwardInvariant`, `IsPeriodicFilippovSol`, `orbitalDeriv`, `clarkeMaxSymmEig`,
  `clarkeTangentialMaxSymmEig`, and Assumptions `(A1)`–`(A4)` (`IsPeriodicField`,
  `IsSmoothContractionCond`, `IsJumpDirectionalCond`, `IsRepairedJumpDirectionalCond`,
  `IsSlidingContractionCond`).
- [`ComparisonAndAppendix.lean`](Papers/arxiv_2507_06408/ComparisonAndAppendix.lean):
  - `comparison_jumps_fin`, `comparison_jumps`, and `comparison_jumps_rightContinuous_sharp`
    (Lemma 1, `lem:comparison_jumps`, finite and countable impulsive exponential comparison
    principles with explicit one-sided continuity hypotheses and sharpness witness).
  - `local_to_global_contraction` and `local_to_global_contraction_of_isPathConnected`
    (Lemma 2, `lem:local_to_global_contraction`, proved via a finite $\delta/2$-ball cover and
    chain reachability rather than the unrectifiable Lipschitz-path step).
  - `euclidean_decay_of_weighted` and `euclidean_decay_of_periodic_weight`
    (Corollary 1, `cor:euclidean_decay`).
  - `riemannian_metric_posDef_and_condNum_le`, `euclidean_decay_of_riemannian`, and
    `euclidean_decay_of_const_riemannian` (Remark 2, `rem:contraction_results`).
- [`FrameworkRefutation.lean`](Papers/arxiv_2507_06408/FrameworkRefutation.lean): joint non-vacuity and formal
  refutations of Theorem 1 (`thm:existence_stability`).
- [`GieslExample.lean`](Papers/arxiv_2507_06408/GieslExample.lean): sound verification lemmas for Section 3
  (`giesl2D_isFilippovSetup`, `giesl2D_isPeriodicField`, `giesl2D_forwardInvariant`,
  `giesl2DTransition_contDiff_deriv_bounds`, `giesl2D_smooth_contraction_of_small_delta`,
  `giesl2D_sliding_vec`, `giesl2D_tangential_sliding_contraction`) alongside the refutations and
  discrepancies in Example 1 (`ex:giesl_2d_modified`).
- **Figures**: All 11 figures (`fig:filippov_limit_cycle_3d`–`fig:poincare3d`) are numerical
  forward-Euler trajectory or weight-slice plots for Example 1 (`ex:giesl_2d_modified`); the claims
  accompanying `fig:contraction_verification_example` and `fig:contraction_verified_updated` are
  addressed analytically by `giesl2D_weight_continuous_at_sigma_erratum` and
  `giesl2D_paper_params_fail_A2`.

## Formalization Notes

This document records verified statement discrepancies and proof gaps encountered during the Lean 4
formalization of Pascal Stiefenhofer, *A Spectral Contraction Framework for Periodic Solutions in
Nonsmooth Dynamical Systems* (`arXiv:2507.06408`, 2025-07-08; compiled source
`special_case_final_archive.tex`). All refutation theorems and
non-vacuity witnesses below are proved in `namespace Papers.arxiv_2507_06408` strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Main Contraction and Periodic-Orbit Theorem (`thm:existence_stability`)

- **Source location**: `special_case_final_archive.tex:101-135` (Assumptions 1 and 2,
  `assump:filippov_system_setup`, `assump:structure_contraction`), `195-200`
  (Theorem 1, `thm:existence_stability`), `204-210` (Remark 1,
  `rem:basin_of_attraction`), `215-652` (proof).
- **Statement discrepancy**:
  1. Assumption `(A3)` (`special_case_final_archive.tex:124-128`,
     `eq:jump_directional_contraction`) bounds the unit-direction difference
     $\langle (x - y)/\Vert x - y\Vert, v_x - v_y\rangle \le -(\nu + \epsilon)$ without a factor of
     $\Vert x - y\Vert$ on the right-hand side. For Lipschitz/continuous selections, this literal
     bound fails on any compact set containing a sequence of distinct pairs in $K \cap \Sigma$
     approaching one another, yet holds vacuously whenever $K \cap \Sigma$ has at most one point.
  2. More fundamentally, even after restoring the factor $\Vert x - y\Vert$ on the right-hand side of
     `(A3)` (`IsRepairedJumpDirectionalCond`), imposing the jump magnitude inequality
     $e^{W(t,x)}\Vert f^+(t,x)\Vert \le e^{W(t,x)}\Vert f^-(t,x)\Vert$ across $K \cap \Sigma$
     (`special_case_final_archive.tex:88,288`), and assuming $K$ is compact, **convex**,
     forward-invariant, and has nonempty interior, **Theorem 1 still fails**: nothing in
     Assumptions 1 and 2 prevents repulsive switching across $\Sigma = \{h = 0\}$, where $f^+$
     points into $\{h > 0\}$ and $f^-$ points into $\{h < 0\}$.
- **Formal witnesses (`Papers/arxiv_2507_06408/FrameworkRefutation.lean`)**:
  - Standing system on `EuclideanSpace ℝ (Fin 2)` with $h(x) = x_0$,
    $f^\pm(t,x) = (-x_0 \pm 1, -2 x_1)$, $W(t,x) = 0$, $f_{\mathrm{slide}}(t,x) = -2 x$, $T = 1$,
    $\nu = 1$, $\varepsilon = 1$:
  - `Papers.arxiv_2507_06408.assumptions_nonvacuous`: proves `IsFilippovSetup`, compactness,
    path-connectedness, nonempty interior, `IsForwardInvariant`, `IsPeriodicField`,
    `IsSmoothContractionCond`, `IsJumpDirectionalCond`, and `IsSlidingContractionCond` hold jointly
    on `counterexampleDomain` ($\overline{B}(e_0, 1) \cup \overline{B}(-e_0, 1)$).
  - `Papers.arxiv_2507_06408.refute_existence_stability_uniqueness`: under those exact hypotheses,
    three distinct constant $1$-periodic Filippov solutions in $K$ ($(-1,0)$, $(0,0)$, $(1,0)$)
    have pairwise disjoint ranges.
  - `Papers.arxiv_2507_06408.refute_existence_stability_contraction`: under those exact
    hypotheses, global exponential contraction $\Vert\gamma_x(t) - \gamma_y(t)\Vert \le
    C e^{-\nu' t}\Vert x_0 - y_0\Vert$ fails for every $C > 0$ and $\nu' > 0$ along trajectories
    separating from $(\pm \eta, 0)$ toward $(\pm 1, 0)$.
  - `Papers.arxiv_2507_06408.repaired_assumptions_nonvacuous` and
    `Papers.arxiv_2507_06408.refute_repaired_existence_stability`: prove the same joint
    non-vacuity and simultaneous failure of uniqueness and exponential contraction on the compact
    convex square `counterexampleConvexDomain` ($[-2, 2]^2$) under `IsRepairedJumpDirectionalCond`
    and the jump magnitude inequality on $K \cap \Sigma$.
- **Omitted downstream result**: `Remark 1` (`rem:basin_of_attraction`,
  `special_case_final_archive.tex:204-210`) invokes `thm:existence_stability` to assert that
  $K$ lies in the basin of attraction of the unique exponentially stable periodic orbit and is
  therefore omitted.

### 2. Planar Giesl Example (`ex:giesl_2d_modified`) and Section 3 Verification

- **Source location**: `special_case_final_archive.tex:661-732` (Example 1,
  `ex:giesl_2d_modified`), `736-853` (parameter verification), `991-1000` and
  `1013-1034` (parameter discussion and numerical verification figures).
- **Statement discrepancies**:
  1. **Non-uniqueness of periodic orbits (`special_case_final_archive.tex:727-731`)**: For all
     parameters $\mu > 0$, $\alpha \in \mathbb{R}$ (in particular any $\alpha > 0$, where
     `giesl2D_forwardInvariant` additionally guarantees forward invariance), $R_1 > 1/\mu$, and
     $R_2 > 0$, the system `giesl2DField μ α` on $K = [-R_1, R_1] \times [-R_2, R_2]$
     (`giesl2DRectangle R₁ R₂`) admits at least three distinct $2\pi$-periodic Filippov solutions in
     $K$ with pairwise distinct ranges: the constant sliding solution $\gamma_0(t) \equiv (0,0)$, a
     nontrivial nonnegative $2\pi$-periodic solution $\gamma_+(t)$ that enters $\{x_1 > 0\}$ when
     $\sin t > 0$ and returns to $\Sigma$ to slide during $[t_*, 2\pi]$, and its reflection
     $\gamma_-(t) = -\gamma_+(t)$. Formal witnesses:
     `Papers.arxiv_2507_06408.refute_giesl2D_unique_periodic_orbit` and
     `Papers.arxiv_2507_06408.not_unique_giesl2D_periodic_orbit`.
  2. **Failure of exponential contraction (`special_case_final_archive.tex:728-731`)**: For every
     $\mu > 0$, $\alpha \in \mathbb{R}$ (in particular any $\alpha > 0$), $R_1 > 1/\mu$, and
     $R_2 > 0$, and any $C > 0$, $\nu' > 0$, solutions initialized at $(\pm\eta, 0) \in K$ diverge
     on $[0, \pi]$ to separation at least $2(1 + e^{-\mu\pi})/(\mu^2 + 1)$, exceeding
     $C e^{-\nu' \pi}(2\eta)$ for small $\eta > 0$. Formal witnesses:
     `Papers.arxiv_2507_06408.exists_noncontracting_giesl2D_pair` and
     `Papers.arxiv_2507_06408.refute_giesl2D_exponential_contraction`.
  3. **Continuity of the regularized weight at $\Sigma$ (`special_case_final_archive.tex:709-711`,
     `752-759`, `827-835`)**: Because $W(t, x) = -\delta\,\sigma_\varepsilon(x_1)$ is globally
     continuous with $\sigma_\varepsilon(0) = 1/2$, both one-sided limits at $\Sigma = \{x_1 = 0\}$
     equal $-\delta/2$ rather than $W^+ = -\delta$ and $W^- = 0$. Consequently,
     $e^{W(t,x)}\Vert f^+(t,x)\Vert = e^{W(t,x)}\Vert f^-(t,x)\Vert$ on $\Sigma$, and the strict
     jump contraction inequality $\le e^{-\delta} e^{W^-(t,x)}\Vert f^-(t,x)\Vert$ fails whenever
     $\sin^2 t + \alpha^2 x_2^2 > 0$. Formal witness:
     `Papers.arxiv_2507_06408.giesl2D_weight_continuous_at_sigma_erratum`.
  4. **Published `(A2)` parameter values (`special_case_final_archive.tex:792`, `1016-1023`)**: At
     $\mu = 1.8$, $\alpha = 0.1$, $R_1 = 1.2$, $R_2 = 1.5$, both explicit parameter pairs
     $(\delta = 0.05, \varepsilon = 0.01)$ and $(\delta = 0.15, \varepsilon = 0.2)$ fail `(A2)` at
     $t = \pi/2$ and $x = (-\varepsilon/4, 0) \in K \setminus \Sigma$, where
     $W'(t, x) + \lambda_{\max}^{Cl}(f(t, \cdot); x) > 0$. Formal witness:
     `Papers.arxiv_2507_06408.giesl2D_paper_params_fail_A2`. (By contrast, `(A2)` does hold when
     $\delta > 0$ is chosen small enough relative to $\varepsilon$ so that
     $\delta\varepsilon^{-1}(\mu\varepsilon + 1) \le \frac{1}{2}\min(\mu, \alpha)$, proved in
     `Papers.arxiv_2507_06408.giesl2D_smooth_contraction_of_small_delta`.)
  5. **Ambient vs. tangential sliding eigenvalue (`special_case_final_archive.tex:715-719`,
     `837-847`)**: The ambient Jacobian $D_x f_{\mathrm{slide}} = \mathrm{diag}(0, -\alpha)$ has
     maximal symmetric eigenvalue $0$ rather than $-\alpha$
     (`Papers.arxiv_2507_06408.giesl2D_ambient_sliding_eig_zero`); the bound $-\alpha$ holds for
     the tangential Rayleigh quotient restricted to $T\Sigma$ (`clarkeTangentialMaxSymmEig`),
     yielding `IsSlidingContractionCond` when $\nu \le \alpha$
     (`Papers.arxiv_2507_06408.giesl2D_tangential_sliding_contraction`, note also that
     $W'(t, x) = 0$ on $\Sigma$ holds because $\nabla W \perp f_{\mathrm{slide}}$, not because
     $\sigma_\varepsilon'(0) = 0$).

### 3. Formalization Notes on Sound Framework and Appendix Results

- **Proof of Lemma 2 (`lem:local_to_global_contraction`, `special_case_final_archive.tex:1101-1144`)**:
  The statement of Lemma 2 is sound and holds more generally for any compact preconnected subset $K$
  of a normed additive group. However, its printed proof (`1118-1144`) assumes that any two points
  $x_0, y_0 \in K$ in a compact path-connected set can be joined by a Lipschitz path whose total
  variation along partitions is bounded uniformly by $\Lambda \Vert x_0 - y_0\Vert$.
  `Papers.arxiv_2507_06408.local_to_global_contraction` and
  `local_to_global_contraction_of_isPathConnected` replace this unrectifiability gap with a finite
  $\delta/2$-ball cover and discrete chain-reachability induction.
- **One-sided continuity in Lemma 1 (`lem:comparison_jumps`, `special_case_final_archive.tex:144-160`)**:
  The source statement tacitly uses the càdlàg convention $A(t_k) = A(t_k^+)$ at $0$ and jump
  times $t_k$. In `Papers.arxiv_2507_06408.comparison_jumps_fin` and `comparison_jumps`,
  right-continuity at $0$ and interior jump times (plus left-continuity at $T$ when $T$ is not a
  jump time) is stated explicitly; `Papers.arxiv_2507_06408.comparison_jumps_rightContinuous_sharp`
  exhibits a concrete function satisfying all other hypotheses whose point value at a jump time
  violates the exponential bound when right-continuity fails.
- **Weight domain in Corollary 1 (`cor:euclidean_decay`, `special_case_final_archive.tex:1149-1153`)**:
  The corollary text writes $K \subset \mathbb{R}^n$ with $W(t, x)$ continuous on $K$ and
  $M := \sup_{(t,x) \in K} |W(t,x)|$ (implicitly taking $(t,x)$ over $[0,T] \times K$ by time
  periodicity, or bounding $|W|$ uniformly on $[0,\infty) \times K$). Both formulations are proved in
  `Papers.arxiv_2507_06408.euclidean_decay_of_weighted` and
  `Papers.arxiv_2507_06408.euclidean_decay_of_periodic_weight`.
