# Early Warning of Critical Transitions: Distinguishing Tipping Points from Turing Destabilizations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory, spatial early-warning methodology, and extended
Klausmeier bifurcation analysis from Paul A. Sanders and Robbin Bastiaansen, *"Early warning of
critical transitions: distinguishing tipping points from Turing destabilizations"*
(`arXiv:2510.01959`).

## Formalization Notes

The notes below record two minor typographical discrepancies in Appendix A of Paul A. Sanders and Robbin
Bastiaansen, *"Early warning of critical transitions: distinguishing tipping points from Turing
destabilizations"* (`arXiv:2510.01959`, `main.tex`). In both cases,
the paper's subsequent stability conclusions remain unaffected once the typographical slips are
corrected.

---

### 1. Denominator Factor and Branch Determinant Signs in Appendix A, Eq. (A.3) (`main.tex`, lines 468–470)

- **Source location**: `arXiv:2510.01959`, Appendix A,
  `main.tex`, lines 468–470 (Eq. (A.3) and the immediately
  following sentence).
- **Source text**:
  $$\det(A_{1,2})(0) = \frac{D \mp p\sqrt{D}}{2m + hp}, \qquad D = -4m^2 - 4hmp + p^2,$$
  followed on line 470 by: *"In the domain for $p > p_{SN}$ $\det(A_1)$ is positive and
  $\det(A_2)$ is negative. So $(v_1, w_1)$ is unstable and we check the stability of $(v_2, w_2)$
  with the trace."*
- **Formalization note**:
  1. Evaluating the determinant of the homogeneous Jacobian $A_{1,2}(0)$ (Eq. (A.2)) at the
     vegetated equilibria $(u_{1,2}, v_{1,2})$ (Eq. (A.1), which carry denominator $2m + 2hp$ in
     $v_{1,2}$) gives denominator $2m + 2hp = 2(m + hp)$ rather than $2m + hp$:
     $$\det(A_{1,2}(0)) = \frac{D \mp p\sqrt{D}}{2m + 2hp}.$$
  2. For all $m > 0$, $h \ge 0$, and $p > p_{\mathrm{SN}} = 2m(h + \sqrt{1 + h^2})$, one has
     $0 < D = p^2 - 4hmp - 4m^2 < p^2$, so $\sqrt{D} < p$. Consequently $D - p\sqrt{D} < 0$ and
     $D + p\sqrt{D} > 0$, meaning $\det(A_1(0)) < 0$ (negative rather than positive) and
     $\det(A_2(0)) > 0$ (positive rather than negative). This matches the Routh–Hurwitz criterion
     $\det(A(0)) > 0$ stated on line 466 as well as the paper's conclusion on line 470 that
     $(u_1, v_1)$ is a saddle-unstable branch while $(u_2, v_2)$ proceeds to the trace condition
     $\mathrm{Tr}(A_2) < 0$.
- **Lean counterexample & amended theorems** (`Papers/arxiv_2510_01959/KlausmeierEquilibria.lean`):
  - Counterexample at the paper's baseline parameters $(p, m, h) = (6, 1/2, 1/10)$ satisfying all
    standing assumptions ($0 < m$, $0 < h$, $m \le 2 + 2h^2$, $p > p_{\mathrm{SN}}$):
    `Papers.arxiv_2510_01959.erratum_klausmeier_det_and_sign_counterexample`.
  - Repaired determinant formulas and strict sign theorems:
    `Papers.arxiv_2510_01959.det_klausmeierJacobian_vegState1`,
    `Papers.arxiv_2510_01959.det_klausmeierJacobian_vegState2`,
    `Papers.arxiv_2510_01959.det_klausmeierJacobian_vegState1_neg`, and
    `Papers.arxiv_2510_01959.det_klausmeierJacobian_vegState2_pos`.

---

### 2. Reversed Routh–Hurwitz Inequality Signs in Appendix A Prose (`main.tex`, line 487)

- **Source location**: `arXiv:2510.01959`, Appendix A,
  `main.tex`, line 487.
- **Source text**:
  *"Together with the stability conditions for the homogeneous spatial vegetation state,
  $a + d > 0$ and $ad - bc < 0$, from the trace and determinant respectively, we find two minimal
  conditions for Turing patterns within a stable vegetation state:"* followed by Eq. (A.6):
  $$(a < 0,\; d > 0,\; bc < 0,\; 0 < \delta < 1) \quad \text{OR} \quad
    (a > 0,\; d < 0,\; bc < 0,\; \delta > 1).$$
- **Formalization note**:
  As stated earlier in Appendix A (lines 466 and 472), homogeneous linear stability of a $2 \times 2$
  Jacobian requires negative trace $a + d < 0$ and positive determinant $ad - bc > 0$; the inline
  prose on line 487 reverses both inequality signs. Under the intended Routh–Hurwitz conditions
  $a + d < 0$ and $ad - bc > 0$ together with $\delta > 0$ and $a\delta + d > 0$, the minimal
  sign dichotomy in Eq. (A.6) holds verbatim. By contrast, a $2 \times 2$ Jacobian with
  $a + d > 0$ and $ad - bc < 0$ is saddle-unstable rather than homogeneously stable and need not
  satisfy Eq. (A.6) (for instance $a = 1, b = 1, c = 2, d = 1, \delta = 1$).
- **Lean counterexample & amended theorems** (`Papers/arxiv_2510_01959/KlausmeierBifurcations.lean`):
  - Counterexample at the paper's baseline parameters $(p, m, h) = (6, 1/2, 1/10)$ (where
    $(u_2, v_2)$ is homogeneously locally asymptotically stable yet satisfies $a + d < 0$ and
    $ad - bc > 0$) and for the $2 \times 2$ system $M = \begin{psmallmatrix} 1 & 1 \\ 2 & 1 \end{psmallmatrix}$
    at $\delta = 1$: `Papers.arxiv_2510_01959.erratum_hurwitz_signs_line487_counterexample`.
  - Repaired minimal sign dichotomy theorem matching Eq. (A.6):
    `Papers.arxiv_2510_01959.turing_minimal_sign_dichotomy` and
    `Papers.arxiv_2510_01959.turing_minimal_sign_dichotomy_of_hurwitz`.

## Source & Attribution

- **Title**: *Early warning of critical transitions: distinguishing tipping points from Turing destabilizations*
- **Author(s)**: Paul A. Sanders, Robbin Bastiaansen
- **Copyright**: Copyright © 2025 Paul A. Sanders, Robbin Bastiaansen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.01959 (`arXiv:2510.01959v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations reside in `namespace Papers.arxiv_2510_01959` and are proved in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems or
open-conjecture hypotheses:

- **Formalized analytical content (Sections 2.1, 2.2, 3.1, 3.2, 4, Appendix A, and Appendix B
  Eq. `eq:linearPDE_app`)**:
  - Classical $C^{1,2}$ two-component 1D reaction-diffusion PDEs, spatially homogeneous steady
    states, Fréchet Jacobians, complex exponential Fourier plane waves, zero-flux Neumann cosine
    modes on $[0, L]$, quadratic characteristic equations, Routh–Hurwitz dispersion stability,
    critical wavenumbers ($k_c = 0$ versus $k_c > 0$), coercive high-wavenumber decay, existence
    of dominant perturbation wavenumbers, and the pre-bifurcation dominant-wavenumber dichotomy
    $$k_* = 0 \quad\lor\quad k_*^2 = \frac{a\delta + d}{2\delta} - \frac{1 + \delta}{2\delta}\lambda(k_*).$$
  - All six steps of the spatial early-warning methodology for $\alpha$-component systems on
    $d$-dimensional Euclidean space: per-step spatial equilibrium estimation, centered spatial
    fluctuations, contiguous time-window slicing, multi-species linear reaction-diffusion PDEs,
    forward-time and central-space finite differences, Euclidean norm-sum and least-squares
    regression (global minimizer existence and unique exact parameter recovery under spanning
    features), multi-species dispersion matrices, Gershgorin high-wavenumber decay, and exact
    two-component bridges.
  - Deterministic extended Klausmeier dryland model: saddle-node tipping threshold
    $p_{\mathrm{SN}} = 2m(h + \sqrt{1 + h^2})$, exhaustive equilibrium classification across
    $p < p_{\mathrm{SN}}$, $p = p_{\mathrm{SN}}$, and $p > p_{\mathrm{SN}}$, algebraic equivalence
    between the main-text and Appendix A vegetated equilibrium formulas, nonlinear local asymptotic
    stability of the bare-soil equilibrium $(p, 0)$, nonlinear Lyapunov saddle instability of the
    lower vegetated equilibrium $(u_1, v_1)$, and necessity and sufficiency of
    $0 < m \le 2 + 2h^2$ for negativity of $\mathrm{Tr}(A_2(0))$ and nonlinear local asymptotic
    stability of $(u_2, v_2)$.
  - Klausmeier Turing instability and global bifurcation dichotomy: exact existence and uniqueness
    criterion $\delta < m / (2(1 + h^2))$ for a Turing bifurcation threshold $p_T > p_{\mathrm{SN}}$,
    global dispersion stability for all $p > \max(p_{\mathrm{SN}}, p_T)$ with Turing instability on
    $(p_{\mathrm{SN}}, p_T)$ when $p_T$ exists, global dispersion stability for all
    $p > p_{\mathrm{SN}}$ when $p_T$ does not exist, numerical enclosures at $(m, h) = (1/2, 1/10)$
    verifying $p_{\mathrm{SN}} \in (1.104987, 1.104988)$, absence of Turing bifurcations for all
    $p > p_{\mathrm{SN}}$ in the tipping regimes $\delta = 1/2$ and $\delta = 3/10$, unique Turing
    bifurcation points $p_T \in (1.633975, 1.633985)$ at $\delta = 1/100$ and
    $p_T \in (1.114445, 1.114455)$ at $\delta = 1/10$, and pre-bifurcation early-warning
    separation at the Table 1 baseline $(p, m, h) = (6, 1/2, 1/10)$ ($k_* = 0$ for $\delta = 1/2$
    versus $k_* > 0$ for $\delta = 1/100$, even while $d_{\mathrm{KL}} < 0$ and both regimes share
    identical $k = 0$ decay rates).
- **Empirical / expository scope boundary**: Monte Carlo ensemble statistics (100-realization
  Euler–Maruyama stochastic runs with white and squared-exponential spatially filtered Gaussian
  noise, kernel density plots, and empirical fitted-parameter tables in Section 4 and Appendix B)
  and qualitative ecological commentary (Sections 1 and 5) are empirical or expository rather than
  formal theorems.
- **Source statement notes**: Two minor typographical slips in Appendix A (`main.tex` lines
  468–470 and line 487) are documented in `## Formalization Notes` alongside baseline-parameter
  Lean counterexamples and amended theorems.

## Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2510_01959.lean` | Re-exports all five paper modules |
| Section 2.1 (`\label{sec:theory_theory}`, Eqs. 2.1–2.5) | `Papers/arxiv_2510_01959/DispersionTheory.lean` | `IsReactionDiffusion1DSol`, `reactionJacobian`, `dispersionMatrix2D`, `isLinearizedRD1DSol_exp_fourier_iff`, `charpoly_dispersionMatrix2D_eval_eq_zero_iff`, `dominantGrowthRate2D`, `IsDispersionStable`, `IsCriticalBifurcationWavenumber`, `exists_isDominantWavenumber2D`, `dominant_wavenumber_eq_zero_or_sq_eq` |
| Section 2.2 (`\label{sec:methodology}`, Steps 1–6) & Appendix B | `Papers/arxiv_2510_01959/Methodology.lean` | `spatialEquilibrium`, `spatialFluctuation`, `timeWindowSlice`, `IsMultiSpeciesLinearRDSol`, `blockParameterMatrix`, `forwardTimeDiff`, `centralSecondSpaceDiff`, `normSumLoss`, `leastSquaresLoss`, `exists_minimizer_normSumLoss`, `exists_minimizer_leastSquaresLoss`, `unique_minimizer_of_exact_linearRD`, `multiDispersionMatrix`, `maxEigenvalueRealPart`, `endToEnd_methodology_distinguishes_tipping_and_turing` |
| Section 3.1 (`\label{sec:method_model}`, Eqs. 3.1–3.2) & Appendix A (lines 448–478, Eqs. A.1–A.4) | `Papers/arxiv_2510_01959/KlausmeierEquilibria.lean` | `klausmeierVectorField`, `klausmeierSaddleNodeP`, `klausmeierVegState1`, `klausmeierVegState2`, `klausmeierMainTextState_eq_vegState2`, `klausmeierVectorField_eq_zero_iff`, `det_klausmeierJacobian_vegState1`, `det_klausmeierJacobian_vegState2`, `not_isLyapunovStable_klausmeierVegState1`, `isLocallyAsymptoticallyStable_klausmeierVegState2`, `forall_trace_klausmeierJacobian_vegState2_neg_iff` |
| Section 3.1 (`\label{sec:method_model}`, lines 281–289) & Appendix A (lines 479–501, Eqs. A.5–A.8) | `Papers/arxiv_2510_01959/KlausmeierBifurcations.lean` | `exists_pos_criticalBifurcationWavenumber_iff`, `turing_minimal_sign_dichotomy`, `reactionJacobian_klausmeier`, `isTuringUnstable_klausmeier_iff`, `klausmeier_turing_bifurcation_iff`, `klausmeierCriticalDiffusion`, `strictAntiOn_klausmeierTuringMargin`, `exists_klausmeier_turing_point_iff`, `existsUnique_klausmeier_turing_point`, `klausmeier_stability_of_no_turing_point`, `klausmeier_stability_and_instability_of_turing_point` |
| Sections 3.1–3.2, Section 4, & Appendix B | `Papers/arxiv_2510_01959/KlausmeierBenchmarks.lean` | `klausmeierSaddleNodeP_benchmark_bounds`, `benchmark_tipping_regime_no_turing`, `benchmark_intermediate_no_turing_three_tenths`, `existsUnique_benchmark_turing_point_001`, `benchmark_turing_regime_dichotomy_001`, `existsUnique_benchmark_turing_point_01`, `benchmark_intermediate_regime_dichotomy_01`, `baseline_klausmeier_early_warning_separation`, `intermediate_regime_dominant_wavenumber_shift` |
