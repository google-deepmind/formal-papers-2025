# EigenWave: An Optimal $O(N)$ Method for Computing Eigenvalues and Eigenvectors by Time-Filtering the Wave Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, spectral analysis, discrete
time-stepping analysis, Krylov--Arnoldi / IRAM theory, benchmark domain eigenmode formulas, and
complexity/convergence analysis in `arXiv:2507.18282`.

## Formalization Notes

The following four algebraic and pseudocode discrepancies were identified in the compiled LaTeX
source of `arXiv:2507.18282v1` (submitted 2025-07-24, updated 2025-07-25). Each item is accompanied
by a compiling counterexample on genuine carriers and a sharp amended theorem in
`Papers/arxiv_2507_18282/Errata.lean` (all inside `namespace Papers.arxiv_2507_18282`, proved
under standard Lean axioms).

---

### 1. Implicit-versus-explicit CPU cost ratio (Appendix C.3, Eq. (32), `tex/implicitVersusExplicit.tex:35-42`)

**Compiled source statement.** In Appendix C.3 (`tex/implicitVersusExplicit.tex:35-42`, Eq. (32)),
the paper sets $N_t = N_p N_{\mathrm{ITS}}$, $T_f = N_p (2\pi / \omega)$, and
$\Delta t = K_{\mathrm{CFL}} h$ for the explicit scheme, and writes:
$$
\frac{\text{CPU implicit}}{\text{CPU explicit}}
= \frac{C_{\mathrm{implicit}} N N_t}{C_{\mathrm{explicit}} N (T_f / \Delta t)}
= \frac{C_{\mathrm{implicit}}}{C_{\mathrm{explicit}}} \frac{N_t K_{\mathrm{CFL}} \omega h}{2\pi c}
= \frac{C_{\mathrm{implicit}}}{C_{\mathrm{explicit}}} \frac{N_t K_{\mathrm{CFL}}}{N_{\mathrm{PPW}}},
$$
where $N_{\mathrm{PPW}} = 2\pi c / (\omega h)$.

**Discrepancy.** Two algebraic factors differ between the left- and right-hand expressions:
1. Substituting $N_t = N_p N_{\mathrm{ITS}}$ and $T_f = N_p (2\pi / \omega)$ cancels $N_p$ between
   numerator and denominator, leaving $N_{\mathrm{ITS}}$ rather than $N_t = N_p N_{\mathrm{ITS}}$.
2. Substituting the literal $\Delta t = K_{\mathrm{CFL}} h$ omits the wave-speed divisor $c$; the
   factor $1/c$ needed to express the ratio in terms of $N_{\mathrm{PPW}} = 2\pi c / (\omega h)$
   comes from the physical CFL condition $\Delta t = K_{\mathrm{CFL}} h / c$.

As a result, the literal left-hand side equals $(c / N_p)$ times the stated right-hand side and
differs whenever $c \ne N_p$.

**Lean counterexamples & repair (`Papers/arxiv_2507_18282/Errata.lean` & `ScalingAndConvergence.lean`).**
- `cpuRatio_literal_eq_scale_claimed` and `cpuRatio_literal_ne_claimed`: proves the exact factor
  $c / N_p$ and strict inequality for all positive parameters with $c \ne N_p$.
- `cpuRatio_np_cancellation_counterexample`: concrete witness at $c = 1, N_p = 2, N_{\mathrm{ITS}} = 10, \omega = 12, h = 1/128, K_{\mathrm{CFL}} = 1/2, N = 100$ isolating $N_p$ cancellation (`lhs = (1/2) * rhs < rhs`).
- `cpuRatio_waveSpeed_counterexample`: concrete witness at $N_p = 1, c = 2$ isolating the omitted
  $1/c$ factor (`lhs = 2 * rhs > rhs`).
- `cpuRatio_repaired_eq` (and `implicitWaveSolveCost_div_explicitWaveSolveCost` in
  `ScalingAndConvergence.lean`): proves the sharp amended identity
  $$\frac{\text{CPU implicit}}{\text{CPU explicit}} = \frac{C_{\mathrm{implicit}}}{C_{\mathrm{explicit}}} \frac{N_{\mathrm{ITS}} K_{\mathrm{CFL}}}{N_{\mathrm{PPW}}}$$
  under $\Delta t = K_{\mathrm{CFL}} h / c$, where both $N$ and $N_p$ cancel identically.

---

### 2. Wave-solves-per-eigenpair lower bound (Appendix C.4, `tex/convergenceProperties.tex:47-53`)

**Compiled source statement.** In Appendix C.4 (`tex/convergenceProperties.tex:47-53`), with
$N_e = N_r + 1$ and $N_a = N_r + N_e = 2 N_r + 1$, the paper states: *"Note that the IRAM algorithm
uses at least $N_a - 1$ wave-solves, and thus in this case the number of wave-solves per eigenpair
is at least $2 + 1 / N_r$."*

**Discrepancy.** Because $N_a = 2 N_r + 1$, we have $N_a - 1 = 2 N_r$, so performing the minimum
$N_{\mathrm{mv}} = N_a - 1$ wave-solves gives
$$
\frac{N_a - 1}{N_r} = \frac{2 N_r}{N_r} = 2 < 2 + \frac{1}{N_r}
$$
for every $N_r \ge 1$. The bound $2 + 1 / N_r$ corresponds instead to $N_a / N_r$ (i.e. $N_{\mathrm{mv}} \ge N_a$).

**Lean counterexamples & repair (`Papers/arxiv_2507_18282/Errata.lean` & `ScalingAndConvergence.lean`).**
- `waveSolvesPerEigenpair_disproof_forall`: proves $(N_a - 1) / N_r = 2 < 2 + 1 / N_r$ for every
  $N_r \ge 1$.
- `waveSolvesPerEigenpair_counterexample_16`: concrete witness at $N_r = 16, N_e = 17, N_a = 33, N_{\mathrm{mv}} = 32$.
- `waveSolvesPerEigenpair_repaired_bound` (and `waveSolvesPerEigenpair_ge_two` in
  `ScalingAndConvergence.lean`): proves the sharp lower bound $N_{\mathrm{mv}} / N_r \ge 2$ for
  $N_{\mathrm{mv}} \ge N_a - 1$, alongside $N_{\mathrm{mv}} / N_r \ge 2 + 1 / N_r$ for
  $N_{\mathrm{mv}} \ge N_a$.

---

### 3. Arnoldi pseudocode matrix-vector product and subdiagonal index (Appendix B, Algorithm 3, `tex/arnoldi.tex:75, 80`)

**Compiled source statement.** In Appendix B (`tex/arnoldi.tex:74-85`, Algorithm 3),
inside the loop `for j = 1, 2, ..., m`, line 4 writes `w = A v` (multiplying by the fixed starting
vector $v$ rather than the current Arnoldi basis vector $v_j$), and line 9 writes
`h_{j+1, i} = ‖w‖_2` (referencing the inner-loop index $i$ outside the `i`-loop rather than $j$,
while line 10 divides by `h_{j+1, j}`).

**Discrepancy.** Applying $A$ to the fixed starting vector $v$ at every step leaves $A v \in \mathrm{span}\{v_1, v_2\}$ after $j = 1$, so at $j = 2$ modified Gram--Schmidt orthogonalization
against $\{v_1, v_2\}$ produces an identically zero residual $w = 0$ whenever $\dim \mathcal{K}_2(A, v) = 2$, collapsing the iteration before spanning $\mathcal{K}_m(A, v)$ for $m \ge 3$.

**Lean counterexamples & repair (`Papers/arxiv_2507_18282/Errata.lean`).**
- `literalArnoldiStep1_eq_arnoldiVec` and `literalArnoldiStep2_res_eq_zero`: proves that step 1
  produces $v_2$, after which $A v \in \mathrm{span}\{v_1, v_2\}$ and the step-2 residual vanishes
  identically whenever $\dim \mathcal{K}_2(A, v) = 2$.
- `arnoldi_fixedVector_counterexample_fin3`: concrete witness on the $3 \times 3$ symmetric
  positive-definite matrix $A = \mathrm{diag}(1, 2, 3)$ and $v = (1, 1, 1)$ where
  $\dim \mathcal{K}_3(A, v) = 3$, yet the literal `w = A v` update collapses with zero residual at
  step 2 while the repaired `w = A v_j` update has nonzero residual and spans $\mathbb{R}^3$.
- `arnoldi_repaired_full_krylov`: proves that the repaired update $w = A v_j$ with subdiagonal
  $h_{j+1, j} = \|w\|_2$ yields nonzero intermediate residuals and an exact $m$-step Arnoldi
  decomposition $V_m^\top A V_m = H_m$ spanning $\mathcal{K}_m(A, v)$.

---

### 4. IRAM restarted residual vector (Appendix B, Algorithm 4, `tex/arnoldi.tex:120-125`)

**Compiled source statement.** In Appendix B (`tex/arnoldi.tex:120-125`, Algorithm 4), after
accumulating the orthogonal shifted-QR matrix $Q \in \mathbb{R}^{N_a \times N_a}$ and setting
$\beta_{N_r} = H_{N_a}(N_r + 1, N_r)$ and $\sigma_{N_r} = Q(N_a, N_r)$, line 11 writes
$$
f_{N_r} = v_{N_r + 1} \beta_{N_r} + f_{N_a} \sigma_{N_r}
$$
using the unrotated column $v_{N_r + 1}$ of $V_{N_a}$ (and boldface $\mathbf{f}_{N_a}$ rather than
$f_{N_a}$), followed by $V_{N_r} = V_{N_a} Q(:, 1 : N_r)$, $H_{N_r} = H_{N_a}(1 : N_r, 1 : N_r)$,
and the claimed $N_r$-step Arnoldi factorization $A V_{N_r} = V_{N_r} H_{N_r} + f_{N_r} e_{N_r}^*$.

**Discrepancy.** In Sorensen's implicitly restarted Arnoldi compression, the $(N_r + 1)$-st column
entering $f_{N_r}$ must be the rotated vector $v^+_{N_r + 1} = (V_{N_a} Q)_{:, N_r + 1}$ rather than
the original column $(V_{N_a})_{:, N_r + 1}$. Using the unrotated column violates the restarted
Arnoldi relation whenever $\beta_{N_r} \ne 0$ and $(V_{N_a} Q)_{:, N_r + 1} \ne (V_{N_a})_{:, N_r + 1}$
(and also breaks residual orthogonality $V_{N_r}^\top f_{N_r} = 0$).

**Lean counterexample & repair (`Papers/arxiv_2507_18282/Errata.lean` & `KrylovArnoldi.lean`).**
- `iram_repaired_and_unrotated_residual_iff`: proves that the repaired rotated residual
  $f_{\mathrm{rot}} = \beta_k (V Q)_{:, k} + \sigma_k f$ satisfies $V_k^\top f_{\mathrm{rot}} = 0$
  and the exact restarted $k$-step Arnoldi decomposition, while the unrotated residual satisfies the
  restarted relation if and only if $\beta_k = 0$ or $(V Q)_{:, k} = V_{:, k}$.
- `iram_unrotated_residual_counterexample_fin2`: concrete $2 \times 2$ symmetric witness
  $A = \bigl[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr]$, $V = I_2$, $H = A$,
  $f = 0$, shift $\mu = 2$ ($N_a = 2, N_r = 1, N_e = 1$), where $\beta_1 = 3/5 \ne 0$, the
  unrotated residual violates both $A V_1 = V_1 H_1 + f e_1^\top$ and $V_1^\top f = 0$, and the
  repaired rotated residual satisfies the exact restarted $1$-step Arnoldi factorization.

## Source & Attribution

- **Title**: *EigenWave: An Optimal O(N) Method for Computing Eigenvalues and Eigenvectors by Time-Filtering the Wave Equation*
- **Author(s)**: Daniel Appelö, Jeffrey W. Banks, William D. Henshaw, Ngan Le, Donald W. Schwendeman
- **Copyright**: Copyright © 2025 Daniel Appelö, Jeffrey W. Banks, William D. Henshaw, Ngan Le, Donald W. Schwendeman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18282 (`arXiv:2507.18282v1`, submitted 2025-07-24, updated 2025-07-25); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems live inside `namespace Papers.arxiv_2507_18282` (exported
by `Papers/arxiv_2507_18282.lean`) and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture
hypotheses.

- **Formalized**: All mathematical definitions, spectral theorems, continuous and discrete
  WaveHoltz filter analyses, explicit and implicit three-level wave schemes, adjusted target
  frequency analysis, Stage-2 Rayleigh quotient accuracy, active/inactive constraint elimination
  and reciprocal generalized eigenvalue equivalence, Arnoldi projection and Sorensen IRAM implicit
  restart compression, exact continuous and Cartesian finite-difference Dirichlet eigenmodes and
  multiplicities on squares, boxes, disks, and solid spheres, $O(N)$ scaling bounds, repaired
  implicit-versus-explicit CPU cost ratios, thin-QR simultaneous iteration convergence, and
  asymptotic $N_p$-invariance of the simultaneous-iteration convergence-rate estimate.
- **Outside formal scope**: Floating-point numerical experiments, curvilinear overset grid
  construction on complex domains (circle-in-a-channel, three shapes, RPI letters, Penrose double
  ellipse, pipe, double ellipsoid), empirical Ogmg multigrid cycle counts, and SLEPc/ARPACK runtime
  tables in Sections 6–7 and Appendices B–D.

## Section-to-Module Mapping

| Paper Section / Source File | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2–3 (`tex/algorithm.tex`, `tex/eigenWaveAlgorithm.tex`, `tex/analysis.tex`, Theorem 1) | `Papers/arxiv_2507_18282/ContinuousWaveHoltz.lean` | `waveHoltzBeta`, `waveHoltzBeta_eq_three_sincs`, `range_waveHoltzBeta`, `modalWavePropagator`, `continuousEigenWaveOp`, `theorem_eigenvalues_of_eigenWave_operator`, `theorem_eigenWave_powerIteration_convergence`, `exists_unitSquare_dirichletLaplacian_eigenWave` |
| Sec. 4 & App. A (`tex/discreteApproximations.tex`, `tex/discreteAnalysis.tex`) | `Papers/arxiv_2507_18282/DiscreteTimeStepping.lean` | `explicitWaveStep`, `explicitAdjustedFreq`, `explicitScheme_cfl_instability`, `implicitStepMatrix`, `posDef_implicitStepMatrix`, `implicitWaveStep`, `implicitAdjustedFreq`, `implicitScheme_unconditional_stability`, `correctedDiscreteWaveHoltzBeta`, `implicitEigenWaveMatrix_mulVec_eigenvector`, `adjustedTargetFreq`, `correctedDiscreteWaveHoltzBeta_adjusted_self`, `adjustedTargetFreq_sharpness_le_four`, `tendsto_correctedDiscreteWaveHoltzBeta` |
| Sec. 5, App. B, App. C.1–C.2 (`tex/usingExistingEigenvalueRoutines.tex`, `tex/arnoldi.tex`, `tex/accuracyOfEigenpairs.tex`, `tex/implicitTolerance.tex`) | `Papers/arxiv_2507_18282/KrylovArnoldi.lean` | `weightedRayleighQuotient`, `subsetRayleighQuotient`, `rayleighQuotient_quadratic_error`, `applyBoundaryConditions`, `reducedActiveOperator`, `gep_iff_reduced_evp`, `gep_iff_reciprocal_gep`, `eigenWaveMatVec_eq_reduced`, `arnoldi_projection_eq`, `arnoldi_ritz_residual_eq`, `eigenWave_arnoldi_two_stage_recovery`, `iram_shifted_qr_invariants`, `iram_compression`, `iram_multi_shift_filter` |
| Sec. 6 & App. C.1 (`tex/numericalResults.tex`, `tex/squareEigenpairs.tex`, `tex/diskEigenpairs.tex`, `tex/boxEigenpairs.tex`, `tex/sphereEigenpairs.tex`, `tex/accuracyOfEigenpairs.tex`) | `Papers/arxiv_2507_18282/DomainEigenmodes.lean` | `eigenvalueRelErr`, `eigenvectorRelErr`, `eigenpairRelRes`, `eigenspaceProjDistInf`, `isDirichletEigenvalue_unitSquare`, `exists_two_orthonormal_dirichletEigenfunctions_unitSquare`, `exists_six_orthonormal_dirichletEigenfunctions_unitBox`, `discreteSquareLaplacian_mulVec_mode`, `tendsto_discreteSquareEig`, `isDirichletEigenvalue_disk`, `exists_two_orthogonal_dirichletEigenfunctions_disk`, `sphereCosMode_sphericalPoint3D`, `isDirichletEigenvalue_ball`, `exists_ballDirichletEigenfunctions_multiplicity`, `exists_ballDirichletEigenvalue_multiplicity_ge` |
| Sec. 5, Sec. 7 & App. C (`tex/optimalAlgorithm.tex`, `tex/properties.tex`, `tex/implicitVersusExplicit.tex`, `tex/convergenceProperties.tex`, `tex/convergenceRateEstimation.tex`, `tex/simultaneousIterationAlgorithm.tex`) | `Papers/arxiv_2507_18282/ScalingAndConvergence.lean` | `abs_waveHoltzBeta_le_of_gt`, `abs_waveHoltzBeta_lt_half_of_ge`, `eigenWaveTotalWork_isBigO`, `implicitWaveSolveCost_div_explicitWaveSolveCost`, `eventually_implicitWaveSolveCost_lt_explicitWaveSolveCost`, `arnoldiStorage_default`, `waveSolvesPerEigenpair_ge_two`, `simultaneousIterState`, `simultaneousIter_invariant_iff_res_zero`, `simultaneousIterState_convergence_rate`, `filterHalfWidth`, `siEstimatedCR`, `tendsto_scaled_filterHalfWidth_and_siEstimatedCR` |
| Formalization notes & Repairs (App. B & App. C) | `Papers/arxiv_2507_18282/Errata.lean` | `cpuRatio_literal_eq_scale_claimed`, `cpuRatio_np_cancellation_counterexample`, `cpuRatio_waveSpeed_counterexample`, `cpuRatio_repaired_eq`, `waveSolvesPerEigenpair_disproof_forall`, `waveSolvesPerEigenpair_repaired_bound`, `literalArnoldiStep2_res_eq_zero`, `arnoldi_fixedVector_counterexample_fin3`, `arnoldi_repaired_full_krylov`, `iram_repaired_and_unrotated_residual_iff`, `iram_unrotated_residual_counterexample_fin2` |

## Reusable Library Modules Added

Two general, paper-independent library modules were added to `PaperLib/` to support canonical
analytic and PDE carriers under standard Lean axioms:

- `PaperLib.Analysis.SpecialFunctions.CosineFilterRange`: sharp global range `[-1 / 2, 1]` and
  strict attainment characterizations for `Real.cosineFilter ω T (1 / 2)` over integer periods,
  explicit tail decay and uniform `< 1 / 2` sidelobe bounds, $O(N^{-2})$ sinc convergence near the
  carrier frequency, and strict monotonicity on `[1, 1 + 1 / (4 * N)]`.
- `PaperLib.Analysis.PDE.BallDirichletModes`: smooth Dirichlet Laplacian eigenmodes on arbitrary
  Euclidean balls $B_a(0) \subset \mathbb{R}^d$ built from `Real.besselJOrderReduced` and
  homogeneous harmonic polynomials in `MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ`, weak
  `H¹₀(B_a(0))` realizations in `TauCeti.W1p0`, multiplicity lower bounds (`2 * ℓ + 1` in `d = 3`),
  and explicit 3D spherical-coordinate / associated Legendre--Fourier formulas.
