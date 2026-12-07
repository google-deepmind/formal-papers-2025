# Accelerating Conjugate Gradient Solvers for Homogenization Problems with Unitary Neural Operators

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, operator constructions, algorithms, lemmas,
remarks, and convergence/training derivations in `arXiv:2508.02681v2` (2026-02-04).

## Source & Attribution

- **Title**: *Accelerating Conjugate Gradient Solvers for Homogenization Problems with Unitary Neural Operators*
- **Author(s)**: Julius Herb, Felix Fritzen
- **Copyright**: Copyright © 2026 Julius Herb, Felix Fritzen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02681 (`arXiv:2508.02681v2`, 2026-02-04); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2508_02681` and are verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no
unproved conjecture or preprint hypotheses.

Experimental microstructure dataset generation, hardware wall-clock benchmarks, and empirical plot
tables in Section 6 are numerical experiments rather than mathematical claims; all mathematical
definitions, complexity counts, error metrics (`domainMean`, `nRMSE`, `precondEffectiveness`),
Dirac delta fundamental-solution extraction, and end-to-end homogenization solver guarantees from
Sections 1–6 and Appendices A–C are formalized. Three minor statement discrepancies in the compiled
source (`arXiv:2508.02681v2`, 2026-02-04) are recorded in [Formalization Notes](#formalization-notes) with
compiling counterexamples and repaired theorems.

## Module Map

| Module | Paper sections | Mathematical content |
| :--- | :--- | :--- |
| `Papers/arxiv_2508_02681.lean` | Umbrella | Re-exports all seven modules of the formalization. |
| `Papers/arxiv_2508_02681/GridAndNeuralOperators.lean` | §§1.5, 1.6, 2, 3.1 | Regular grids, periodic/Dirichlet DOF counts, node-major and component-major vectorization equivalences, parametric linear PDEs, matrix-valued Green's integral and convolution operators, continuous Neural Operator layers, discrete 2D FNO spectral layers, and mode conjugate symmetry (`unitaryDFT2D_multiplier_real_iff`). |
| `Papers/arxiv_2508_02681/IterativeSolversAndFANS.lean` | §§3.1–3.3, 6.1 | Galerkin FEM stiffness and load assembly, preconditioned linear systems, Jacobi preconditioner, Algorithm 1 (Hestenes–Stiefel PCG) and exact step-by-step agreement with `Matrix.pcgIterate`, Chebyshev energy-norm convergence and iteration estimate `cgItersEst`, Cholesky split preconditioning (`cholesky_splitPrecond_posDef_and_spectrum_eq`), Lippmann–Schwinger equation, Moulinec–Suquet basic scheme, and 2D FANS preconditioners. |
| `Papers/arxiv_2508_02681/UnitaryPreconditioner.lean` | §4.2, Apps. B.1 & C | CG preconditioner admissibility conditions `[A1]`–`[A3]`, Hilbert-space and discrete Unitary Neural Operator (UNO) preconditioners (`unoPrecondComplex`, `unoPrecondReal`, `unoPrecondFromComplex`), Cholesky-like local parametrizations `localParam1`/`2`/`3` and general `localParamLower`, Table 1 mode cardinalities (periodic, Dirichlet, mixed), sparse band matrix `unoSparseMatrix`, global parametrizations `globalParam1`/`2`/`3`, Lemma 1 (`spectrum_unoPrecondComplex`, `spectrum_unoPrecondReal`), Remark 1 Sylvester safety check (`forall_gt_spectrum_unoPrecond_iff_isSylvesterPosDef3`), and concrete 2D DST-I (`unoTransformDST2D`) and periodic 2D DFT (`unoTransformDFT2D`, `map_ofReal_unoPrecondFromComplex_dft2D`) transforms. |
| `Papers/arxiv_2508_02681/HomogenizationPDE.lean` | §§5, 6, App. A | RVE cube `rveDomain` and boundary faces `rveFaceNeg`/`rveFacePos`, two-phase partitions and phase contrast, zero-mean and Dirichlet/periodic/mixed boundary conditions (with smooth non-zero polynomial witness `exists_nonzero_zeroMean_bc_fluctuation`), thermal homogenization weak form and uniform ellipticity, 2D/3D Mandel orthonormal bases, plane-strain embedding, isotropic projectors and Lamé stiffness coercivity, mechanical displacement decomposition, `nRMSE`, and `precondEffectiveness`. |
| `Papers/arxiv_2508_02681/FastTraining.lean` | §§4.1, 4.3, 4.4 | Discrete training dataset predicate `IsDiscreteTrainingData`, MSE preconditioner loss `unoTrainLoss`, Algorithm 3 naive gradient descent (`naiveGDStep`, `naiveGDRun`), unitary Plancherel loss reduction (`mseSampleLoss_unoPrecond_eq`), and condensed features, losses, Fréchet gradients, Hessians, and periodic 2D DFT bridges for $c = 1, 2$ (`unoTrainLoss_dft2D_eq_condensedLoss1`/`2`, `hasFDerivAt_condensedLoss1`/`2`, `hasFDerivAt_condensedGrad1`/`2`). |
| `Papers/arxiv_2508_02681/NewtonTraining.lean` | §4.4, App. B.2 | Three-component ($c = 3$) condensed features, loss, gradient, $6 \times 6$ block-diagonal Hessian, and periodic 2D DFT bridge (`unoTrainLoss_dft2D_eq_condensedLoss3`, `hasFDerivAt_condensedLoss3`, `hasFDerivAt_condensedGrad3`), first- and second-order Fréchet chain rules (`hasFDerivAt_comp_grad`, `hasFDerivAt_comp_hess`), derivatives of `localParam1`/`2`/`3`, condensed memory compression ratio $2 N_s / (c + 1)$ (`condensedMemoryRatio_eq`), and Algorithm 4 Newton–Raphson step (`newtonStepRepaired`, `newtonRunRepaired`, `newtonStepRepaired_quadratic_exact`). |
| `Papers/arxiv_2508_02681/HybridSolverSynthesis.lean` | §4.2.4, Alg. 2, Remark 2, §§5–6 | Exact reproduction of FANS by UNO (`unoPrecondComplex_dft2D_eq_fansPrecondMatrix2D`, `unoHilbertOp_fourier2D_eq_fansPrecond2D`), real-orthogonal and complex-unitary Algorithm 2 (`unoCGStep`, `unoCGRunIter`, `unoCGRunTol`, `unoCGStepComplex`, `unoCGRunIterComplex`, `unoCGRunTolComplex`) and exact trajectory agreement with Algorithm 1, FLOP count `unoApplyFlops`, UNO-CG finite-step and Chebyshev convergence (including periodic 2D DFT `unoCGRunIterComplex_converges_dft2D`), Remark 2 semidefinite PCG/UNO-CG convergence on $\mathrm{range}(A)$ (`pcgRunIter_semidefinite_range_converges`, `unoCGRunIter_semidefinite_range_converges`, `unoCGRunIterComplex_semidefinite_range_converges`), Dirac delta extraction (`unoPrecondReal_mulVec_single`, `unoPrecondFromComplex_mulVec_single`, `unoPrecondFromComplex_dft2D_mulVec_single`), and end-to-end homogenization + FEM + UNO-CG synthesis (`exists_periodic_dft2D_unocg_witness`). |

## Shared Mathematical Foundations Reused

The formalization states its operators, matrices, tensors, and PDE spaces directly on shared
carriers from `Mathlib`, `TauCeti`, and `PaperLib`, including:

- **2D Fourier & BCCB operators** (`PaperLib.Analysis.Fourier.CircularConvolution2D`):
  `Matrix.unitaryDFT1D`, `Matrix.unitaryDFT2D`, `Matrix.circConv2D`, `Matrix.IsBCCB2D`.
- **Finite element discretization & DST-I** (`PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic`,
  `PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Basic`): `Matrix.galerkinStiffness`,
  `Matrix.q1Stiffness2D`, `Matrix.dstMatrix`, `Matrix.dstMatrix2D`.
- **Krylov & preconditioned Conjugate Gradient theory**
  (`PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning`,
  `TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm`, `TauCeti.Analysis.Matrix.Sqrt`):
  `Matrix.pcgIterate`, `Matrix.pcgPrecondMatrix`, `Matrix.energyNorm`, `Matrix.entryZeroNorm`,
  `l2CondNumber`, `spectralCond`, `CFC.sqrt`.
- **Fourth-order elasticity tensors & Sylvester criteria**
  (`PaperLib.Analysis.Elasticity.WalpoleProjector`, `PaperLib.Analysis.Elasticity.Orthotropic`):
  `Elasticity.FourthOrderTensor`, `Elasticity.symmIdentity`, `Elasticity.sphericalProjector`,
  `Elasticity.deviatoricProjector`, `Matrix.infinitesimalStrain`, `Elasticity.IsSylvesterPosDef3`.

## Formalization Notes

This document records three minor mathematical statement discrepancies identified while formalizing
`main.tex` (Julius Herb and Felix Fritzen, *Accelerating Conjugate
Gradient Solvers for Homogenization Problems with Unitary Neural Operators*, `arXiv:2508.02681v2`,
2026-02-04), together with their compiling counterexamples and repaired formulations in
`namespace Papers.arxiv_2508_02681`.

---

### 1. Full-Grid 2D+ Mode Conjugation in Section 2.2.2 (`\eqref{eq:fno-complex-conjugate}`, `\eqref{eq:fno-def-param}`)

- **Compiled source location**: `main.tex`, Section 2.2.2, lines
  886–906 (, ,
  ; also referenced in Section 4.2.2, line 1334).
- **Source statement**: Equations `\eqref{eq:fno-complex-conjugate}` and `\eqref{eq:fno-def-param}`
  define the frequency conjugation map on $\mathbb{Z}^d$ by negating only the last coordinate,
  $$\mathrm{conj}(k_1, \dots, k_{d-1}, k_d) = (k_1, \dots, k_{d-1}, -k_d),$$
  and state that enforcing $\widehat{K}(\mathrm{conj}(k)) = \widehat{K}(k)^*$ over all
  $k \in \mathbb{Z}^d$ ensures real-valued spatial outputs of the Fourier operator (reflecting
  half-spectrum `rfftn` array indexing where only the last axis is truncated, while the paper's
  mathematical Fourier transform is written on the full grid $\mathbb{Z}^d$).
- **Counterexample**: In dimension $d \ge 2$, negating only the last coordinate leaves modes of the
  form $(k_1, \dots, k_{d-1}, 0)$ fixed even when $k_1 \not\equiv -k_1 \pmod{N_1}$. In
  `Papers/arxiv_2508_02681/GridAndNeuralOperators.lean`, `erratumModeKernel` on the $3 \times 3$
  2D grid `Fin 3 × Fin 3` satisfies `\eqref{eq:fno-complex-conjugate}` identically for every mode
  (`erratumModeKernel_paper_conjSymm`), yet maps the real discrete impulse $\delta_{(0,0)}$ to an
  output whose $(1, 0)$ imaginary part is $\frac{2}{9}\sin(2\pi / 3) = \frac{\sqrt{3}}{9} \ne 0$
  (`erratumModeKernel_impulse_im_eq`, `erratumModeKernel_impulse_im_ne_zero`).
- **Repaired formulation**: Full-grid real-valuedness of a 2D unitary DFT multiplier holds if and
  only if the multiplier satisfies full vector negation symmetry
  $\widehat{K}(-k_1, -k_2) = \overline{\widehat{K}(k_1, k_2)}$ (`trueModeConj`,
  `fnoParamKernel_conjSymm`, and `unitaryDFT2D_multiplier_real_iff` in
  `GridAndNeuralOperators.lean`).

---

### 2. Cholesky Factor Transpose Order in Section 3.2 (Line 1078)

- **Compiled source location**: `main.tex`, Section 3.2, line 1078.
- **Source statement**: For a symmetric positive definite preconditioner $P = L L^{\mathsf{T}}$ and
  symmetric positive definite stiffness matrix $A$, line 1078 writes the split-preconditioned
  matrix as $\widetilde{A} = L A L^{\mathsf{T}}$ and states that $L A L^{\mathsf{T}}$ has the same
  eigenvalues as $P A = L L^{\mathsf{T}} A$.
- **Counterexample**: Similarity of $L L^{\mathsf{T}} A$ via $L^{-1} (L L^{\mathsf{T}} A) L =
  L^{\mathsf{T}} A L$ places the transpose on the left rather than the right; when $L$ is not
  symmetric (for instance, a lower-triangular Cholesky factor with non-zero off-diagonal entries),
  $L A L^{\mathsf{T}}$ is congruent to $A$ via $L^{\mathsf{T}}$ rather than $L$ and generally has
  different eigenvalues from $P A$. In `Papers/arxiv_2508_02681/IterativeSolversAndFANS.lean`,
  `exists_cholesky_transpose_order_counterexample` exhibits a lower-triangular matrix $L$ with
  positive diagonal, $P = L L^{\mathsf{T}} \succ 0$, and $A \succ 0$ in $\mathbb{R}^{2 \times 2}$
  for which $\mathrm{tr}(L A L^{\mathsf{T}}) = 5 \ne 4 = \mathrm{tr}(P A)$ and
  $\mathrm{spectrum}\,\mathbb{R}\,(L A L^{\mathsf{T}}) \ne \mathrm{spectrum}\,\mathbb{R}\,(P A)$.
- **Repaired formulation**: `cholesky_splitPrecond_posDef_and_spectrum_eq` in
  `IterativeSolversAndFANS.lean` proves that for $P = L L^{\mathsf{T}}$ with $L$ invertible and
  $A$ symmetric positive definite, $L^{\mathsf{T}} A L$ is symmetric positive definite and shares
  both its characteristic polynomial and spectrum with $P A$.

---

### 3. Newton–Raphson Step Sign in Section 4.4, Algorithm 4 (Lines 1780–1781)

- **Compiled source location**: `main.tex`, Section 4.4, Algorithm 4,
  lines 1780–1781.
- **Source statement**: Lines 6–7 of Algorithm 4 compute the Newton step
  $\Delta\theta = H^{-1} g$ (where $g = \partial \mathcal{L} / \partial \theta$ and
  $H = \partial^2 \mathcal{L} / \partial \theta \partial \theta$) and update the weights via
  $\theta \gets \theta + \Delta\theta$, omitting the minus sign of Newton–Raphson minimization
  $\theta \gets \theta - H^{-1} g$ (compare Algorithm 3, step 6, line 1628, which writes
  $\underline{\theta} \gets \underline{\theta} - \eta \underline{g}$).
- **Counterexamples**: In `Papers/arxiv_2508_02681/NewtonTraining.lean`, both condensed-space and
  weight-space counterexamples are proved:
  1. `exists_alg4_newton_sign_counterexample`: on the strictly convex condensed scalar loss
     $\mathcal{L}(\theta) = \theta^2 - 2\theta + 1$ ($H = [2] \succ 0$) starting at $\theta_0 = 0$,
     the repaired step `newtonStepRepaired` reaches the global minimizer $\theta_1 = 1$ with
     $\mathcal{L}(1) = 0$ and $g(1) = 0$, whereas Algorithm 4's literal update `newtonStepPaper`
     steps to $\theta_1 = -1$ with $\mathcal{L}(-1) = 4 > 1 = \mathcal{L}(0)$.
  2. `exists_alg4_unoTrainLoss_weight_counterexample`: for symmetric positive definite discrete
     training data `IsDiscreteTrainingData A r s` ($A_0 = 2 I \succ 0$, $s_0 = 1$, $r_0 = 2$),
     orthogonal transform $T = I$, and the nonlinear Cholesky-like UNO parametrization
     $\psi_1(\theta) = \theta^2$ at $\theta_0 = [1]$ ($P(\theta_0) = I \succ 0$), the weight-space
     loss $\mathcal{L}(\theta) = \mathrm{unoTrainLoss}(P(\theta), r, s) = (2\theta_0^2 - 1)^2$ has
     positive definite Hessian $H(\theta_0) = [40] \succ 0$; `newtonStepRepaired` decreases the
     loss from $1$ to $49 / 625$, whereas `newtonStepPaper` increases it from $1$ to $2209 / 625$.
- **Repaired formulation**: `newtonStepRepaired` ($\theta \gets \theta - H(\theta)^{-1} g(\theta)$)
  and its multi-epoch iterate `newtonRunRepaired` are formalized in `NewtonTraining.lean`, and
  `newtonStepRepaired_quadratic_exact` proves one-step exact global minimization for any positive
  definite quadratic objective.
