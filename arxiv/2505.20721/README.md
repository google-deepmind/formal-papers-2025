# Recurrent Neural Operators: Stable Long-Term PDE Prediction (`arXiv:2505.20721v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, neural operator architectures, autoregressive error bounds, universal approximation results, and benchmark PDE formulations in Zaijun Ye, Chen-Song Zhang, and Wansheng Wang, *"Recurrent Neural Operators: Stable Long-Term PDE Prediction"* (`arXiv:2505.20721v1`).

## Formalization Notes

Source version checked: `arXiv:2505.20721v1` (`RNO.tex`).

- **Universal Approximation (Appendix B, Lemma 1, `RNO.tex:468-476`)**:
  - `RNO.tex` states Lemma 1 for continuous operators $\mathcal{O}^* : H^s(\Omega) \to H^r(\Omega)$ citing Theorem 3.1 of He et al. (2024) for MgNO. In `Papers/arxiv_2505_20721/MgNOBounds.lean`, `exists_neuralOperator_approx_compact` specializes the domain and codomain to 2D periodic Sobolev spaces `UnitAddTorus.PeriodicSobolev 2 1 s → UnitAddTorus.PeriodicSobolev 2 1 r` on $\Omega = [0, 1]^2$ with integer orders `s, r : ℕ` (matching the 2D periodic benchmark PDE setting of Appendix C), and realizes the approximating operator as a finite-band Fourier encoder, a sigmoid `NeuralNetwork.ANN`, and Fourier decoder (`PeriodicSobolevNeuralOperator`) rather than `mkMultigridNeuralOperator` (whose single-space `V → V` V-cycle structure does not change Sobolev regularity `s → r` and whose pointwise sigmoid activation on $H^r_{\mathrm{per}}$ for `r ≥ 1` requires higher-order Sobolev Nemytskii composition theorems).
  - Companion theorem `exists_mgno_grid_approx_compact` directly establishes compact-set universal approximation for the genuine MgNO V-cycle architecture `mkMultigridNeuralOperator` using 2-level convolutional `MultigridHierarchy` V-cycles `gridConvVCycle` on discretized 2D periodic grids `Fin (2 * h) × Fin (2 * w) → ℝ` with coarse grid `Fin h × Fin w → ℝ` (`0 < h`, `0 < w`, `conv2DGridCLM`, `stridedRestrict2DCLM`, `transposedProlong2DCLM`), constant first-layer bias `b0`, `affineBias`, and pointwise `Real.sigmoid` activation.
- **Navier–Stokes Biot–Savart / Stream-Function Convention (Appendix C.4, `RNO.tex:591-603`)**:
  `RNO.tex` states $\partial_t w + u \cdot \nabla w = \nu \Delta w + f$ with $\nabla \cdot u = 0$ and the Biot–Savart relation between velocity $u$ and vorticity $w$ without fixing a stream-function sign convention. `BenchmarkPDEs.lean` formalizes the velocity via $u = \nabla^\perp \psi = (-\partial_{x_1}\psi, \partial_{x_0}\psi)$ (`ops.perpGrad ψ`) paired with $\Delta \psi = w$ (`IsStreamFunction ops w ψ`), so that both $\nabla \cdot u = 0$ (`isDivergenceFree2D_perpGrad`) and $\nabla \times u = \partial_{x_0} u_1 - \partial_{x_1} u_0 = \Delta \psi = w$ (`curl2D_perpGrad_eq_of_isStreamFunction`) hold coherently.
- **Theorem 1 Explicit Hypotheses (`RNO.tex:197-210`, `478-549`)**:
  In `ErrorPropagation.lean`, the asymptotic $O(\Delta t^2)$ Euler truncation residual in `RNO.tex` is expressed via an explicit non-negative truncation constant `M : ℝ` (`‖u (n + 1) - (u n + dt • D (u n) f)‖ ≤ M * dt ^ 2`), and the universal approximation and Lipschitz assumptions used in the Appendix B proof are stated as explicit hypotheses (`hLip`, `hTF_approx`, `hRNO_approx`).

## Source & Attribution

- **Title**: *Recurrent Neural Operators: Stable Long-Term PDE Prediction*
- **Author(s)**: Zaijun Ye, Chen-Song Zhang, Wansheng Wang
- **Copyright**: Copyright © 2025 Zaijun Ye, Chen-Song Zhang, Wansheng Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.20721 (`arXiv:2505.20721v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations reside in `namespace Papers.arxiv_2505_20721` across four modules:

- **`Papers/arxiv_2505_20721/Architecture.lean`** (Section 1 Eq. 1, Section 3.1 Eqs. 2–3, Appendix A.1–A.2):
  - Time-dependent PDE evolution problem (`EvolutionProblem`, `IsEvolutionSolution`).
  - General deep neural operator architecture (`DeepNeuralOperator`, `DeepNeuralOperator.eval`, `affineBias`, `norm_affineBias_sub_le`).
  - Fourier Neural Operator layer (`FNOLayer`, `FNOLayer.eval`, `FNOLayer.unitaryDFT2D_mulVec_eval`, `FNOLayer.norm_sq_eval_le`) built on 2D unitary discrete Fourier transforms and circular convolutions.
  - Multigrid Neural Operator (MgNO) V-cycle hierarchy (`residualCorrectionStep`, `residualCorrection`, `mgnoRestrict`, `mgnoProlong`, `MultigridLevelData`, `MultigridHierarchy`, `MultigridHierarchy.vCycleEval`, `conv2DGridCLM`, `stridedRestrict2DCLM`, `transposedProlong2DCLM`).
- **`Papers/arxiv_2505_20721/ErrorPropagation.lean`** (Section 3.2 Eqs. 4–7, Section 3.3 Theorem 1, Appendix B, Appendix D.3):
  - Forward Euler time-stepping (`eulerStep`, `IsEulerSequence`), Teacher Forcing single-step objective (`teacherForcingLoss`, `teacherForcingLoss_eq_zero_iff`), Recurrent Neural Operator (RNO) rollout (`autoregressiveRollout`), trajectory training loss (`rnoTrajectoryLoss`, `rnoTrajectoryLoss_eq_zero_iff`), and maximum horizon error (`horizonMaxError`).
  - Teacher Forcing stability bound (`theorem_error_estimate_tf`), RNO rollout stability bound (`theorem_error_estimate_rno`), and the combined error estimate comparison (`theorem_error_estimate_comparison`, `theorem_error_estimate_comparison_timeDep`, `rno_bound_lt_tf_bound`) proving that RNO reduces the per-step error amplification factor relative to Teacher Forcing.
  - Mean relative $L^2$ evaluation metric (`meanRelativeL2Error`, `meanRelativeL2Error_nonneg`, `meanRelativeL2Error_self`, `meanRelativeL2Error_smul`).
- **`Papers/arxiv_2505_20721/MgNOBounds.lean`** (Appendix B Proposition 1 and Lemma 1):
  - Boundedness and global Lipschitz continuity of MgNO V-cycles and deep neural operators (`residualCorrection_bounded`, `multigridHierarchy_vCycle_bounded`, `deepNeuralOperator_lipschitz`, `mgno_bounded`, `mgno_vCycle_bounded`, `concreteGridVcycleHierarchy`, `gridConvVCycle`), formalizing Proposition 1.
  - Universal approximation of continuous operators on compact subsets of $H^s_{\mathrm{per}}([0,1]^2)$ (`periodicFourierEncode`, `periodicFourierDecode`, `PeriodicSobolevNeuralOperator`, `PeriodicSobolevNeuralOperator.eval_def`, `PeriodicSobolevNeuralOperator.continuous_eval`, `exists_neuralOperator_approx_compact`) and on compact subsets of discretized 2D periodic grids for `mkMultigridNeuralOperator` with `gridConvVCycle` (`exists_mgno_grid_approx_compact`), formalizing Lemma 1.
- **`Papers/arxiv_2505_20721/BenchmarkPDEs.lean`** (Appendix C.1–C.5, Eq. 15):
  - 2D periodic differential calculus (`IsPeriodic2D`, `Periodic2DDiffOps`, `coordDiffOps`, `trigMode2D`, `curl2D`) and benchmark PDE formulations for transient heat conduction (`heatConductionProblem`), Allen–Cahn (`allenCahnProblem`), Cahn–Hilliard (`cahnHilliardProblem`, `cahnHilliard_zero_mean_mode`), and 2D Navier–Stokes in vorticity form (`navierStokesVorticityProblem`, `IsStreamFunction`, `isDivergenceFree2D_perpGrad`, `curl2D_perpGrad`, `curl2D_perpGrad_eq_of_isStreamFunction`).
  - Periodic Gaussian process covariance kernel (`periodicGPKernel`) with symmetry, unit diagonal, positivity, upper bound $1$, $\mathbb{Z}^2$-periodicity, and positive semidefiniteness (`periodicGPKernel_posSemidef`).

## Verification & Scope

- Every mathematical definition, equation, proposition, lemma, and theorem in `RNO.tex` (Sections 1, 3.1–3.3, and Appendices A–C and D.3) is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical experimental tables, runtime timings, and training curves in Section 4 and Appendix D.1–D.2 are empirical benchmark measurements outside formal proof scope.
