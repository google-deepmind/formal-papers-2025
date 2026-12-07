# Energy Dissipation Law and Maximum Bound Principle-Preserving Linear BDF2 Schemes with Variable Steps for the Allen–Cahn Equation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bingyin Zhang, Hongfei Fu, Rihui Lan, and Shusen Xie, *Energy dissipation law and maximum bound principle-preserving linear BDF2 schemes with variable steps for the Allen-Cahn equation*, `arXiv:2502.04616` (DOI `10.1007/s10915-025-03077-8`, *J. Sci. Comput.*, 101:51, 2025).

All declarations reside in `namespace Papers.arxiv_2502_04616` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Energy dissipation law and maximum bound principle-preserving linear BDF2 schemes with variable steps for the Allen-Cahn equation*
- **Author(s)**: Bingyin Zhang, Hongfei Fu, Rihui Lan, Shusen Xie
- **Copyright**: Copyright © 2025 Bingyin Zhang, Hongfei Fu, Rihui Lan, Shusen Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.04616 (`arXiv:2502.04616v2`); DOI: https://doi.org/10.1007/s10915-025-03077-8; J. Sci. Comput., 101:51, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every theorem in `Papers.arxiv_2502_04616` depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical Scope**: All definitions, structural assumptions (**A1**–**A2**), lemmas, theorems, remarks, and appendices (Sections 1–4 and Appendices A–C of `Linear_BDF2_sESAV.AllenCahn.tex`) are formalized, including positive definiteness of variable-step BDF2 kernels (`lem:BDF2_P1`), kernel recombination and the DCC Grönwall lemma (`lem:Gron`), the piecewise cubic Hermite cutoff functional `auxCutoffV`, discrete $L^2$ and $L^\infty$ operator estimates (`lem:MBP_left`, `lem:boundQ`, Remark `rem:Neumann_3D`), unique solvability and discrete maximum bound principles for BDF2-sESAV-I/II/III (`lem:MBP_BDF1`, `thm:MBP_2`, `rem:MBP0`, `rem:MBP`), modified energy dissipation (`thm:energy_2`), $H^1$/$R$ and $L^\infty$ error estimates (`lem:estig`, `lem:estihat`, `thm:ErrR`, `thm:ErrPhi`), original-vs-modified energy approximation (`thm:Err_Energy`), global trajectory existence/uniqueness, and a non-degenerate graded-step joint non-vacuity witness. Section 5 (`Numerical experiments`) consists of empirical convergence plots and long-time simulation figures rather than theorem statements.
- **Reused Upstream Modules**:
  - `PaperLib.NumericalAnalysis.TimeIntegration.VariableStepBDF.Basic` (`vBDF2Coeff0`, `vBDF2Coeff1`, `vBDF2Coeff2`, `vBDF2RatioFactor`, `vBDF2ZeroStabBound`, `norm_vBDF2_truncation_le`, `monotoneOn_vBDF2RatioFactor`)
  - `PaperLib.NumericalAnalysis.FiniteDifference.{PeriodicLaplacian2D,DirichletLaplacian2D,BoxNeumannLaplacian,NeumannLaplacian2D}` (`Matrix.periodicLaplacian2D`, `Matrix.periodicDiffX`, `Matrix.periodicDiffY`, `Matrix.neumannLaplacian2D`, `Matrix.neumannLaplacian3D`, `centeredSecondDiff_sub_iteratedDeriv_two_le`)
  - `Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule` (`trapezoidal_integral`, `trapezoidal_error_le_of_c2`)

## Formalization Notes

- **Temporal step-ratio index range (`2 ≤ k ≤ n + 1` / `2 ≤ k ≤ N + 1`)**: In Lemma 2.1 (`lem:BDF2_P1`), the source preprint states the step-ratio bound `0 < r_k < r_{\max} := 4.864 - \delta` for `2 ≤ k ≤ n`, whereas `G[w^n]` depends on `r_{n+1}` (and the paper's own proof checks `r_2` when `n = 1` and concludes `k ≥ 2`). Accordingly, `bdf2Kernel_posDef` and downstream theorems (`discreteInner_bdf2Diff_nablaTau_ge`, `bdf2_sESAV1_energy_dissipation_sharp`, `bdf2_sESAV1_energy_dissipation`, `thm_ErrR`, `thm_ErrPhi`, `thm_Err_Energy`) require `P.ratio k ≤ 4.864 - δ` for `2 ≤ k ≤ n + 1` (respectively `2 ≤ k ≤ N + 1`).
- **Domain of `F_deriv` in `ContinuousAllenCahnEstigData` and `ContinuousAllenCahnData`**: The potential differentiability field `F_deriv` is stated on the invariant interval `∀ z ∈ Set.Icc (-β) β, HasDerivAt F (-f z) z` rather than globally on `ℝ`, so singular potentials on `(-1, 1)` such as the Flory–Huggins potential `fhPotential` (with `β ∈ (0, 1)`) directly instantiate the continuous PDE data structures without off-interval extension.
- **Minor internal proof repairs**:
  - In eq. (3.4) (`Formula:new_ker_2`), the recurrence `d^{(n)}_k = η d^{(n)}_{k-1}` holds for `1 ≤ k ≤ n` when `n = 1` and for `2 ≤ k ≤ n` when `n ≥ 2` (since for `n ≥ 2`, `d^{(n)}_1 = b^{(n)}_0 η + b^{(n)}_1 ≠ η b^{(n)}_0`); `TemporalPartition.recombinedKernel_succ_eq` formalizes the exact range `2 ≤ k ∨ (n = 1 ∧ 1 ≤ k)`.
  - In `thm_ErrR_threshold` (Appendix B/C), the Young-inequality absorption of `J_1 + J_3` against `δ ‖∇_τ e_φ^n‖^2 / (64 τ_n)` yields `C_hat = (128 Kbar^2 + 512 κ^2 β^2) L^2 / δ` (a factor-of-2 correction over the corresponding constant in the preprint).

## Module Map

- `Papers/arxiv_2502_04616.lean`: Root module re-exporting all submodules.
- `Papers/arxiv_2502_04616/TemporalKernels.lean`: Variable-step temporal partition `TemporalPartition`, discrete backward differences `nablaTau`, `bdf1Diff`, `bdf2Diff`, BDF2 convolution kernels `bdf2Kernel`, and `bdf2Kernel_posDef` (`lem:BDF2_P1`).
- `Papers/arxiv_2502_04616/KernelRecombination.lean`: Recombined kernels `recombinedKernel`, recombined states `recombinedSeq`, `optimalEta`, `etaStepBoundCoeff_properties` (`rem:eta`), and DCC Grönwall inequality `recombined_discrete_gronwall` (`lem:Gron`).
- `Papers/arxiv_2502_04616/AuxCutoff.lean`: Reaction MBP condition `HasSignMBP`, stabilized bound `stabilized_reaction_bound` (`lem:MBP_right`), assumptions `AuxCutoffA1`/`AuxCutoffA2`, concrete piecewise cubic Hermite cutoff `auxCutoffV`, and double-well/Flory–Huggins potentials (`dwPotential`, `dwReaction`, `fhPotential`, `fhReaction`).
- `Papers/arxiv_2502_04616/DiscreteOperators.lean`: Discrete $L^2$/$L^\infty$ norms, 2D periodic Laplacian `discreteLaplacian2D` and gradient `discreteGrad2D`, integration by parts, `linfty_diag_dom_lower` (`lem:MBP_left`), `recombinedOpQ_linfty_le` (`lem:boundQ`), 2D/3D Neumann operators (`rem:Neumann_3D`), and 2D trapezoidal quadrature / 5-point stencil error bounds.
- `Papers/arxiv_2502_04616/SchemeAndMBP.lean`: BDF1 predictor `IsBDF1PredictorStep`, BDF2-sESAV-I/II/III schemes and unique single-step solvability (`existsUnique_bdf2sESAV1Step`, `def:other_S`), `bdf1_predictor_mbp` (`lem:MBP_BDF1`), `bdf2_sESAV1_mbp` (`thm:MBP_2`), `bdf2_sESAV1_penalty_bound` (`rem:MBP`), and `bdf2_sESAV2_mbp`/`bdf2_sESAV3_mbp` (`rem:MBP0`).
- `Papers/arxiv_2502_04616/EnergyStability.lean`: Original discrete energy `discreteOrigEnergy`, modified energy `discreteModEnergy`, `bdf2_sESAV1_energy_dissipation` (`thm:energy_2`), and uniform bounds `bdf2_sESAV1_R_and_grad_bounded`.
- `Papers/arxiv_2502_04616/ErrorEstimates.lean`: Discretization-independent continuous Allen–Cahn PDE data structures `ContinuousAllenCahnEstigData`, `ContinuousAllenCahnPredData`, `ContinuousAllenCahnData`, `RExact_hasDerivWithinAt`, `discreteOrigEnergy_gridSample_zero_le`, error grid functions `ePhiHat`, `ePhi`, `eR`, quadrature bounds, and `estig_bound` (`lem:estig`).
- `Papers/arxiv_2502_04616/TruncationEstimates.lean`: BDF1 predictor error estimate `estihat_l2_bound`/`estihat_linfty_bound` (`lem:estihat`) and truncation errors `truncErr1`, `truncErr2`, `truncErr3` with uniform bounds.
- `Papers/arxiv_2502_04616/DiscreteGronwallAndSteps.lean`: Maximum stepsize `TemporalPartition.maxTau`, explicit/implicit variable-step discrete Grönwall inequalities, stepsize threshold `thm_ErrR_threshold`, and stepwise phase-field $H^1$ error estimate `step_energy_phi_estimate`.
- `Papers/arxiv_2502_04616/StepEnergyREstimate.lean`: Stepwise auxiliary-variable estimate `step_energy_R_estimate` for Appendix C.
- `Papers/arxiv_2502_04616/ErrREstimate.lean`: Theorem `thm_ErrR` (`thm:ErrR`, uniform constants for the $\mathcal{O}(\tau + h^2)$ bound on $e_R^n$ and sharpened $\mathcal{O}(\tau^2 + h^2)$ $H^1$-norm bound on $e_\phi^n$).
- `Papers/arxiv_2502_04616/ErrPhiEstimate.lean`: Theorem `thm_ErrPhi` (`thm:ErrPhi`, uniform $\mathcal{O}(\tau^2 + h^2)$ $L^\infty$-norm error bound for $e_\phi^n$).
- `Papers/arxiv_2502_04616/EnergyApproxEstimate.lean`: Theorem `thm_Err_Energy` (`thm:Err_Energy`, uniform energy-approximation constant), global trajectory well-posedness `existsUnique_bdf2sESAV1Solution`, and joint non-vacuity witness `joint_nonvacuity_bdf2_sESAV1`.
