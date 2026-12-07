# Phasor-Based Evolutionary De-Homogenization (`arXiv:2510.08830v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical formulation, invariants, optimality properties, and geometry-processing operators from *Data-driven multifidelity and multiscale topology optimization based on phasor-based evolutionary de-homogenization* (`arXiv:2510.08830v1`).

## Formalization Notes

Record of statement discrepancies identified in Shuzhi Xu, Yifan Guo, Hiroki Kawabe, and Kentaro Yaji, *Data-driven multifidelity and multiscale topology optimization based on phasor-based evolutionary de-homogenization* (`arXiv:2510.08830v1`, `main2.tex`).

### 1. Statement Discrepancies with Counterexamples and Repairs

#### Discrepancy #1 — Voigt stiffness frame-rotation law (`main2.tex:282–295`)

1. **Source location**: Section 2.1 (Eqs. 2–3), displayed equations for $\tilde{\mathbf{C}}^{\text{H}}$ and $\mathbf{T}(\theta)$ (`main2.tex:282–295`, `arXiv:2510.08830v1`; also referenced in Sections 4.1.1 and 4.3.1 at lines `648` and `770`).
2. **Mathematical counterexample**: The displayed matrix $\mathbf{T}(\theta)$ places factors of $2$ in column 3 (rows 1–2) and $1$ in row 3 (columns 1–2), which is the Voigt *stress* transformation matrix $T_\sigma(\theta)$, and the text forms $\tilde{\mathbf{C}}^{\text{H}} = \mathbf{T}^{\mathsf{T}}(\theta) \mathbf{C}^{\text{H}} \mathbf{T}(\theta)$. Under the standard 2D engineering Voigt convention ($\boldsymbol{\sigma}_v = (\sigma_{11}, \sigma_{22}, \sigma_{12})^{\mathsf{T}} = \mathbf{C}^{\text{H}} (\varepsilon_{11}, \varepsilon_{22}, 2\varepsilon_{12})^{\mathsf{T}}$), $\mathbf{T}^{\mathsf{T}}(\theta) \mathbf{C}^{\text{H}} \mathbf{T}(\theta)$ is the congruence action for Voigt *compliance* rather than stiffness. On the paper's own isotropic plane-stress base material from Section 3.2 ($E = 1$, $\nu = 0.3$, `main2.tex:540`), $\mathbf{C}_{\mathrm{ps}}(1, 3/10)$ is symmetric, positive definite, and physically rotation-invariant, yet at $\theta = \pi/4$ the $(1, 1)$-entry of $\mathbf{T}^{\mathsf{T}}(\pi/4) \mathbf{C}_{\mathrm{ps}}(1, 3/10) \mathbf{T}(\pi/4)$ changes from $100/91$ to $7375/9100 \neq 100/91$.
3. **Compiling Lean disproofs**:
   - Literal definition: `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.paperLiteralRotatedTensor` (`Papers/arxiv_2510_08830/MultifidelityModel.lean`).
   - Disproofs: `Elasticity.rotateCompliance2D_planeStressStiffness2D_pi_div_four_ne` (`PaperLib/Analysis/Elasticity/PlaneVoigt.lean`) and `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.paperLiteralRotatedTensor_planeStress_counterexample` (`Papers/arxiv_2510_08830/MultifidelityModel.lean`).
4. **Amended definitions and theorems**:
   - `Elasticity.voigtStrainRot2D`, `Elasticity.rotateStiffness2D`, `Elasticity.rotateStiffness2D_eq_stressRot` ($T_\varepsilon(\theta)^{\mathsf{T}} C T_\varepsilon(\theta) = T_\sigma(-\theta) C T_\sigma(-\theta)^{\mathsf{T}}$), `Elasticity.rotateStiffness2D_mul_rotateCompliance2D`, and `Elasticity.rotateStiffness2D_planeStressStiffness2D` (`PaperLib/Analysis/Elasticity/PlaneVoigt.lean`).
   - `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.rotatedHomogenizedStiffness` and `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.elementRotatedStiffness` (`Papers/arxiv_2510_08830/MultifidelityModel.lean`).

#### Discrepancy #2 — Stencil centering in bicubic deformation mutation (`main2.tex:593–596`)

1. **Source location**: Section 3.5 (Mutation; Eq. 27), displayed bicubic approximation formula (`main2.tex:593–596`, `arXiv:2510.08830v1`).
2. **Mathematical counterexample**: The displayed sum writes
   $$I_{\text{out},\mathrm{m}}(\boldsymbol{\phi}_{\mathrm{m}}(i,j)) \approx \sum_{m=-1}^{2} \sum_{n=-1}^{2} I_{\text{in},\mathrm{m}}(\boldsymbol{\phi}_{\mathrm{m}}(i+m, j+n)) \, \omega\!\big(\boldsymbol{\phi}'_{\mathrm{m}}(i,j) - \boldsymbol{\phi}_{\mathrm{m}}(i+m, j+n)\big),$$
   indexing the $4 \times 4$ stencil around the output pixel $(i, j)$ rather than the integer floor cell $(\lfloor x' \rfloor, \lfloor y' \rfloor)$ of $\boldsymbol{\phi}'_{\mathrm{m}}(i,j) = (x', y')$. Because $w_c$ vanishes outside $(-2, 2)$, centering at $(i, j)$ violates partition of unity and constant reproduction on $I_{\text{in}} \equiv 1$ at $a = -1/2$ as soon as $\boldsymbol{\phi}'_{\mathrm{m}}(i,j) \notin [i, i+1] \times [j, j+1]$: for a sub-pixel negative shift $(x', y') = (i - 1/2, j)$, the formula evaluates to $17/16 \neq 1$, and for $(x', y') = (i + 3, j)$ (inside the Section 4.2.1 perturbation radius $r_m = 20$), all 16 weights vanish and the formula returns $0 \neq 1$.
3. **Compiling Lean disproofs**:
   - Literal definition: `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.paperLiteralBicubicStencil` (`Papers/arxiv_2510_08830/RadialMutation.lean`).
   - Disproofs: `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.paperLiteralBicubicStencil_const_neg_half_shift` and `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.paperLiteralBicubicStencil_const_three_shift` (`Papers/arxiv_2510_08830/RadialMutation.lean`).
4. **Amended definitions and theorems**:
   - `CubicConvolution.bicubicConv2D` (`PaperLib/NumericalAnalysis/Approximation/CubicConvolution.lean`), centering the $4 \times 4$ stencil at $(\lfloor x' \rfloor + m, \lfloor y' \rfloor + n)$, and `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.bicubicDeformMutate`, `bicubicDeformMutate_const`, `bicubicDeformMutate_biquadratic_neg_half`, and `abs_bicubicDeformMutate_neg_half_le` (`Papers/arxiv_2510_08830/RadialMutation.lean`).

#### Discrepancy #3 — Regularity order of Keys cubic convolution at $a = -0.5$ (`main2.tex:608–609`)

1. **Source location**: Section 3.5 (Mutation), discussion following the Keys cubic convolution kernel equation (Eq. 28; `main2.tex:608–609`, `arXiv:2510.08830v1`).
2. **Mathematical counterexample**: The text states that adopting $a = -0.5$ in the Keys cubic convolution kernel $w_c$ "ensures smooth transitions and second-order continuity". While $a = -0.5$ yields global $C^1$ regularity (`ContDiff ℝ 1`) and quadratic polynomial exactness ($O(h^3)$ truncation accuracy), neither $w_a$ for any $a \in \mathbb{R}$ nor the 2D bicubic interpolant on the unit discrete impulse grid $I_\delta(i, j) = \delta_{i,0}\delta_{j,0}$ belongs to $C^2$: at $a = -0.5$, the one-sided second derivatives of $w_{-0.5}$ jump at $r = 1$ ($4$ vs. $2$) and at $r = 2$ ($-1$ vs. $0$).
3. **Compiling Lean disproofs**:
   - `CubicConvolution.not_contDiff_two_keysKernel_neg_half_witness` (`PaperLib/NumericalAnalysis/Approximation/CubicConvolution.lean`).
   - `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.unitImpulseGrid` and `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.not_contDiff_two_bicubicConv2D_unitImpulse` (`Papers/arxiv_2510_08830/RadialMutation.lean`).
4. **Amended theorems**:
   - `CubicConvolution.contDiff_one_keysKernel`, `CubicConvolution.contDiff_one_bicubicConv2D`, `CubicConvolution.bicubicConv2D_biquadratic_neg_half` (`PaperLib/NumericalAnalysis/Approximation/CubicConvolution.lean`), and `Papers.arxiv_2510_08830.EvolutionaryDehomogenization.contDiff_one_bicubicDeformField` (`Papers/arxiv_2510_08830/RadialMutation.lean`).

---

### 2. Formalization Notes and Standing Conventions

- **Equal Arc-Length Resampling right endpoint (`main2.tex:441, 444`, Section 2.2.2)**: The resampling formula writes $s_i \le (k - 1)\Delta s < s_{i+1}$ for $k \in \{1, \dots, N_{\mathrm{ear}}\}$ and divides by $N_{\mathrm{ear}} - 1$. At the terminal sample $k = N_{\mathrm{ear}}$, $(k - 1)\Delta s = L = s_{N_{\mathrm{msa}}}$ sits at the closed endpoint $\mathbf{p}_{\mathrm{int}}^{(N_{\mathrm{msa}})}$, and defining $\Delta s$ requires $N_{\mathrm{ear}} \ge 2$. `arcLengthParam` and `earResample` (`Papers/arxiv_2510_08830/GeometryExtraction.lean`) handle the full closed interval $[0, L]$ via $s \in [s_i, s_{i+1}]$ and `N_ear = m + 2`.
- **VAE variance positivity (`main2.tex:576`, Section 3.4)**: The closed-form KL divergence formula $\mathcal{L}_{\mathrm{KL}} = -\frac{1}{2}\sum_{i=1}^{N_{\mathrm{lat}}} (1 + \log \sigma_i^2 - \mu_i^2 - \sigma_i^2)$ assumes nonvanishing standard deviations $\sigma_i \neq 0$, made explicit on `klDiv_vaePosterior_prior`, `vaeKlLoss_nonneg`, and `vaeKlLoss_eq_zero_iff` (`Papers/arxiv_2510_08830/LatentEvolution.lean`).
- **Duplicate LaTeX label `eq:macro-rho` (`main2.tex:649, 771`)**: The label `eq:macro-rho` appears on both the density-coupled tensor equation in Section 4.1.1 and the SIMP-coupled tensor equation in Section 4.3.1; both models are formalized cleanly in `Papers/arxiv_2510_08830/MultifidelityModel.lean`.

## Source & Attribution

- **Title**: Data-driven multifidelity and multiscale topology optimization based on phasor-based evolutionary de-homogenization
- **Authors / Creators**: Shuzhi Xu, Yifan Guo, Hiroki Kawabe, Kentaro Yaji
- **Copyright**: Copyright © 2025 the author(s), retained under the source license.
- **Source**: [https://arxiv.org/abs/2510.08830v1](https://arxiv.org/abs/2510.08830v1) (`arXiv:2510.08830v1`, `math.OC`, 2025-10-09; `main2.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules ([`Papers/arxiv_2510_08830.lean`](Papers/arxiv_2510_08830/) and [`Papers/arxiv_2510_08830/*.lean`](.)) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint. Mathematical definitions, algorithmic operators, and structural properties were translated and proved in Lean 4 using standard Lean axioms, with three source-statement discrepancies documented in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

This formalization covers all formalizable mathematical components of Sections 2–4 in `main2.tex`: Rank-2 microstructure parameterization, bivariate polynomial surrogate fitting, 2D Voigt elasticity tensor rotations, global PCA dimensionality reduction, phasor-based de-homogenization, Marching Squares boundary extraction, Equal Arc-Length Resampling and Hausdorff shape accuracy, multi-objective Pareto sorting and low-fidelity elastic equilibrium, VAE Gaussian reparameterization and KL regularization, radial bicubic deformation mutation, and density/SIMP parameterizations. Empirical finite-element, CAD meshing, and runtime software experiments in Section 4 (COMSOL Multiphysics, MATLAB, and TensorFlow simulations) lie outside the formal mathematical scope.

- Umbrella module: [`Papers/arxiv_2510_08830.lean`](Papers/arxiv_2510_08830/) (`Papers.arxiv_2510_08830`, declarations in `namespace Papers.arxiv_2510_08830.EvolutionaryDehomogenization`).
- Supporting mathematical infrastructure:
  - `PaperLib.Analysis.Elasticity.PlaneVoigt`: 2D Voigt stress and engineering-strain representations, Reuter conjugation, transpose duality, stiffness/compliance frame rotations, orthotropic Sylvester positive definiteness, and isotropic plane-stress tensors.
  - `PaperLib.NumericalAnalysis.Approximation.CubicConvolution`: Keys (1981) cubic convolution kernels, $C^1(\mathbb{R})$ vs. $\neg C^2(\mathbb{R})$ regularity, stencil moments, 1D/2D biquadratic polynomial reproduction at $a = -1/2$, and uniform $25/16$ Lebesgue stability.
  - `PaperLib.Optimization.Multiobjective.Basic`, `PaperLib.InformationTheory.KullbackLeibler.Gaussian`, and `PaperLib.LinearAlgebra.TensorProduct.ModeProduct`.

| Module | Source section (`main2.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`MultifidelityModel.lean`](Papers/arxiv_2510_08830/MultifidelityModel.lean) | Sections 2.1, 4.1.1, 4.3.1 | `IsDensityField`, `IsAdmissibleMicrostructureField`, `bivariatePolyEval`, `bivariateLeastSquaresLoss`, `isMinOn_bivariateLeastSquaresLoss_iff_normal`, `orthotropicSurrogateTensor`, `paperLiteralRotatedTensor`, `rotatedHomogenizedStiffness`, `elementRotatedStiffness`, `pcaEncode`, `pcaDecode`, `pcaReconstruct`, `frobenius_norm_sq_pca_pythagoras`, `frobenius_norm_pca_best_approx`, `macroDensityWidths`, `DoubleClampedBoxFeasible`, `simpBarWidth`, `latentToDehomogenizedField`, `binaryMicrostructureBool_msaEdgeInterp_bridge`, `mftd_endToEnd_intendedDomain_witness` |
| [`PhasorDehomogenization.lean`](Papers/arxiv_2510_08830/PhasorDehomogenization.lean) | Section 2.2.1 | `laminationDir`, `orthonormal_laminationDir`, `anisotropicDistSq`, `phasorKernel`, `globalPhasorField`, `norm_globalPhasorField_le_one`, `sawtoothPeriodic`, `demodulatedPhase`, `symmetricDemodPhase`, `laminationLayer`, `binaryMicrostructureSet`, `binaryMicrostructureBool`, `volume_demodulatedPhase_lt_one_period`, `twoElementWitness_valid` |
| [`GeometryExtraction.lean`](Papers/arxiv_2510_08830/GeometryExtraction.lean) | Section 2.2.2 | `binarizeCorner`, `msaCaseCode`, `HasIsoCrossing`, `msaEdgeInterp`, `msaEdgeInterp_mem_segment`, `cumArcLength`, `totalArcLength`, `arcLengthParam`, `norm_arcLengthParam_sub_le`, `earStep`, `earResample`, `hausdorffDist_earResample_curve_le`, `shapeDeviation`, `shapeDeviation_eq_max_sup_inf`, `geomAccuracy`, `geomAccuracy_ear_curve_lower_bound`, `lShapedPolyline_ear_witness` |
| [`LatentEvolution.lean`](Papers/arxiv_2510_08830/LatentEvolution.lean) | Sections 3.1–3.4 | `biObjective`, `ParetoDominates`, `isEfficient_iff_no_paretoDominates`, `nonDominatedFront`, `nonDominatedFront_nonempty`, `exists_dominating_in_nonDominatedFront`, `nonDominatedFront_strict_tradeoff`, `potentialEnergy`, `existsUnique_equilibrium_of_posDef`, `compliance_pos_of_posDef`, `equilibrium_iff_isMinOn_potentialEnergy`, `LowFidelityFeasible`, `vaeReparam`, `map_vaeReparam_stdGaussian`, `vaeKlLoss`, `klDiv_vaePosterior_prior`, `vaeKlLoss_nonneg`, `vaeTotalLoss` |
| [`RadialMutation.lean`](Papers/arxiv_2510_08830/RadialMutation.lean) | Sections 3.5, 4.2.1 | `gridPoint`, `radialAttenuation`, `radialAttenuation_eq_zero_iff`, `radialAttenuation_anti_dist`, `deformedSampleCoord`, `bicubicDeformMutate`, `bicubicDeformMutate_eq_of_le_dist`, `bicubicDeformMutate_biquadratic_neg_half`, `abs_bicubicDeformMutate_neg_half_le`, `contDiff_one_bicubicDeformField`, `paperLiteralBicubicStencil_const_neg_half_shift`, `not_contDiff_two_bicubicConv2D_unitImpulse`, `lBracketMutation_witness` |

## Verification Commands

```bash
lake build PaperLib.Analysis.Elasticity.PlaneVoigt PaperLib.NumericalAnalysis.Approximation.CubicConvolution Papers.arxiv_2510_08830
lake exe runLinter --no-build PaperLib.Analysis.Elasticity.PlaneVoigt PaperLib.NumericalAnalysis.Approximation.CubicConvolution Papers.arxiv_2510_08830
lake exe axioms --module PaperLib.Analysis.Elasticity.PlaneVoigt
lake exe axioms --module PaperLib.NumericalAnalysis.Approximation.CubicConvolution
lake exe axioms --module Papers.arxiv_2510_08830
```
