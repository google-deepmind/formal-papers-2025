# Numerical Solution of Mixed-Dimensional PDEs Using a Neural Preconditioner (`arXiv:2505.08491v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, remarks, and solver
constructions in Nunzio Dimola, Nicola Rares Franco, and Paolo Zunino, *"Numerical Solution of
Mixed-Dimensional PDEs Using a Neural Preconditioner"* (`arXiv:2505.08491v1`, 2025), inside
`namespace Papers.arxiv_2505_08491`.

## Formalization Notes

The notes below record minor mathematical discrepancies and dimensional adjustments observed in the
compiled LaTeX source of Nunzio Dimola, Nicola Rares Franco, and Paolo Zunino, *"Numerical Solution of
Mixed-Dimensional PDEs Using a Neural Preconditioner"* (`arXiv:2505.08491v1`), together with the
corresponding repairs and counterexamples formalized in `namespace Papers.arxiv_2505_08491` under
standard Lean axioms.

1. **Repeated trial argument in the 1D term of the coupled weak form (`preprint.tex`, Section 2.1,
   line 189)**.
   - *Source statement*: Following Eq. (2), the unnumbered display defines
     $a^\mu(u, v) = a_\Omega(u_\Omega, v_\Omega) + a_\Lambda^\mu(u_\Lambda, u_\Lambda) +
     b_\Lambda^\mu(\mathcal{T}_\Lambda u_\Omega - u_\Lambda, \mathcal{T}_\Lambda v_\Omega -
     v_\Lambda)$, repeating $u_\Lambda$ in both slots of $a_\Lambda^\mu$.
   - *Counterexample & repair*: Whenever $V_\Lambda$ is nontrivial and $a_\Lambda^\mu$ is coercive,
     evaluating $a_\Lambda^\mu(u_\Lambda, u_\Lambda)$ makes the form neither additive in the test
     argument $v$ nor symmetric (`printedMixedDimDisplay_not_symm_not_linear_right`, instantiated
     on the genuine Sobolev spaces $H^1(\Omega) \times H^1_{0, \{0\}}(0, 1)$ over nested 3D balls
     with the Lipschitz frontier-trace and cross-sectional-average operator `sobolevTraceAvgOp` in
     `exists_measureTheory_mixedDim_coercive_operator` and
     `exists_printed_mixedDim_display_not_symm_not_linear_right` in
     [`MixedDimensionalModel.lean`](Papers/arxiv_2505_08491/MixedDimensionalModel.lean)). The bilinear
     form `mixedDimBilin` replaces $a_\Lambda^\mu(u_\Lambda, u_\Lambda)$ with
     $a_\Lambda^\mu(u_\Lambda, v_\Lambda)$.

2. **Dimension of the 1D solution vector in the acceptable right-hand side set $\mathcal{B}$
   (`preprint.tex`, Section 2.2, Eq. (11), lines 304–306)**.
   - *Source statement*: The definition of $\mathcal{B}$ writes $\mathbf{x} \in
     \mathbb{R}^{N_h^\Omega}$ in the condition $(K_{11}^\mu + 2\pi\epsilon M_{11,h}^\mu)
     \mathbf{x} = \mathbf{f}_h^\mu$ and $-2\pi\epsilon M_{01,h}^\mu \mathbf{x}$.
   - *Formalization adjustment*: Because $K_{11}^\mu + 2\pi\epsilon M_{11,h}^\mu$ acts on the 1D
     discrete space of dimension $N_h^\Lambda$ (`n₁`) and $M_{01,h}^\mu$ maps
     $\mathbb{R}^{N_h^\Lambda} \to \mathbb{R}^{N_h^\Omega}$, `acceptableRhsSet` in
     [`MixedDimensionalModel.lean`](Papers/arxiv_2505_08491/MixedDimensionalModel.lean) types the 1D solution vector as
     `x : Fin n₁ → ℝ` (matching $\mathbb{R}^{N_h^\Lambda}$).

3. **Convexity / absolute-retract hypothesis for Dugundji extension (`preprint.tex`, Section 3.1,
   Remark 4, line 372)**.
   - *Source statement*: Remark 4 assumes that $\mathcal{P}$ is compact and $\mathscr{F}: \mu
     \mapsto b^\mu$ is continuous and injective, and states that $\mathscr{F}^{-1}:
     \mathscr{F}(\mathcal{P}) \to \mathcal{P}$ can be extended continuously to $V' \supset
     \mathscr{F}(\mathcal{P})$ via Dugundji's extension theorem (Dugundji, 1951).
   - *Counterexample & repair*: Compactness of $\mathcal{P}$ alone does not permit continuous
     extension to the connected dual space $V'$ when $\mathcal{P}$ is disconnected: for compact
     $\mathcal{P} = \{0, 1\} \subset \mathbb{R}$ and Hilbert space $V = \mathbb{R}^2$, no
     continuous left inverse $g : V' \to \mathcal{P}$ of a continuous injective map $b:
     \mathcal{P} \to V'$ exists (`not_exists_continuous_leftInverse_twoPoint` in
     [`OperatorPreconditioning.lean`](Papers/arxiv_2505_08491/OperatorPreconditioning.lean)). Dugundji's theorem applies
     when $\mathcal{P}$ is an absolute retract for metrizable spaces
     (`exists_dugundji_implicitPreconditioner`) and in particular when $\mathcal{P}$ is a nonempty
     compact convex subset of a locally convex topological vector space
     (`exists_dugundji_implicitPreconditioner_of_convex`).

4. **Repeated-sample double counting in the indicator-sum empirical kernel (`preprint.tex`,
   Section 3.2, Eq. (15) empirical risk definition, lines 407 and 413–415)**.
   - *Source statement*: For an i.i.d. sample $\mu_1, \dots, \mu_{N_{\mathcal{P}}} \sim \varrho$,
     Section 3.2 defines $\varrho_{N^{\mathcal{K}^\mu}} = \sum_{j=1}^{N_{\mathcal{P}}}
     \mathbf{1}_{\{\mu_j\}}(\mu) \varrho_{N_{\mathcal{K}^{\mu_j}}}$ and equates the iterated
     integral against $\varrho_{N_{\mathcal{K}^\mu}}(dv)\varrho_{N_{\mathcal{P}}}(d\mu)$ to the
     empirical double average in Eq. (15) (whose outer sum upper limit is written as $N$ rather than
     $N_{\mathcal{P}}$ on line 414).
   - *Counterexample & repair*: When an i.i.d. draw repeats a parameter value ($\mu_{j_1} =
     \mu_{j_2}$ for $j_1 \ne j_2$, e.g. under an atomic parameter distribution on compact convex
     $\mathcal{P} = [0, 1]$ with Hilbert space $V = \mathbb{R}^2$), the indicator sum accumulates
     both summands at the repeated parameter and strictly exceeds the empirical double average
     (`exists_populationRisk_empiricalKernel_ne_empiricalRisk` in
     [`OperatorPreconditioning.lean`](Papers/arxiv_2505_08491/OperatorPreconditioning.lean)). The integral-to-sum identity
     holds for any kernel satisfying $\varrho_{\mathcal{K}}(\mu_j) =
     \varrho_{N_{\mathcal{K}^{\mu_j}}}$ (`populationRisk_empiricalParamMeasure_eq_empiricalRisk`)
     and for the indicator-sum kernel whenever `Function.Injective μs` holds
     (`populationRisk_empiricalKernel_eq_empiricalRisk`, with outer sum over `Fin N_P`).

5. **Order of the Krylov subspace for $p' + p + 1$ orthonormal basis vectors (`preprint.tex`,
   Section 4.1.1, lines 473–475)**.
   - *Source statement*: After defining $\mathcal{K}_q(O, x) = \mathrm{span}(x, O x, \dots,
     O^{q-1} x)$ of order $q$, lines 473–475 take $q_0^{\mu_j}, \dots, q_{p' + p}^{\mu_j}$
     ($p' + p + 1$ vectors) to be an orthonormal basis of $\mathcal{K}_{p + p'}(C_h^{\mu_j},
     b_h^{\mu_j})$.
   - *Counterexample & repair*: Because $\mathcal{K}_m(O, x)$ is spanned by $m$ vectors, its
     dimension is at most $m$, so no orthonormal family of $m + 1$ vectors can belong to
     $\mathcal{K}_m(O, x)$ (`not_exists_orthonormal_mem_krylovSubspace` in
     [`FlexibleGMRESTraining.lean`](Papers/arxiv_2505_08491/FlexibleGMRESTraining.lean)). `IsOrthonormalKrylovBasis`
     indexes the $m + 1$ orthonormal vectors $q_0, \dots, q_m$ inside the order-$(m + 1)$ Krylov
     subspace `Module.End.krylovSubspace (m + 1) O b`.

6. **Logarithmic intercept in the total solver runtime law (`preprint.tex`, Section 5.6,
   line 865)**.
   - *Source statement*: Combining iteration count $m = N_h^{p_i}$ with single-iteration runtime
     $t_{\mathrm{iter}} = c_i N_h$ gives $T_{\mathrm{tot}} = N_h^{p_i} (c_i N_h)$, whose logarithm
     is written on line 865 as $\log T_{\mathrm{tot}} = c_i + (p_i + 1) \log N_h$.
   - *Counterexample & repair*: Expanding $\log(N_h^{p_i} (c_i N_h))$ yields additive intercept
     $\log c_i$ (`log_totalSolverTime`), and since $\log c_i < c_i$ for every $c_i > 0$,
     $\log(N_h^{p_i} (c_i N_h)) \ne c_i + (p_i + 1) \log N_h$ for all $c_i > 0$, $N_h > 0$, and
     $p_i \in \mathbb{R}$ (`log_totalSolverTime_ne_add_const` in
     [`SpectralAndCoupledSolver.lean`](Papers/arxiv_2505_08491/SpectralAndCoupledSolver.lean)).

7. **Perturbation threshold and series majorant in the proof of Lemma A.1 Part 3 (`appendix.tex`,
   Appendix A, Lemma A.1, lines 47–50 and 63)**.
   - *Source statement*: While all three conclusions of Lemma A.1 hold as stated
     (`banach_generalLinear_inversion`), the proof of Part 3 selects $n_0$ with $\|E_n\| < 1 /
     \|A\|$ (where $E_n = A - A_n$ for $A_n, A \in \mathcal{GL}(V, W)$) to infer convergence of
     $\sum_{k=0}^\infty (A^{-1} E_n)^k$ (lines 47–50), and bounds $\left\|\sum_{k=1}^\infty
     (A^{-1} E_n)^k\right\| \le \|A^{-1}\| \sum_{k=1}^\infty \|E_n\|^k = \frac{\|A^{-1}\|
     \|E_n\|}{1 - \|E_n\|}$ (line 63).
   - *Counterexample & repair*: On $V = W = \mathbb{R}^2$, invertible operators $A = \frac{1}{4} I$
     and $B = -\frac{1}{12} I$ satisfy $\|A - B\| = \frac{1}{3} < 1 < 4 = 1 / \|A\|$, yet
     $A^{-1}(A - B) = \frac{4}{3} I$ so $\sum_{k=0}^\infty (A^{-1}(A - B))^k$ diverges
     (`exists_invertible_threshold_one_div_norm_counterexample_fin_two`, alongside
     `exists_threshold_one_div_norm_counterexample_fin_two` in
     [`BanachInversion.lean`](Papers/arxiv_2505_08491/BanachInversion.lean)). Likewise, invertible operators $A = \frac{1}{4} I$ and
     $B = \frac{1}{20} I$ on $\mathbb{R}^2$ satisfy $0 < \|A\|$, $\|A - B\| = \frac{1}{5} < 1$,
     $\|A - B\| < 1 / \|A\|$, and $\|A^{-1}(A - B)\| = \frac{4}{5} < 1$, yet violate the unscaled
     bound $\|\mathrm{Id}_V - B^{-1} A\| \le \frac{\|A^{-1}\| \|A - B\|}{1 - \|A - B\|}$
     (`exists_neumann_proof_step_counterexample_fin_two`). `continuous_generalLinearInversion` and
     `mem_generalLinearSet_of_norm_inverse_mul_sub_lt_one` use the threshold
     $\|E_n\| < 1 / \|A^{-1}\|$ and geometric bound
     $\frac{\|A^{-1}\| \|E_n\|}{1 - \|A^{-1}\| \|E_n\|}$.

8. **Table 1 parameter counts vs. unstated internal sub-block kernel sizes (`preprint.tex`,
   Section 4.2, Table 1, lines 519–538)**.
   - *Source statement*: Table 1 lists seven coarse architecture rows totaling `1,091,929`
     parameters (`u3Table1ParamCounts`, `u3Table1TotalParams_eq`, and
     `u3Table1TotalParams_near_one_million`, matching $\theta \approx 10^6$), without specifying the
     internal sub-block layer counts, kernel widths, or padding used in Stage 1 (`13,840`), Stage 6
     (`71,912`), and Stage 7 (`545`).
   - *Formalization adjustment*: While Stages 2–4 match $C_{\mathrm{in}} \cdot C_{\mathrm{out}}
     \cdot 3^3$ and Stage 5 matches $128 \cdot 64 \cdot 2^3 + (64 + 64) \cdot 64 \cdot 3^3 + 64 =
     286{,}784$ (`u3Table1_stage_kernel_formulas`), the single-$3^3$-kernel Stage 6 formula yields
     `71,712` rather than `71,912` (`u3Table1_stage6_ne_single_tconv_conv`). In
     [`UNetArchitecture.lean`](Papers/arxiv_2505_08491/UNetArchitecture.lean), `u3ActiveParamDim`
     (`3,487,937`, `u3ActiveParamDim_eq`) packs every active $3^3$ stencil and bias weight of
     `u3MultiLevelUNetAtRes` into `EuclideanSpace ℝ (Fin u3ActiveParamDim)` (`u3PrecondVecAtRes`,
     `u3PrecondVec`), while `u3Table1ParamCounts` and `u3Table1TotalParams` formalize the reported
     Table 1 schedule explicitly.

9. **Compactness/coercivity hypothesis for unconstrained empirical risk minimization over
   $\mathbb{R}^t$ (`preprint.tex`, Sections 3.2 and 4.1–5.1, lines 420, 494, 590)**.
   - *Source statement*: The empirical risk minimization problem $\min_{\theta \in \mathbb{R}^t}
     \widehat{\mathcal{R}}(\theta)$ optimizes over unconstrained Euclidean parameters $\theta \in
     \mathbb{R}^t$ without explicit coercivity or compact parameter bounds.
   - *Counterexample & repair*: For an invertible scalar operator $A = \mathrm{Id}$ and smooth
     $\mathbb{R}^1$-parametrized family $\theta \mapsto 1 - 1 / (1 + \theta^2)$, the unconstrained
     empirical risk $\theta \mapsto 1 + 1 / (1 + \theta^2)$ approaches $1$ asymptotically without
     attaining a minimum (`exists_not_attained_empiricalRisk_univ` in
     [`OperatorPreconditioning.lean`](Papers/arxiv_2505_08491/OperatorPreconditioning.lean)).
     Exact attainment over $\mathbb{R}^t$ holds on any closed Euclidean ball `Metric.closedBall 0 R`
     (`exists_isLeast_empiricalRisk_closedBall`,
     `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes_closedBall`), globally over $\mathbb{R}^t$
     whenever the empirical risk is coercive at infinity (`exists_isLeast_univ_of_continuous_coercive`,
     `exists_isLeast_empiricalRisk_univ_of_tendsto`,
     `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes_univ_of_tendsto`), and unconditionally over
     all of $\mathbb{R}^t$ under $\ell^2$ weight regularization $\lambda \|\theta\|^2$ for
     $\lambda > 0$ (`exists_isLeast_regularizedEmpiricalRisk_univ`,
     `exists_isLeast_regularizedScaledEmpiricalRisk_u3PrecondVecAtRes_univ`).

## Source & Attribution

- **Title**: *Numerical Solution of Mixed-Dimensional PDEs Using a Neural Preconditioner*
- **Author(s)**: Nunzio Dimola, Nicola Rares Franco, Paolo Zunino
- **Copyright**: Copyright © 2025 Nunzio Dimola, Nicola Rares Franco, Paolo Zunino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08491 (`arXiv:2505.08491v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized declarations in `Papers/arxiv_2505_08491/*.lean` are proved under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved
conjecture or preprint hypotheses.

Every mathematical definition, strong and weak Sobolev formulation, Galerkin block assembly,
preconditioning identity, learning-theoretic risk formulation, finite-dimensional $\mathbb{R}^t$
U-Net operator and Table 1 schedule, spectral/nullspace characterization, and two-step coupled
solver identity in the compiled source (`preprint.tex` and `appendix.tex` of `arXiv:2505.08491v1`) is
formalized. Empirical numerical experiments, finite element simulation tables, blood-perfusion /
porous-fracture benchmark plots, and hardware timing measurements in Sections 5.2–5.7 and Section 6
are empirical evaluations rather than mathematical theorems and lie outside the formal theorem
scope. Minor source discrepancies observed during formalization are documented with compiling
counterexamples in `## Formalization Notes`.

## Module Map

- [`BanachInversion.lean`](Papers/arxiv_2505_08491/BanachInversion.lean) — **Appendix A (Lemma A.1)**: operator-norm
  quotient supremum characterization (`norm_eq_sSup_opNormQuotientSet`), invertible bounded linear
  operator set `generalLinearSet`, openness in the operator norm topology (`isOpen_generalLinearSet`),
  uniqueness and invertibility of the bounded inverse (`existsUnique_inverse_of_mem_generalLinearSet`,
  `inverse_mem_generalLinearSet`), continuity and homeomorphism of operator inversion
  (`continuous_generalLinearInversion`, `generalLinearInversionHomeomorph`,
  `banach_generalLinear_inversion`), and `Fin 2` counterexamples for the intermediate threshold and
  series-majorant steps in the proof of Part 3.
- [`SobolevMixedDim.lean`](Papers/arxiv_2505_08491/SobolevMixedDim.lean) — **Section 2 Sobolev Foundations**:
  coordinate isometry `e3ToProd`, 3D and 1D Sobolev spaces `H1Space` ($W^{1,2}(\Omega)$),
  `h1IntervalZeroLeftSubmodule`, and `h1DirichletZeroSubmodule` ($H^1_{0,\partial\Lambda_D}(0, S)$),
  translated affine manifold `H1DirichletOneSet`, 1D Poincaré inequalities
  (`sobolev_interval_poincare`, `sobolev_interval_poincare_left`), Lipschitz boundary measure and
  perimeter pushforward (`frontierSurfaceMeasure`, `pushforwardPerimeterMeasure`), genuine Lipschitz
  frontier-trace and cross-sectional-average operator `sobolevTraceAvgOp` ($\mathcal{T}_\Lambda$),
  nested-ball Sobolev setup `nestedBallSobolevSetup`, and continuous 1D Sobolev-to-$L^2$ trace
  embedding `h1IntervalToLp`.
- [`MixedDimensionalModel.lean`](Papers/arxiv_2505_08491/MixedDimensionalModel.lean) — **Sections 1 and 2**: generalized
  cylinder geometry (`generalizedCylinder`, `generalizedCylinderUnion`), 3D distance maps
  `graphDistMap` and `graphDistBCF`, unique identification of nonempty closed graphs
  (`graphDistMap_eq_iff_eq`), Hausdorff 1-Lipschitz stability (`dist_graphDistBCF_le_hausdorffDist`),
  nodal distance vectors (`nodalDistVec`), strong-form coupled PDE (`IsStrongMixedDimSolution`,
  `strongMixedDim_implies_weak`, `exists_strongMixedDimSolution_witness`), coupled 3D-1D weak
  bilinear form `mixedDimBilin` and Sobolev realizations (`sobolevEllipticReactionBilin`,
  `sobolevArcDiffusionBilin`, `existsUnique_sobolev_mixedDim_weak_solution`,
  `existsUnique_sobolev_mixedDim_affine_solution`, `exists_measureTheory_mixedDim_coercive_operator`),
  coercivity and unique continuous/Galerkin solvability (`isCoercive_mixedDimBilin`,
  `existsUnique_mixedDim_weak_solution`, `existsUnique_mixedDim_product_galerkin_solution`), $2 \times 2$ Galerkin block assembly
  (`coupledSystemMatrix`, `galerkinStiffness_mixedDimBilin`, `coupledSystemMatrix_mulVec_eq_iff`),
  positive semidefiniteness of metric coupling blocks, decoupled 3D/1D blocks (`decoupled3DMatrix`,
  `decoupled1DMatrix`), upper-triangular block preconditioner `coupledUpperTriPart`, and acceptable
  3D right-hand sides `acceptableRhsSet`.
- [`OperatorPreconditioning.lean`](Papers/arxiv_2505_08491/OperatorPreconditioning.lean) — **Section 3**: parametrized
  linear problem `paramSolution`, Lax–Milgram and Euclidean matrix invertibility bridges
  (`mem_generalLinearSet_of_isCoercive`, `mem_generalLinearSet_dualizedMatrix_iff`), operator
  condition number `opCondNumber` and optimal linear right preconditioning
  (`opCondNumber_optimal_rightPreconditioner`), continuity and joint nonlinearity of the ideal
  matrix-free preconditioner `idealPreconditioner` (Lemma 1), Dugundji implicit preconditioner
  `implicitPreconditioner` (Remark 4), separation of supervised and unsupervised minimizers
  (`exists_supervised_ne_unsupervised_minimizer_fin_two`), Bochner population / empirical risk
  minimization (`singleRhsPopulationRisk`, `populationRisk`, `empiricalRisk`,
  `populationRisk_empiricalParamMeasure_eq_empiricalRisk`,
  `populationRisk_empiricalKernel_eq_empiricalRisk`, `exists_isLeast_empiricalRisk`), and
  finite-dimensional $\mathbb{R}^t$ ERM attainment / non-attainment results
  (`exists_isLeast_empiricalRisk_closedBall`, `exists_isLeast_univ_of_continuous_coercive`,
  `exists_isLeast_empiricalRisk_univ_of_tendsto`, `exists_isLeast_regularizedEmpiricalRisk_univ`,
  `exists_not_attained_empiricalRisk_univ`).
- [`FlexibleGMRESTraining.lean`](Papers/arxiv_2505_08491/FlexibleGMRESTraining.lean) — **Sections 4.0 and 4.1**: AMG
  coarse/fine kernel decomposition (`HasKernelDecomposition`), unit-sphere normalization via
  `NormedSpace.normalize` and ensemble training sets (`unitNormalizeSet`, `augmentedTrainingSet`,
  `ensembleTrainingSet`), shifted orthonormal Krylov augmentation (`IsOrthonormalKrylovBasis`,
  `krylovAugmentSet`), random unit-sphere augmentation and Gaussian pushforward law
  (`randomSphereAugmentSet`, `multivariateGaussian_map_normalize_eq_uniformSphereMeasure`), mesh
  Nyquist frequency scale `meshMaxFrequency`, and nonlinear step-dependent preconditioning inside
  Flexible GMRES (`nonlinearPrecondBasis`, `nonlinearStepMatrix`,
  `isLeast_norm_linearResidual_nonlinearPrecond`).
- [`ConvolutionAndUNet.lean`](Papers/arxiv_2505_08491/ConvolutionAndUNet.lean) — **Section 4.2**: discrete
  $d$-dimensional lattice convolution `convLattice` (bilinearity, translation equivariance,
  finite-stencil continuity), zero-padded finite-grid convolution `convGrid`, skip-connection channel
  stacking `channelStack`, recursive multi-level U-Net `MultiLevelUNet`, layerwise and
  parameter-to-operator continuity (`MultiLevelUNet.continuous_eval`,
  `MultiLevelUNet.continuous_eval_ofConvGrid_param`), and hypothesis-space embedding
  `unetHypothesisSet`.
- [`TransposedConvolution.lean`](Papers/arxiv_2505_08491/TransposedConvolution.lean) — **Section 4.2 (Fig. 3, Table 1)**:
  multi-channel $d$-dimensional affine grid convolutions (`convGridAffine`,
  `continuous_convGridAffine_uncurried`) and trainable stride-$s$ transposed lattice and grid
  convolutions (`convTransposeLattice`, `convTransposeGrid`, `convTransposeGridCLM`,
  `convTransposeGridAffine`, `continuous_convTransposeGridAffine_uncurried`).
- [`UNetArchitecture.lean`](Papers/arxiv_2505_08491/UNetArchitecture.lean) — **Section 4.2 (Fig. 3, Table 1) and
  Section 5.6**: concrete seven-stage depth-3 (`L = 3`) 3D convolutional U-Net $\mathcal{U}_3$
  (`2 → 32 → 64 → 128 → 128 → 64 → 32 → 1`) across mesh resolutions (`u3MultiLevelUNetAtRes`,
  `u3PrecondAtRes`) and baseline $21 \times 21 \times 21$ resolution (`u3MultiLevelUNet`,
  `u3Precond`), finite-dimensional Euclidean $\mathbb{R}^t$ parameterization (`u3ActiveParamDim`,
  `u3ActiveParamDim_eq`, `u3Pack`, `u3Unpack`, `u3PrecondVecAtRes`, `u3PrecondVec`,
  `unetHypothesisSet_u3MultiLevelUNetAtRes_eq_range_vec`), Table 1 parameter schedule
  (`u3Table1ParamCounts`, `u3Table1TotalParams`, `u3Table1TotalParams_eq`,
  `u3Table1_stage_kernel_formulas`), continuity in inputs and trainable parameters
  (`continuous_u3PrecondAtRes`, `continuous_u3PrecondVecAtRes`,
  `continuous_u3PrecondAtRes_theta`, `continuous_u3PrecondVecAtRes_theta`), homogeneous zero
  preservation under zero biases (`u3PrecondAtRes_zero_of_zero_bias`), signed fine-grid
  inhabitation (`exists_u3PrecondAtRes_mem_unetHypothesisSet`,
  `exists_u3PrecondVecAtRes_mem_unetHypothesisSet`), and active coarse-bottleneck propagation across
  both transposed-convolutional upsampling stages for $N \ge 4$
  (`exists_u3PrecondAtRes_coarse_bottleneck_active`,
  `exists_u3PrecondVecAtRes_coarse_bottleneck_active`).
- [`SpectralAndCoupledSolver.lean`](Papers/arxiv_2505_08491/SpectralAndCoupledSolver.lean) — **Sections 5 and 6**:
  diagonal-RMS normalization (`diagRMSNorm`, `meanDiagRMSNorm`), $\alpha$-scaled empirical risk
  minimization for $\mathcal{U}_3$ (`scaledEmpiricalRisk`,
  `exists_isLeast_scaledEmpiricalRisk_u3PrecondAtRes`,
  `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes`,
  `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes_closedBall`,
  `exists_isLeast_scaledEmpiricalRisk_u3PrecondVecAtRes_univ_of_tendsto`,
  `exists_isLeast_regularizedScaledEmpiricalRisk_u3PrecondVecAtRes_univ`), Jacobi pre- and
  post-smoothing (`jacobiSmooth`, `prePostSmoothedPrecond`), SVD right-singular-vector and PSD
  quadratic-form nullspace theorems (`ker_toEuclideanLin_eq_span_rightSingularBasis_zero`,
  `ker_toEuclideanLin_add_smul_posSemidef`, `ker_decoupled3DMatrix_eq_inf`), $d$-dimensional DFT
  Parseval identity and centered-spectrum magnitude invariance (`multidimDFT`,
  `sum_norm_sq_multidimDFT`, `centeredMultidimDFT`, `norm_centeredMultidimDFT`), logarithmic solver
  runtime law (`log_totalSolverTime`), batched ensemble forward pass (`batchStackEquiv`,
  `batchEvalPrecond`, `continuous_batchEvalPrecond_u3AtRes`,
  `continuous_batchEvalPrecond_u3VecAtRes`), and two-step block upper-triangular right
  preconditioning coupled with $\mathcal{U}_3$-preconditioned FGMRES (`blockUpperTriMatrix`,
  `inexactBlockRightPrecond`, `coupled_inexactBlockRightPrecond_u3_fgmres`,
  `coupled_inexactBlockRightPrecond_u3Vec_fgmres`).
