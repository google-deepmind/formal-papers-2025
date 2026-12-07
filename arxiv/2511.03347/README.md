# Formalization of `arXiv:2511.03347v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Mario Ayala, Nicolas Dirr, Grigorios A.
Pavliotis, and Johannes Zimmer, *"Reversibility, covariance and coarse-graining for Langevin
dynamics: On the choice of multiplicative noise"*, `arXiv:2511.03347v1` (2025-11-05; English source,
no figures), inside `namespace Papers.arxiv_2511_03347` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero megatheorems, and zero conjecture or
preprint hypotheses.

## Source & Attribution

- **Title**: *Reversibility, covariance and coarse-graining for Langevin dynamics: On the choice of multiplicative noise*
- **Author(s)**: Mario Ayala, Nicolas Dirr, Grigorios A. Pavliotis, Johannes Zimmer
- **Copyright**: Copyright © 2025 Mario Ayala, Nicolas Dirr, Grigorios A. Pavliotis, Johannes Zimmer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03347 (`arXiv:2511.03347`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope, Carriers, and Source Repairs

Every compiled definition, construction, lemma, proposition, theorem, corollary, and proof in
`main.tex` (`arXiv:2511.03347v1`) is formalized faithfully on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Induced Riemannian metric, Levi-Civita connection, Christoffel symbols, Riemannian volume density,
  and Laplace–Beltrami operator via `TauCeti.WithMetric`, `TauCeti.riemannianVolume`,
  `TauCeti.Manifold.christoffelSecondKind`, `TauCeti.Manifold.leviCivitaConnection`, and
  `TauCeti.laplaceBeltrami`.
- Diffusion generators and carré du champ via `ProbabilityTheory.diffusionGenerator`,
  `ProbabilityTheory.multivariateDiffusionGenerator`, `ProbabilityTheory.coordPartial`, and
  `ProbabilityTheory.bilinearCarreDuChamp`.
- Weak Sobolev spaces, Gaussian Poincaré inequalities, and symmetric matrix square roots via
  `TauCeti.HasWeakLineDerivOn`, `MeasureTheory.Measure.PoincareInequality`, and `TauCeti.Analysis`.
- Varying Hilbert spaces, closed quadratic forms, symmetric contraction semigroups, Mosco
  convergence, Kolesnikov's criterion, and the Mosco–Kuwae–Shioya resolvent/semigroup equivalence via
  `PaperLib/Analysis/Variational/`.

Eleven mathematical discrepancies in `arXiv:2511.03347v1` are resolved with explicit
counterexample theorems on genuine smooth uniformly elliptic / $\ell^2(\mathbb{N})$ witnesses
together with sharp repaired theorems and all downstream proofs; see
[Formalization Notes](#formalization-notes). The qualitative numerical-simulation/conclusion remarks in Section 5 of
the preprint contain no theorem statements or code artifacts.

## Module Architecture

Root barrel module: [`Papers/arxiv_2511_03347.lean`](Papers/arxiv_2511_03347/) (imports all 20
paper modules below).

### Paper Modules (`Papers/arxiv_2511_03347/`)

| Module | Sections (`main.tex`) | Mathematical Contents |
| :--- | :--- | :--- |
| [`Stationarity.lean`](Papers/arxiv_2511_03347/Stationarity.lean) | §2.1 | `IsStationaryFor`, `IsReversibleFor`, `IsReversibleFor.isStationaryFor`, 3-cycle counterexample (`exists_isStationaryFor_and_not_isReversibleFor`), weak Fokker–Planck adjoint (`isStationaryFor_smoothCompactSupport_iff_adjoint_eq_zero`) |
| [`SymmetricFlux.lean`](Papers/arxiv_2511_03347/SymmetricFlux.lean) | §2.1 | `vecDiv`, `symmetricFluxGenerator`, `planarRotationGenerator` non-reversible stationary Gaussian witness, `isReversibleFor_symmetricFluxGenerator` |
| [`OneDimLangevin.lean`](Papers/arxiv_2511_03347/OneDimLangevin.lean) | §1.1 | `langevin1DGenerator`, `isReversibleFor_langevin1DGenerator_iff`, Klimontovich reversibility vs. non-Klimontovich constancy |
| [`NoiseConversion.lean`](Papers/arxiv_2511_03347/NoiseConversion.lean) | §1.2, §2.4, App. A | `diffusionMatrix`, `IsUniformlyElliptic`, `IsConfiningPotential`, `euclideanRowDiv`, `noiseDriftCorrection`, `noiseConvertedDrift` cocycle and conversion dictionary, `langevinLambdaGenerator`, carré du champ |
| [`RiemannianMetric.lean`](Papers/arxiv_2511_03347/RiemannianMetric.lean) | §1.2, §2.4 | `invMetricMatrix`, `diffusionRiemannianMetric`, `omegaM`, `riemannianVolDensity`, `map_ofWithMetric_riemannianVolume`, `diffusionGibbsMeasure`, Christoffel metric compatibility and trace identity |
| [`CovariantOperators.lean`](Papers/arxiv_2511_03347/CovariantOperators.lean) | §2.2, §2.4, §3 (1–3) | `covDerivScalar`, `covDerivVec`, `covDerivTwoZero`, `tensorCovDivTwoZero`, `covHessian`, `rowCovDiv`, `laplaceBeltramiCoord`, `gibbsGenerator`, `isReversibleFor_gibbsGenerator` |
| [`CovariantFokkerPlanck.lean`](Papers/arxiv_2511_03347/CovariantFokkerPlanck.lean) | §2.3 | `covariantFPAdjoint`, weak/density-adjoint equivalence (`isDensityAdjointOn_langevinLambdaGenerator`, `isStationaryFor_langevinLambdaGenerator_iff_covariantFPAdjoint_eq_zero`) |
| [`Reversibility.lean`](Papers/arxiv_2511_03347/Reversibility.lean) | §1.3, §3 (4), §3.1 | `gibbsReversibilityCondition`, `mainThmKlimGeo`, `flatGibbsMeasure`, `flatGibbsReversibilityCondition`, Itô/Stratonovich/Klimontovich specializations, `sinPerturbedVol1D` and `sinPerturbedDiag2D` counterexamples |
| [`GrahamDiosi.lean`](Papers/arxiv_2511_03347/GrahamDiosi.lean) | §3.2 | Repaired `grahamCovariantDriftCorr` and Diósi equivalence (`diosi_stratonovich_eq_ito_of_repaired_graham`), counterexamples to `paperGrahamWrongCorr` and `paperDiosiSingleTerm` |
| [`AveragingEffective.lean`](Papers/arxiv_2511_03347/AveragingEffective.lean) | §4.1–§4.2 | `slowFast2DVol`, `slowFast2DGenerator`, `IsSlowFastConfining`, `marginalPartitionZ`, `effectiveSigmaSq`, `effectiveDrift`, repaired `deriv_effectiveSigmaSq`, effective Klimontovich generator & disproofs |
| [`OrthogonalAveraging.lean`](Papers/arxiv_2511_03347/OrthogonalAveraging.lean) | §4.5 | `diagOrthogonalMatrix`, `avgPartitionZ`, `effectiveDiagSq`, `effectiveOrthogonalSigma`, Bochner identity, preservation of `VeriKlimCond`, quotient-rule sign counterexamples |
| [`AveragingMosco.lean`](Papers/arxiv_2511_03347/AveragingMosco.lean) | §4.3 | `gibbs2DMeasure`, `marginalGibbsMeasure`, `conditionalSliceMeasure`, `liftEmbedding`, completeness and density of `slowFastDirichletForm` |
| [`EffectiveDirichletForm.lean`](Papers/arxiv_2511_03347/EffectiveDirichletForm.lean) | §4.3 | `effectiveDirichletForm`, `hasWeakLineDerivOn_zero_snd_implies_lift`, `projDirformagrees_bilinear`, `projDirformagrees_eval`, `liftFormEmbedding` |
| [`AveragingMoscoConvergence.lean`](Papers/arxiv_2511_03347/AveragingMoscoConvergence.lean) | §4.3 | `liftHilbertConvergence`, `slowFastKolesnikovConvergence`, `slowFast_tendstoMoscoForm`, `slowFast_tendstoResolventStrong`, `slowFast_tendstoSemigroupStrong`, `HasUniformFastPoincare`, `slowFast_quadratic_mosco_semigroup_witness`, §4.3 disproofs |
| [`HigherDimBlock.lean`](Papers/arxiv_2511_03347/HigherDimBlock.lean) | §4.4–§4.5 | `blockJoin`/`blockFst`/`blockSnd`, `slowFastBlockVol`, `slowFastBlockGenerator`, repaired flat-Gibbs Proposition & counterexample, Bochner `effectiveDiffMatrix`, `effectiveSqrtMatrix`, higher-dimensional Gibbs measures & lift |
| [`HigherDimDirichletForm.lean`](Papers/arxiv_2511_03347/HigherDimDirichletForm.lean) | §4.4–§4.5 | `continuous_effectiveSqrtMatrix`, completeness and density of `higherDimSlowFastDirichletForm` and `higherDimEffectiveDirichletForm` |
| [`HigherDimProjection.lean`](Papers/arxiv_2511_03347/HigherDimProjection.lean) | §4.4–§4.5 | `hasWeakLineDerivOn_zero_snd_implies_higherDimLift`, `higherDimProjDirformagrees_bilinear`, `higherDimProjDirformagrees_eval`, `higherDimLiftFormEmbedding` |
| [`HigherDimAveraging.lean`](Papers/arxiv_2511_03347/HigherDimAveraging.lean) | §4.4, App. B | `higherDimLiftHilbertConvergence`, `higherDimKolesnikovConvergence`, `higherDim_tendstoMoscoForm`, `higherDim_tendstoResolventStrong`, `higherDim_tendstoSemigroupStrong` |
| [`HigherDimAveragingWitness.lean`](Papers/arxiv_2511_03347/HigherDimAveragingWitness.lean) | §4.4 | `higherDimEffectiveDirichletForm_bilinear_contDiff_eq_neg_integral_symmetricFluxGenerator`, `isReversibleFor_higherDimEffective_symmetricFluxGenerator`, `HasUniformHigherDimFastPoincare`, `higherDim_quadratic_mosco_semigroup_witness` |
| [`MoscoAppendix.lean`](Papers/arxiv_2511_03347/MoscoAppendix.lean) | App. B | Bridges for Kuwae–Shioya Hilbert/Mosco convergence, `MKS`, repaired `KolesnikovThm`, `H¹`-strong vs. weak remarks, and $\ell^2(\mathbb{N})$ counterexamples |

### Supporting Library Modules (`PaperLib/Analysis/Variational/`)

| Module | Mathematical Contents |
| :--- | :--- |
| `PaperLib/Analysis/Variational/VaryingHilbert.lean` | Kuwae–Shioya convergence of varying real Hilbert spaces (`Variational.HilbertConvergence`), strong/weak vector and strong operator convergence, weak precompactness under separability |
| `PaperLib/Analysis/Variational/ClosedFormSemigroup.lean` | Closed nonnegative symmetric quadratic forms (`Variational.ClosedQuadraticForm`), form Hilbert spaces `FormSpace`, Lax–Milgram resolvents, Yosida forms, Lumer–Phillips symmetric contraction semigroups |
| `PaperLib/Analysis/Variational/VaryingMosco.lean` | Mosco convergence (`Variational.HilbertConvergence.TendstoMoscoForm`), `Variational.KolesnikovConvergence`, repaired `Variational.mosco_of_kolesnikov`, and $\ell^2(\mathbb{N})$ counterexamples |
| `PaperLib/Analysis/Variational/VaryingFormSemigroup.lean` | Full Kuwae–Shioya equivalence between Mosco convergence, strong resolvent convergence, and strong semigroup convergence (`Variational.tendstoMoscoForm_iff_tendstoSemigroupStrong`) |

## Formalization Notes

This section records the mathematical discrepancies identified in Mario Ayala, Nicolas
Dirr, Grigorios A. Pavliotis, and Johannes Zimmer, *"Reversibility, covariance and coarse-graining
for Langevin dynamics: On the choice of multiplicative noise"*, `arXiv:2511.03347v1`
(`main.tex`). Each entry pairs an explicit counterexample theorem on
canonical smooth uniformly elliptic carriers—proved in `namespace Papers.arxiv_2511_03347` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)—with the corresponding sharp
repair and downstream proofs.

### 1. Nonconstant 1D Stratonovich Reversibility (`main.tex:180`, Section 1.3)

- **Source statement**: `main.tex:180` states that the Stratonovich reversibility condition
  $\sigma\,(\nabla^c \cdot \sigma^\top) = 0$ fails in dimension $d = 1$ unless $\sigma$ is
  constant.
- **Resolution and repair**: In $d = m = 1$, the single Christoffel symbol satisfies
  $\Gamma^0_{00} = -\sigma^{-1}\partial_0 \sigma$, which cancels the Euclidean derivative in the
  covariant divergence of $\sigma^\top$ for **every** differentiable nonvanishing $\sigma$:
  `Papers.arxiv_2511_03347.rowCovDiv_transpose_oneDim_eq_zero` (`Reversibility.lean`). Hence the
  1D Stratonovich ($\lambda = 1/2$) Langevin generator is always reversible on
  $C_c^\infty(\mathbb{R})$ with respect to the Riemannian Gibbs measure `diffusionGibbsMeasure`
  (`Papers.arxiv_2511_03347.isReversibleFor_langevinLambdaGenerator_stratonovich_oneDim`), whereas
  constancy is required only for the flat Lebesgue Gibbs measure
  (`Papers.arxiv_2511_03347.isReversibleFor_langevin1DGenerator_iff_const_of_ne_one`).
- **Counterexample theorem**:
  `Papers.arxiv_2511_03347.sinPerturbedVol1D_stratonovich_reversible_and_nonconstant`
  (`Reversibility.lean`), using the $C^\infty$ uniformly elliptic nonconstant field
  `sinPerturbedVol1D x = !![2 + Real.sin (x 0)]` and `quadraticV 1`.

### 2. Automatic 1D and Diagonal Klimontovich Reversibility (`main.tex:185, 635, 637-643`, Sections 1.3 & 3.1)

- **Source statement**: `main.tex:185`, `main.tex:635`, and `main.tex:637-643` claim that the
  Klimontovich ($\lambda = 1$) Riemannian-Gibbs condition
  $\nabla^c \cdot (\sigma\sigma^\top) = 2\,\sigma\,(\nabla^c \cdot \sigma^\top)$
  (`gibbsReversibilityCondition 1`) holds automatically in $d = 1$, for diagonal $\sigma(x)$, and
  for constant orthogonal conjugates $U\,\mathrm{diag}(a_1(x), \dots, a_d(x))\,U^\top$.
- **Resolution and repair**: Those automatic Klimontovich identities hold for the **flat** Gibbs
  measure `flatGibbsMeasure` (`flatGibbsReversibilityCondition 1`), proved in
  `Papers.arxiv_2511_03347.isReversibleFor_langevinLambdaGenerator_flatGibbs_klimontovich_oneDim`,
  `Papers.arxiv_2511_03347.isReversibleFor_langevinLambdaGenerator_flatGibbs_klimontovich_diagonal`,
  and
  `Papers.arxiv_2511_03347.isReversibleFor_langevinLambdaGenerator_flatGibbs_klimontovich_orthogonal_diagonal`
  (`Reversibility.lean`). For the Riemannian Gibbs measure `diffusionGibbsMeasure`,
  `gibbsReversibilityCondition 1` requires
  $\nabla^c \cdot (\sigma\sigma^\top) = 2\,\sigma\,(\nabla^c \cdot \sigma^\top)$. In $d = m = 1$,
  $\nabla^c \cdot \sigma^\top = 0$ identically (`rowCovDiv_transpose_oneDim_eq_zero`), whereas the
  row covariant divergence satisfies $(\nabla^c \cdot (\sigma\sigma^\top))_0 =
  \sigma_{00}\,\partial_0 \sigma_{00}$ (`rowCovDiv_diffusionMatrix_oneDim`), which is nonzero
  whenever $\sigma$ is nonconstant (and similarly in 2D diagonal coordinates).
- **Counterexample theorems**:
  - `Papers.arxiv_2511_03347.not_gibbsReversibilityCondition_klimontovich_sinPerturbedVol1D`
    (`Reversibility.lean`): refutes `gibbsReversibilityCondition 1` and Riemannian-Gibbs
    Klimontovich reversibility on `sinPerturbedVol1D` for every $C^1$ potential $V$ (and
    specifically `quadraticV 1`).
  - `Papers.arxiv_2511_03347.not_gibbsReversibilityCondition_klimontovich_sinPerturbedDiag2D`
    (`Reversibility.lean`): refutes the 2D diagonal (and constant orthogonal conjugate with $U = I$)
    claim on `sinPerturbedDiag2D x = Matrix.diagonal ![2 + Real.sin (x 0), 1]` with `quadraticV 2`.

### 3. Graham–Diósi Density Factor Position and Omitted Summation (`main.tex:661, 673, 693, 703-705`, Section 3.2)

- **Source statement**: The Graham–Itô SDE displays (`main.tex:661`, `main.tex:673`) and the Diósi
  matching-term displays (`main.tex:693`, `main.tex:703-705`) in Section 3.2 write the covariant
  drift correction as $\sqrt{\omega_M}\,\partial_\alpha(M^{\alpha\mu}/\sqrt{\omega_M})$ (and omit
  summation over the contracted index at lines `693` and `703-705`).
- **Resolution and repair**: Placing $\sqrt{\omega_M}$ inside the derivative and
  $1/\sqrt{\omega_M}$ outside,
  `grahamCovariantDriftCorr σ x μ := (riemannianVolDensity σ x)⁻¹ * ∑ α, coordPartial α (fun y ↦ riemannianVolDensity σ y * diffusionMatrix σ y α μ) x`,
  matches the Christoffel trace sign $+\Gamma^k_{k\alpha}$ and agrees unconditionally with
  `rowCovDiv σ (diffusionMatrix σ)` (`Papers.arxiv_2511_03347.grahamCovariantDriftCorr_eq_rowCovDiv`,
  `GrahamDiosi.lean`). Under $\sigma\,(\nabla^c \cdot \sigma^\top) = 0$ (and hence under
  $\nabla^c \cdot \sigma^\top = 0$), this yields the repaired Diósi equivalence
  `Papers.arxiv_2511_03347.diosi_noiseDriftCorrection_eq_grahamCovariantDriftCorr` and
  `Papers.arxiv_2511_03347.diosi_stratonovich_eq_ito_of_repaired_graham`.
- **Counterexample theorems** (`GrahamDiosi.lean`):
  - `Papers.arxiv_2511_03347.paperGrahamWrongCorr_eq_euclideanRowDiv_sub_christoffel` (exhibiting
    the flipped $-\Gamma^k_{k\alpha}$ sign);
  - `Papers.arxiv_2511_03347.not_paperGrahamWrongCorr_eq_rowCovDiv`,
  - `Papers.arxiv_2511_03347.not_paperGrahamWrongCorr_eq_noiseDriftCorrection`, and
  - `Papers.arxiv_2511_03347.not_paperGraham_drift_eq_stratonovich_to_ito`, refuting the literal
    expressions (`paperGrahamWrongCorr` and `paperDiosiSingleTerm`) on `sinPerturbedVol1D` at
    $x = 0$ ($6 \neq 2$).

### 4. Sign in the Derivative of the Effective 1D Squared Volatility (`main.tex:773`, Section 4.2)

- **Source statement**: `main.tex:773` differentiates $\bar{\sigma}_1^2(x) = Z_V(x)^{-1} \int_{\mathbb{R}} \sigma_1(x,y)^2 e^{-V(x,y)}\,dy$ as
  $\partial_x(\bar{\sigma}_1^2) = \bar{b} + \bar{\sigma}_1^2 (\partial_x Z_V / Z_V)$.
- **Resolution and repair**: By the quotient rule for differentiating $Z_V(x)^{-1}$, the second
  term carries a minus sign:
  $\partial_x(\bar{\sigma}_1^2) = \bar{b} - \bar{\sigma}_1^2 (\partial_x Z_V / Z_V)$
  (`Papers.arxiv_2511_03347.deriv_effectiveSigmaSq`, `AveragingEffective.lean`).
- **Counterexample theorem**:
  `Papers.arxiv_2511_03347.not_deriv_effectiveSigmaSq_add_paper_eq` (`AveragingEffective.lean`), on
  the smooth uniformly elliptic confining Gaussian witness $V(x,y) = \frac{1}{2}(x^2+y^2)$,
  $\sigma_1 \equiv 1$, $\sigma_2 \equiv 1$ at $x = 1$ ($0 \neq -2$).

### 5. Sign in the Effective 1D Klimontovich Drift (`main.tex:777`, Section 4.2)

- **Source statement**: `main.tex:777` writes the effective 1D Klimontovich drift term as
  $-\bar{\sigma}_1^2 \partial_x \ln Z_V$ (plus $\partial_x(\bar{\sigma}_1^2)$).
- **Resolution and repair**: Substituting the repaired identity `deriv_effectiveSigmaSq` into
  $\bar{b}(x)$ gives $+\bar{\sigma}_1^2 \partial_x \ln Z_V + \partial_x(\bar{\sigma}_1^2)$
  (`Papers.arxiv_2511_03347.effectiveDrift_eq_langevin1D_klimontovich` and
  `Papers.arxiv_2511_03347.effectiveItoGenerator_eq_langevin1D_klimontovich`,
  `AveragingEffective.lean`), matching the Klimontovich potential $V_{\mathrm{eff}}(x) = -\ln Z_V(x)$
  for the marginal Gibbs measure $Z_{\mathrm{eff}}^{-1} Z_V(x)\,dx$.
- **Counterexample theorem**: `Papers.arxiv_2511_03347.not_neg_klimontovich_drift_paper_eq`
  (`AveragingEffective.lean`), refuting the negative sign on the same Gaussian witness at $x = 1$
  ($+1 \neq -1$).

### 6. Scaling of the Fast Diffusion Block in $M_n$ (`main.tex:802`, Section 4.3)

- **Source statement**: The diffusion-matrix display for $M_n$ in Section 4.3 (`main.tex:802`)
  writes the $(2,2)$-entry of $M_n = \sigma_n \sigma_n^\top$ as $\sqrt{n}\,\sigma_2^2$ rather than
  $n\,\sigma_2^2$.
- **Resolution and repair**: Since $\sigma_n = \mathrm{diag}(\sigma_1, \sqrt{n}\,\sigma_2)$, the
  diffusion tensor $M_n = \sigma_n \sigma_n^\top$ has $(2,2)$-entry $n\,\sigma_2^2$
  (`Papers.arxiv_2511_03347.diffusionMatrix_slowFast2DVol`, `AveragingEffective.lean`).
- **Counterexample theorem**: `Papers.arxiv_2511_03347.not_diffusionMatrix_slowFast2DVol_sqrt_n`
  (`AveragingMoscoConvergence.lean`), for $n = 2$ and $\sigma_1 \equiv \sigma_2 \equiv 1$
  ($2 \neq \sqrt{2}$).

### 7. Sign in the Effective 1D Limiting Generator (`main.tex:820`, Section 4.3)

- **Source statement**: `main.tex:820` writes the effective 1D limiting generator as
  $\mathcal{L} f = (-\bar{\sigma}_1^2 \partial_x \ln Z_V + \partial_x \bar{\sigma}_1^2) \partial_x f + \bar{\sigma}_1^2 \partial_x^2 f$.
- **Resolution and repair**: Because the effective potential for $\mu_\infty(dx) = Z_V^{-1} Z_V(x)\,dx$
  is $V_{\mathrm{eff}}(x) = -\ln Z_V(x)$ (so $-V_{\mathrm{eff}}'(x) = +\partial_x \ln Z_V(x)$), the
  first-order drift coefficient is $+\bar{\sigma}_1^2 \partial_x \ln Z_V + \partial_x(\bar{\sigma}_1^2)$
  (`Papers.arxiv_2511_03347.effectiveItoGenerator_eq_langevin1D_klimontovich`,
  `AveragingEffective.lean`; integrated by parts in
  `Papers.arxiv_2511_03347.effectiveDirichletForm_bilinear_contDiff_eq_neg_integral_generator`,
  `AveragingMoscoConvergence.lean`).
- **Counterexample theorem**: `Papers.arxiv_2511_03347.not_paperEffectiveGenerator_eq_effective`
  (`AveragingMoscoConvergence.lean`), evaluating `paperEffectiveGenerator` on $f = \mathrm{id}$ at
  $x = 1$ on the Gaussian witness ($+1 \neq -1$).

### 8. Flat-Gibbs vs. Riemannian-Gibbs Criterion in the Higher-Dimensional Block Proposition (`main.tex:902, 933`, Section 4.4)

- **Source statement**: Proposition 5 (Section 4.4, `main.tex:897-934`) states reversibility of the
  $(d+m)$-dimensional slow-fast block generator `slowFastBlockGenerator` with respect to the flat
  Gibbs measure $\mu_n(d\mathbf{x}\,d\mathbf{y}) = Z_V^{-1} e^{-V(\mathbf{x},\mathbf{y})}\,d\mathbf{x}\,d\mathbf{y}$
  (`flatGibbsMeasure`), yet invokes Theorem 1 and cites its Riemannian-Gibbs reversibility
  criterion (`gibbsReversibilityCondition 1`, `main.tex:558`).
- **Resolution and repair**: Reversibility with respect to `flatGibbsMeasure` is governed by
  `flatGibbsReversibilityCondition 1`, which decouples cleanly across slow and fast blocks for all
  $n > 0$ (`Papers.arxiv_2511_03347.flatGibbsReversibilityCondition_slowFastBlockVol_iff` and
  `Papers.arxiv_2511_03347.isReversibleFor_slowFastBlockGenerator_flatGibbs_iff`,
  `HigherDimBlock.lean`).
- **Counterexample theorem**:
  `Papers.arxiv_2511_03347.not_slowFastBlock_flatGibbs_implies_gibbsReversibilityCondition`
  (`HigherDimBlock.lean`), showing for $d = m = 1$, $V(z) = \frac{1}{2}(z_0^2+z_1^2)$,
  $\sigma_1(\mathbf{x},\mathbf{y}) = [2 + \sin(x_0)]$, $\sigma_2(\mathbf{x},\mathbf{y}) = [1]$,
  and every $n \ge 1$ that `slowFastBlockGenerator` is flat-Gibbs reversible while
  `gibbsReversibilityCondition 1` fails.

### 9. Quotient-Rule Sign in Orthogonal-Diagonalized Effective Derivatives (`main.tex:980, 1011`, Section 4.5)

- **Source statement**: The effective-derivative display in Section 4.5 (`main.tex:980`) and the
  $B_2$ calculation (`main.tex:1011`) in the verification display for the effective Klimontovich
  condition (`VeriKlimCond`, `main.tex:966`) write
  $+(\partial_{x_r} Z_V / Z_V)\,\bar{\Lambda}_\ell^2$ in $T_2^{\ell j}$ and in the corresponding
  $B_2$ term of $\nabla \cdot \bar{M}_1$.
- **Resolution and repair**: The quotient rule produces a minus sign in `effectiveTermT2` and $B_2$
  (`Papers.arxiv_2511_03347.effectiveDiagSq_coordPartial_eq_sum`,
  `Papers.arxiv_2511_03347.euclideanRowDiv_diffusionMatrix_effectiveOrthogonalSigma_eq_sum`,
  `OrthogonalAveraging.lean`), under which the preservation of the Klimontovich condition
  `VeriKlimCond` holds (`Papers.arxiv_2511_03347.euclideanRowDiv_effectiveOrthogonalSigma_sq_eq_two_mul`,
  `Papers.arxiv_2511_03347.isReversibleFor_effectiveOrthogonal_langevin`).
- **Counterexample theorems** (`OrthogonalAveraging.lean`):
  `Papers.arxiv_2511_03347.not_effectiveDiagSq_coordPartial_paper_eq` and
  `Papers.arxiv_2511_03347.not_euclideanRowDiv_effectiveOrthogonalSigma_paper_eq`, for every
  $d \ge 1$, $m \in \mathbb{N}$ on $V(\mathbf{x},\mathbf{y}) = \frac{1}{2}(\|\mathbf{x}\|^2 + \|\mathbf{y}\|^2)$,
  $U = I_d$, $\Lambda \equiv 1$ at $\mathbf{x} = (1,\dots,1)$, coordinate $0$ ($0 \neq -2$).

### 10. Full-Sequence vs. Subsequential $\mathcal{H}^1$-Weak Precompactness in Kolesnikov's Theorem (`main.tex:1155-1157`, Appendix B)

- **Source statement**: Theorem 3 (Appendix B, `main.tex:1155-1157`) states that
  Kolesnikov convergence together with $\mathcal{H}^1$-weak convergence for full sequences
  $(f_n)_{n \in \mathbb{N}}$ of bounded-energy $\mathcal{H}$-weakly convergent sequences implies
  Mosco convergence.
- **Resolution and repair**: Requiring $\mathcal{H}^1$-weak convergence along **every strictly
  increasing subsequence** $\varphi : \mathbb{N} \to \mathbb{N}$ makes Kolesnikov's theorem true
  (`Variational.mosco_of_kolesnikov` in `PaperLib/Analysis/Variational/VaryingMosco.lean`,
  bridged as `Papers.arxiv_2511_03347.appendix_kolesnikovThm` in `MoscoAppendix.lean`).
- **Counterexample theorem**: `Papers.arxiv_2511_03347.appendix_not_fullSeq_kolesnikovThm`
  (`MoscoAppendix.lean`, backed by `Variational.exists_fullSeq_kolesnikov_not_mosco` in
  `VaryingMosco.lean`), constructed explicitly on $\ell^2(\mathbb{N})$.

### 11. $\mathcal{H} = \mathcal{H}^1$ Remark on Weak Convergence Coincidence (`main.tex:1159-1161`, Appendix B)

- **Source statement**: The Remark at `main.tex:1159-1161` asserts that when
  $D(\xi_n) = D(\xi) = H$, one has $\mathcal{H} = \mathcal{H}^1$, so $\mathcal{H}$-weak
  convergence suffices in Kolesnikov's theorem.
- **Resolution and repair**: Even when $D(\xi_n) = D(\xi) = \ell^2(\mathbb{N})$ with uniformly
  equivalent form norms $\|u\|_{\ell^2}^2 \le \|u\|_{H_n^1}^2 \le 5\,\|u\|_{\ell^2}^2$,
  $\mathcal{H}$-weak convergence of zero-energy sequences need not imply $\mathcal{H}^1$-weak
  convergence, and Mosco convergence can still fail.
- **Counterexample theorem**: `Papers.arxiv_2511_03347.appendix_remark_H_eq_H1_counterexample`
  (`MoscoAppendix.lean`, backed by `Variational.exists_kolesnikov_H_eq_H1_remark_counterexample` in
  `VaryingMosco.lean`).
