# Formalization of `arXiv:2509.02490v2`: Non-Variationality of the Trace-Free Einstein Tensor

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"The trace-free Einstein tensor is not variational for the metric as field variable"* by Arian L. von Blanckenburg, Domenico Giulini, and Philip K. Schwartz, inside `namespace Papers.arxiv_2509_02490` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The trace-free Einstein tensor is not variational for the metric as field variable*
- **Author(s)**: Arian L. von Blanckenburg, Domenico Giulini, Philip K. Schwartz
- **Copyright**: Copyright © 2026 Arian L. von Blanckenburg, Domenico Giulini, Philip K. Schwartz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02490 (`arXiv:2509.02490v2`); DOI: https://doi.org/10.1088/1361-6382/ae4709; Classical and Quantum Gravity 43, 047001 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2509.02490v2` (`trace-free_Einstein_not_variational.tex`).
- **Mathematical coverage**:
  - Covariant, densitised, and contravariant trace-free Einstein tensors on smooth pseudo-Riemannian manifolds (`TauCeti.Manifold.ContMDiffNondegenerateMetric`), metric trace-freeness, vanishing in dimension `n ≤ 2`, the contracted second Bianchi identity for the Einstein tensor, the covariant divergence formula for `G^{tf}`, the two-way equivalence between trace-free Einstein equations (with conserved energy--momentum tensor on a preconnected manifold) and full Einstein equations with a cosmological constant (`traceFreeEinsteinEquation_iff_exists_einsteinEquation`), and an explicit `n ≥ 3` Lorentzian metric whose trace-free Einstein tensor has nonzero divergence (`divBilin_traceFreeEinsteinTensor_lorentzianWitness_ne_zero`).
  - Finite-order jet calculus on normed spaces, local Lagrangians, local differential operators, first variations, fundamental lemma of the calculus of variations, second-variation symmetry along general scaling rays (`a ∈ ℝ ∪ {±∞} \ {1}`), the extended Vainberg--Tonti Lagrangian, the variational completion theorem (`vainbergTonti_firstVariation`), its non-variationality contrapositive (`not_isLocallyVariationalOn_of_vainbergTonti_zero`), and a 1D Dirichlet witness (`dirichlet_vainbergTonti_witness`).
  - Smooth second-order coordinate-jet operators on the invertible symmetric matrix domain `invertibleSymMatrixSet n` (using `TauCeti`'s Frobenius inner-product space on `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)`), chart bridges identifying intrinsic and coordinate-jet tensors, scaling laws under metric and inverse-metric rescalings, asymptotic limits for `n ≥ 3`, non-variationality on any nonempty open domain `Ω ⊆ EuclideanSpace ℝ (Fin n)` for both the full invertible cone and any fixed pseudo-Riemannian signature cone `signatureSymMatrixSet n p q` (`p + q = n ≥ 3`, including Lorentzian `(n - 1, 1)` / `(1, n - 1)` and Riemannian `(n, 0)`), for both the inverse-metric field variable (`densitisedTraceFreeEinstein_not_variational_of_nonempty`, `densitisedTraceFreeEinstein_not_variational_of_signature`, Theorem 1 / `\label{thm:non-var}`) and the metric field variable (`contravariantTraceFreeEinstein_not_variational_of_nonempty`, `contravariantTraceFreeEinstein_not_variational_of_signature`), plus manifold chart non-variationality corollaries.
  - Note on the contravariant scaling exponent: `contravariant_scaling_paper_formula_false` records a minor exponent discrepancy at lines 385--386 (`|u|^{n/2 - 2}` vs `|u|^{n/2}`), detailed in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source lines (`trace-free_Einstein_not_variational.tex`) | Main declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2509_02490.lean`](Papers/arxiv_2509_02490/) | Full paper | Umbrella re-exporting all 11 submodules |
| [`JetCalculus.lean`](Papers/arxiv_2509_02490/JetCalculus.lean) | 208--211, 271--286 | `JetFiber`, `jetProlong`, `LocalLagrangian`, `LocalDiffOp`, `HasVariationalDerivativeOn`, `IsLocallyVariationalOn`, `ScalingRay`, `IsLocallyVariationalAlongRay` |
| [`SecondVariation.lean`](Papers/arxiv_2509_02490/SecondVariation.lean) | 300--306 | `fundamental_lemma_variational`, `secondVariation_symm` |
| [`VariationalCompletion.lean`](Papers/arxiv_2509_02490/VariationalCompletion.lean) | 271--319 | `vainbergTontiLagrangian`, `HasVainbergTontiData`, `vainbergTonti_firstVariation`, `not_isLocallyVariationalAlongRay_of_vainbergTonti_zero`, `not_isLocallyVariationalOn_of_vainbergTonti_zero`, `not_isLocallyVariationalOn_of_vainbergTonti_ne` |
| [`VariationalWitness.lean`](Papers/arxiv_2509_02490/VariationalWitness.lean) | 300--306 (non-vacuity) | `dirichletLagrangian`, `negSecondDerivOp`, `dirichlet_vainbergTonti_witness` |
| [`SymmetricMatrix.lean`](Papers/arxiv_2509_02490/SymmetricMatrix.lean) | 140, 204--211, 325--346 | `SymMatrix`, `invertibleSymMatrixSet`, `invSymMatrix`, `contDiffOn_invSymMatrix`, `inverseMetric`, `inverseMetric_nondegenerate` |
| [`IntrinsicTensors.lean`](Papers/arxiv_2509_02490/IntrinsicTensors.lean) | 139--206, 378--381 | `einsteinTensor`, `traceFreeEinsteinTensor`, `metricTrace_traceFreeEinsteinTensor`, `densitisedTraceFreeEinsteinTensor`, `contravariantTraceFreeEinsteinTensor`, `contravariantDensitisedTraceFreeEinsteinTensor`, `divBilin_einsteinTensor_eq_zero`, `divBilin_traceFreeEinsteinTensor_eq`, `traceFreeEinsteinTensor_eq_zero_of_finrank_le_two`, `traceFreeEinsteinEquation_iff_exists_einsteinEquation` |
| [`CoordinateJets.lean`](Papers/arxiv_2509_02490/CoordinateJets.lean) | 196--211, 325--346, 368--389 | `ricciOfJet`, `traceFreeEinsteinOfJet`, `densitisedTraceFreeEinsteinOfJet`, `densitisedTraceFreeEinsteinInvJet`, `contravariantDensitisedTraceFreeEinsteinJet`, `inner_inv_densitisedTraceFreeEinsteinOfJet_eq_zero`, `inner_contravariantDensitisedTraceFreeEinsteinJet_eq_zero` |
| [`ManifoldJetBridge.lean`](Papers/arxiv_2509_02490/ManifoldJetBridge.lean) | 196--211, 325--346, 378--389 | `ricciTensor_eq_ricciOfJet`, `scalarCurvature_eq_scalarCurvatureOfJet_nondegenerate`, `densitisedTraceFreeEinstein_chart_eq_invJet`, `contravariantDensitisedTraceFreeEinstein_chart_eq_jet` |
| [`ScalingWitness.lean`](Papers/arxiv_2509_02490/ScalingWitness.lean) | 183--190, 329--352, 378--389 | `smulMetric`, `densitisedTraceFreeEinsteinTensor_invSmul`, `contravariantDensitisedTraceFreeEinsteinTensor_smul`, `tendsto_smul_densitisedTraceFreeEinsteinInvJet_atTop`, `tendsto_smul_contravariantDensitisedTraceFreeEinsteinJet_nhdsWithin_zero`, `lorentzianWitnessMetricAt`, `lorentzianWitnessMetric`, `divBilin_traceFreeEinsteinTensor_lorentzianWitness_ne_zero` |
| [`NonVariationality.lean`](Papers/arxiv_2509_02490/NonVariationality.lean) | 194--206, 324--389 | `densitisedTraceFreeEinsteinInvOp`, `contravariantDensitisedTraceFreeEinsteinOp`, `orientedIntegral_posInf_rpow_eq`, `orientedIntegral_zero_rpow_eq`, `densitisedTraceFreeEinstein_not_variational_of_nonempty`, `contravariantTraceFreeEinstein_not_variational_of_nonempty`, `contravariant_scaling_paper_formula_false` |
| [`SignatureNonVariationality.lean`](Papers/arxiv_2509_02490/SignatureNonVariationality.lean) | 140, 194--206, 324--389 | `signatureSymMatrixSet`, `isOpen_signatureSymMatrixSet`, `smul_mem_signatureSymMatrixSet`, `signatureWitnessFieldAt`, `densitisedTraceFreeEinstein_not_variational_of_signature`, `contravariantTraceFreeEinstein_not_variational_of_signature`, `densitisedTraceFreeEinstein_not_variational_lorentzian`, `densitisedTraceFreeEinstein_not_variational_riemannian` |

## Formalization Notes

Source: `trace-free_Einstein_not_variational.tex` (`arXiv:2509.02490v2`).

### 1. Contravariant Scaling Exponent (`trace-free_Einstein_not_variational.tex`, lines 381--386)

### Source location and statement

In the concluding paragraph following the proof of Theorem 1 (`arXiv:2509.02490v2`, lines 378--389), the paper discusses the contravariant trace-free Einstein tensor $G^{\mathrm{tf}\,\mu\nu} = R^{\mu\nu} - \frac{1}{n} R g^{\mu\nu}$ as an operator of the metric $g_{\mu\nu}$ under rescaling $g_{\mu\nu} \mapsto u g_{\mu\nu}$ ($u \in \mathbb{R} \setminus \{0\}$). After correctly observing that the inverse metric scales by $u^{-1}$, the Christoffel symbols and Ricci tensor $R_{\mu\nu}$ are invariant, the Ricci scalar $R$ scales by $u^{-1}$, and the determinant factor $\sqrt{|\det(g_{\kappa\lambda})|}$ scales by $|u|^{n/2}$, lines 385--386 write:

> Combined, the densitised contravariant trace-free Einstein tensor is scaled with $|u|^{n/2}$, which yields $a = 0$ as the lower integration limit in the integral in the definition of the Vainberg--Tonti Lagrangian.

### Discrepancy

Because both indices on $G^{\mathrm{tf}\,\mu\nu} = g^{\mu\alpha} g^{\nu\beta} G^{\mathrm{tf}}_{\alpha\beta}$ are raised using the inverse metric $g^{\cdot\cdot}$, each index contributes a factor of $u^{-1}$ under $g_{\mu\nu} \mapsto u g_{\mu\nu}$:
- $R^{\mu\nu} = g^{\mu\alpha} g^{\nu\beta} R_{\alpha\beta}$ scales by $u^{-2} = |u|^{-2}$,
- $\frac{1}{n} R g^{\mu\nu}$ scales by $u^{-1} \cdot u^{-1} = u^{-2} = |u|^{-2}$.

Multiplying by $\sqrt{|\det(g_{\kappa\lambda})|} \mapsto |u|^{n/2} \sqrt{|\det(g_{\kappa\lambda})|}$, the exact scaling factor of the densitised contravariant trace-free Einstein tensor $\tilde{G}^{\mathrm{tf}\,\mu\nu}$ is $|u|^{n/2 - 2}$ rather than $|u|^{n/2}$.

Note that the mathematical argument of the paper remains completely intact for every $n \ge 3$: multiplying by $u$ gives $u |u|^{n/2 - 2} = \mathrm{sgn}(u) |u|^{(n-2)/2}$, which vanishes as $u \to 0$ (selecting the same lower limit $a = 0$), and the integral $\int_0^1 u^{n/2 - 2}\, \mathrm{d}u = \frac{2}{n - 2}$ converges for all $n \ge 3$, so the Vainberg--Tonti Lagrangian still vanishes identically by trace-freeness $g_{\mu\nu} \tilde{G}^{\mathrm{tf}\,\mu\nu} = 0$.

### Lean counterexample and repaired statements

- **Counterexample**: [`Papers.arxiv_2509_02490.contravariant_scaling_paper_formula_false`](Papers/arxiv_2509_02490/NonVariationality.lean) proves on the 3-dimensional Lorentzian witness metric `lorentzianWitnessMetric 3 (by decide)` at `x0 = 0` and scaling factor `u = 2` that the $(e_2^*, e_2^*)$ component of `contravariantDensitisedTraceFreeEinsteinTensor (smulMetric 2 _ g) x0 x0` does not equal $|2|^{3/2}$ times the unscaled component.
- **Repaired scaling laws**:
  - [`Papers.arxiv_2509_02490.contravariantDensitisedTraceFreeEinsteinTensor_smul`](Papers/arxiv_2509_02490/ScalingWitness.lean) proves the exact scaling factor $|u|^{n/2 - 2}$ for any smooth nondegenerate metric `g`.
  - [`Papers.arxiv_2509_02490.contravariantDensitisedTraceFreeEinsteinJet_smul`](Papers/arxiv_2509_02490/ScalingWitness.lean) proves the exact $|u|^{n/2 - 2}$ scaling law on coordinate 2-jets.
  - [`Papers.arxiv_2509_02490.contravariantTraceFreeEinstein_not_variational_of_nonempty`](Papers/arxiv_2509_02490/NonVariationality.lean) establishes the full non-variationality result for `n ≥ 3` using the exact $|u|^{n/2 - 2}$ scaling and the lower integration limit `a = 0`.
