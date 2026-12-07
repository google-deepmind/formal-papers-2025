# Tropical Sampling from Feynman Measures (`arXiv:2504.09613v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, identities, and theorems in
Michael Borinsky and Mathijs Fraaije, *Tropical sampling from Feynman measures*
(`feynsamp.tex`, `arXiv:2504.09613v2`).

## Source & Attribution

- **Title**: *Tropical sampling from Feynman measures*
- **Author(s)**: Michael Borinsky, Mathijs Fraaije
- **Copyright**: Copyright © 2025 Michael Borinsky, Mathijs Fraaije (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.09613 (`arXiv:2504.09613v2`); DOI: https://doi.org/10.1016/j.cpc.2025.109846; Computer Physics Communications 317, 2025, 109846
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All paper and prerequisite proofs are checked under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.
- All mathematical definitions, lemmas, propositions, and theorems in `feynsamp.tex` (Sections 1,
  2.1–2.6, 3.1–3.2, mathematical content of Sections 4–6, and Appendix A) are formalized on canonical
  `Mathlib`, `TauCeti`, and `PaperLib` carriers in `namespace Papers.arxiv_2504_09613`.
  In particular, `PropagatorPositivity.ae_propagator_pos_of_genDeg_pos` establishes almost-everywhere
  strict positivity of all Euclidean propagators directly from the Hepp convergence conditions, so
  all graph-backed integral, weighted-measure, rejection-sampling, and Monte Carlo theorems apply
  without pointwise positivity assumptions to massive, partially-massive, and massless topologies;
  the matrix-level Schwinger representations in `SchwingerKernel` and `SchwingerParametrization`
  require only almost-everywhere propagator positivity (`∀ᵐ k, ∀ e, 0 < propagator M p m e k`).
- Five minor typographical/sign discrepancies in `feynsamp.tex` (`arXiv:2504.09613v2`) are
  counterexample-witnessed and repaired in the formalization; see
  [Formalization Notes](#formalization-notes).
- Purely empirical Monte Carlo visualizations (`fig:triangle_plot` / `triangle.pdf`,
  `fig:double_triangle_plot` / `double_triangle.pdf`), hardware runtime measurements, and benchmark
  variance tables in Sections 3.2, 4, 5, and 6 are non-theorem empirical content and are not
  encoded as Lean claims.

## Reusable `PaperLib` Prerequisites

- `PaperLib/Combinatorics/Graph/CycleBasis.lean`: `Graph.Orientation.IsUnimodularCycleBasis`,
  `Graph.Orientation.fundamentalCycleMatrix`, unimodularity and incidence-orthogonality API.
- `PaperLib/Combinatorics/Graph/Symanzik.lean`: spanning two-forests `Graph.twoForestSets`,
  cut flows `Graph.twoForestCutFlow`, and first and second Symanzik polynomials
  (`Graph.firstSymanzikPoly`, `Graph.firstSymanzikMvPoly`, `Graph.secondSymanzikPoly`,
  `Graph.secondSymanzikMvPoly`).
- `PaperLib/Combinatorics/Graph/LoopLaplacian.lean`: loop Laplacian `Graph.loopLaplacian`,
  determinant identity `Graph.det_loopLaplacian_eq_firstSymanzikPoly`, positive definiteness
  `Graph.posDef_loopLaplacian`, and Schur-complement identity
  `Graph.firstSymanzikPoly_mul_schur_eq_secondSymanzikPoly`.

## Paper Module Map (`Papers/arxiv-2504.09613/`)

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | Sec 1, 2.1–2.2 (`feynsamp.tex:68-140`) | `propagator`, `feynmanIntegral`, `feynmanMeasure`, `IsMassMomentumSpanning`, `IsScalelessCograph`, `superficialDeg`, `genDeg`, `heppBound`, `feynmanPrefactor`, `exists_literalSourceOmega0_ne_superficialDeg` |
| `WeightBounds.lean` | Sec 2.4 (`feynsamp.tex:201-234`) | `tropicalApprox`, `firstSymanzikTrop`, `secondSymanzikTrop`, `symanzikWeight`, `weightBound`, `symanzikWeight_le_weightBound` |
| `TropicalSectors.lean` | Sec 2.3, 2.6, App A (`feynsamp.tex:148-168, 1132-1163`) | `remSubgraph`, `tropStepProb`, `sectorProb`, `heppBound_eq_sum_inv_prod_genDeg`, `sum_sectorProb_eq_one` |
| `KruskalTropical.lean` | Sec 2.3–2.4 (`feynsamp.tex:152-168, 211-230`) | `tropAlgU`, `tropAlgV`, `tropAlgU_eq_tropFirstSymanzikPoly`, `tropV_eq_tropAlgV` |
| `TropicalFlattening.lean` | Sec 2.3, App A (`feynsamp.tex:152-168, 1174-1256`) | `tropKappaSeq`, `tropFlatten`, `tropGaugeSector`, `det_fderiv_tropFlatten`, `lintegral_tropGaugeSector_tropFlatten` |
| `ProjectiveSimplex.lean` | Sec 2.6, App A (`feynsamp.tex:363-374, 1074-1093`) | `unitOpenSimplex`, `weightedSimplex`, `weightedProjMap`, `det_fderiv_weightedProjMap`, `chengWu_weightedSimplex_eq_posOrthant` |
| `LoopCholesky.lean` | Sec 2.3, 2.6 (`feynsamp.tex:180-195, 273-337`) | `schwingerLaplacian`, `loopShiftVec`, `schurPolyV`, `choleskyFactor`, `loopMomentumFromGaussian`, `abs_det_fderiv_loopMomentumFromGaussian`, `exists_literalSourceCholeskyResidual_ne_one` |
| `PropagatorPositivity.lean` | Sec 2.1, 2.2 (`feynsamp.tex:73-75, 108, 123-130`) | `ae_propagator_pos_of_genDeg_pos` |
| `SchwingerSimplex.lean` | Sec 2.6 (`feynsamp.tex:258-269`) | `schwinger_rpow_inv_eq`, `openSimplex`, `schwingerMap`, `lintegral_Ioi_pi_eq_simplex` |
| `SchwingerKernel.lean` | Sec 2.6 (`feynsamp.tex:310-354`) | `choleskyOrOne`, `simplexParam`, `schwingerReducedKernel`, `simplexWeight`, `simplexLoopMom`, `feynmanIntegralENNReal_eq_k_simplex` |
| `SchwingerParametrization.lean` | Sec 2.6 Eq. (31) (`feynsamp.tex:339-382`) | `feynmanIntegralENNReal_eq_lintegral_Ioi_simplex_gaussian`, `feynmanIntegralENNReal_eq_gamma_simplex_gaussian`, `feynmanIntegral_eq_gamma_simplex_gaussian` |
| `TropicalMeasure.lean` | Sec 2.3, 2.6, App A (`feynsamp.tex:148-168, 342-376`) | `tropMeasure`, `isProbabilityMeasure_tropMeasure`, `step1SamplerMeasure`, `step1SamplerMeasure_eq_tropMeasure`, `feynmanIntegralENNReal_eq_tropMeasure_integral` |
| `AlgorithmProof.lean` | Sec 2.1, 2.3, 2.6 (`feynsamp.tex:108-199, 230`) | `measurable_choleskyOrOne_simplexParam`, `weightedFeynmanMeasure`, `weightedFeynmanMeasure_eq_step1Sampler`, `ae_mem_Icc_weightBound_weightedFeynmanMeasure`, `integrable_feynmanIntegrand_of_genDeg_pos`, `feynmanIntegral_eq_weightedFeynmanMeasure`, `isProbabilityMeasure_feynmanMeasure_of_genDeg_pos` |
| `MonteCarloSampling.lean` | Sec 2.1 Eq. (7), 2.3, 2.5, 3.1 (`feynsamp.tex:116, 173, 231-248, 491, 518-520`) | `tendsto_mc_weightedFeynmanMeasure`, `isAERejectionEnvelope_weightedFeynmanMeasure`, `rejectionAcceptedLaw_weightedFeynmanMeasure_map_fst`, `rejectionAcceptProb_weightedFeynmanMeasure`, `map_neg_log_uniformMeasure_zero_one`, `map_sum_neg_log_uniformMeasure`, `momtropUniformDim_breakdown`, `unnormalized_feynmanIntegral_eq_momtropJacobian`, `exists_weightedFeynmanMeasure_banana`, `exists_weightedFeynmanMeasure_massless_banana` |
| `DoubleTriangle.lean` | App A, Sec 3.2 (`feynsamp.tex:533-550, 1058-1330`) | `dtGraph`, `dtGraph_firstSymanzikPoly`, `dtGraph_secondSymanzikPoly`, `dtQ`, `dtQInvTrue`, `dtQ_mul_dtQInvLit_ne_one`, `lintegral_dtSector`, `exists_literalSourceDT_erratum4`, `sphericalDir`, `norm_sphericalDir_eq_one`, `exists_literalSourceSphericalDir_norm_ne_one` |
| `MultiChannelling.lean` | Sec 4, 6 (`feynsamp.tex:569-609, 973-985`) | `triGraph`, `tri_superficialDeg`, `tri_propagators_vanish_iff`, `dtSec4_example`, `multiChannel_partition_of_unity`, `exists_loopMomentum_vanishing_cotree`, `ncard_vanishing_propagator_le_cyclomaticNumber`, `exists_tri_vanishing_propagator_witness` |

## Verification Summary

All modules compile without `sorry` and import cleanly through `Papers/arxiv-2504.09613.lean`.
Disproofs and sharp repairs for the five typographical discrepancies in `arXiv:2504.09613v2` are
verified under standard Lean axioms and documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

This document records the five minor typographical and sign discrepancies identified in
`feynsamp.tex` (`arXiv:2504.09613v2`, *Tropical sampling from
Feynman measures* by Michael Borinsky and Mathijs Fraaije) during Lean 4 formalization, together
with formal counterexample witnesses and sharp repairs verified under standard Lean axioms in
`namespace Papers.arxiv_2504_09613`.

### Erratum 1: Subgraph Sum Index in Superficial Degree `ω₀` (`feynsamp.tex:129`)

- **Location**: `feynsamp.tex:129` (`arXiv:2504.09613v2`), Section 2.2 (Preprocessing).
- **Discrepancy**: Line 129 prints `\omega_0 = \sum_{e \in \gamma} \nu_e - D L_G / 2`, summing over
  subgraph edges `e ∈ γ` instead of all graph edges `e ∈ E(G)`. As printed, the literal formula
  depends on the choice of subgraph `γ` rather than defining a graph-level constant.
- **Disproof**: `Papers.arxiv_2504_09613.exists_literalSourceOmega0_ne_superficialDeg` (in
  `Defs.lean`) constructs the 2-edge banana graph `G = Graph.banana 0 1 Set.univ` with `D = 2` and
  `ν ≡ 1`, proving `superficialDeg G 2 ν = 1`, `literalSourceOmega0 G 2 ν {false} = 0`,
  `literalSourceOmega0 G 2 ν Set.univ = 1`, and
  `literalSourceOmega0 G 2 ν {false} ≠ superficialDeg G 2 ν`.
- **Repair**: `Papers.arxiv_2504_09613.superficialDeg` sums `ν e` over `e ∈ E(G)`. All
  downstream definitions (`genDeg`, `heppBound`, `feynmanPrefactor`, `weightBound`,
  `weightedFeynmanMeasure`) use this graph-wide sum.

### Erratum 2: Transposition Convention in Cholesky Factorization (`feynsamp.tex:332`)

- **Location**: `feynsamp.tex:332` (`arXiv:2504.09613v2`), Section 2.6 (Proof of the algorithm).
- **Discrepancy**: Line 332 writes `L = Q^T Q` for a lower-triangular Cholesky factor `Q`, whereas
  Step 6 (`feynsamp.tex:185`) writes `L = Q Q^T` and Eq. (30) (`feynsamp.tex:329`) applies the
  change of variables `k = \sqrt{V / (2\lambda)} (Q^T)^{-1} q - L^{-1} u`, which yields
  `k^T L k` diagonalized only when `Q^{-1} L (Q^T)^{-1} = I`, i.e. `L = Q Q^T`.
- **Disproof**: `Papers.arxiv_2504_09613.exists_literalSourceCholeskyResidual_ne_one` (in
  `LoopCholesky.lean`) evaluates `Q^{-1} (Q^T Q) (Q^T)^{-1}` on the lower-triangular
  positive-diagonal matrix `Q = ![![1, 0], ![1, 1]]` (`det Q = 1`), proving
  `literalSourceCholeskyResidual Q 0 0 = 2 ≠ 1`.
- **Repair**: `Papers.arxiv_2504_09613.choleskyFactor_mul_transpose` establishes `Q * Qᵀ = L`
  and `Papers.arxiv_2504_09613.inv_mul_mul_transpose_mul_transpose_inv_eq_one` proves
  `Q⁻¹ * (Q * Qᵀ) * (Qᵀ)⁻¹ = 1`, yielding the quadratic/Jacobian identity in Section 2.6.
  (Note that Appendix A explicitly uses an upper-triangular `Q` with `L = Qᵀ Q` consistently for
  the double-triangle example.)

### Erratum 3: Off-Diagonal Sign in Double-Triangle Inverse `Q⁻¹` (`feynsamp.tex:1316`)

- **Location**: `feynsamp.tex:1316` (`arXiv:2504.09613v2`), Appendix A (Double-triangle worked
  example).
- **Discrepancy**: For the upper-triangular Cholesky matrix `Q` (`dtQ`, `feynsamp.tex:1301-1308`),
  line 1316 prints the `(0, 1)` matrix entry inside `\mathcal{U}(x)^{-1/2} (...)` as
  `-x_3 / \sqrt{x_1 + x_2 + x_3}` instead of `+x_3 / \sqrt{x_1 + x_2 + x_3}`.
- **Disproof**: `Papers.arxiv_2504_09613.dtQ_mul_dtQInvLit_ne_one` (in `DoubleTriangle.lean`)
  evaluates the literal product at `x ≡ 1`, proving
  `dtQ (fun _ ↦ 1) * dtQInvLit (fun _ ↦ 1) ≠ 1`.
- **Repair**: `Papers.arxiv_2504_09613.dtQInvTrue` uses `+x_3 / \sqrt{x_1 + x_2 + x_3}` at
  `(0, 1)`, and `Papers.arxiv_2504_09613.dtQ_mul_dtQInvTrue` proves `dtQ x * dtQInvTrue x = 1`
  for all positive `x`.

### Erratum 4: Double-Triangle Sector Integral and Exponents (`feynsamp.tex:1118, 1180-1188`)

- **Location**: `feynsamp.tex:1118` and `feynsamp.tex:1180-1188` (`arXiv:2504.09613v2`), Appendix A.
- **Discrepancy**: Along the double-triangle ordering sector `σ = (e_1, e_2, e_3, e_4, e_5)`
  (represented in `DoubleTriangle.lean` with 0-indexed edges `0, 1, 2, 3, 4 : Fin 5`):
  1. Line 1118 omits `-ω₀` from the outer factor of the sector integral denominator, printing
     `(ν_5 (ν_4 + ν_5) (ν_3 + ν_4 + ν_5 - D/2) (ν_2 + ν_3 + ν_4 + ν_5 - D/2))⁻¹` (after
     factoring out `1 / I^{\tr}`) instead of
     `(ω({e_5}) ω({e_4, e_5}) ω({e_3, e_4, e_5}) ω({e_2, e_3, e_4, e_5}))⁻¹`, where
     `ω({e_2, e_3, e_4, e_5}) = ν_2 + ν_3 + ν_4 + ν_5 - D/2 - ω₀`.
  2. Lines 1180–1188 (and lines 1213–1244) subtract all subsequent generalized degrees
     `∑_{j > k} ω_j` in each sector exponent (writing `ω_k = ω(G \ {e_1, ..., e_k})` for
     `k = 1, 2, 3, 4`) rather than only the immediate successor `ω_{k+1}` (with `ω_5 = 0`).
- **Disproof**: `Papers.arxiv_2504_09613.exists_literalSourceDT_erratum4` (in
  `DoubleTriangle.lean`) evaluates both literal expressions on the convergent parameter choice
  `D = 4`, `ν ≡ 1`, `p = (1, 0, 0, 0)`, `m₀ = 1` (proving `ω₀ = 1 > 0`, `∅` is not
  mass-momentum spanning, and `0 < genDeg` for every nonempty proper subgraph `γ ⊂ Fin 5`), where
  the convergent `lintegral_dtSector` value is `(1 * 2 * 1 * 1)⁻¹ = 1 / 2`. It proves
  `literalSourceDTSectorIntegral 4 ν = 1 / 4 ≠ 1 / 2` and
  `literalSourceDTExponents 4 ν P m 0 = -4 ≠ -1 = dtSectorExp 4 ν 0`,
  `literalSourceDTExponents 4 ν P m 1 = -3 ≠ -2 = dtSectorExp 4 ν 1`.
- **Repair**: `Papers.arxiv_2504_09613.dtSectorExp` and
  `Papers.arxiv_2504_09613.lintegral_dtSector` formalize the exact exponents `ω_k - ω_{k+1} - 1`
  and exact sector integral `(∏ ω(γ_k))⁻¹`.

### Erratum 5: Radicand Sign in Spherical Parametrization (`feynsamp.tex:535-536`)

- **Location**: `feynsamp.tex:535-536` (`arXiv:2504.09613v2`), Section 3.2, Eq. (33).
- **Discrepancy**: Lines 535–536 write `\sqrt{z_\ell (z_\ell - 1)}` for `z_\ell ∈ [0, 1]` instead of
  `\sqrt{z_\ell (1 - z_\ell)}` (needed for `cos θ = -1 + 2z`, `sin θ = 2\sqrt{z(1-z)}`). On the
  entire open interval `z ∈ (0, 1)`, the radicand `z(z - 1)` is strictly negative, so no real
  square root exists.
- **Disproof**: `Papers.arxiv_2504_09613.exists_literalSourceSphericalDir_norm_ne_one` (in
  `DoubleTriangle.lean`) witnesses `z = 1/2 ∈ (0, 1)`, proving `(1/2) * (1/2 - 1) < 0` with
  `¬ ∃ r : ℝ, r ^ 2 = (1/2) * (1/2 - 1)` (and under Lean's totalized `Real.sqrt`,
  `‖literalSourceSphericalDir y (1 / 2)‖ = 0 ≠ 1`).
- **Repair**: `Papers.arxiv_2504_09613.sphericalDir` and `Papers.arxiv_2504_09613.sphericalParam`
  use `√(z * (1 - z))`, and `Papers.arxiv_2504_09613.norm_sphericalDir_eq_one` proves
  `‖sphericalDir y z‖ = 1` for all `z ∈ [0, 1]`.
