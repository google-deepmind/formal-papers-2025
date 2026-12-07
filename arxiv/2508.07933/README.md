# Calculating the Projective Norm of Higher-Order Tensors Using a Gradient Descent Algorithm (`arXiv:2508.07933`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, theorems, propositions, corollaries, variational objectives, and analytical pure- and mixed-state benchmarks from:

> Aaditya Rudra and Maria Anastasia Jivulescu, *"Calculating the Projective Norm of higher-order tensors using a gradient descent algorithm"*, `arXiv:2508.07933`.

Every theorem in this package is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2508_07933` | Root re-export umbrella for the full package. |
| `Papers.arxiv_2508_07933.TensorNorms` | Projective and injective tensor norms on finite-dimensional Banach spaces (Section 2), crossnorm factorization, duality, extremality of reasonable crossnorms (Ryan 2002), finite-dimensional attainment, and the tensor rank upper bound (Section 3.3). |
| `Papers.arxiv_2508_07933.SchattenMatrix` | Hilbert-space tensor product, **Proposition 3** (`prop:sep-pure`), geometric measure of entanglement faithfulness, matrix Schatten 1-norm `‖X‖₁ = Tr √(Xᴴ X)`, and the order-2 projective-norm / Schatten-1 identity. |
| `Papers.arxiv_2508_07933.QuantumSeparability` | Multipartite matrix and self-adjoint tensor products, ensemble and separable density matrices, **Theorem 4** (`th:projective-norm`, Rudolph 2000), density-matrix projective-norm infimum formula, and the pure-state identity `‖|ψ⟩⟨ψ|‖_{(S_1)^{⊗_π}} = ‖ψ‖_{(ℓ_2)^{⊗_π}}²`. |
| `Papers.arxiv_2508_07933.NuclearRank` | Norm-induced nuclear rank, **Proposition 5** (`prop:nuclear-rank`, closed sublevel sets, sequential convergence, lower semicontinuity, and source-note witness), **Corollary 6** (`corollary:nuclear-rank`), symmetric tensor decompositions via polarization, and ARCPD/NRCPD/SNRCPD/NRCPDMD variational objectives and exact attainment. |
| `Papers.arxiv_2508_07933.PureBenchmarks` | Exact analytical norms for the 2-qubit Bell state (bridged to `Cslib.Quantum.bell`), 2-qubit separable state, 3-qubit GHZ state, and real vs. complex field separations for the 3-qubit `W` and `B` states (Section 4.1). |
| `Papers.arxiv_2508_07933.MixedBenchmarks` | Analytical mixed-state benchmarks (Section 4.2) for `|W⟩⟨W|`, the `3 ⊗ 3` Horodecki–DPS04 family, the `4 ⊗ 4` DPS04 family, the `3 ⊗ 3` ZZZG08 noisy family, and non-degenerate joint witnesses. |

## Formalized Results

| Source reference (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2508_07933.*`) |
| :--- | :--- |
| Definition 1 (`eq:def-projective-norm`, `eq:def-projective-norm-2`, lines 222–235) | `projectiveNorm`, `projectiveNorm_eq_piTensorProduct`, `projectiveNorm_eq_sInf_sum_prod`, `projectiveNorm_eq_sInf_weighted` |
| Definition 2 (`eq:def-injective-norm`, lines 236–242) | `dualEval`, `injectiveNorm`, `injectiveNorm_eq_sSup` |
| Crossnorm factorization (line 244) | `projectiveNorm_tprod`, `injectiveNorm_tprod` |
| Projective / injective duality (lines 247–248) | `tensorPairing`, `tensorPairingEquiv`, `projectiveNorm_eq_sSup_dual_injective`, `injectiveNorm_eq_sSup_dual_projective` |
| Extremality of tensor norms (lines 250–251, Ryan 2002) | `IsReasonableCrossnorm`, `injectiveNorm_le_of_isReasonableCrossnorm`, `le_projectiveNorm_of_isReasonableCrossnorm`, `isReasonableCrossnorm_hilbertTensorSeminorm` |
| **Proposition 3** (`prop:sep-pure`, lines 262–265) | `IsSeparablePure`, `isSeparablePure_iff_injectiveNorm_eq_one`, `isSeparablePure_iff_projectiveNorm_eq_one`, `isSeparablePure_iff_injectiveNorm_and_projectiveNorm` |
| Schatten 1-norm `‖X‖₁ = Tr √(Xᴴ X)` (lines 268–270) | `schattenOneSeminorm`, `schattenOneSeminorm_eq_trace_operatorAbs`, `schattenOneSeminorm_of_posSemidef` |
| **Theorem 4** (`th:projective-norm`, lines 275–282, Rudolph 2000) | `selfAdjointTensorEquiv`, `schattenOneProjectiveNorm`, `selfAdjointProjectiveNorm`, `separableMixed_tfae` |
| Pure-state density-matrix norm identity (line 287, [JLN20]) | `schattenOneProjectiveNorm_pureState` |
| Geometric measure of entanglement faithfulness (line 289, [FLN24]) | `geometricMeasureOfEntanglement`, `geometricMeasureOfEntanglement_mem_Icc`, `geometricMeasureOfEntanglement_eq_zero_iff` |
| Tensor rank upper bound `r(T) ≤ (∏ d_i) / max d_i` (line 324, [BFZ23]) | `HasTensorDecomp`, `tensorRank`, `tensorRank_mul_max_le_prod`, `tensorRank_le_prod_div_max` |
| **Proposition 5** (`prop:nuclear-rank`, lines 340–342, [FL14]) | `normUnitBall`, `normExtremePoints`, `HasNuclearDecomp`, `normNuclearRank`, `isClosed_normNuclearRank_le`, `normNuclearRank_le_of_tendsto`, `lowerSemicontinuous_normNuclearRank`, `not_upperSemicontinuous_normNuclearRank_real` |
| **Corollary 6** (`corollary:nuclear-rank`, lines 344–351) | `realProjectiveNorm`, `isCompact_extremePoints_realProjectiveUnitBall`, `exists_best_nuclearRank_approx`, `exists_best_nuclearRank_approx_frobenius` |
| Symmetric tensor decomposition (`eq:symmetric-tensor-decomposition`, lines 396–401, [CGLM08]) | `IsSymmetricTensor`, `polarization_tprod`, `exists_symmetric_decomp_weighted`, `exists_symmetric_decomp_complex` |
| ARCPD / NRCPD / SNRCPD / NRCPDMD objectives & attainment (`eq:ARCPD-initialisation`–`eq:NRCPDMD-objective-fn`, lines 316–527) | `normalizedTprod`, `arcpdReconstruct`, `arcpdObjective`, `nrcpdObjective`, `projectiveNorm_le_sum_norm_arcpd`, `exists_nrcpd_exact_attainment`, `snrcpdReconstruct`, `snrcpdObjective`, `projectiveNorm_le_sum_norm_snrcpd`, `normalizedKetBra`, `nrcpdmdReconstruct`, `nrcpdmdObjective`, `schattenOneProjectiveNorm_le_sum_norm_nrcpdmd`, `exists_nrcpdmd_exact_attainment` |
| Definition 7, separability & density-matrix projective norm (`eq:density-matrix-def`–`eq:density-matrix-projective-norm-def`, lines 449–471) | `ensembleDensityMatrix`, `isDensityMatrix_ensembleDensityMatrix`, `IsSeparableMixed`, `IsSeparableMixed.isDensityMatrix`, `schattenOneProjectiveNorm_eq_sInf_unit` |
| Order-2 projective norm = Schatten 1-norm (lines 535, 541) | `orderTwoToMatrix`, `projectiveNorm_orderTwo_eq_schattenOne` |
| Pure-state benchmarks: Bell, separable, GHZ, real/complex `B` and `W` states (Section 4.1, lines 541–600) | `bellTensor`, `bellTensor_apply_eq_cslib_bell`, `injectiveNorm_bellTensor`, `projectiveNorm_bellTensor`, `not_isSeparablePure_bellTensor`, `geometricMeasureOfEntanglement_bellTensor`, `separableTwoQubit`, `ghzTensor`, `injectiveNorm_ghzTensor`, `projectiveNorm_ghzTensor`, `bTensor`, `injectiveNorm_bTensor_real`, `projectiveNorm_bTensor_real`, `projectiveNorm_bTensor_complex`, `projectiveNorm_bTensor_complex_lt_real`, `wTensor`, `projectiveNorm_wTensor_real`, `injectiveNorm_wTensor_complex`, `projectiveNorm_wTensor_complex`, `projectiveNorm_wTensor_complex_lt_real` |
| Mixed-state benchmarks: `|W⟩⟨W|`, `3 ⊗ 3` Horodecki–DPS04, `4 ⊗ 4` DPS04, `3 ⊗ 3` ZZZG08 (Section 4.2, lines 653–737) | `schattenOneProjectiveNorm_pureW`, `schattenOneProjectiveNorm_separableThreeQubit`, `horodecki3x3`, `isDensityMatrix_horodecki3x3`, `isSeparableMixed_horodecki3x3_iff`, `schattenOneProjectiveNorm_horodecki3x3_eq_one_iff`, `one_lt_schattenOneProjectiveNorm_horodecki3x3`, `dps4x4`, `isDensityMatrix_dps4x4`, `not_isSeparableMixed_dps4x4`, `one_lt_schattenOneProjectiveNorm_dps4x4`, `zzzg3x3`, `zzzg3x3Noisy`, `isDensityMatrix_zzzg3x3`, `isDensityMatrix_zzzg3x3Noisy`, `isSeparableMixed_zzzg3x3Noisy_zero`, `schattenOneProjectiveNorm_zzzg3x3Noisy_zero` |

## Upstream Reuse

* **Mathlib**: `PiTensorProduct.projectiveSeminorm`, `EuclideanSpace`, `Matrix.PosSemidef`, `Set.extremePoints`, `closure_convexHull_extremePoints`, `LowerSemicontinuous`, `UpperSemicontinuous`, `LinearMap.trace`.
* **TauCeti**: `PiTensorProduct.projectiveSeminormOf`, `PiTensorProduct.norm_tprod`, `TauCeti.UnitarilyInvariantSeminorm.schatten`, `LinearMap.eq_sum_singularValues_smul_rankOne`, `LinearMap.operatorAbs`, `IsCompact.convexHull`, `Finset.sum_powerset_neg_one_pow_card_of_ring`.
* **CslibFrontier**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.bell`.

## Formalization Notes

1. **Terminology clarification in Proposition 5 (`prop:nuclear-rank`, `main.tex:340-342`, `arXiv:2508.07933`)**:
   Proposition 5 states that *"the nuclear rank $\mathrm{rank}_\nu(x_m): V \to \mathbb{R}$ is an upper semi-continuous function, i.e., if $(x_m)_{m=1}^\infty$ is a convergent sequence in $V$ with $\mathrm{rank}_\nu(x_m) \le r$ for all $m \in \mathbb{N}$, then $x = \lim_{m\to\infty} x_m$ must have $\mathrm{rank}_\nu \le r$."* The stated closed-sublevel-set property ($\{x \in V \mid \mathrm{rank}_\nu(x) \le r\}$ is closed) is mathematically **lower** semi-continuity rather than upper semi-continuity. In `Papers.arxiv_2508_07933.NuclearRank`, we prove the closed-sublevel-set theorem (`isClosed_normNuclearRank_le`), the sequential statement (`normNuclearRank_le_of_tendsto`), and lower semicontinuity (`lowerSemicontinuous_normNuclearRank`), and we include the witness `not_upperSemicontinuous_normNuclearRank_real` showing that on $V = \mathbb{R}$ with $\nu(x) = |x|$ (whose unit-ball extreme points $\{-1, 1\}$ are compact), $x \mapsto \mathrm{rank}_\nu(x)$ equals $0$ at $0$ and $1$ at every $x \neq 0$ and is therefore not upper semicontinuous. All downstream applications—in particular Corollary 6 (`exists_best_nuclearRank_approx`)—rely solely on closedness of the sublevel sets and are proved in full.
2. **Mathematical vs. empirical content in Sections 3 and 4**:
   The paper formalizes optimization objectives (`eq:ARCPD-objective-fn`, `eq:NRCPD-objective-fn`, `eq:SNRCPD-objective-fn`, `eq:NRCPDMD-objective-fn`), proves exact variational bounds and existence of best nuclear-rank approximations, and evaluates PyTorch/Adam gradient-descent runs empirically on pure states (orders 2–6) and mixed states. Our formalization proves the exact variational upper bounds, exact attainment theorems, and all analytical benchmarks (2-qubit Bell and separable states, 3-qubit GHZ, real vs. complex 3-qubit `W` and `B` states, `|W⟩⟨W|`, the `3 ⊗ 3` Horodecki–DPS04 family, the `4 ⊗ 4` DPS04 family, and the `3 ⊗ 3` ZZZG08 density-matrix family); empirical PyTorch convergence trajectories and higher-order numerical estimates without closed-form proofs in the source are outside the scope of theorem proving.

## Source & Attribution

- **Title**: *Calculating the Projective Norm of higher-order tensors using a gradient descent algorithm*
- **Author(s)**: Aaditya Rudra, Maria Anastasia Jivulescu
- **Copyright**: Copyright © 2025 Aaditya Rudra, Maria Anastasia Jivulescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.07933 (`arXiv:2508.07933v1`); arXiv:2508.07933
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
