# Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces* (`arXiv:2508.15686v1`).

## Source & Attribution

- **Title**: *Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces*
- **Author(s)**: Renan J. S. Isneri, Josias V. Baca, Lucas M. Fernandes
- **Copyright**: Copyright © 2025 Renan J. S. Isneri, Josias V. Baca, Lucas M. Fernandes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.15686 (`arXiv:2508.15686v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in `Ren-Jos-Luc__2025_.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over an arbitrary scalar field `𝕜` with `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`), strictly inside `namespace Papers.arxiv_2508_15686`. The paper-independent Halbeisen–Hungerbühler Banach-space Hamel-basis cardinality theorem and `ℓ^∞` cardinality/non-separability facts are factored into `PaperLib/Analysis/Normed/BanachBasisCardinality.lean`. Three Section 3 statements whose compiled source text omitted infinite-dimensionality hypotheses are formalized with the necessary guards alongside genuine-carrier counterexamples; see `## Formalization Notes` below.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2508_15686/Defs.lean) | `VectorNorm` (bridged to `PaperLib.Analysis.NormedSpace.DefiniteSeminorm`), `NormsEquivalent`, `VectorNorm.induced`, `C1ZeroLeft`, `NormedCarrier`, `PreservedUnderEquivNorms`, `PreservedUnderLinearIsometries`, `PreservedUnderIsometries`, `IsReflexiveNorm` |
| [`NormEquivalenceCore.lean`](Papers/arxiv_2508_15686/NormEquivalenceCore.lean) | Boundedness/continuity equivalence, Open Mapping norm comparison (`normsEquivalent_of_le`), induced norms (Lemma 2.1, `lemma3_1_a`, `inducedInnerProductSpace`, `lemma3_1_c`–`lemma3_1_g`), Theorem 1.2 |
| [`NormEquivalence.lean`](Papers/arxiv_2508_15686/NormEquivalence.lean) | Topological equivalence (`normsEquivalent_topologicalSpace_eq`), `C([0, 1], ℝ)` supremum vs. `L¹` norm example, Example 2.2, Corollary 2.3 (`normsEquivalent_iff_cauchySeq`) |
| [`NonEquivalentNorms.lean`](Papers/arxiv_2508_15686/NonEquivalentNorms.lean) | Discontinuous linear involutions (Remark 3.1), non-equivalent Banach norms (Theorem 1.3), Corollaries 3.2–3.4 (`corollary3_1`–`corollary3_3`) |
| [`SeparabilityAndInvariants.lean`](Papers/arxiv_2508_15686/SeparabilityAndInvariants.lean) | Recalls of Banach-space Hamel basis cardinality, Section 1 remark on discontinuous isometric embeddings, non-separable norms (Theorem 1.4), Remark 3.5, Corollary 3.6 (Hilbert non-inner-product non-separable norm), Corollary 3.7 (unit-sphere separability), invariant-property transfer (Theorem 1.5) |
| [`ReflexivityInvariants.lean`](Papers/arxiv_2508_15686/ReflexivityInvariants.lean) | Reflexivity invariance under equivalent norms, linear isometries, and real metric isometries (via Mazur–Ulam), non-reflexivity of `ℓ^∞`, Corollary 3.8 (non-reflexive norm), and the `ℝ²` Euclidean vs. sum norm uniform-convexity example |
| [`HamelBasisPNormCore.lean`](Papers/arxiv_2508_15686/HamelBasisPNormCore.lean) | Hamel-basis `p`-norms (`finsuppPNorm`, `hamelPNorm`), Lemma 4.1 (`lemma4_1_a`, `lemma4_1_b`) |
| [`HamelBasisPNorm.lean`](Papers/arxiv_2508_15686/HamelBasisPNorm.lean) | Inner-product structure for `p = 2`, Corollary 4.2 (separability iff countable basis), coordinate-functional continuity (Remark 4.4), completeness characterization (Theorem 4.3), incompleteness in infinite dimensions (Theorem 1.1), Example 4.5 (polynomial max-coefficient counterexample) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2508_15686/ErrataCounterexamples.lean) | Counterexamples on `ℝ` and `ℓ²(ℕ, ℝ)` for the three unguarded Section 3 statements, plus the unconditional joint non-vacuity witness `nonvacuous_banach_invariants_lp2` |

Reusable prerequisites in `PaperLib/`:

- [`PaperLib/Analysis/Normed/BanachBasisCardinality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Normed/BanachBasisCardinality.lean): `NormedSpace.card_eq_continuum_of_separable`, `NormedSpace.continuum_le_card_basis_of_complete`, `NormedSpace.card_basis_eq_card_of_complete`, `NormedSpace.linearEquivOfCardEqOfComplete`, `lp.not_separableSpace_top`, `lp.card_top_eq_continuum`, `lp.not_finiteDimensional_top`.

## Theorem-to-Declaration Correspondence

- **Section 1 & Section 2**:
  - Equivalence of norms, topologies, and Cauchy sequences: `NormsEquivalent`, `normsEquivalent_refl`, `normsEquivalent_symm`, `normsEquivalent_trans`, `normsEquivalent_iff_continuous_id`, `normsEquivalent_topologicalSpace_eq`, `normsEquivalent_of_le`
  - Section 1 `C([0, 1], ℝ)` example (supremum vs. `L¹` norm): `c01L1Norm`, `C01_L1Norm_le_supNorm`, `C01_supNorm_not_equiv_L1`, `C01_L1Norm_not_complete`
  - Lemma 2.1: `VectorNorm.induced`, `lemma3_1_a`, `inducedInnerProductSpace`, `lemma3_1_c`–`lemma3_1_g`
  - Theorem 1.2: `theorem1_2`
  - Example 2.2: `C1ZeroLeft`, `example2_2`
  - Corollary 2.3: `normsEquivalent_iff_cauchySeq`
- **Section 3**:
  - Remark 3.1: `exists_discontinuous_linearEquiv_involution`
  - Theorem 1.3: `theorem1_3`
  - Corollaries 3.2, 3.3, 3.4: `corollary3_1`, `corollary3_2`, `corollary3_3`
  - Section 1 Remark (discontinuity of `T̃ : (E, ‖·‖*) → F` for isometric embeddings): `discontinuous_isometric_embedding_of_not_equiv`
  - Theorem 1.4: `theorem1_4`
  - Remark 3.5 (discontinuity of `T` or `T⁻¹` for `T : E ≃ₗ[𝕜] ℓ^∞`): `theorem1_4_operator_discontinuous`
  - Corollary 3.6 (Hilbert space non-inner-product non-separable norm): `separable_hilbert_nonInner_nonSeparable_norm`
  - Corollary 3.7 (separable and non-separable unit spheres, guarded by `¬ FiniteDimensional 𝕜 E`): `unitSphere_separable_and_nonSeparable`
  - Reflexivity invariance under equivalent norms and isometries: `isReflexiveNorm_preservedUnderEquivNorms`, `isReflexiveNorm_preservedUnderLinearIsometries`, `isReflexiveNorm_preservedUnderIsometries_real`
  - Theorem 1.5 (guarded by `¬ FiniteDimensional 𝕜 E` and `¬ FiniteDimensional 𝕜 F`): `theorem1_5`, `theorem1_5_of_isometries`
  - Corollary 3.8 (non-reflexive norm on reflexive Banach space of cardinality `𝔠`, guarded by `¬ FiniteDimensional 𝕜 E`): `reflexive_continuum_nonReflexive_norm`
  - Section 3 concluding remark (`ℝ²` Euclidean vs. sum norm uniform convexity): `euclidFin2Norm`, `sumFin2Norm`, `euclidFin2Norm_equiv_sumFin2Norm`, `euclidFin2Norm_uniformConvex`, `sumFin2Norm_not_uniformConvex`
- **Section 4**:
  - Hamel basis `p`-norm (Equations (1.1)–(1.2)): `finsuppPNorm`, `hamelPNorm`, `hamelPNormTwoInnerProductSpace`
  - Lemma 4.1: `lemma4_1_a`, `lemma4_1_b`
  - Corollary 4.2 (separability of `(E, ‖·‖_p)` iff countable basis): `hamelPNorm_separable_iff_countable`
  - Remark 4.4 (continuity of coordinate functionals): `coord_continuous_iff_bound`
  - Theorem 4.3 and coordinate-continuity consequence: `theorem4_3`, `coord_continuous_iff_finiteDimensional`
  - Theorem 1.1: `theorem1_1`
  - Example 4.5 (polynomial max-coefficient norm example and general incompleteness): `polynomialMaxCoeffNorm`, `polynomial_not_complete_any_norm`, `polynomial_maxCoeffNorm_not_complete`

## Formalization Notes

Three statements in Section 3 of `Ren-Jos-Luc__2025_.tex` (`arXiv:2508.15686v1`) omit explicit infinite-dimensionality hypotheses that are needed for the conclusions to hold as stated (indeed, every norm on a finite-dimensional real or complex vector space is equivalent to the standard norm, hence both separable and reflexive, with separable unit sphere). Each is formalized below with its exact infinite-dimensionality guard together with a genuine-carrier counterexample to the unguarded literal statement:

1. **Corollary 3.7 (`Ren-Jos-Luc__2025_.tex:444-446`, proof at `Ren-Jos-Luc__2025_.tex:447-465`, `arXiv:2508.15686v1`)**: The compiled statement assumes only that `(E, ‖·‖₁)` is a separable Banach space, while its proof applies Theorem 1.4 (`Ren-Jos-Luc__2025_.tex:188-190`), which assumes `dim E = ∞`. On `E = ℝ` with the standard norm, every norm `‖·‖₂` satisfies `‖x‖₂ = |x| ‖1‖₂`, so its unit sphere has cardinality at most `2` and is separable.
   - Counterexample: `Papers.arxiv_2508_15686.erratum_unitSphere_counterexample` (`ErrataCounterexamples.lean`).
   - Repaired theorem: `Papers.arxiv_2508_15686.unitSphere_separable_and_nonSeparable` (`SeparabilityAndInvariants.lean`), adding `¬ FiniteDimensional 𝕜 E`.

2. **Theorem 1.5 (`Ren-Jos-Luc__2025_.tex:196-198`, proof at `Ren-Jos-Luc__2025_.tex:487-493`, `arXiv:2508.15686v1`)**: The proof invokes Halbeisen–Hungerbühler to deduce from `|E| = |F|` that Hamel bases of `E` and `F` have the same cardinality. Over `𝕜 ∈ {ℝ, ℂ}`, `|B| = |E|` holds only for infinite-dimensional Banach spaces (whereas `|ℝ| = 𝔠` with 1-dimensional Hamel basis), so both `E` and `F` must be infinite-dimensional:
   - Finite-dimensional `E`: `E = ℝ`, `F = ℓ^∞(ℕ, ℝ)`, and `P = IsReflexiveNorm ℝ` satisfy all unguarded hypotheses (including equivalent-norm, linear-isometry, and metric-isometry invariance), yet every norm on `ℝ` is equivalent to `|·|` and reflexive (`Papers.arxiv_2508_15686.erratum_theorem1_5_finiteDimE_counterexample`).
   - Finite-dimensional `F`: `E = ℓ²(ℕ, ℝ)`, `F = ℝ`, and `P X ν := ¬ ProperSpace (X, ν)` satisfy all unguarded hypotheses (including equivalent-norm, metric-isometry, and hence via `PreservedUnderIsometries.toLinear` linear-isometry invariance), yet every norm on `ℓ²(ℕ, ℝ)` fails `ProperSpace` (`Papers.arxiv_2508_15686.erratum_theorem1_5_finiteDimF_counterexample`).
   - Repaired theorems: `Papers.arxiv_2508_15686.theorem1_5` and `Papers.arxiv_2508_15686.theorem1_5_of_isometries` (`SeparabilityAndInvariants.lean`), adding `¬ FiniteDimensional 𝕜 E` and `¬ FiniteDimensional 𝕜 F`.

3. **Corollary 3.8 (`Ren-Jos-Luc__2025_.tex:495-497`, proof at `Ren-Jos-Luc__2025_.tex:498-500`, `arXiv:2508.15686v1`)**: Deduced from Theorem 1.5 with `F = ℓ^∞`, this statement inherits the requirement `dim E = ∞`. On `E = ℝ`, `(ℝ, |·|)` is a reflexive real Banach space of cardinality `𝔠`, yet every norm on `ℝ` is equivalent to `|·|` and reflexive.
   - Counterexample: `Papers.arxiv_2508_15686.erratum_corollary3_counterexample` (`ErrataCounterexamples.lean`).
   - Repaired theorem: `Papers.arxiv_2508_15686.reflexive_continuum_nonReflexive_norm` (`ReflexivityInvariants.lean`), adding `¬ FiniteDimensional 𝕜 E`.
