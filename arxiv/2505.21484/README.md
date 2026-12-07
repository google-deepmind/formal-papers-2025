# Formalization of `arXiv:2505.21484v2` — *A fixed-point theorem for face maps, or deletion-tolerant random finite sets*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Paper**: Tom Hutchcroft, Nicolas Monod, and Omer Tamuz, *A fixed-point theorem for face maps, or deletion-tolerant random finite sets* (`arXiv:2505.21484v2`, [arXiv:2505.21484](https://arxiv.org/abs/2505.21484), DOI: [10.1017/S0305004126101868](https://doi.org/10.1017/S0305004126101868))
- **Compiled source**: `sums.tex`

### Note

None on the main mathematical claims: every compiled theorem, proposition, lemma, claim, and corollary in `sums.tex` (`arXiv:2505.21484v2`) holds unconditionally as stated and is formalized under standard Lean axioms.

### Proof-Method Note

- **Appendix A (`sums.tex`, line 754, `arXiv:2505.21484v2`, following Proposition A.1)**:
  - **Source remark**: Line 754 remarks that *"the same proof implies a more general result: if $x_1, x_2, \ldots, x_k$ are independent (but not necessarily identically distributed) random variables taking values in $\mathbf{N}$, and if $*$ is a binary operation on $\mathbf{N}$ satisfying (i) $x * y > x$ and (ii) $x \ge x'$, $y > y'$ implies $x * y > x' * y'$, then the joint distribution of the partial products $x_1 * \cdots * x_i$ cannot be almost invariant to deletions."*
  - **Clarification & Lean declarations**:
    1. **Unconditional two-deletion obstruction (`> 1 / 6`)**: The stated conclusion — that partial products $x_1 * \cdots * x_i$ ($k \ge 2$) cannot be almost invariant to deletions — holds unconditionally without any identical-distribution assumption: testing the first two deletions $\alpha_1, \alpha_2$ on the event $\{y_2 \le y_1 * M_2\}$ where $M_2$ is the median threshold of $x_2$ yields $\max\bigl(d_{\mathrm{TV}}(\alpha_1 \nu_{k+1}, \nu_k),\, d_{\mathrm{TV}}(\alpha_2 \nu_{k+1}, \nu_k)\bigr) > \frac{1}{6}$ for all $k \ge 2$ (`Papers.arxiv_2505_21484.one_sixth_lt_max_measureTVDist_partialOpMeasure` and `Papers.arxiv_2505_21484.no_partialOp_obstruction`, with non-identically-distributed witness `Papers.arxiv_2505_21484.nonIID_partialOp_obstruction_witness`).
    2. **Single-deletion $\alpha_1$ specialization (`> 1 / 4` when $\mu_0 = \mu_1$, sharpness when $\mu_0 \neq \mu_1$)**: Proposition A.1's proof tests only the first deletion $\alpha_1$, which gives $d_{\mathrm{TV}}(\alpha_1 \nu_{k+1}, \nu_k) > \frac{1}{4}$ when $x_1$ and $x_2$ share the same law (`Papers.arxiv_2505_21484.one_fourth_lt_measureTVDist_partialOpMeasure`), whereas for $\mu_0 \neq \mu_1$ testing $\alpha_1$ alone need not stay bounded away from $0$: taking $x_1 \sim \mathrm{Uniform}\{1, 2, 3, 4, 5\}$ and $x_i = 1$ almost surely for $i \ge 2$ under addition $+$ satisfies all standing hypotheses and yields $d_{\mathrm{TV}}(\alpha_1 \nu_3, \nu_2) = \frac{1}{5} \le \frac{1}{4}$ (`Papers.arxiv_2505_21484.measureTVDist_alphaSeq_zero_fiveDriftStepMeasures` and `Papers.arxiv_2505_21484.measureTVDist_alphaSeq_zero_fiveDriftStepMeasures_le_one_fourth`; more generally $\frac{1}{N}$ for $x_1 \sim \mathrm{Uniform}\{1, \ldots, N\}$).

## Source & Attribution

- **Title**: *A fixed-point theorem for face maps, or deletion-tolerant random finite sets*
- **Author(s)**: TOM HUTCHCROFT, NICOLAS MONOD, OMER TAMUZ
- **Copyright**: Copyright © 2026 TOM HUTCHCROFT, NICOLAS MONOD, OMER TAMUZ (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21484 (`arXiv:2505.21484v2` / `arXiv:2505.21484`); DOI: https://doi.org/10.1017/S0305004126101868; *Mathematical Proceedings of the Cambridge Philosophical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Compiled source**: `sums.tex` (`arXiv:2505.21484v2`)
- **Umbrella module**: `Papers/arxiv_2505_21484.lean` (`namespace Papers.arxiv_2505_21484`)
- **Axioms**: Verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conditional hypotheses.
- **Scope note on Appendix A**: Every mathematical definition, lemma, proposition, theorem, claim, corollary, and remark across Sections 1–6, Appendix A (lines 713–755), and Appendix B & Epilogue (lines 792–993) is formalized; lines 757–790 of `sums.tex` outline an open conjectural exponential-tower ansatz with no theorem, proposition, or lemma statements.
- **Shared mathematical prerequisites**:
  - `PaperLib.GroupTheory.Amenable.DiscreteMean`: discrete means (`lp.DiscreteMean`) on arbitrary sets as normalized positive linear functionals on $\ell^\infty(X, \mathbb{R})$, finitely additive subset measures, pushforwards, canonical subset restriction/extension equivalences, Banach–Alaoglu weak-$*$ compactness, and diffuse means.
  - `PaperLib.GroupTheory.Amenable.ArensDayMazur`: multiplicative and additive left Arens convolutions, diffuseness of additively idempotent means on $\mathbb{N}_+$, shift-invariant diffuse means on $\mathbb{N}_+$ and $\mathbb{N}$, and the Day–Mazur Hahn–Banach $\ell^1$ approximation theorem.
  - `PaperLib.GroupTheory.Amenable.MonoidSemidirect`: left and right semidirect products of monoids (`Monoid.SemidirectLeft`, `Monoid.SemidirectRight`) along endomorphism actions, opposite-monoid duality, and Klawe's combinatorial strong-Følner obstruction in right-cancellative semigroups.
  - `PaperLib.GroupTheory.Amenable.DayFixedPoint`: Day's four-way fixed-point and Reiter $\ell^1$ equivalence theorem on compact convex subsets of arbitrary Hausdorff real topological vector spaces (without assuming local convexity), Frey's one-sided Følner property for left-amenable semigroups, Markov–Kakutani fixed-point theorem, right-absorbing power amenability, monoid semidirect product permanence, and topological amenability of topological monoids.
  - `PaperLib.GroupTheory.Rewriting.{StringRewriting, KnuthBendix}` and `TauCeti.Probability.Ergodic.{MeanErgodic, BernoulliShift}`: string rewriting confluence and Koopman mean ergodic theory.

## Source-to-Lean Correspondence

| Paper Item (`sums.tex`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2505_21484`) |
|:--- |:--- |:--- |
| Sec. 1, Theorem A & poset / infinite-chain generalization | `RandomSets.lean` | `exists_deletion_tolerant_finset_prob`, `exists_alphaAtLeast_invariant_mean`, `PosetChain`, `alphaChain`, `exists_deletion_tolerant_chain_prob`, `alphaLinearFinset`, `exists_deletion_tolerant_linearOrder_prob` |
| Sec. 1, Theorem B & finite-$n$ sharpness | `FixedPoint.lean` | `exists_common_fixedPoint_faceMaps_convexComb`, `exists_common_fixedPoint_faceMaps_affineMap`, `exists_common_fixedPoint_faceMaps_ambientAffine`, `exists_fixedPointFree_truncated_faceMaps`, `faceMaps_noncommuting_nonvacuity` |
| Sec. 2, Remarks 2.1–2.2 | `RandomSets.lean` | `IncrSeq`, `incrSeqEquivFinsetCard`, `alphaSeq`, `alphaFinset`, `meanSubtypeEquiv`, `arensWalkMean`, `setMeasure_arensWalkMean_incrCylinder` |
| Sec. 2, Theorem 2.3 | `RandomSets.lean` | `map_alphaSeq_arensWalkMean`, `map_alphaFinset_arensFinsetMean` |
| Sec. 3, Lemma 3.1 | `DeletingFilling.lean` | `IsPinHeaded`, `PinHeadedSet`, `deleteFillInv`, `deleteFillEquiv` |
| Sec. 3, Lemma 3.2 | `DeletingFilling.lean` | `holeFill`, `IsPinHeaded.alphaFinset`, `deleteFillEquiv_alphaFinset` |
| Sec. 3, Proposition 3.3 | `DeletingFilling.lean` | `setMeasure_isPinHeaded_arensFinsetMean`, `setMeasure_isPinHeaded_arensFinsetCardMean` |
| Sec. 3, Corollary 3.4 | `DeletingFilling.lean` | `arensPinCardMean`, `map_alphaFinset_arensPinCardMean_toCard`, `map_alphaFinset_arensPinCardMean`, `map_alphaFinset_arensPinMean` |
| Sec. 3, Corollary 3.5 | `DeletingFilling.lean` | `holeFillWalkMean`, `map_holeFill_holeFillWalkMean`, `exists_holeFill_equivariant_means` |
| Sec. 3, Corollary 3.6 | `DeletingFilling.lean` | `exists_holeFill_invariant_mean` |
| Sec. 4, Lemma 4.1 | `FacialMonoid.lean` | `FacialMonoid`, `facialGen`, `IsFlatNormalForm`, `isConvergentSystem_facialRel`, `existsUnique_flatNormalForm`, `facialFlatNormalEquiv` |
| Sec. 4, Lemma 4.2 | `FixedPoint.lean` | `facialFlatNormalEquiv_facialGen_mul_eq_holeFill` |
| Sec. 4, Lemma 4.3 | `FacialMonoid.lean` | `facialMonoid_mul_right_cancel`, `instIsRightCancelMulFacialMonoid` |
| Sec. 4, Lemma 4.4 | `FacialMonoid.lean` | `FacialTruncMonoid`, `facialSubmonoid`, `facialTruncToFacial_injective`, `facialTruncToSubmonoid_injective`, `facialTruncMulEquivSubmonoid` |
| Sec. 4, Proposition 4.5 | `FixedPoint.lean` | `not_isLeftAmenable_facialTruncMonoid`, `not_isLeftAmenable_facialSubmonoid` |
| Sec. 5, Theorem 5.1 (Day's Theorem) | `FixedPoint.lean` | `isLeftAmenable_facialMonoid`, `day_monoid_tfae`, `day_semigroup_tfae` |
| Sec. 5, Remark 5.2 | `FixedPoint.lean` | `isLeftAmenable_facialMonoid_op`, `exists_leftInvariantMean_facialMonoid_op` |
| Sec. 5, Proposition 5.3 (Frey's one-sided Følner property & Klawe's obstruction) | `FixedPoint.lean` | `facialMonoid_folner_left_almost_invariant`, `facialMonoid_folner_obstruction`, `facialMonoid_folner_symmDiff_obstruction` |
| Sec. 5, Corollary 5.4 | `FixedPoint.lean` | `isLeftAmenable_facialSemidirect`, `isLeftAmenable_facialSemidirectNat`, `isLeftAmenable_facialSemidirectInt` |
| Sec. 5, Proposition 5.5 (Thompson monoid $F_+$) | `FixedPoint.lean` | `ThompsonPosMonoid`, `thompsonPosToSemidirect`, `thompsonPosToSemidirectNat`, `thompsonPosToSemidirect_injective`, `thompsonPosToSemidirectNat_injective`, `thompsonPosToSemidirectInt_injective`, `proj_comp_thompsonPosToSemidirect` |
| Sec. 6, Equation (6.i) & Proposition 6.1 | `FaceShiftDefs.lean`, `DeFinetti.lean` | `faceShift`, `SatisfiesFaceRelations`, `IsFaceInvariant`, `IsIIDMeasure`, `IsFaceErgodic`, `eq_infinitePi_of_isFaceInvariant_of_isFaceErgodic`, `isIIDMeasure_of_isFaceInvariant_of_isFaceErgodic` |
| Sec. 6, Claim 6.2 | `FaceShiftDefs.lean` | `ergodic_one_of_isJointlyErgodic`, `isJointlyErgodic_iff_ergodic_one` |
| Sec. 6, Proposition 6.3 | `DeFinetti.lean` | `exists_equivariant_bernoulli_factor`, `bernoulli_faceShift_nonvacuity` |
| Appendix A, Proposition A.1 & non-diffuse / monotone-operation obstructions | `ExplicitObstruction.lean` | `randomWalkMeasure`, `measureTVDist`, `measureTVDist_eq_half_tsum`, `one_fourth_lt_measureTVDist_randomWalkMeasure`, `no_random_walk_obstruction`, `exists_pos_lower_bound_of_not_isDiffuse`, `one_sixth_lt_max_measureTVDist_partialOpMeasure`, `no_partialOp_obstruction`, `one_fourth_lt_measureTVDist_partialOpMeasure`, `measureTVDist_alphaSeq_zero_fiveDriftStepMeasures`, `nonIID_partialOp_obstruction_witness` |
| Appendix B, Theorem B.1 | `MonotoneCore.lean`, `MonotoneAmenability.lean` | `PNatSelfMap`, `endLe`, `embLe`, `epiLe`, `endLeInfty`, `polishMonoids_topologicallyAmenable_and_not_leftAmenable`, `isTopologicallyAmenable_endLe`, `isTopologicallyAmenable_embLe`, `isTopologicallyAmenable_epiLe`, `isTopologicallyAmenable_endLeInfty`, `not_isLeftAmenable_endLe`, `not_isLeftAmenable_embLe`, `not_isLeftAmenable_epiLe`, `not_isLeftAmenable_endLeInfty` |
| Appendix B, Proposition B.3 | `MonotoneCore.lean` | `pseudoInv`, `pseudoInv_mul`, `pseudoInv_mul_self_le_one`, `one_le_self_mul_pseudoInv`, `pseudoInv_mul_self_eq_one_iff`, `self_mul_pseudoInv_eq_one_iff` |
| Appendix B, Corollary B.4 | `MonotoneCore.lean` | `pseudoInv_mem_epiLe_of_mem_embLe`, `pseudoInv_mem_embLe_of_mem_epiLe`, `embToEpiPseudoInv`, `epiToEmbPseudoInv` |
| Appendix B, Proposition B.5 | `MonotoneAmenability.lean` | `facialMulEquivEpiLeTr`, `facialOpMulEquivEmbLeTr`, `bigPicture_diagram_commutes` |
| Appendix B, Proposition B.6 | `MonotoneCore.lean` | `continuous_pseudoInv`, `pseudoInv_injOn_epiLe`, `surjective_embToEpiPseudoInv` |
| Appendix B, Corollary B.7 | `MonotoneAmenability.lean` | `endLeTr`, `epiLeTr`, `embLeTr`, `endLeFin`, `isLeftAmenable_epiLeTr`, `isLeftAmenable_embLeTr`, `isLeftAmenable_endLeTr`, `not_isLeftAmenable_endLeFin`, `countableSubmonoids_amenability` |
| Epilogue, Simplicial Factorization | `MonotoneAmenability.lean` | `endLeTr_eq_epiLeTr_mul_embLeTr` |
