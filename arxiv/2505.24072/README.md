# Code-Based $[3,1]$-Avoiders in Finite Affine Spaces $\mathrm{AG}(n,2)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Code-based $[3,1]$-avoiders in finite affine spaces $\mathrm{AG}(n,2)$*
- **Author(s)**: Benedek Kovács
- **Copyright**: Copyright © 2025 Benedek Kovács (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.24072 (`arXiv:2505.24072v1`, dated 2025-05-29 in the staged source); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems, corollaries, and formalizable remarks in Benedek Kovács's preprint `arXiv:2505.24072`, formalized in `namespace Papers.arxiv_2505_24072` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

- **Formalized objects**: Affine $k$-flats in $\mathbb{F}_2^n$ (`AffineSubspace (ZMod 2) (Fin n → ZMod 2)`), $[k,t]$-avoiders and $[k,c]$-evasive sets, binary linear codes (`Submodule (ZMod 2) (Fin ℓ → ZMod 2)`), Euclidean duals, generator and parity-check matrices, Hamming weight enumerators (`Set.weightEnumerator` and `weightEnumeratorEval`), binary Reed–Muller codes $\mathcal{R}_2(k-1, n)$, set-based hypergraphs (`Hypergraph (Fin n)`) and simple graphs (`SimpleGraph (Fin n)`), free products (`Monoid.Coprod`), free groups (`FreeGroup (Fin 2)`), and $\mathrm{GL}_2(\mathbb{Q})$.
- **Open conjecture & open problems**: Conjecture 1.1 (`KovacsNagyConjecture`), Problem 3.6 (possible weights of elementwise disjunctions in $\mathrm{RM}(n, k-1)$), and Problems 4.3–4.4 (`numWeightEnumerators`, `numWeightEnumeratorValues`) are formalized as their exact mathematical predicates/quantities without assuming or asserting their resolution.
- **Generalized ping-pong formulation**: Lemma 5.5 (`lem_pingPong`) drops the redundant hypotheses $\lvert\Gamma_2\rvert \ge 2$ and explicit nonemptiness $\emptyset \ne X_1, X_2$ (which already follow from $X_2 \not\subseteq X_1$, $\lvert\Gamma_1\rvert \ge 3$, and condition (1)), strictly generalizing the paper's statement.

## Section-to-Module Mapping

| Paper section / result | Module | Key declarations |
|:--- |:--- |:--- |
| §1 Affine $k$-flats, avoiders, spectrum, Conjecture 1.1 | `Basic.lean` | `IsKFlat`, `InducesKTFlat`, `IsKTAvoider`, `ArrowKT`, `spectrum`, `spectrumDensity`, `KovacsNagyConjecture` |
| §1 Theorem 1.2 (`thm:ujgur`) | `Basic.lean` | `IsKEvasive`, `IsKEvasive.isKTAvoider_of_lt`, `exists_isKEvasive_card_ge` |
| §2–3 $k$-profiles, Observations 3.1 & 3.3, Corollary 3.2 | `Basic.lean` | `kProfile`, `HasEvenKProfile`, `obs_subspace_even_kProfile`, `obs_subspace_avoider`, `isKTAvoider_one_iUnion`, `basic_avoider_iUnion_flats`, `symmDiffFin`, `hasEvenKProfile_symmDiffFin`, `isKTAvoider_one_symmDiffFin_flats`, `isKTAvoider_one_union_symmDiffFin_flats` |
| §3.2 Reed–Muller code perspective | `Basic.lean` | `elemDisj`, `mem_reedMullerCode_iff_symmDiff_flats`, `elemDisj_reedMullerCode_iff_union_symmDiff_flats`, `weight_elemDisj_reedMullerOne_iff` |
| §3.1 Proposition 3.4, Corollary 3.5 | `Hypergraph.lean` | `hypergraphIndepCount`, `edgeFlat`, `hypergraphAvoiderSet`, `prop_hypergraph_example`, `graphToHypergraph`, `corollary_graph_avoider` |
| §2.1 Lemma 2.1 (`lem:macwilliams`) | `CodeConstruction.lean` | `weightEnumeratorEval`, `weightEnumeratorEval_eq_aeval`, `macWilliams_integral`, `macWilliams_identity` |
| §4 Construction 4.1, Theorem 1.5, Remark 4.2 | `CodeConstruction.lean` | `codeBlockFlat`, `codeBlockIndicator`, `codeSignature`, `codeBasedAvoider`, `thm_avoiderFromCode`, `remark_affine_avoiderFromCode` |
| §4 Problems 4.3–4.4, Propositions 4.5–4.6, Corollary 4.7 | `CodeConstruction.lean` | `numWeightEnumerators`, `numWeightEnumeratorValues`, `codeBasedSizes`, `prop_elementaryBound`, `prop_dualBound`, `ncard_codeBasedSizes_le`, `isBigO_codeBasedSizes`, `cor_macWilliams_limit` |
| §5 Definition 5.1, Lemma 5.2, Figure 1 | `ExponentialSizes.lean` | `transformA`, `transformB`, `lem_transfA`, `lem_transfB`, `genMatA`, `genMatB`, `isGeneratorMatrix_genMatA`, `isGeneratorMatrix_genMatB`, `CodeOp`, `applyWord`, `finrank_applyWord` |
| §5 Notation 5.3 & Observation 5.4 | `ExponentialSizes.lean` | `weightVec`, `matAInt`, `matBInt`, `wordMatrixInt`, `obs_twomatr`, `weightVec_applyWord`, `weightVec_bot_zero` |
| §2.2, §5 Lemma 5.5 (`lem:pingpong`), Proposition 5.6 | `ExponentialSizes.lean` | `lem_pingPong`, `lem_pingPong_of_natCard`, `matA`, `matB`, `injective_freeGroupLift_matAB`, `prop_freeSubgroup` |
| §5 Theorem 1.6 (`thm:expmany`) | `ExponentialSizes.lean` | `appendZero1`, `weightEnumeratorEval_appendZero1`, `central_binom_lower`, `thm_expmany` |
| Non-vacuity witnesses | All four modules | `exists_nontrivial_avoider_and_evasive`, `exists_nontrivial_hypergraph_avoider`, `nonvacuity_codeBasedAvoider_4`, `nonvacuity_two_avoiders_8` |
| Umbrella re-export | `Papers/arxiv_2505_24072.lean` | Re-exports `Basic`, `Hypergraph`, `CodeConstruction`, and `ExponentialSizes` |
