# Lifting for Arbitrary Gadgets (`arXiv:2503.24351`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Siddharth Iyer, *Lifting for Arbitrary Gadgets*
(`arXiv:2503.24351`), built directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier`
definitions and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Lifting for Arbitrary Gadgets*
- **Author(s)**: Siddharth Iyer
- **Copyright**: Copyright © 2025 Siddharth Iyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.24351 (`arXiv:2503.24351v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (Apache-2.0) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalized Results

All public declarations live in `namespace Papers.arxiv_2503_24351` and are re-exported by
[`Papers/arxiv_2503_24351.lean`](Papers/arxiv_2503_24351/).

### Modules

- [`Defs.lean`](Papers/arxiv_2503_24351/Defs.lean): gadget composition `composeGadget` (`f ∘ g`), `n`-fold direct sum
  `repeatGadget` (`g^n`), monochromatic cover number `monoCoverNumber` (`C(F)`), base-2
  KL-divergence `klDivBits`, Sections 1–2 preliminaries (`fact_entropy_upper_bound`,
  `entropy_chain_rule`, `conditionalEntropy_le_entropy`, `claim_kl_nonneg`, `fact_rank_subadd`,
  `fact_log_rank`, `eq_dt_all`, `eq_deg_sens`, `eq_deg_dt`,
  `ecomplexityFun_composeGadget_le_complexity_mul`), and protocol leaf-set rebalancing
  (`protocol_rebalance_depth_le`, `fact_rebalancing`).
- [`MatrixHelpers.lean`](Papers/arxiv_2503_24351/MatrixHelpers.lean): finite row/column basis extraction over an arbitrary
  field (`exists_col_basis_subset`, `exists_row_basis_subset`, `exists_col_basis_univ_eq`,
  `exists_row_basis_univ_eq`), submatrix rank (`subRank`), the Section 4 rank-decrement lemma
  (`rank_decrement_of_monoRect`), and the Gavinsky–Lovett biased monochromatic rectangle lemma
  (`gavinsky_lovett_biased_monoRect`).
- [`DenseRectangle.lean`](Papers/arxiv_2503_24351/DenseRectangle.lean): prefix/suffix conditional entropy chain rules
  (`sum_conditionalEntropy_maskLt_prefix`, `sum_conditionalEntropy_maskGt_prefix`), Claim 13
  (`claim_subadditivity`), and Lemma 5 (`dense_monochromatic_rectangle_mul`,
  `dense_monochromatic_rectangle`).
- [`MainTheorem.lean`](Papers/arxiv_2503_24351/MainTheorem.lean): row/column gadget deduplication (`dedupGadget`), the
  recursive protocol construction (`build_submatrix_protocol`), general-field sensitivity lifting
  (`sensitivity_lifting_upper_field`, `sensitivity_lifting_field`), Theorem 3 (`main_theorem`),
  and Theorem 2 (`xor_lemma`).
- [`RankAndCorollary.lean`](Papers/arxiv_2503_24351/RankAndCorollary.lean): Yang's rank lifting Lemma 14
  (`yang_rank_lifting_of_pos`, `yang_rank_lifting`, `yang_degree_cc_lifting`), Corollary 4
  (`cor_sensitivity_degree_lifting`), rank-independent lifting (`rank_independent_lifting`),
  decision-tree complexity lifting `Ω(DT(f) ^ (1 / 6) · √D(g))` (`decisionTree_lifting`), and
  disjunction lifting `Ω(n · √D(g))` (`or_lifting`).
- [`DirectSumAndRemarks.lean`](Papers/arxiv_2503_24351/DirectSumAndRemarks.lean): Theorem 1 (the FKNN direct sum theorem,
  `direct_sum_fknn`), block-sensitivity and `Ω(DT(f) ^ (1 / 3) · √D(g))` lifting for gadgets with
  row- or column-complement symmetry (`blockSensitivity_lifting_of_rowComplement`,
  `blockSensitivity_lifting_of_colComplement`, `decisionTree_cube_root_lifting_of_rowComplement`,
  `decisionTree_cube_root_lifting_of_colComplement`, `indexGadget`,
  `hasColComplement_indexGadget`), Anup Rao's `𝔽₂`-rank lifting (`rao_f2_sensitivity_lifting`),
  exact `𝔽₂`-rank and sensitivity lifting for the inner-product gadget (`rank_zmod2_dotProduct_eq`,
  `innerProd_sensitivity_lifting`), and concrete non-vacuous instantiations
  (`witness_or_equality_lifting`, `witness_parity_innerProd_lifting`,
  `witness_indexGadget_cube_root_lifting`).

### Paper-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2503_24351.*`) |
| --- | --- |
| Query simulation `D(f ∘ g) ≤ DT(f) · D(g)` (§1) | `ecomplexityFun_composeGadget_le_complexity_mul` |
| `OR_n` lifting `D(OR_n ∘ g) ≥ Ω(n · √D(g))` (§1) | `or_lifting` |
| Theorem 1 (FKNN direct sum, §1) | `direct_sum_fknn` |
| Theorem 2 (XOR lemma, §1) | `xor_lemma` |
| Theorem 3 (Main sensitivity lifting, §1 & §4) | `main_theorem`, `sensitivity_lifting_field` |
| Corollary 4 (Sensitivity–degree lifting, §1 & §4.1) | `cor_sensitivity_degree_lifting` |
| Eq. (4) (`Ω(min(s, deg) · √D(g))`, §1) | `rank_independent_lifting` |
| `Ω(DT(f) ^ (1 / 6) · √D(g))` lifting (§1) | `decisionTree_lifting` |
| Lemma 5 (§1 & §3) | `dense_monochromatic_rectangle`, `dense_monochromatic_rectangle_mul` |
| Fact 7 (Entropy upper bound, §2) | `fact_entropy_upper_bound` |
| Eq. (5) & conditioning reduces entropy (§2) | `entropy_chain_rule`, `conditionalEntropy_le_entropy` |
| Fact 9 (KL-divergence non-negativity, §2) | `claim_kl_nonneg` |
| Fact 10 & Fact 11 (Rank subadditivity & log-rank, §2) | `fact_rank_subadd`, `fact_log_rank` |
| Fact 12 (Protocol rebalancing, §2) | `fact_rebalancing`, `protocol_rebalance_depth_le` |
| Eqs. (1), (2), (3) (`DT`, `deg`, `s` relations, §1) | `eq_dt_all`, `eq_deg_sens`, `eq_deg_dt` |
| Gavinsky–Lovett biased rectangle (§3, Case 1) | `gavinsky_lovett_biased_monoRect` |
| Claim 13 (§3, Case 2) | `claim_subadditivity` |
| Eq. (8) (Rank decrement, §4) | `rank_decrement_of_monoRect` |
| Lemma 14 (Yang's rank lifting, §4.1) | `yang_rank_lifting`, `yang_rank_lifting_of_pos` |
| Concluding Remarks 1: `bs(f)` & `DT(f) ^ (1 / 3)` lifting (§5) | `blockSensitivity_lifting_of_rowComplement`, `blockSensitivity_lifting_of_colComplement`, `decisionTree_cube_root_lifting_of_rowComplement`, `decisionTree_cube_root_lifting_of_colComplement`, `hasColComplement_indexGadget` |
| Concluding Remarks 2: `𝔽₂`-rank & `IP_m` lifting (§5) | `rao_f2_sensitivity_lifting`, `rank_zmod2_dotProduct_eq`, `innerProd_sensitivity_lifting` |

## Formalization Notes

- In Lemma 14 (Section 4.1, `main.tex:339-340`, `arXiv:2503.24351`), the proof selects a nonzero
  monomial of degree `d = deg(f)` (`main.tex:342`), which implicitly assumes `f` is not identically
  `false` (`yang_rank_lifting_const_false_counterexample` verifies that for `f ≡ false`,
  `rk_ℝ(f ∘ g) = 0 < 1 = (rk_ℝ(g) - 1) ^ deg(f)`). Both the positive-degree form
  (`yang_rank_lifting_of_pos`, assuming `1 ≤ deg(f)`) and the non-identically-zero form
  (`yang_rank_lifting`, assuming `∃ z, f z = true`) are formalized.
- Universal constants in `main_theorem`, `xor_lemma`, and `cor_sensitivity_degree_lifting` are
  instantiated explicitly as `c₀ = 5` and `c = 1 / 376` (with `c = 1 / 564` in the AM-GM
  rank-independent bounds).

## Verification

Verified with:
- `lake build`
- `lake exe module-system Papers.arxiv_2503_24351`
- `lake exe axioms --module Papers.arxiv_2503_24351`
- `lake exe runLinter --no-build`
