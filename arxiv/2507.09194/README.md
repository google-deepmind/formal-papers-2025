# Formalization of `arXiv:2507.09194v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Simple and Effective ASP-Based Tool for Enumerating Minimal Hitting Sets*
- **Author(s)**: Mohimenul Kabir, Kuldeep S Meel
- **Copyright**: Copyright © 2026 Mohimenul Kabir, Kuldeep S Meel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.09194 (`arXiv:2507.09194v3`); DOI: https://doi.org/10.4204/EPTCS.439.17; EPTCS 439, 2026, pp. 238-247
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, syntactic and semantic ASP encoding
(`HS2ASP`), classical model and answer-set bijections, normal-program
shifting translation with quadratic literal-count blowup, extended reasoning tasks (counting,
specified size, required-item integrity constraints, general and weighted objective optimization,
brave and cautious reasoning), instance-size and average-disjunction-size metrics, and the concrete
running example and sharpness witnesses from Kabir and Meel (`arXiv:2507.09194v3`). Empirical solver
runtime plots, tool configurations (Clingo/Wasp), and hardware cluster benchmark tables in Section 4
(`section/experiment.tex`) are experimental evaluations rather than deductive theorems.

## Formalization Notes

None.

## Module Map

- **`Papers/arxiv_2507_09194.lean`**: Umbrella module re-exporting all four components below.
- **`Papers/arxiv_2507_09194/Preliminaries.lean`**:
  - Universe `setUniverse`, hitting sets `IsHittingSet` (wrapping `Set.IsHittingSet`), and
    minimal hitting sets `minimalHittingSets` (`Set.blocker`) and `IsMinimalHittingSet`, with
    universe containment `IsMinimalHittingSet.subset_setUniverse`.
  - Finite-set family embeddings (`coeFamily`, `finsetSetFamily`, `finsetUniverse`), finiteness of
    minimal hitting sets (`IsMinimalHittingSet.finite_of_finite`,
    `finite_minimalHittingSets_of_finite`), and minimal-hitting-set existence
    (`hasMinimalHittingSets_coeFamily_of_finite`).
  - Quantitative metrics `instanceSize` and `avgDisjunctionSize` with nonnegativity and
    min/max cardinality bounds.
  - Positive empty-body ASP facts `factRule` (`a₁ ∨ … ∨ aₗ ← ⊤`).
- **`Papers/arxiv_2507_09194/Reduction.lean`**:
  - Disjunctive ASP encoding `hs2aspRule` and `hs2asp`, proof of positivity
    (`isPositive_hs2asp`), invariance under Gelfond–Lifschitz reduct (`reduct_hs2asp`),
    head-cycle freeness (`isHeadCycleFree_hs2asp`), and proper disjunctiveness characterization
    (`isDisjunctive_hs2asp_iff`).
  - Classical model correspondence (`isModel_hs2asp_iff`,
    `isModel_hs2asp_iff_inter_setUniverse`, `isModel_hs2asp_image_iff_of_subset`,
    `hittingSetsEquivModels`).
  - Main correspondence theorems (`mhstoasp_part_one`, `mhstoasp_part_two`,
    `lemma_mhstoaspproof`, `answerSets_hs2asp_eq_image`, `answerSets_hs2asp_id`,
    `minimalHittingSetsEquivAnswerSets`).
- **`Papers/arxiv_2507_09194/Extensions.lean`**:
  - Counting (`ncard_answerSets_hs2asp`, `finite_answerSets_hs2asp_of_finite`) and specified-size
    minimal hitting sets (`answerSets_hs2asp_ncard_eq_image`, `sizeMinimalHittingSetsEquiv`,
    `ncard_sep_answerSets_hs2asp`).
  - Containment constraints, both set-theoretic (`answerSets_hs2asp_superset_eq_image`) and via
    ASP integrity constraints `⊥ ← not g(a)` (`requireConstraint`, `hs2aspWithRequired`,
    `answerSets_hs2aspWithRequired_eq_image`).
  - General objective-function and weighted optimal minimal hitting sets
    (`IsOptimalMinimalHittingSetObj`, `IsOptimalAnswerSetObj`, `isOptimalAnswerSetObj_hs2asp_iff`,
    `setWeight`, `IsOptimalMinimalHittingSet`, `IsOptimalAnswerSet`,
    `isOptimalAnswerSet_hs2asp_iff`, `isOptimalAnswerSet_hs2asp_exists_iff`).
  - Brave (`mem_sUnion_minimalHittingSets_iff`) and cautious
    (`forall_mem_minimalHittingSets_iff`) reasoning correspondences.
  - Normal-program shifting translation (`shiftFactRules`, `shiftHs2asp`, `isNormal_shiftHs2asp`,
    `answerSets_shiftHs2asp`) and exact quadratic literal-count blowup (`ruleSize`,
    `sum_ruleSize_shiftFactRules`, `sum_ruleSize_shiftFactRules_hs2aspRule_of_injOn`).
- **`Papers/arxiv_2507_09194/Examples.lean`**:
  - Complete verification of the paper's running example `S = {{1, 2}, {3}, {2, 3, 4}}`:
    universe `{1, 2, 3, 4}`, `instanceSize = 3`, `avgDisjunctionSize = 2`,
    `MHS(S) = {{1, 3}, {2, 3}}`, `HS2ASP(S)` rules and answer sets, head-cycle freeness,
    non-normal disjunctiveness, specified-size, required-item integrity-constraint, shifting
    translation and quadratic-blowup, brave/cautious, and optimal weighted answer-set witnesses.
  - Sharpness witness `not_mhstoasp_of_not_injOn` showing injectivity of `g` on the universe
    cannot be omitted from Lemma 1, plus empty-set (`{∅, {1}}`) and empty-family (`∅`) witnesses.
- **`PaperLib/Logic/AnswerSet/{Defs,Basic}.lean`** (reusable foundation):
  - Propositional disjunctive ASP syntax (`AnswerSet.Rule`, `AnswerSet.Program`), classical
    models, Gelfond–Lifschitz reducts, answer sets, positive dependency graphs,
    head-cycle freeness, the antichain property, positive-program minimal-model equivalence, and
    concrete separation witnesses.
