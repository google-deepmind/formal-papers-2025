# Safety, Relative Tightness and the Probabilistic Frame Rule

> This formalization is of v7 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Janez Ignacij Jereb and Alex Simpson, *Safety, Relative Tightness and the Probabilistic Frame Rule* (`arXiv:2506.01626`, MFPS 2025 / ENTICS vol. 5 no. 12, DOI `10.46298/entics.16743`).

## Overview

This formalization establishes the semantic framework, small-step operational semantics with memory faults, path-based probability conservation, semantic assertion logic with separating conjunction, relative tightness (Theorem 1), soundness of the probabilistic frame rule for both partial and total correctness (Corollary 1), and the Section 6 counterexamples demonstrating that the built-in safety guarantee is indispensable for both relative tightness and framing. All definitions and theorems are universe-polymorphic over an arbitrary variable type `Var : Type u` (requiring no `DecidableEq Var` typeclass assumption) and reuse Mathlib's `PMF` and `ProbabilityTheory.IndepFun` together with `Cslib.Probability.PMF` conditioning primitives and `ENNReal.tsum_iSup_of_monotone`.

## Module Structure

All public declarations live in `namespace Papers.arxiv_2506_01626` and are re-exported by `Papers/arxiv_2506_01626.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2506_01626.Preliminaries` | Section 2: discrete sample spaces (`SampleSpace`), surjective sample space morphisms (`SampleSpaceHom`), distributions (`rvDist`), independence (`Indep`, Eq. 1, Mathlib `IndepFun` bridge), conditioning (`condSampleSpace`, `condRV`, `Cslib.Probability.PMF.conditionalSnd` bridge, Eq. 2), conditional independence (`CondIndep`, Eqs. 3–4), partial states with finite domain (`State`, Eqs. 5 and 15), and random states (`RandomState`, Eq. 6). |
| `Papers.arxiv_2506_01626.Language` | Section 3: open expression signatures (`ExprSignature`), `pwhile` syntax (`Cmd`), modified variables `MV(C)` (Figure 4), small-step operational semantics with memory faults (`Step`, Figure 2), single-step masking invariance, one-step transition distribution (`stepDist`), and Lemma 1 (`mv_deterministic`). |
| `Papers.arxiv_2506_01626.ExecutionPaths` | Section 3 & Section 6: terminal, faulting, nonterminal, and infinite execution paths (`TerminalPath`, `FaultPath`, `NontermPath`, `InfinitePath`, Eqs. 7 and 9), termination/fault/divergence probabilities (`termProb`, `faultProb`, `divProb`, Eq. 10), probability conservation (`termProb_add_faultProb_add_divProb`, Eq. 11), termination distribution `p_{C, σ}` (`termDist`, Eq. 8), and Lemma 3 (masking of terminal and infinite paths, `divProb_le_mask`, Eq. 18). |
| `Papers.arxiv_2506_01626.Assertions` | Section 4: semantic assertions (`SemanticAssertion`) satisfying `(SA1)–(SA3)`, footprint uniqueness (`fv_unique`), Equation (12) (`restrict_eval_eq`), distribution invariance (`eval_eq_of_rvDist_eq`), classical connectives, boolean/equality/distribution/determinism assertions, conditioning modality (`condMod`), separating conjunction (`sepConj`), Equations (13)–(14), and overlap determinism (`sepConj_overlap_deterministic`). |
| `Papers.arxiv_2506_01626.FrameRule` | Sections 5–6: random-configuration fault-freeness and termination (`RandomConfig.FaultFree`, `RandomConfig.Terminating`), termination sample space (`termSampleSpace`), projection (`termProj`), termination random state (`termRandomState`), partial and total correctness (Definitions 1–2), Lemma 2 (`mv_random`), Theorem 1 (`relative_tightness`, Eq. 15), and Corollary 1 (`frame_rule_partial`, `frame_rule_total`, plus semantic-MV generalizations). |
| `Papers.arxiv_2506_01626.Examples` | Concrete syntactic expression signature (`stdLang`), Section 6 counterexamples for `X := X mod 2` (`UnsafePartiallyCorrect`, Eqs. 19–20), and non-degenerate multi-variable probabilistic witnesses (`sampleFairCoin_totallyCorrect`, `sampleFairCoin_frame_witness`, `sampleFairCoin_mask_witness`). |

## Paper-to-Lean Correspondence

Every formal definition, lemma, theorem, corollary, figure, and counterexample in Sections 2–6 of `main.tex` (`arXiv:2506.01626`) is formalized 1-to-1:

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2506_01626.*`) |
| :--- | :--- |
| Section 2: Sample spaces & surjective morphisms (`L307–318`) | `SampleSpace`, `SampleSpaceHom`, `SampleSpaceHom.surjective` |
| Section 2, Eq. (1) (`indep-function`, `L330`) | `Indep`, `Indep.comp_right`, `indep_iff_indepFun` |
| Section 2, Eq. (2) (`indep-cond`, `L348`) | `condSampleSpace`, `condRV`, `rvDist_condRV_eq_conditionalSnd`, `indep_iff_cond_eq` |
| Section 2, Eq. (3) (`L361`) | `CondIndep`, `condIndep_iff` |
| Section 2, Eq. (4) (`cond-indep-rule`, `L365`) | `indep_pair_of_condIndep` |
| Section 2, Eqs. (5)–(6) (`eqn:state-order`, `eqn:state-restriction`, `L376–420`) | `State`, `State.restrict`, `State.IsTotalOn`, `RandomState.IsTotalOn`, `RandomState.restrict`, `RandomState.projectVar` |
| Section 3, Figure 2 (`fig:op-sem`, `L484–571`) | `ExprSignature`, `Cmd`, `Config`, `StepLabel`, `Step`, `StepAny`, `FaultFree` |
| Section 3, Eqs. (7)–(10) (`eqn:terminal-path`, `prob-pi`, `eqn:infinite-path`, `L581–615`) | `TerminalPath`, `InfinitePath`, `termProb`, `Terminating`, `termDist`, `divProb` |
| Section 3, Eq. (11) (`L622`) | `termProb_add_faultProb_add_divProb`, `termProb_add_divProb_le_one`, `termProb_add_divProb_eq_one_iff_faultFree` |
| Section 4, `(SA1)–(SA3)` & Eq. (12) (`eqn:SAA-SAB`, `L645–699`) | `SemanticAssertion`, `SemanticAssertion.fv_unique`, `SemanticAssertion.restrict_eval_eq`, `SemanticAssertion.eval_eq_of_rvDist_eq` |
| Section 4, assertion constructors (`L702–789`) | `SemanticAssertion.top`, `ofBool`, `eqExpr`, `distExpr`, `detExpr`, `neg`, `and`, `or`, `imp`, `condMod`, `sepConj` |
| Section 4, Eqs. (13)–(14) (`star-B`, `star-C`, `L809–827`) & overlap remark (`L833–840`) | `SemanticAssertion.satisfies_sepConj_iff_restricted`, `SemanticAssertion.satisfies_sepConj_iff_exists_subsets`, `SemanticAssertion.sepConj_overlap_deterministic` |
| Section 5, `Ω_{C, Σ}`, `q_{C, Σ}`, `T_{C, Σ}` (`L846–882`) | `RandomConfig.FaultFree`, `RandomConfig.Terminating`, `termSampleSpace`, `termProj`, `termRandomState` |
| Section 5, Definition 1 (`definition:partial-correctness`, `L885–892`) | `PartiallyCorrect` |
| Section 5, Definition 2 (`L894–899`) | `TotallyCorrect`, `TotallyCorrect.partiallyCorrect` |
| Section 6, Figure 4 (`figure:MV`, `L916–923`) | `Cmd.modVars`, `Cmd.modVars_finite` |
| Section 6, Lemma 1 (`lemma:MV-deterministic`, `L932–936`) | `mv_deterministic` |
| Section 6, Lemma 2 (`lemma:MV-random`, `L937–940`) | `mv_random`, `mv_random_of_semantic_mv` |
| Section 6, Theorem 1 (`theorem:independence`, Eq. 15 / `eqn:relative-tightness`, `L957–967`) | `relative_tightness` |
| Section 6, Corollary 1 (`corollary:frame`, Figure 3 / `figure:frame-rule`, `L906–924`, `L973–1044`) | `frame_rule_partial`, `frame_rule_total`, `frame_rule_partial_of_semantic_mv`, `frame_rule_total_of_semantic_mv` |
| Section 6, masking & Lemma 3 (`lemma:masking`, Eqs. 15 and 18, `L1052–1135`) | `State.mask`, `State.mask_eq_of_le`, `TerminalPath.mask`, `InfinitePath.mask`, `divProb_le_mask`, `termDist_mask_eq_map` |
| Section 6, safety counterexamples (Eqs. 19–20 / `violation`, `frame-violation`, `L1287–1336`) | `UnsafePartiallyCorrect`, `modTwoSpec_not_partiallyCorrect`, `modTwoSpec_unsafePartiallyCorrect`, `modTwoSpec_violates_relative_tightness`, `modTwoSpec_violates_frame_rule` |

Section 7 (*Further work*, Figure 5) presents a provisional future-work rule for general while loops rather than a theorem of the paper and is accordingly outside the formalized theorem inventory.

## Axioms

- Conjecture axioms: None.

## Source & Attribution

- **Title**: *Safety, Relative Tightness and the Probabilistic Frame Rule*
- **Author(s)**: Janez Ignacij Jereb, Alex Simpson
- **Copyright**: Copyright © 2025 Janez Ignacij Jereb, Alex Simpson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.01626 (`arXiv:2506.01626v7`); DOI: https://doi.org/10.46298/entics.16743
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
