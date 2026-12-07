# Better Extension Variables in DQBF via Independence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Leroy Chew and Tomáš Peitl, *"Better Extension Variables in DQBF via Independence"* (`arXiv:2505.20069`), proving all compiled definitions, lemmas, theorems, corollaries, and worked examples unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Better Extension Variables in DQBF via Independence*
- **Author(s)**: Leroy Chew, Tomáš Peitl
- **Copyright**: Copyright © 2025 Leroy Chew, Tomáš Peitl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.20069 (`arXiv:2505.20069v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the S-form DQBF proof system `IndExtFrege + ∀red` (extending `Cslib.Logic.PL.Frege` with conditional independent extension variables and universal reduction) and proves its soundness, refutational completeness, p-equivalence with `IndExt QU-Res`, and p-simulations of `DQBF-IR-calc`, Fork Resolution, `QRAT` (false and true QBFs), `IR(D^{rrs})-calc`, `DQRAT`, and the QBF sequent calculus `G`. All proofs are `sorry`-free and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical propositional, CNF, Frege, and QBF carriers from `Cslib` and `CslibFrontier`.

## Formalization Notes

Three compiled statements in `mainlncs.tex` (`arXiv:2505.20069`) require minor side-condition or statement refinements to hold in full generality. Each is accompanied by a compiling counterexample theorem under standard Lean axioms and a sharp repaired theorem supporting all downstream results:

1. **Theorem 1 (`mainlncs.tex:778–780`, `arXiv:2505.20069`)**: The literal step/size expression `O(w^2 l)` vanishes when the `DQBF-IR-calc` width is `w = 0` (`E = ∅`, `l = 1`) and omits dependence on the input matrix clause width when `w = 1, l = 3` and an input clause has unbounded universal literals. Both cases are proved in `Papers.arxiv_2505_20069.dqbfIR_literal_bound_counterexample` (`DQBFIR.lean`). Replacing `w` by `W = dqbfIRWidth π + matrixWidth φ + 1` gives the sharp repaired `O(W^2 (l + 1))` step bound and `O(W)` max formula size bound in `Papers.arxiv_2505_20069.indExtFrege_psim_dqbfIR` (`DQBFIRSim.lean`).
2. **Figure 5 (`IndExt QU-Res`, `mainlncs.tex:933`, `arXiv:2505.20069`)**: The printed second defining clause `(\bar α ∨ \bar v ∨ y₂)` of the independent NAND extension rule negates `v` instead of keeping `v` positive, allowing a five-step refutation of the true S-form DQBF `∃ 0, 1. (¬0 ∧ ¬1)` (`Papers.arxiv_2505_20069.figure5_literal_indExt_unsound` in `IndExtQURes.lean`). Correcting the second clause to `(\bar α ∨ v ∨ y₂)` (encoding `α → (v ↔ ¬y₁ ∨ ¬y₂)`) restores soundness (`Papers.arxiv_2505_20069.indExtQURes_sound`) and yields full p-equivalence with `IndExtFrege + ∀red` (`Papers.arxiv_2505_20069.indExtQURes_pequiv_indExtFrege` in `IndExtQUResThm3.lean`).
3. **Lemma 8 (`D^{rrs}` simulation, `mainlncs.tex:1556–1562`, `arXiv:2505.20069`)**: The literal wording removes `u` from `D_x` for independent variables `(u, x) ∉ D^{rrs}` while leaving dependent variables `e` (`(u, e) ∈ D^{rrs}`) fixed. On a five-clause true S-form DQBF with `(u, x) ∉ D^{rrs}` and `(u, e) ∈ D^{rrs}`, Skolem-strategy preservation (`indExtFrege_preserves_skolem`) proves that no `IndExtFrege + ∀red` derivation can derive `φ[x := x']` with `u ∉ D_{x'}` while holding `e` fixed (`Papers.arxiv_2505_20069.drrs_fixed_dependent_counterexample` in `DRRSDefs.lean`). Simultaneously replacing dependent variables by fresh copies `e'` preserving `D_{e'} = D_e` (consistent with the mixed universal reduction of Lemma 6) and partitioning the independent variables into four disjoint resolution-path groups (`G3pos`, `G3neg`, `G4u`, `G4nu`) yields the repaired Lemma 8 (`Papers.arxiv_2505_20069.lem_drrs_sim`), full-prefix `D^{rrs}` simulation (`Papers.arxiv_2505_20069.lem_drrs_prefix_sim`), Corollary 4 (`Papers.arxiv_2505_20069.indExtFrege_psim_irDrrs`), and Corollary 5 (`Papers.arxiv_2505_20069.indExtFrege_psim_dqrat`).

## Formalized Results

| Source item (`mainlncs.tex`) | Lean declaration(s) (`Papers.arxiv_2505_20069`) | Module |
| :--- | :--- | :--- |
| Section 2.1 (Frege completeness) | `frege_kalmar_complete`, `frege_implicational_complete`, `FregeBounded.of_schema` | `FregeComplete.lean`, `FregeClause.lean` |
| Section 2.2 (S-form DQBF & QBF equiv) | `DQBFPrefix`, `DQBFTrue`, `dqbfTrue_iff_skolemFuncs`, `PrenexPrefix.qbf_eval_eq_true_iff_dqbfTrue` | `DQBF.lean` |
| Lemma 1 (`lem:redsound`, L647) | `lem_redsound` | `DQBF.lean` |
| Lemma 2 (`lem:IndExt`, L693) | `lem_IndExt_skolem`, `lem_IndExt` | `DQBF.lean` |
| Figure 3 & Example (`DQBF-IR-calc`, L719, L800) | `DQBFIRProof`, `dqbfIR_inst_example`, `dqbfIR_sound`, `dqbfIR_complete` | `DQBFIR.lean` |
| Theorem 1 (L778) | `indExtFrege_psim_dqbfIR`, `dqbfIR_literal_bound_counterexample` | `DQBFIRSim.lean`, `DQBFIR.lean` |
| Corollary 1 (L812) | `indExtFrege_complete` | `DQBFComplete.lean` |
| Figure 4 & Theorem 2 (L821, L863) | `IndExtFregeProof`, `indExtFrege_preserves_skolem`, `indExtFrege_sound` | `DQBF.lean` |
| Section 3.2 Example (`Select` → `Duality`, L882) | `select_to_duality` | `SelectDuality.lean` |
| Figure 5 & Theorem 3 (L908, L948) | `IndExtQUResProof`, `figure5_literal_indExt_unsound`, `indExtQURes_sound`, `indExtFrege_psim_indExtQURes`, `indExtQURes_psim_indExtFrege`, `indExtQURes_pequiv_indExtFrege` | `IndExtQURes.lean`, `IndExtQUResThm3.lean` |
| Lemma 3 & Corollary 2 (Fork Res, L1011, L1036) | `ForkResProof`, `forkRes_sound`, `indExtFrege_psim_forkExt`, `indExtFrege_psim_forkRes` | `ForkRes.lean` |
| Definitions 1–7, Lemma 4, Example, Lemma 7 (QRAT, L1050–1448) | `outerClauseQBF`, `outerClauseDQBFExist`, `outerClauseDQBFUniv`, `rpathL`, `rpathC`, `QRATFalseProof`, `lem_ATA`, `qrat_mixedred_example`, `lem_spcases_qratu`, `lem_spcases_eur` | `QRAT.lean` |
| Lemma 5 (`lem:QRATA`, L1190) | `lem_QRATA` | `QRATA.lean` |
| Lemma 6 (`lem:mixedred`, L1234) | `lem_mixedred_active`, `lem_mixedred` | `QRATMixedRed.lean` |
| Corollary 3 (False QRAT, L1459) | `indExtFrege_psim_qrat_false` | `QRATSim.lean` |
| Figure 6, `DQRAT`, Lemma 8 (L1480–1562) | `drrsRel`, `drrsPrefix`, `IRDrrsProof`, `DQRATProofBounded`, `drrs_fixed_dependent_counterexample`, `lem_drrs_sim`, `lem_drrs_prefix_sim` | `DRRSDefs.lean`, `DRRSSim.lean` |
| Corollary 4 (`IR(D^{rrs})-calc`, L1607) | `indExtFrege_psim_irDrrs_dqbf`, `indExtFrege_psim_irDrrs` | `DRRS.lean` |
| Corollary 5 (`DQRAT`, L1611) | `indExtFrege_psim_dqrat` | `DRRS.lean` |
| Figure 7 & Def. 8 (`G`, L1623, L1749) | `GProof`, `QBFExtEnc`, `encodeQBF`, `encodeQBFMemo` | `SequentG.lean`, `SequentGEncTable.lean` |
| Lemma 9 (`lem:LK`, L1790) | `lem_LK` | `SequentGLK.lean` |
| Lemma 10 (`lem:aequiv`, L1926) | `lem_aequiv` | `SequentGAEquiv.lean` |
| Lemma 11 (`lem:Aintro`, L1954) | `lem_Aintro_allR`, `lem_Aintro_exL` | `SequentGAIntro.lean` |
| Lemma 12 (`lem:Eintro`, L1993) | `lem_Eintro_exR`, `lem_Eintro_allL` | `SequentGEIntro.lean` |
| Corollary 6 (`cor:gsim`, L2015) | `cor_gsim` | `SequentGSim.lean` |
| Lemma 13 (`lem:newvar`, L2026) | `lem_newvar` | `SequentG.lean` |
| Lemmas 14–15 (`lem:Aunfold`, `lem:Eunfold`, L2035, L2065) | `lem_Aunfold`, `lem_Eunfold` | `SequentGUnfold.lean` |
| Theorem 4 (`G` false & true, L2087) | `indExtFrege_psim_G_false`, `indExtFrege_psim_G_true` | `SequentGTrue.lean` |
| Corollary 7 (True & False QRAT, L2107) | `G_psim_qrat_true`, `indExtFrege_psim_qrat_true`, `indExtFrege_psim_qrat_both` | `QRATTrue.lean`, `QRATSim.lean` |
| Non-vacuity witnesses | Concrete non-degenerate joint-hypothesis witnesses for all headline theorems | `Witnesses.lean` |

## Module Architecture

- **Propositional & DQBF core**: `FregeComplete.lean`, `FregeClause.lean`, `DQBF.lean`, `DQBFGrow.lean`, `SelectDuality.lean`.
- **`DQBF-IR-calc` & completeness**: `DQBFIR.lean`, `DQBFIRHelpers.lean`, `DQBFIRSim.lean`, `DQBFComplete.lean`.
- **`IndExt QU-Res` p-equivalence**: `IndExtQURes.lean`, `IndExtQUResSim.lean`, `IndExtQUResAx.lean`, `IndExtQUResThm3.lean`.
- **Fork Resolution**: `ForkRes.lean`.
- **QRAT & mixed universal reduction**: `QRAT.lean`, `QRATASetup.lean`, `QRATA.lean`, `QRATMixedRedSetup.lean`, `QRATMixedRedDerive.lean`, `QRATMixedRedC.lean`, `QRATMixedRed.lean`, `QRATSimSetup.lean`, `QRATTrueSetup.lean`, `QRATTruePrefix.lean`, `QRATTrue.lean`, `QRATSim.lean`.
- **`D^{rrs}`, `IR(D^{rrs})-calc`, and `DQRAT`**: `DRRSDefs.lean`, `DRRSGroup3.lean`, `DRRSElim.lean`, `DRRSSim.lean`, `DRRS.lean`.
- **Sequent Calculus `G`**: `SequentG.lean`, `SequentGAEquiv.lean`, `SequentGLK.lean`, `SequentGAEquivExt.lean`, `SequentGEncTable.lean`, `SequentGUnfold.lean`, `SequentGEIntro.lean`, `SequentGAIntro.lean`, `SequentGSim.lean`, `SequentGPrep.lean`, `SequentGTrue.lean`.
- **Witnesses & entry point**: `Witnesses.lean`, `../arxiv-2505.20069.lean`.
