# Combinatorial proofs of totals of some statistics on Catalan words (`arXiv:2512.07008v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark Shattuck, *"Combinatorial proofs of totals of some statistics on Catalan words"* (`arXiv:2512.07008v1`, `Comb_proofs.tex`).

## Source & Attribution

- **Title**: *Combinatorial proofs of totals of some statistics on Catalan words*
- **Author(s)**: Mark Shattuck
- **Copyright**: Copyright © 2025 Mark Shattuck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.07008 (`arXiv:2512.07008v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, bijections, intermediate identities, and headline summation formulas from `arXiv:2512.07008v1` (`Comb_proofs.tex`, Sections 1–4, Table 1 Rows 1–10, and Equation `(1)`) are formalized and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), stated over canonical Dyck-word, lattice-path reflection, Raney cycle-lemma, and Narayana-number types.

## Section-to-Module Map

| Source Section (`Comb_proofs.tex`) | Lean Module | Key Results |
|:--- |:--- |:--- |
| §1 (lines 64–119), §2.1 (lines 128–131) | `Papers.arxiv_2512_07008.CatalanWord` | `CatalanWord`, `catalanWordEquivDyck` ($\imath : \mathcal{C}_n \simeq \mathcal{D}_n$), `card_catalanWord` ($|\mathcal{C}_n| = C_n$), `card_catalanWord_four`, `toList_catalanWordEquivDyck_exampleSix`, `factorCount`, `MarkedDyckPath`, `markedHeightOneUpEquivMultiUnit`, `card_markedUpHeightGeTwo` |
| §2 (lines 125–198) | `Papers.arxiv_2512_07008.WordStatistics` | `IsMaximalWordRun`, `CatalanWord.runsOfDescents_eq`, `CatalanWord.runsOfWeakAscents_eq`, `CatalanWord.runsOfAscents_eq`, `CatalanWord.runsOfWeakDescents_eq`, `sum_lValleys_eq_card_oneValleys`, `sum_symmetricLPeaks_eq`, `sum_lPeaks_eq`, and the exact $\imath$-dictionary for `uu`, `udu`, `ddu`, `ud(du)^ℓu`, `ud^ju^2`, `u^2d^2u`, and non-terminal `u^2d^2` |
| §2.1, Table 1 Rows 1–2 (lines 80–82, 125–158) | `Papers.arxiv_2512_07008.ValleyTotals` | `markedUpHeightGeTwoEquivSymmValley`, `stepPathOddOneEquiv`, `choose_two_mul_sub_one_eq_sum`, `symmValley_catalan_identity`, `sum_symmetricValleys_eq`, `lValleyDecompEquiv`, `card_mathcalJ`, `card_mathcalK`, `sum_lValleys_eq`, `sum_valleys_eq` |
| §2.2, Table 1 Rows 3–4 (lines 84–86, 159–175) | `Papers.arxiv_2512_07008.PeakTotals` | `markedSymmOnePeakEquivStepPath`, `sum_symmetricLPeaks_eq_choose`, `sum_symmetricPeaks_eq`, `markedUUDDEquivDyckProdFin`, `terminalUUDDEquivStepPath`, `card_terminalUUDD`, `sum_lPeaks_eq_choose`, `sum_peaks_eq` |
| §2.3, Table 1 Rows 5–8 (lines 88–94, 176–199) | `Papers.arxiv_2512_07008.RunTotals` | `card_markedDyckPath_UU`, `card_markedDyckPath_UDU`, `card_markedDyckPath_DDU`, `centralBinom_eq_weakasce1`, `sum_runsOfDescents_eq`, `unitSplitEquiv`, `choose_two_sub_two_eq_add_catalan`, `sum_runsOfWeakAscents_eq`, `sum_cornersHU_eq`, `sum_cornersDH_eq`, `sum_runsOfAscents_eq`, `sum_runsOfWeakDescents_eq` |
| §2.3 Remarks (lines 194–198) | `Papers.arxiv_2512_07008.NarayanaRuns` | `CatalanWord.runsOfAscents_eq_one_add_valleys`, `CatalanWord.runsOfAscents_eq_peaks`, `CatalanWord.runsOfWeakDescents_add_runsOfAscents`, `mul_card_dyckWord_peaks_eq`, `card_dyckWord_peaks_eq_narayanaNumber`, `card_catalanWord_runsOfAscents_eq_narayanaNumber`, `card_catalanWord_runsOfWeakDescents_eq_narayanaNumber`, `card_catalanWord_runsOfWeakDescents_eq_runsOfAscents` |
| §3, lines 206–236 | `Papers.arxiv_2512_07008.PeakBlockRaney` | `DyckWithDDU`, `DyckWithDDUAndUDU`, `catalan_eq_sum_card_dyckWithDDU`, `dyckEquivRunSeq`, `dyckWithDDUAndUDUZeroEquivValidAB`, `validUVProdFinEquivSlotPair`, `mul_card_dyckWithDDUAndUDU_zero` |
| §3, Eq. `(1)` (lines 106–109, 237–259) | `Papers.arxiv_2512_07008.CatalanIdentity` | `dyckWithDDUAndUDUEquivProd`, `card_dyckWithDDUAndUDU`, `sum_choose_triple_eq`, `card_dyckWithDDU`, `catalan_eq_sum_raney_form`, `catalan_eq_sum_barril_form`, `card_catalanWord_eq_sum_barril_form` |
| §4, Table 1 Rows 9–10 (lines 96–98, 260–300) | `Papers.arxiv_2512_07008.BargraphTotals` | `CatalanWord.bargraphSemiPerimeter_eq`, `choose_two_mul_add_one_eq`, `sum_bargraphSemiPerimeter_eq`, `CatalanWord.bargraphArea_eq_upStepHeightSum`, `areaBijection` ($g : \mathcal{D}_n^* \simeq \mathcal{L}_n$), `card_negHeightStepPath`, `sum_bargraphArea_eq` |
| Root Entrypoint | `Papers.arxiv_2512_07008` | Re-exports all modules of the formalization |
