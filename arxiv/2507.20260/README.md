# Rook decomposition of the Partition function (`arXiv:2507.20260v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of N. Guru Sharan, *"Rook decomposition of the Partition function"* (`arXiv:2507.20260v1`, 2025-07-27, `math.CO`), constructed in `namespace Papers.arxiv_2507_20260` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Rook decomposition of the Partition function*
- **Author(s)**: N. Guru Sharan
- **Copyright**: Copyright © 2025 N. Guru Sharan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20260 (`arXiv:2507.20260v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, corollaries, exact formulas, generating functions, recurrences, periodic congruences, asymptotics, and parity theorems in `rook_paper_int_seq.tex` (`arXiv:2507.20260v1`) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The concluding asymptotic conjecture (Section 5, item 6) is formalized as a `Prop` definition `rookPartCountAsymptoticConjecture` together with proved witnesses for `1 ≤ k ≤ 4` (`rookPartCountAsymptotic_witness_of_le_four`).

## Formalization Notes

Every numbered theorem, corollary, display identity (`\eqref{PR_j}`, `\eqref{R1E}`, `\eqref{ScrF2GF}`, `\eqref{R2Rec}`, `\eqref{R2E}`, `\eqref{FExp}`, Theorem `\ref{FGF}`, `\eqref{ScrF3GF}`, `\eqref{R3Rec}`, `\eqref{ScrF4GF}`, `\eqref{ScrF5GF}`, `\eqref{R3formula}`, `\eqref{R4formula}`, `R3CTh`, `R4CTh`, `R5CTh`), and Table 1 entry in `rook_paper_int_seq.tex` holds as stated. Four minor intermediate slips in the paper's prose/proof displays do not affect any claimed statement:

- **L444 (proof of Theorem `\ref{F3T}`)**: prints the self-overlap subtraction for `ℓ = 0` with `m = 1, s = 1`, whereas `m, s ≥ 0` (as stated at L441) yields the `q^6 / (1 - q)^2` subtraction leading to `\eqref{ScrF3GF}`.
- **L721 (proof of Theorem `\ref{F5T}`)**: prose prints `"size 4"` where Durfee triangle size `5` is meant.
- **L1183 (proof of Theorem `\ref{R5CTh}`)**: intermediate factoring prints `(1 - q^{15})` where `(1 - q^5)` is intended (dividing by `1 - q^5` gives the printed line L1185 and L1196).
- **L1198 (proof of Theorem `\ref{R5CTh}`)**: prose mentions `R_4(n)` where `R_5(n)` is intended.

(Note on `\eqref{PR_j}`, L166: `P(n) = ∑_{k=1}^n R_k(n)` holds for all positive integers `n ≥ 1`, matching the convention `P(0) = 1` at L57 and summation range `1 ≤ k ≤ n`.)

## Canonical Carriers Reused

- `Nat.Partition`, `Nat.Partition.indiscrete`, `Nat.Partition.conjugate`, `YoungDiagram`, `YoungDiagram.ofPartition`, `YoungDiagram.toPartition`, `YoungDiagram.transpose` (`Mathlib` & `TauCeti.Combinatorics.Enumerative.Partition.Conjugate`)
- `YoungDiagram.staircase` (`PaperLib.AlgebraicGeometry.Enumerative.PfaffianDegree`)
- `YoungDiagram.durfee`, `Nat.Partition.durfee` (`PaperLib.Combinatorics.Enumerative.Partition`)
- `RookBoard.IsRookPlacement`, `RookBoard.rookPlacements`, `RookBoard.rookNumber` (`PaperLib.Combinatorics.FerrersRook.Basic`)
- `TauCeti.qPochhammerInf` (`PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer`)
- `QSeries.tsum_pow_tri_eq_qPochhammerInf` (`PaperLib.NumberTheory.QSeries.ThetaAsymptotics`)
- `PowerSeries`, `PowerSeries.invOneSubPow`, `Asymptotics.IsEquivalent`, `ZMod` (`Mathlib`)

## Module Map

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2507_20260` (`Papers/arxiv_2507_20260.lean`) | Root export module re-exporting all 11 modules |
| `Papers.arxiv_2507_20260.Defs` | Core definitions (`triNum`, `durfeeTriangle`, `partDurfeeTriangle`, `maxRookBoard`, `maxRook`, `maxRookMax`, `rookPartCount`, `rookPartSeries`), `maxRook_eq_partDurfeeTriangle`, `\eqref{PR_j}`, `\eqref{R1E}`, Figure `ExPic` witness |
| `Papers.arxiv_2507_20260.TriangularGenerating` | `maxRookMax` exact values and `\eqref{FExp}`, Theorem `\ref{FGF}`, `R_2` formula `\eqref{R2E}`, recurrence `\eqref{R2Rec}`, and generating function `\eqref{ScrF2GF}` |
| `Papers.arxiv_2507_20260.GeneratingSeriesTools` | Formal `stepSum` telescoping, `ydSeries` Young-diagram series, `mkPartitionOfRowLens`, and polynomial-denominator convergence lifting on `‖q‖ < 1` |
| `Papers.arxiv_2507_20260.GeneratingThree` | Figure `\ref{R_3Pic}` family decomposition, Theorem `\ref{F3T}` (`\eqref{ScrF3GF}`), and Corollary `\ref{R3RecCor}` (`\eqref{R3Rec}`) |
| `Papers.arxiv_2507_20260.GeneratingFour` | Figure `\ref{R_4Pic}` family decomposition (`A4, B4, C4`), `\eqref{F4TA}`–`\eqref{F4TC}`, overlaps, and Theorem `\ref{F4T}` (`\eqref{ScrF4GF}`) |
| `Papers.arxiv_2507_20260.GeneratingFiveFamilies` | Figure `\ref{R_5Pic}` family definitions (`isTypeA5`, `isTypeB5`, `isTypeC5`), classification, and disjointness |
| `Papers.arxiv_2507_20260.GeneratingFiveOverlaps` | Self-conjugate overlap series `\eqref{F5TAa}`, `\eqref{F5TBb}`, `\eqref{F5TCc}` |
| `Papers.arxiv_2507_20260.GeneratingFiveSeries` | Individual rational generating series `\eqref{F5TA}`, `\eqref{F5TB}`, `\eqref{F5TC}` |
| `Papers.arxiv_2507_20260.GeneratingFive` | Theorem `\ref{F5T}` (`\eqref{ScrF5GF}`) and Table 1 evaluations `R_5(15)`–`R_5(20)` |
| `Papers.arxiv_2507_20260.ExactFormulas` | Theorems `\ref{R3thmexk}` & `\ref{R4thmexk}` (`\eqref{R3formula}`, `\eqref{R4formula}`, mod-`p` periodicity), Corollaries `\ref{CorR3G}` & `\ref{CorR4G}`, and Section 5 item 6 conjecture & witnesses |
| `Papers.arxiv_2507_20260.ParityCongruences` | `SeriesModEq`, Theorems `\ref{R3CTh}`, `\ref{R4CTh}` (+ Remark), `\ref{R5CTh}` (+ Remark), Table 1 values (`R_3(6..9)`, `R_4(10..16)`), and sharpness/non-vacuity witnesses |

## Claim-to-Declaration Correspondence

| Paper Item (`rook_paper_int_seq.tex`) | Lean Declaration(s) |
| --- | --- |
| Section 1 (`t_n`, Durfee triangle, max-rook, L54–88) | `triNum`, `durfeeTriangle`, `partDurfeeTriangle`, `maxRookBoard`, `maxRook`, `maxRookBoard_cells_eq_durfeeTriangle`, `maxRook_eq_partDurfeeTriangle` |
| Figure `\ref{ExPic}` (`(5,3,2,1)` of `11`, L90–148) | `maxRook_fiveThreeTwoOne` |
| `\eqref{Fdefn}`, `\eqref{RkDef}`, `\eqref{scrFkDef}` (L150–163) | `maxRookMax`, `rookPartCount`, `rookPartSeries` |
| `\eqref{PR_j}` (`P(n) = ∑_{k=1}^n R_k(n)`, L165–167) | `card_partition_eq_sum_rookPartCount`, `rookPartCount_eq_zero_of_lt_triNum` |
| Table `\ref{table R}` (L171–193) | `rookPartCount_one_one`, `rookPartCount_one_of_two_le`, `rookPartCount_two_*`, `rookPartCount_three_six`..`nine`, `rookPartCount_four_ten`..`sixteen`, `rookPartCount_five_fifteen`..`twenty`, `parity_thresholds_sharp_and_nonvacuous` |
| `\eqref{R1E}` (`R_1(n)` formula, L198–204) | `rookPartCount_one_one`, `rookPartCount_one_of_two_le` |
| `\eqref{ScrF2GF}`, `\eqref{R2Rec}`, `\eqref{R2E}` (L206–225) | `rookPartSeries_two_mul_denom`, `tsum_rookPartCount_two_eq`, `rookPartCount_two_rec`, `rookPartCount_two_eq` |
| Theorem `\ref{FGF}`, `\eqref{FExp}` (L268–312) | `maxRookMax_eq_of_triNum_le_lt`, `maxRookMax_sub_pred_eq`, `tsum_maxRookMax_eq` |
| Theorem `\ref{F3T}`, `\eqref{ScrF3GF}`, Figure `\ref{R_3Pic}` (L314–447) | `isTypeA3`, `isTypeB3`, `durfeeTriangle_eq_three_iff`, `ydSeries_isTypeA3_mul_denom`, `ydSeries_isTypeB3_mul_denom`, `rookPartSeries_three_mul_denom`, `tsum_rookPartCount_three_eq` |
| Corollary `\ref{R3RecCor}`, `\eqref{R3Rec}`, `\eqref{R3RecInt}` (L214–217, L449–484) | `rookPartCount_three_rec` |
| Theorem `\ref{F4T}`, `\eqref{ScrF4GF}`, Figure `\ref{R_4Pic}` (L486–710) | `isTypeA4`, `isTypeB4`, `isTypeC4`, `durfeeTriangle_eq_four_iff`, `ydSeries_isTypeA4_mul_denom`, `ydSeries_isTypeB4_mul_denom`, `ydSeries_isTypeC4_mul_denom`, `rookPartSeries_four_mul_denom`, `tsum_rookPartCount_four_eq` |
| Theorem `\ref{F5T}`, `\eqref{ScrF5GF}`, Figure `\ref{R_5Pic}` (L712–986) | `isTypeA5`, `isTypeB5`, `isTypeC5`, `durfeeTriangle_eq_five_iff`, `ydSeries_isTypeA5_mul_denom`, `ydSeries_isTypeB5_mul_denom`, `ydSeries_isTypeC5_mul_denom`, `ydSeries_isTypeA5_and_transpose`, `ydSeries_isTypeB5_and_transpose_mul_denom`, `ydSeries_isTypeC5_and_transpose_mul_denom`, `rookPartSeries_five_mul_denom`, `tsum_rookPartCount_five_eq` |
| Section 4 congruence mod `p` (L995) | `SeriesModEq`, `seriesModEq_iff_map_zmod` |
| Theorem `\ref{R3thmexk}`, `\eqref{R3formula}` (L996–1042) | `rookPartCount_three_eq_of_nine_lt`, `rookPartCount_three_eq`, `rookPartCount_three_modEq_add_three_mul` |
| Corollary `\ref{CorR3G}` (L1043–1055) | `rookPartCount_three_tendsto_div`, `rookPartCount_three_isEquivalent` |
| Theorem `\ref{R4thmexk}`, `\eqref{R4formula}` (L1057–1098) | `exactR4Formula`, `rookPartCount_four_eq_of_sixteen_lt`, `rookPartCount_four_eq`, `rookPartCount_four_modEq_add_twelve_mul` |
| Corollary `\ref{CorR4G}` (L1099–1111) | `rookPartCount_four_tendsto_div`, `rookPartCount_four_isEquivalent` |
| Theorem `\ref{R3CTh}` (L1114–1134) | `rookPartSeries_three_zmod2`, `rookPartCount_three_mod_two`, `rookPartCount_three_odd_of_even`, `rookPartCount_three_even_of_odd` |
| Theorem `\ref{R4CTh}` & Remark (L1135–1167) | `rookPartSeries_four_zmod2`, `rookPartCount_four_mod_two`, `rookPartCount_four_odd_of_odd` |
| Theorem `\ref{R5CTh}` & Remark (L1168–1202) | `rookPartSeries_five_zmod2`, `rookPartCount_five_mod_two`, `rookPartCount_five_odd_of_even` |
| Section 5 Conjecture (L1212–1218) | `rookPartCountAsymptoticConjecture`, `rookPartCountAsymptoticConjecture_iff_tendsto`, `rookPartCountAsymptotic_witness_of_le_four` |
