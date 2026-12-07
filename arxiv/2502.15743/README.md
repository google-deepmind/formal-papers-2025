# How Prime Factors Form Fractals (`arXiv:2502.15743v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Micah D. Tillman, *How Prime Factors Form Fractals* (`arXiv:2502.15743v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *How Prime Factors Form Fractals*
- **Author(s)**: Micah D. Tillman
- **Copyright**: Copyright © 2025 Micah D. Tillman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15743 (`arXiv:2502.15743v1`); arXiv `math.GM` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, and geometric constructions in the compiled source `primefactors.tex` (`arXiv:2502.15743v1`, Sections 2–6) are formalized inside `namespace Papers.arxiv_2502_15743` under standard Lean axioms. Section 5 poses eight open exploratory questions about angles and combinations of $p$-adic valuation sequences; the underlying general-angle planar turtle walk (`turtleWalkAngle`) and $p$-adic valuation sequences (`padicValSeq`) are formalized, while those open questions are not claimed as theorems in the source paper.

## Module Map

- **`Papers/arxiv_2502_15743.lean`**: Root export module importing all four formalization leaves.
- **`Papers/arxiv_2502_15743/Sieve.lean`** (Section 2, `primefactors.tex:70–300`):
  - Division-free copy-concatenate-increment sequence generator (`sieveStep`, `sieveSeqIter`, `sieveSeq`) and sieve table execution (`SieveRow`, `SieveTable`, `findNextHeader`, `sieveStepTable`, `runSieve`, `identifiedPrimes`, `readFactorization`).
  - **Proposition 1** (`eratosthenes_selection_iff_prime`), **Proposition 2** (`sieveSeqIter_pos_iff_dvd`, `runSieve_entry_pos_iff_dvd`), **Lemma 3** (`identifiedPrimes_iff`), **Proposition 4** (`sieveSeqIter_getElem_eq_padicValNat`, `runSieve_entry_eq_padicValNat`), **Lemma 5** (`readFactorization_runSieve`, `readFactorization_runSieve_prod`), and **Theorem 6** (`sieve_correct`).
- **`Papers/arxiv_2502_15743/FractalSequences.lean`** (Section 3, `primefactors.tex:308–437`):
  - 1-indexed $p$-adic valuation sequence $v_p\langle\rangle$ and set $v_p\{\}$ (**Definition 7**: `padicValSeq`, `padicValSet`), proper subsequence index maps (`IsProperSubseqIndex`), self-containment (**Definition 9**: `IsSelfContaining`), computable predictable self-containment (**Definition 10**: `IsPredictablySelfContaining`), periodic block repetition and aperiodicity (**Definition 11**: `repeatFiniteSeq`, `IsAperiodicSeq`), and fractal sequences (**Definition 8**: `IsFractalSeq`).
  - Three-step decimation rule `decimationIndex` ($f \mapsto (p + 1) f$), its computability (`decimationIndex_computable`) and valuation invariance (`padicValSeq_decimationIndex`), **Lemma 12** (`padicValSeq_isPredictablySelfContaining`), **Lemma 13** (`padicValSeq_isAperiodic`), and **Theorem 14** (`padicValSeq_isFractal`, `padicValSet_isFractal`).
- **`Papers/arxiv_2502_15743/LevyDragon.lean`** (Sections 4–5, `primefactors.tex:438–723`):
  - General-angle and 90-degree counterclockwise planar turtle walks (`turtleWalkAngle`, `turtleWalkRightAngle`), specialization at $\theta = \pi / 2$ (`turtleWalkAngle_pi_div_two`), and modulo-`4` turn invariance (`turtleWalkRightAngle_eq_mod_four`).
  - 8-step spike / "T" block decomposition of $v_2\langle\rangle$ (`padicValSeq_two_eight_block`, `turtleStateRightAngle_padicVal_two_eight_block`, `turtleWalkRightAngle_padicVal_two_eight_mul`) and uniform spike deviation bound (`turtleWalk_padicVal_two_block_dist_le`).
  - Geometric right-isosceles bisection of the Lévy Dragon (`levyMidpoint`, `levySubdivide`, `levyCurve`, `levyOrientedEdges`), turn-generation algorithm (`levyStep`, `levyIter`, `levyTurnSeq`), interior turn count equivalence (`levyCurve_orientedTurnCounts_eq_levyIter`), **Theorem 15** (`levyIter_getElem_two_pow_mul_odd`, `levyTurnSeq_eq_three_add_padicVal`, `levyTurnSeq_eq_padicVal_eight_mul`), and geometric curve correspondence (`turtleWalk_padicVal_two_eight_mul_eq_levy`, `levyCurve_getElem_eq_scaled_turtleWalk`).
- **`Papers/arxiv_2502_15743/HeighwayDragon.lean`** (Section 6 Appendix, `primefactors.tex:724–943`):
  - Even part $2^{v_2(n)}$ (`evenPart`) and odd part $o(n) = \mathrm{ordCompl}_2(n)$ (`oddPart`, `oddPartSeq`), factorization and division identities (`evenPart_mul_oddPart`, `oddPart_eq_div`, `oddPart_eq_factorization_prod`, `pnat_eq_evenPart_mul_oddPart`).
  - Decimation invariance (`oddPartSeq_decimation`, `oddPartSeq_iter_decimation`), bottom-up stage reconstruction (`oddPartReconstructUpTo`, `oddPartReconstructUpTo_eq_some_iff`, `oddPartReconstructUpTo_padicVal`), and proof that $o\langle\rangle$ is fractal (`oddPartSeq_isPredictablySelfContaining`, `oddPartSeq_isAperiodic`, `oddPartSeq_isFractal`).
  - Alternating `1`/`3` turn insertion (`heighwayInsertAux`, `heighwayInsert`, `heighwayRawIter`, `heighwayTurns`, `heighwayTurnSeq`), geometric paper-folding subdivision (`heighwayMidpointRight`, `heighwayMidpointLeft`, `heighwaySubdivideAux`, `heighwayCurve`, `heighwayOrientedEdges`, `heighwayCurve_orientedTurnCounts_eq_heighwayTurns`), modulo-`4` equivalence between Heighway Dragon turns and $o\langle\rangle$ (`odd_mod_four_eq`, `heighwayTurns_getElem_eq_oddPart_mod_four`, `heighwayTurnSeq_eq_oddPartSeq_mod_four`), and turtle-walk / geometric curve equality (`turtleWalk_oddPartSeq_eq_heighway`, `heighwayCurve_getElem_eq_scaled_turtleWalk`, `heighwayCurve_getElem_eq_scaled_oddPart_turtleWalk`).
