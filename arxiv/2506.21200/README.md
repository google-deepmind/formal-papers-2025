# A Lebesgue Variant of the Additive Square Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ingrid Vukusic**, *"A Lebesgue variant of the additive square problem"* (`arXiv:2506.21200v1`, June 2025).

## Source & Attribution

- **Title**: A Lebesgue variant of the additive square problem
- **Author**: Ingrid Vukusic (University of Waterloo)
- **Copyright**: Copyright © 2025 Ingrid Vukusic, retained under the license below.
- **Source**: https://arxiv.org/abs/2506.21200 (`arXiv:2506.21200v1`, submitted 2025-06-26)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" and without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2506.21200*` and the accompanying `README.md` (`## Formalization Notes`) are an AI-generated formalization adapted from `arXiv:2506.21200v1`, translating the paper's definitions, lemmas, theorem, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Formalization Notes

None.

## Mathematical Scope

Every definition, lemma, and theorem in `arXiv:2506.21200v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no open-conjecture or conditional hypotheses.

In particular:
- **Lebesgue measurability** of $f : \mathbb{R} \to \mathbb{R}$ is modeled faithfully by `MeasureTheory.NullMeasurable f MeasureTheory.volume` (measurable with respect to the Lebesgue completion on the domain and the Borel $\sigma$-algebra on $\mathbb{R}$, strictly more general than Borel `Measurable f`).
- **Lebesgue interval integrals** $\int_x^{x+y} f \, d\lambda$ are modeled by Mathlib's `∫ t in x..(x + y), f t` with respect to `volume : Measure ℝ`, accompanied by explicit `IntervalIntegrable` and `IntegrableOn` theorems confirming that every bounded or finite-range Lebesgue measurable function is integrable on all bounded intervals.
- **Lebesgue's density theorem** along symmetric open intervals $(a - r, a + r)$ as $r \to 0^+$ is proved unconditionally for arbitrary (not necessarily measurable) subsets $A \subseteq \mathbb{R}$ via Mathlib's Besicovitch covering differentiation machinery (`Besicovitch.ae_tendsto_measure_inter_div`).

## Section-to-Module Mapping

| Paper Section & Item (`arXiv:2506.21200v1`) | Lean Module | Main Declarations |
| :--- | :--- | :--- |
| Abstract & Section 1, Question `(1)` (`eq:avoid_square`) | `Papers/arxiv-2506.21200/ContinuityDichotomy.lean`, `Papers/arxiv-2506.21200/AdditiveSquare.lean` | `Papers.arxiv_2506_21200.AvoidsLebesgueAdditiveSquares`, `Papers.arxiv_2506_21200.exists_intervalIntegral_eq_of_mapsTo_finset`, `Papers.arxiv_2506_21200.not_avoidsLebesgueAdditiveSquares_of_finite_range`, `Papers.arxiv_2506_21200.not_avoidsLebesgueAdditiveSquares_of_mapsTo_finset` |
| Section 2, Lemma 1 (`lem:alwaysSmallerOrLarger`) — continuity dichotomy for bounded Lebesgue measurable functions | `Papers/arxiv-2506.21200/ContinuityDichotomy.lean` | `Papers.arxiv_2506_21200.forall_intervalIntegral_lt_or_gt_of_ne`, `Papers.arxiv_2506_21200.AvoidsLebesgueAdditiveSquares.forall_lt_or_forall_gt`, `Papers.arxiv_2506_21200.arctan_avoidsLebesgueAdditiveSquares`, `Papers.arxiv_2506_21200.neg_arctan_avoidsLebesgueAdditiveSquares` |
| Section 2, Lemma 2 (`lem:lebDensity`) — Lebesgue's density theorem on $\mathbb{R}$ | `Papers/arxiv-2506.21200/LebesgueDensity.lean` | `Papers.arxiv_2506_21200.ae_restrict_tendsto_volumeReal_inter_Ioo_div`, `Papers.arxiv_2506_21200.ae_mem_imp_tendsto_volumeReal_inter_Ioo_div`, `Papers.arxiv_2506_21200.ae_restrict_tendsto_volume_inter_Ioo_div`, `Papers.arxiv_2506_21200.exists_mem_Ioo_and_pos_le_volumeReal_inter_Icc` |
| Section 2, Theorem 1 (`thm:lebSquares`) — inavoidability of Lebesgue additive squares for finite-range functions | `Papers/arxiv-2506.21200/AdditiveSquare.lean` | `Papers.arxiv_2506_21200.exists_intervalIntegral_eq_of_finite_range`, `Papers.arxiv_2506_21200.exists_intervalIntegral_eq_of_measurable_of_finite_range`, `Papers.arxiv_2506_21200.not_avoidsLebesgueAdditiveSquares_of_mem_Icc_of_preimage_zero_ne_zero`, `Papers.arxiv_2506_21200.periodicThreeStep_witness`, `Papers.arxiv_2506_21200.exists_bounded_nullMeasurable_forall_intervalIntegral_ne` |
| Umbrella re-export | `Papers/arxiv-2506.21200.lean` | Re-exports all three modules above |
