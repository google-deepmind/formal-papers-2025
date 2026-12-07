# Spectrality of a Measure Consisting of Two Line Segments (`arXiv:2501.11367v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mihail N. Kolountzakis and Sha Wu, *Spectrality of a measure consisting of two line segments* (`arXiv:2501.11367v2`, *Journal of Fourier Analysis and Applications* 31 (2025), DOI `10.1007/s00041-025-10212-4`, source file `sticks.tex`).

## Scope & Verification

All definitions, intermediate lemmas, propositions, theorems, and corollaries in the compiled paper are formalized inside `namespace Papers.arxiv_2501_11367` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Module Map

- [`Papers/arxiv_2501_11367.lean`](Papers/arxiv_2501_11367/): Top-level umbrella module re-exporting all formalization modules.
- [`Basic.lean`](Papers/arxiv_2501_11367/Basic.lean): Planar coordinates on `EuclideanSpace ℝ (Fin 2)`, the symmetric additive measure `symmAdditiveMeasure`, the normalized two-segment measure `twoSegmentMeasure` (`ρ = \frac{1}{2}\mathcal{H}^1|_{[t,t+1]\times\{0\}} + \frac{1}{2}\mathcal{H}^1|_{\{0\}\times[t,t+1]}`), the normalized sinc function `unitSinc`, and the Fourier transform formula `fourierMeasure_twoSegmentMeasure` and zero-set characterization `fourierMeasure_twoSegmentMeasure_eq_zero_iff`.
- [`Projections.lean`](Papers/arxiv_2501_11367/Projections.lean): Orthogonal line projections `projLine`, projected measures `projMeasure`, 1-dimensional spectral pairs `IsSpectralPairReal`, and Theorem 1.2 (`isSpectralPair_image_smul_iff_isSpectralPairReal`).
- [`ZeroSet.lean`](Papers/arxiv_2501_11367/ZeroSet.lean): Discrete separation of spectra, Theorem 2.1 (`sub_eq_div_of_isSpectralPair_twoSegmentMeasure`), Remark 2.1 (`not_subset_zLattice_of_isSpectralPair_twoSegmentMeasure`), Parseval identity (`two_eq_tsum_unitSinc_sq_fst`), and local density bounds (`ncard_fst_inter_Icc_le_four`, `ncard_snd_inter_Icc_le_four`).
- [`LineSpectra.lean`](Papers/arxiv_2501_11367/LineSpectra.lean): Corollary 4.1 (`exists_isSpectralPair_line_of_half_int`, `isSpectralPair_twoSegmentMeasure_halfIntLineSpectrum`, `isSpectralMeasure_twoSegmentMeasure_of_half_int`), half-integer line spectra, and non-vacuous spectrality witnesses for `t = 0`, `t = 1/2`, and `t = 1`.
- [`Intersecting.lean`](Papers/arxiv_2501_11367/Intersecting.lean): Theorem 1.1 (`not_isSpectralPair_twoSegmentMeasure_of_Ioo`, `not_isSpectralMeasure_twoSegmentMeasure_of_Ioo`) showing non-spectrality when `-1/2 < t < 0` (interior intersection of the two segments).
- [`FiniteComplexity.lean`](Papers/arxiv_2501_11367/FiniteComplexity.lean): Coordinate-ratio growth bound (`exists_one_lt_coord_ratio_bound_of_isSpectralPair`), ordered enumeration `enumFst`, and finite complexity of consecutive coordinate gaps (`finite_consecutive_gaps_fst_of_isSpectralPair`).
- [`SpectralGap.lean`](Papers/arxiv_2501_11367/SpectralGap.lean): Fourier transform of `unitSinc ^ 2` on `[-1, 1]`, $C^3$-annihilation on `[0, 1]`, a du Bois-Reymond lemma (`duBoisReymond_Icc`), and Morera-type analytic gluing across the real axis (`differentiableOn_rect_of_glue_real`).
- [`GapSeries.lean`](Papers/arxiv_2501_11367/GapSeries.lean): Integration by parts for second derivatives, termwise differentiation of $\sum_k e^{2\pi i \lambda_k z}/\lambda_k^2$, and iterated Hadamard three-circles decay bounds (`threeCircles_chain_bound`).
- [`MismatchProfile.lean`](Papers/arxiv_2501_11367/MismatchProfile.lean): Asymptotic upper and lower growth bounds (`exists_mismatch_profile_of_not_periodic`, `mismatchUpperBound`, `mismatchLowerBound`) for non-periodic gap sequences.
- [`Periodicity.lean`](Papers/arxiv_2501_11367/Periodicity.lean): Half-integer periodicity of coordinate projections (`exists_pos_half_int_period_fst_of_isSpectralPair`, `exists_pos_half_int_period_snd_of_isSpectralPair`).
- [`Irrational.lean`](Papers/arxiv_2501_11367/Irrational.lean): Infinitely many off-diagonal spectral points (`infinite_off_diag_of_isSpectralPair`), uniqueness of spectral points per anti-diagonal line (`subsingleton_inter_antiDiagLine_of_isSpectralPair`), and Theorem 1.3 (`not_isSpectralPair_twoSegmentMeasure_of_irrational`, `not_isSpectralMeasure_twoSegmentMeasure_of_irrational`) showing non-spectrality for irrational `t`.

## Paper-to-Lean Correspondence (`arXiv:2501.11367v2`)

| Paper Reference (`sticks.tex`) | Lean Declaration(s) in `Papers.arxiv_2501_11367` |
|:--- |:--- |
| Definition 1.1 (`de(1-1)`) | `symmAdditiveMeasure` (`Basic.lean`) |
| Theorem 1.1 (`th:intersecting`) | `not_isSpectralPair_twoSegmentMeasure_of_Ioo`, `not_isSpectralMeasure_twoSegmentMeasure_of_Ioo` (`Intersecting.lean`) |
| Theorem 1.2 (`th:projections`) | `isSpectralPair_image_smul_iff_isSpectralPairReal` (`Projections.lean`) |
| Theorem 1.3 (`th:t-irrational`) | `not_isSpectralPair_twoSegmentMeasure_of_irrational`, `not_isSpectralMeasure_twoSegmentMeasure_of_irrational` (`Irrational.lean`) |
| Theorem 2.1 (`th:lines`) | `sub_eq_div_of_isSpectralPair_twoSegmentMeasure` (`ZeroSet.lean`) |
| Remark 2.1 (`rem:z2`) | `not_subset_zLattice_of_isSpectralPair_twoSegmentMeasure` (`ZeroSet.lean`) |
| Corollary 4.1 (`c:two-segments`) | `exists_isSpectralPair_line_of_half_int`, `isSpectralPair_twoSegmentMeasure_halfIntLineSpectrum`, `isSpectralMeasure_twoSegmentMeasure_of_half_int` (`LineSpectra.lean`) |
| Lemma 5.1 (`l:bounds`) | `exists_one_lt_coord_ratio_bound_of_isSpectralPair` (`FiniteComplexity.lean`) |
| Lemma 5.2 (`l:tiling`) | `two_eq_tsum_unitSinc_sq_fst`, `two_eq_tsum_unitSinc_sq_snd` (`ZeroSet.lean`) |
| Lemma 5.3 (`l:finite-complexity`) | `finite_consecutive_gaps_fst_of_isSpectralPair` (`FiniteComplexity.lean`) |
| Lemma 5.4 (`l:periodic`) | `exists_pos_half_int_period_fst_of_isSpectralPair`, `exists_pos_half_int_period_snd_of_isSpectralPair` (`Periodicity.lean`) |
| Lemma 5.5 (`l:non-diagonal`) | `infinite_off_diag_of_isSpectralPair` (`Irrational.lean`) |
| Lemma 5.6 (`l:only-one-per-line`) | `subsingleton_inter_antiDiagLine_of_isSpectralPair` (`Irrational.lean`) |

## Formalization Notes

Source verified: Mihail N. Kolountzakis and Sha Wu, *Spectrality of a measure consisting of two line segments* (`arXiv:2501.11367v2`, DOI `10.1007/s00041-025-10212-4`, `sticks.tex`).

None.

## Source & Attribution

- **Title**: *Spectrality of a measure consisting of two line segments*
- **Author(s)**: Mihail N. Kolountzakis, Sha Wu
- **Copyright**: Copyright © 2025 Mihail N. Kolountzakis, Sha Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11367 (`arXiv:2501.11367`); DOI: https://doi.org/10.1007/s00041-025-10212-4; Journal of Fourier Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
