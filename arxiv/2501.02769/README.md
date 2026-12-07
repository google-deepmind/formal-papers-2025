# Spectral decomposition of power-bounded operators: The finite spectrum case

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Spectral decomposition of power-bounded operators: The finite spectrum
case* by Shiho Oi and Jyamira Oppekepenguin (`arXiv:2501.02769`).

## Formalization Notes

The items below document statement discrepancies observed when formalizing the compiled source
`main.tex` (`arXiv:2501.02769`, `2025-01-06`).

### 1. Sign of the Resolvent Integrand in the Riesz Projection Definition

- **Source location**: `main.tex` (`arXiv:2501.02769`), Section 3:
  Definition (lines 331–342), repeated inside the proof of Theorem `\ref{KR}` (line 357) and the
  proof of Corollary `\ref{sd}` (line 416).
- **Note**: Under standard positively oriented (counterclockwise) Cauchy contour
  orientation — matching both standard complex analysis (`windingNumber = 1` around enclosed
  spectral points, as in `[GGK, Lemma 2.1, Theorem 2.2]`) and Section 2 of the manuscript itself
  (Lemma `\ref{liouville}`, line 181, integrating over `θ ∈ [0, 2π]` along `r e^{iθ}`) — the
  Riesz projection is
  $$P_\sigma = \frac{1}{2\pi i} \int_\Gamma (w I - T)^{-1}\,dw = -\frac{1}{2\pi i} \int_\Gamma (T - w I)^{-1}\,dw.$$
  With the integrand written verbatim as $(T - w I)^{-1}$, the contour operator evaluates to
  $-P_\sigma$ instead of $P_\sigma$. Consequently, whenever $P_\sigma \neq 0$, the literal
  operator fails idempotence $((-P_\sigma)^2 = P_\sigma \neq -P_\sigma)$, and when $\Gamma$ encloses
  all of $\sigma(T)$, the integral evaluates to $-I \neq I$, contrary to line 341 and line 416.
- **Lean counterexample**: `Papers.arxiv_2501_02769.literalRieszIntegral_counterexample` in
  [`SpectralDecomposition.lean`](Papers/arxiv_2501_02769/SpectralDecomposition.lean) verifies on the complex Banach space
  `X = ℂ` with the two-sided power-bounded operator `T = I : ℂ →L[ℂ] ℂ` (`spectrum ℂ T = {1}`)
  and the positively oriented Cauchy contour `C = circleCycle 1 (1 / 2)` (separating `{1}` from
  `∅` in `resolventSet ℂ T`) that `literalRieszIntegral T C = -1`, hence
  `literalRieszIntegral T C * literalRieszIntegral T C ≠ literalRieszIntegral T C` and
  `literalRieszIntegral T C ≠ 1`.
- **Formalized statement**: Replacing $(T - w I)^{-1}$ by $(w I - T)^{-1}$ (formalized via
  `LinearPMap.rieszProjection`, shown equal to `(2πi)⁻¹ • ∮_C Ring.inverse (algebraMap ℂ _ w - T)`
  in `Papers.arxiv_2501_02769.rieszProjection_eq_contourIntegral_resolvent`) yields an idempotent
  operator whose full-spectrum integral equals `I`, validating all conclusions of Theorem
  `\ref{KR}`, Corollary `\ref{sd}`, and the final corollary.

## Source & Attribution

- **Title**: *Spectral decomposition of power-bounded operators: The finite spectrum case*
- **Authors**: Shiho Oi, Jyamira Oppekepenguin
- **Copyright**: Copyright © 2025 Shiho Oi and Jyamira Oppekepenguin (retained under the source
  license; no separate copyright line appears in `main.tex`).
- **Source**: <https://arxiv.org/abs/2501.02769> (`arXiv:2501.02769v1`, publication date
  `2025-01-06`; no `arxiv_metadata.json` file is present in the source archive, so
  version provenance comes from `SOURCE_LICENSE.txt` without a
  `vN` revision suffix).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source paper is licensed as-is and provided without warranties
  or representations of any kind per Section 5 of CC BY 4.0
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2501_02769.lean` and
  `Papers/arxiv_2501_02769/*.lean`), and `README.md` are an AI-generated formalization
  adapted from the source preprint, translating its definitions, theorems, examples, and proofs
  into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

All results, definitions, and concrete `2 × 2` matrix examples of the compiled paper
(`main.tex`) are formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no imported megatheorems, and
no unproven conjectures.

Under standard positive (counterclockwise) Cauchy contour orientation (`windingNumber = 1`), the
integrand `(T - w I)⁻¹` printed in Section 3 differs by a minus sign from the idempotent Riesz
projection `(w I - T)⁻¹`; the formalization constructs an explicit Banach-space counterexample to the
literal integrand and establishes the Koehler–Rosenthal theorem, spectral decomposition, and
corollaries using the standard positive-orientation resolvent `(w I - T)⁻¹`. See
`## Formalization Notes`.

## Source-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2501_02769`:

| Source location (`main.tex`) | Description | Lean module & declarations |
|:--- |:--- |:--- |
| Section 1, eq. `\eqref{spt}` | Two-sided power-boundedness | [`GelfandTheorem.lean`](Papers/arxiv_2501_02769/GelfandTheorem.lean): `IsTwoSidedPowerBounded`, `isTwoSidedPowerBounded_iff_isUnit_and_isPowerBounded` |
| Section 2, Lemma `\label{liouville}` | Trigonometric-weighted Liouville lemma | [`GelfandTheorem.lean`](Papers/arxiv_2501_02769/GelfandTheorem.lean): `exists_coeffs_eq_sum_of_trigPoly_mul_norm_le`, `eq_const_of_trigPoly_mul_norm_le` |
| Section 2, Lemma `\label{2.2}` | Unimodular spectrum of two-sided power-bounded elements | [`GelfandTheorem.lean`](Papers/arxiv_2501_02769/GelfandTheorem.lean): `spectrum_subset_sphere_of_isTwoSidedPowerBounded`, `norm_eq_one_of_mem_spectrum_of_isTwoSidedPowerBounded` |
| Section 2, Theorem `\label{gelfand}` | Gelfand's theorem on non-commutative complex Banach algebras | [`GelfandTheorem.lean`](Papers/arxiv_2501_02769/GelfandTheorem.lean): `eq_smul_one_of_isTwoSidedPowerBounded_of_spectrum_eq_singleton` |
| Section 2, Example | Conjugates of surjective isometries | [`GelfandTheorem.lean`](Papers/arxiv_2501_02769/GelfandTheorem.lean): `isTwoSidedPowerBounded_conj_isometry` |
| Section 3, Definition (L331–342, L357, L416) | Riesz projection integrand sign discrepancy & repair | [`SpectralDecomposition.lean`](Papers/arxiv_2501_02769/SpectralDecomposition.lean): `literalRieszIntegral`, `literalRieszIntegral_counterexample`, `rieszProjection_eq_contourIntegral_resolvent` |
| Section 3, Theorem `\label{KR}` | Koehler–Rosenthal theorem for two-sided power-bounded operators | [`SpectralDecomposition.lean`](Papers/arxiv_2501_02769/SpectralDecomposition.lean): `isSimpleSpectralPole_of_isTwoSidedPowerBounded_of_isIsolated`, `koehlerRosenthal_of_isTwoSidedPowerBounded` |
| Section 3, Corollary `\label{sd}` | Spectral decomposition & uniqueness for finite spectrum | [`SpectralDecomposition.lean`](Papers/arxiv_2501_02769/SpectralDecomposition.lean): `spectralDecomposition_of_finite_spectrum`, `isTwoSidedPowerBounded_iff_spectralProjections`, `eq_pointRieszProjection_of_spectralProjections` |
| Section 3, Proposition `\label{ilis}` | Lagrange-projection characterization of finite orthogonal decompositions | [`LagrangeProjection.lean`](Papers/arxiv_2501_02769/LagrangeProjection.lean): `spectralProjections_iff_lagrange_of_injective`, `spectralProjections_iff_lagrange`, `isAlgebraic_of_spectralProjections` |
| Section 3, Unlabelled Corollary (L470–475) | Algebraicity & annihilating product for finite spectrum | [`SpectralDecomposition.lean`](Papers/arxiv_2501_02769/SpectralDecomposition.lean): `isAlgebraic_of_isTwoSidedPowerBounded_of_finite_spectrum` |
| Section 3, Example 1 (L476–519) | `2 × 2` diagonalizable power-bounded matrix under any norm on `ℂ²` | [`MatrixExamples.lean`](Papers/arxiv_2501_02769/MatrixExamples.lean): `ex1A_eq_conj_diag`, `isTwoSidedPowerBounded_ex1A`, `spectrum_ex1A`, `hasEigenvalue_ex1A`, `eigenspace_ex1A_one`, `eigenspace_ex1A_neg_one`, `ex1P_ex1Q_spectralDecomposition`, `ex1_euclidean_witness` |
| Section 3, Example 2 (L520–530) | `2 × 2` Jordan shear counterexample | [`MatrixExamples.lean`](Papers/arxiv_2501_02769/MatrixExamples.lean): `isUnit_ex2A`, `ex2A_zpow_eq`, `not_isTwoSidedPowerBounded_ex2A`, `spectrum_ex2A`, `hasEigenvalue_ex2A_one`, `eigenspace_ex2A_one`, `not_exists_proj_ex2A` |
