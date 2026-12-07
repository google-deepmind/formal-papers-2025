# Formalization of `arXiv:2509.20002v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of V. Kadets and M. Manskova, *Norms of partial sums operators for a basis with
respect to a filter* (`arXiv:2509.20002v1`), from
`Norms_partial_sums_for_F-basis.tex`.

## Source & Attribution

- **Title**: *Norms of partial sums operators for a basis with respect to a filter*
- **Author(s)**: V. Kadets, M. Manskova
- **Copyright**: Copyright © 2025 V. Kadets, M. Manskova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.20002 (`arXiv:2509.20002v1`), J. Math. Anal. Appl. (2026), https://doi.org/10.1016/j.jmaa.2026.130481
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

### Shared Infrastructure (`PaperLib/`)

- `PaperLib.Order.Filter.Stationary`:
  `Filter.IsFree`, filter–order-ideal duality (`negligibleIdealOrderIso`), `Nat.nth` trace filter
  identification, and the Cascales–Kadets–Leonov–Aviles stationary convergence theorem.
- `PaperLib.Order.Filter.Summable`: summable
  filters `Filter.summableFilter s`, divergence criteria, and power-series
  witnesses.
- `PaperLib.Order.Filter.Analytic`: Cantor-space coding and analytic filters
  (`Filter.IsAnalytic`), unconditional analyticity of summable filters, and non-analyticity of
  free ultrafilters.
- `PaperLib.Analysis.NormedSpace.FilterBasis`: filter bases (`NormedSpace.IsFilterBasis`), continuous coordinate functionals, idempotent partial-sum and remainder
  projections with norm comparisons, `SchauderBasis` bridge, and a proof (under
  standard Lean axioms) of the de Rancourt–Kania–Swaczyna automatic continuity theorem
  (`[RKS23, Theorem A]`).
- `PaperLib.Analysis.Normed.PisierProjection`:
  `PaperLib.NormedSpace.HasSqrtProjectionLowerBound`, standard Lean axioms Hilbert counterexamples,
  Kadec–Snobar super-`√n` impossibility, and the canonical Pisier (1986, Corollary 10.8)
  `megatheorem`.

### Paper Modules (`Papers/arxiv_2509_20002/`, namespace `Papers.arxiv_2509_20002`)

- `Papers/arxiv_2509_20002/WeakStarAcceptable.lean` (Section 2): `IsAcceptable`,
  `IsWeakStarAcceptable`, `isWeakStarAcceptable_of_isAcceptable_strongDual`, Hilbert characterization, Dvoretzky
  sufficiency, Keith Ball's plank obstruction, `ℓ_∞` finite representability,
  `clusterPt_zero_smul_of_tsum_abs_le`,
  `forall_summable_abs_iff_exists_tsum_abs_le`, and `ℓ₁^* = ℓ_∞`
  characterization.
- `Papers/arxiv_2509_20002/LpAcceptability.lean` (Section 2): Shkarin's coordinate-basis weak-star
  cluster criterion, Shkarin's Gaussian probabilistic obstruction for
  `1 < p < 2`, and `p > 2` separation witnesses.
- `Papers/arxiv_2509_20002/FilterAcceptability.lean` (Section 3): `tendsto_isPositiveSet_tfae`
  and `tendsto_isPositiveSet_free_tfae`, `IsWeakStarFilterAcceptable`, `IsPAdmissible`, universal
  `(F, 1)`-admissibility, complete characterizations on `ℓ₁`, `c₀`-embedded duals, and separable Hilbert
  spaces, and `ℓ_p` bounds for `1 < p < 2`.
- `Papers/arxiv_2509_20002/PartialSumOperators.lean` (Section 4): operator-valued equivalence, remainder acceptability, necessary admissibility bounds, Kadets' `V(U, B)` construction, complete norm realizations on `ℓ₁` and Hilbert
  spaces, and `ℓ_p` realization.
- `Papers/arxiv_2509_20002/SummableAndSlowFilters.lean` (Section 5): summable-filter
  admissibility, dominance by `F^s`, global
  norm-realization TFAE, slow filters with
  power-series witnesses, Pisier-space non-existence of slow-filter bases,
  and general Kadec–Snobar sharpness.

## Formalization Notes

None (verified against `arXiv:2509.20002v1`).
