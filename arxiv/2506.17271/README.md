# Formalization of `arxiv-2506.17271`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Antoine Lhomme, Nicolas Catusse, and Nadia Brauner,
*On the convergence of computational methods for the online bin stretching problem*
(`arXiv:2506.17271`).

## Scope

All compiled definitions, constructions, lemmas, theorems, and corollaries in
`sourcev2.tex` are formalized completely inside
`namespace Papers.arxiv_2506_17271` using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems are used.
The prose-only conclusion (Section 3) and the numerical remark following Theorem 2.4
do not introduce additional theorem statements.

## Module Structure

- [`Papers/arxiv_2506_17271.lean`](Papers/arxiv_2506_17271/): top-level export module.
- [`Papers/arxiv_2506_17271/Defs.lean`](Papers/arxiv_2506_17271/Defs.lean): offline bin packing predicate
  (`FitsInBins`), online bin stretching (`ValidInput`, `OnlineAlgorithm`, `stretchingFactor`,
  `optStretchingFactor`), lower bound game (`ValidLBInput`, `LBAlgorithm`, `lbValue`),
  upper bound game (`ValidUBPlay`, `UBAlgorithm`, `ubValue`), and scaling parameters
  (`scaledBase`, `scaledGranularity`, `ceilScaledGranularity`).
- [`Papers/arxiv_2506_17271/GameBounds.lean`](Papers/arxiv_2506_17271/GameBounds.lean): basic bounds
  (`1 ≤ v* ≤ m`), soundness of the lower and upper bound games (`ℓ_g ≤ v* ≤ u_g`),
  and the explicit `4 / 3` adversarial lower bound for `2` bins at granularity `3`
  (Figure 2).
- [`Papers/arxiv_2506_17271/RepackingLemma.lean`](Papers/arxiv_2506_17271/RepackingLemma.lean): Lemma 2.2
  (`repacking_lemma`) and its corollaries for `scaledGranularity` and integer bin capacities.
- [`Papers/arxiv_2506_17271/Simulation.lean`](Papers/arxiv_2506_17271/Simulation.lean): inductive construction of the
  simulated upper-bound-game strategy (`simulatedUBAlg`), memory sequences (`simMemoryOrig`,
  `simMemory`), load-gap vector (`simDelta`), Equation (1) (`simDelta_bounds`),
  well-definedness of the simulated memory (`simMemory_validInput`, `simMemory_validLBInput`),
  and per-play load comparison (`ubPlayScoreNat_simulated_le`).
- [`Papers/arxiv_2506_17271/Convergence.lean`](Papers/arxiv_2506_17271/Convergence.lean): Equation (2)
  (`ubAlgStretchingFactor_simulated_le`), Equation (3) (`ubValue_bounds`), Theorem 2.1
  (`ubValue_tendsto`), Corollary 2.3 (`optStretchingFactor_ge_of_ubValue`), and Theorem 2.4
  (`lbValue_bounds_of_ge`, `lbValue_bounds`, `lbValue_tendsto`,
  `lbValue_ceilScaledGranularity_tendsto`).

## Paper-to-Lean Correspondence

| Paper reference (`sourcev2.tex`) | Lean declaration (`Papers.arxiv_2506_17271.*`) |
| --- | --- |
| Section 1, Fig. 2 (4/3 lower bound for 2 bins) | `four_thirds_le_lbValue_two_three`, `four_thirds_le_optStretchingFactor_two` |
| Section 1.1 (`ℓ_g ≤ v*`) | `lbValue_le_optStretchingFactor` |
| Section 1.2 (`v* ≤ u_g`) | `optStretchingFactor_le_ubValue` |
| Section 2, Eq. (1) (`-m √g - 1 ≤ δ_{i,j} ≤ √g`) | `simDelta_bounds`, `simDelta_eq_sub` |
| Section 2, Eq. (2) (`r(A^g) ≤ (r(A) g' + m √g + 2) / g`) | `ubAlgStretchingFactor_simulated_le` |
| Section 2, Eq. (3) (`v* ≤ u_g ≤ (v* g' + m √g + 2) / g`) | `ubValue_bounds` |
| Theorem 2.1 (`lim_{g → ∞} u_g = v*`) | `ubValue_tendsto` |
| Lemma 2.2 (repacking incremented items into `h + √h`) | `repacking_lemma`, `repacking_to_scaledGranularity`, `repacking_to_nat_bins` |
| Corollary 2.3 (`v* ≥ (u_g - (m √g + 2) / g) * (g / g')`) | `optStretchingFactor_ge_of_ubValue` |
| Theorem 2.4 (`ℓ_{g'} ≤ v* ≤ (ℓ_{g'} + (m √g + 2) / g') * (g' / g)` and `ℓ_G → v*`) | `lbValue_bounds_of_ge`, `lbValue_bounds`, `lbValue_tendsto`, `lbValue_ceilScaledGranularity_tendsto` |

## Source & Attribution

- **Title**: *On the convergence of computational methods for the online bin stretching problem*
- **Author(s)**: Antoine Lhomme, Nicolas Catusse, Nadia Brauner
- **Copyright**: Copyright © 2025 Antoine Lhomme, Nicolas Catusse, Nadia Brauner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.17271 (`arXiv:2506.17271v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source paper: Antoine Lhomme, Nicolas Catusse, Nadia Brauner, *On the convergence of computational methods for the online bin stretching problem* (`arXiv:2506.17271`, `sourcev2.tex`).
