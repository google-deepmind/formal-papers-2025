# A New Lower Bound for Multi-Color Discrepancy with Applications to Fair Division (`arXiv:2502.10516`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all definitions, lemmas, claims, and
theorems from Ioannis Caragiannis, Kasper Green Larsen, and Sudarshan Shyam, *"A new lower bound
for multi-color discrepancy with applications to fair division"* (`arXiv:2502.10516`), proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *A new lower bound for multi-color discrepancy with applications to fair division*
- **Author(s)**: Ioannis Caragiannis, Kasper Green Larsen, Sudarshan Shyam
- **Copyright**: Copyright © 2025 Ioannis Caragiannis, Kasper Green Larsen, Sudarshan Shyam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10516 (`arXiv:2502.10516v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

- Indivisible-goods allocations and additive valuations:
  `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` and
  `Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation`
  (`CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`).
- Binomial distribution and Stirling bounds:
  `ProbabilityTheory.binomial` (`Mathlib.Probability.Distributions.Binomial`) and
  `Stirling.le_factorial_stirling` / `Stirling.stirlingSeq'_antitone`
  (`Mathlib.Analysis.SpecialFunctions.Stirling`).
- Finite uniform probability spaces:
  `Cslib.Probability.PMF.uniformOfFintype`, `toOuterMeasure_uniformOfFintype_toReal`, and
  `toOuterMeasure_toReal_add_compl` (`CslibFrontier.Probability.PMF.{Uniform,Event}`).
- Convexity and Jensen's inequality:
  `convexOn_of_deriv2_nonneg'` (`Mathlib.Analysis.Convex.Deriv`) and
  `ConvexOn.map_sum_le` (`Mathlib.Analysis.Convex.Jensen`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2502_10516/Defs.lean) | Section 2 definitions (`IsCD`, `cd`, `IsEF`, `ef`, `IsPROP`, `prop`, `SetSystem`, `HasDiscrepancy`, `disc`) and the reduction `DISC(n, k) ≤ CD(n, k)` (`disc_le_cd`) |
| [ReverseChernoff.lean](Papers/arxiv_2502_10516/ReverseChernoff.lean) | Lemma 1 (`lem:reverse-Chernoff`) proved unconditionally via Stirling's bounds, plus uniform Boolean product-space independence helpers |
| [Discrepancy.lean](Papers/arxiv_2502_10516/Discrepancy.lean) | Section 3: Lemma 2 (`lem:badcoloring`), parameter Claim, Lemma 3 (`lemma:actualbound`), Theorem 1 (`thm:discr`), and Theorem 2 (`thm:cd`) |
| [EnvyFree.lean](Papers/arxiv_2502_10516/EnvyFree.lean) | Section 4.1: shared group leader-follower random valuation construction, parameter Claim (`claim:use-reverse-Chernoff`), Lemma 4 (`lem:ef-bound`), and Theorem 3 (`thm:ef`) |
| [Proportionality.lean](Papers/arxiv_2502_10516/Proportionality.lean) | Sections 4.2 and 4.3: parameter Claims, Lemma 5 (`lem:prop-bound`), Theorem 4 (`thm:prop`), Lemma 6 (`lem:propnew-bound`), convexity/Jensen bound, and Theorem 5 (`thm:propnew`) |
| [Witnesses.lean](Papers/arxiv_2502_10516/Witnesses.lean) | Non-degenerate definition sharpness benchmarks and joint-hypothesis non-vacuity witnesses for Lemma 1 and Theorems 1–5 |

## Correspondence with `main.tex`

| Source item (`main.tex` lines) | Lean declaration (`Papers.arxiv_2502_10516.*`) |
| :--- | :--- |
| Definition 1: consensus `1/k`-division up to `d` items (`L230-232`) | `IsCD` |
| Definition 2: `CD(n, k)` (`L236-238`) | `cd` |
| Definition 3: envy-freeness up to `d` items (`L242-244`) | `IsEF` |
| Definition 4: proportionality up to `d` items (`L246-248`) | `IsPROP` |
| Definition 5: `EF(n₁, ..., nₖ)` and `PROP(n₁, ..., nₖ)` (`L252-254`) | `ef`, `prop` |
| Definition 6: multi-color discrepancy (`L258-261`) | `SetSystem`, `HasDiscrepancy` |
| Definition 7: `DISC(n, k)` (`L264-266`) | `disc` |
| Lemma 1: Reverse Chernoff bound (`lem:reverse-Chernoff`, `L287-296`) | `reverseChernoff_le`, `reverseChernoff_ge`, `reverseChernoff_le_of_hasLaw`, `reverseChernoff_ge_of_hasLaw` |
| Theorem 1: multi-color discrepancy lower bound (`thm:discr`, `L302-305`) | `thm_discr`, `exists_setSystem_discrepancy_gt`, `disc_lower_bound` |
| Lemma 2: bad coloring criterion (`lem:badcoloring`, `L336-351`) | `badcoloring_discrepancy_gt` |
| Claim: reverse Chernoff parameters (`L383-389`) | `discr_reverseChernoff_params` |
| Lemma 3: single-event probability bound (`lemma:actualbound`, `L355-401`) | `discr_compl_event_prob_lt` |
| Theorem 2: `CDd` lower bound (`thm:cd`, `L432-434`) | `thm_cd`, `cd_lower_bound` (via `IsCD.hasDiscrepancy_of_toBinaryValuation`, `disc_le_cd`) |
| Theorem 3: `EFd` lower bound (`thm:ef`, `L441-443`) | `thm_ef`, `exists_val_no_ef`, `ef_lower_bound` |
| Claim: `EF` reverse Chernoff parameters (`claim:use-reverse-Chernoff`, `L504-510`) | `ef_reverseChernoff_params` |
| Lemma 4: `EF` agent probability bound (`lem:ef-bound`, `L479-532`) | `ef_event_prob_lt` |
| Theorem 4: `PROPd` lower bound (`thm:prop`, `L445-447`) | `thm_prop`, `exists_val_no_prop`, `prop_lower_bound` |
| Claim: `PROP` reverse Chernoff parameters (`L583-589`) | `prop_reverseChernoff_params` |
| Lemma 5: `PROP` agent probability bound (`lem:prop-bound`, `L555-628`) | `prop_event_prob_le`, `prop_event_prob_lt` |
| Theorem 5: group-minimum `PROPd` lower bound (`thm:propnew`, `L449-451`) | `thm_propnew`, `exists_val_no_propnew`, `propnew_lower_bound` |
| Claim: group-minimum `PROP` reverse Chernoff parameters (`L681-697`) | `propnew_reverseChernoff_params` |
| Lemma 6: group-minimum `PROP` probability bound (`lem:propnew-bound`, `L657-726`) | `propnew_event_prob_lt` |
| Convexity and Jensen inequality (`L738-741`) | `convexOn_exp_neg_mul_three_add_sq`, `sum_exp_propnewZeta_ge` |

## Conventions

- In `IsCD`, `IsEF`, and `IsPROP`, the cardinality threshold `d : ℝ` (`(B.card : ℝ) ≤ d`) matches
  the paper's real-valued thresholds `d = √(m / k)` and `d = √(m / k³)`, while the extremal
  functions `cd`, `ef`, `prop` take the infimum over integer thresholds `d₀ : ℕ` (embedded in
  `ℝ≥0∞` so empty sets map to `⊤` rather than a totalized `0`), and `disc` takes the infimum over
  nonnegative real thresholds `d₀ : ℝ≥0`.
- Definition 6 (`main.tex:260`) writes `| |χ⁻¹(h)| - |S_i| / k | ≤ d` omitting `∩ S_i` in the
  display, whereas the surrounding text (`main.tex:210, 320, 328, 332, 341`) uses
  `| |χ⁻¹(h) ∩ S_i| - |S_i| / k | ≤ d`; `HasDiscrepancy` formalizes the intended intersection
  definition.
