# On Tradeoffs in Learning-Augmented Algorithms (`arXiv:2501.12770`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all theoretical definitions, algorithms, lemmas, propositions, theorems,
and corollaries in Sections 1–4 of Ziyad Benomar and Vianney Perchet,
*On Tradeoffs in Learning-Augmented Algorithms* (`arXiv:2501.12770v1`), verified unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Section 5 of the paper reports empirical Monte Carlo simulations and plots, which are outside the
scope of deductive formalization.

## Source & Attribution

- **Title**: *On Tradeoffs in Learning-Augmented Algorithms*
- **Author(s)**: Ziyad Benomar, Vianney Perchet
- **Copyright**: Copyright © 2025 Ziyad Benomar, Vianney Perchet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12770v1 (`arXiv:2501.12770v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2501_12770` and are re-exported from
`Papers/arxiv_2501_12770.lean`:

- **`Papers/arxiv_2501_12770/Defs.lean`** — Section 1 definitions of consistency, robustness, and
  brittleness (`minConsistency`, `minRobustness`, `IsBrittle`, `maxConsistency`, `maxRobustness`,
  `IsBrittleMax`).
- **`Papers/arxiv_2501_12770/LineSearch.lean`** — Section 2.1 alternating-ray operational line
  search model (`LineSearchStrategy`, `LineSearchStrategy.cost`), Pareto-optimal algorithm
  `A^{LS}_b` (`paretoLineSearchStrategy`, `paretoLineSearchCost`), consistency and global
  robustness, Lemma 2.1 (exact identity, two-sided bound, sharp `O(1 / x)` repair, and disproof of
  literal `o(1 / x)`), and Proposition 2.2 (`paretoLineSearch_brittle`, `paretoLineSearch_isBrittle`).
- **`Papers/arxiv_2501_12770/LineSearchSmooth.lean`** — Section 2.2 Pareto tail-distribution
  calculus via layer-cake integration, Theorem 2.3 (`smoothLineSearch_theorem`, plus branchwise
  theorems `smoothLineSearch_robustness`, `smoothLineSearch_smoothness_ge`,
  `smoothLineSearch_smoothness_lt`), and concrete probability-space witness
  `smoothLineSearch_nonvacuous`.
- **`Papers/arxiv_2501_12770/OneMaxSearch.lean`** — Section 3 One-Max Search operational threshold
  model (`listMax`, `selectFirstGe`, `IsValidPriceSeq`), unique tradeoff `(c(λ), r(λ))`
  (`omCon`, `omRob`, `omCon_omRob_eq`, `omCon_omRob_unique`), deterministic algorithm `A^{OM}_λ`
  (`omAlg`, consistency, robustness), Lemmas 3.1–3.2, Proposition 3.3 (`omAlg_brittle`,
  `omAlg_isBrittleMax`), randomized algorithm `A^{OM}_{λ, ρ}` (`omRandAlg`) over `U ~ U[0, 1]`
  using `MeasureTheory.pdf.IsUniform`, Theorem 3.4 (`smoothOneMaxSearch_theorem`), Lemmas 3.5–3.6
  (`omRandAlg_consistency_smoothness`, `omRandAlg_robustness`), and concrete witness
  `smoothOneMaxSearch_nonvacuous`.
- **`Papers/arxiv_2501_12770/SkiRental.lean`** — Section 4 continuous ski-rental operational model
  (`skiRentalCost`, `skiRentalOpt`), Algorithm 1 (`skiRentalBuyTime`, `skiRentalAlg`), Theorem 4.1
  (`skiRental_smoothness_theorem`), Theorem 4.2 (`skiRental_avg_theorem`), Corollary 4.2.1
  (`skiRentalOptLambda`, `skiRental_avg_corollary`, `skiRental_avg_half_lt_two`), and concrete
  witness `skiRental_avg_nonvacuous`.

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2501_12770.*`) |
| :--- | :--- |
| Definition 1.1 (`def:brittle`, L133–138) | `IsBrittle`, `IsBrittleMax` |
| Section 2 Pareto algorithm `A^{LS}_b` (L181–188) | `LineSearchStrategy`, `paretoLineSearchStrategy`, `paretoLineSearchCost`, `paretoLineSearchCost_consistency`, `paretoLineSearchCost_robustness` |
| Lemma 2.1 (`lem:wc-po-os`, L193–227) | `lineSearchShift_bounds`, `paretoLineSearchCost_pos_eq`, `paretoLineSearchCost_bounds`, `paretoLineSearchCost_residual_isBigO`, `paretoLineSearchCost_residual_not_isLittleO` |
| Proposition 2.2 (`prop:AOS-brittle`, L231–250) | `paretoLineSearch_brittle`, `paretoLineSearch_isBrittle` |
| Theorem 2.3 (`thm:smooth-LS`, L256–351) | `smoothLineSearch_theorem`, `smoothLineSearch_robustness`, `smoothLineSearch_smoothness_ge`, `smoothLineSearch_smoothness_lt` |
| Section 3 system `(c(λ), r(λ))` (L378–392) | `omRob`, `omCon`, `omCon_omRob_eq`, `omCon_omRob_unique`, `omAlg`, `omAlg_consistency`, `omAlg_robustness` |
| Lemma 3.1 (`lem:OM-case1-smooth`, L401–428) | `omAlg_smooth_case1` |
| Lemma 3.2 (`lem:OM-case2-smooth`, L432–515) | `omAlg_smooth_case2` |
| Proposition 3.3 (`prop:OM-brittle`, L524–546) | `omAlg_brittle`, `omAlg_isBrittleMax` |
| Theorem 3.4 (`thm:smooth-OM`, L568–584) | `smoothOneMaxSearch_theorem` |
| Lemma 3.5 (`lem:RAOM-con`, L595–687) | `omRandAlg_consistency_smoothness` |
| Lemma 3.6 (`lem:RAOM-rob`, L690–736) | `omRandAlg_robustness` |
| Algorithm 1 (`algo:ski`, L755–764) | `skiRentalCost`, `skiRentalBuyTime`, `skiRentalAlg` |
| Theorem 4.1 (`thm:sr-smoothness`, L769–843) | `skiRental_smoothness_theorem`, `skiRentalAlg_robustness`, `skiRentalAlg_smoothness` |
| Theorem 4.2 (`thm:sr-avg`, L849–901) | `skiRental_avg_theorem` |
| Corollary 4.2.1 (`cor:sr-avg`, L904–950) | `skiRentalOptLambda`, `skiRentalOptLambda_mem_Icc`, `skiRental_avg_corollary`, `skiRental_avg_half_lt_two` |

## Formalization Notes

1. **Lemma 2.1 (`main.tex:193-199`, `arXiv:2501.12770v1`) — `O(1 / x)` vs. `o(1 / x)` residual**:
   The statement in `main.tex:197` writes
   `A^{LS}_b(x, y) / x = 1 + (2b^2 / (b - 1)) * b^{2(j - 1)} * (y / x) - o(1 / x)`,
   whereas the proof (`main.tex:219, 223-225`) derives the exact identity
   `A^{LS}_b(x, y) / x = 1 + (2b^2 / (b - 1)) * (b^{2(j - 1)} * (y / x) - 1 / (γ_y * b^2 * x))`
   and the two-sided bound with subtracted residual `2 / ((b - 1) * γ_y * x) ≤ 2 / ((b - 1) * x)`.
   Because `1 ≤ γ_y < b` whenever `|y| ≥ 1` (and in particular `γ_1 = 1` for constant `y = 1`),
   the subtracted residual is bounded below by `2 / ((b - 1) * b * x)`, so it is `Θ(1 / x)`
   (specifically `O(1 / x)` and `o(1)`), rather than `o(1 / x)` as `x → ∞`.
   We formalize the exact identity (`Papers.arxiv_2501_12770.paretoLineSearchCost_pos_eq`),
   the two-sided bound (`Papers.arxiv_2501_12770.paretoLineSearchCost_bounds`),
   the sharp `O(1 / x)` statement (`Papers.arxiv_2501_12770.paretoLineSearchCost_residual_isBigO`),
   and a disproof of the literal `o(1 / x)` bound
   (`Papers.arxiv_2501_12770.paretoLineSearchCost_residual_not_isLittleO` together with the
   concrete instance `Papers.arxiv_2501_12770.paretoLineSearchCost_residual_not_isLittleO_witness`
   at `b = 2, y ≡ 1`). All downstream results (Proposition 2.2 and Theorem 2.3) depend only on the
   proved two-sided bound and hold in full.

2. **Clarified boundary domains for division parameters (`ρ > 0`, `λ > 0`)**:
   In real-valued Lean statements where `x / 0 = 0` by totalization, formulas dividing by `ρ`
   (`4(b + 1) / ρ` in Theorem 2.3's `y < x` branch, `(1 - e^{-ρ}) / ρ` and `(c - r) / ρ` in
   Theorem 3.4 and Lemmas 3.5–3.6, `1 + λ / ρ` in Theorem 4.1) or by `λ` (`c / λ` in Lemma 3.2 and
   Theorem 3.4, `1 / λ` in Theorems 4.1–4.2) are stated with the corresponding strict positivity
   hypothesis (`0 < ρ`, `0 < λ`). Boundary cases where no division by zero occurs are proved
   separately at full generality: `ρ = 0` in `smoothLineSearch_robustness`,
   `smoothLineSearch_smoothness_ge`, `omAlg_robustness`, `omAlg_consistency`, `omAlg_brittle`,
   `skiRentalAlg_robustness`, `skiRental_avg_theorem`, and `Q = 1` (`λ* = 0`) in
   `skiRental_avg_corollary`.
