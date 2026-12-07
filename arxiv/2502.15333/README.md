# Improved Sublinear-time Moment Estimation using Weighted Sampling (`arXiv:2502.15333`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Improved Sublinear-time Moment Estimation using Weighted Sampling* by Anup
Bhattacharya and Pinki Pradhan (`arXiv:2502.15333v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Improved Sublinear-time Moment Estimation using Weighted Sampling*
- **Author(s)**: Anup Bhattacharya, Pinki Pradhan
- **Copyright**: Copyright © 2025 Anup Bhattacharya, Pinki Pradhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15333 (`arXiv:2502.15333v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This package formalizes all sound definitions, preliminaries, upper bounds, and valid lower bounds
of `arXiv:2502.15333` on `Cslib.ProbOracleComp` proportional and hybrid sampling oracles, together
with a self-contained proof of the `O((√n / ε) · ln (1 / δ))` proportional-sampling sum estimator
of Beretta and Tětek (SODA 2022, `[BT2022]`).

During formalization, two main lower-bound theorems of `arXiv:2502.15333`—**Theorem 1.2 / Theorem
4.1** (proportional sampling lower bound `Ω(n^(1 - 1/t) · ln (1 / δ) / ε²)` for `t > 1`) and
**Theorem 1.7 / Theorem 5.1** (hybrid sampling lower bound `Ω(n^(1 - 1/t) · ln (1 / δ) / ε²)` for
`t > 1`)—were found to be false as stated. Both are formally refuted under standard Lean axioms in
`Papers/arxiv_2502_15333/Refutations.lean` by constructing an explicit four-stage heavy-light
proportional-sampling estimator achieving
`O((√n / ε) · ln (1 / δ) + (n^(1 - 1/t) / ε^(2/t)) · (ln (1 / δ) + ln (1 / ε)))` queries for all
`t > 1`, which strictly improves on `Ω(n^(1 - 1/t) · ln (1 / δ) / ε²)` (uniformly over all
`n ≥ 1` whenever `t ≥ 2`).

## Formalization Notes

1. **Theorems 1.2 / 4.1 (`main.tex:152, 291`) and Theorems 1.7 / 5.1 (`main.tex:198, 347`, `arXiv:2502.15333`)**:
   In the Section 4 lower-bound construction (`main.tex:305-308`, `main.tex:307`), the count of weight-`d₂` elements
   is set to `n₂ = n · ε^((2t - 1)/(t - 1)) / (n + ε^((2t - 1)/(t - 1)))`. Because
   `(2t - 1)/(t - 1) > 2 > 0` for all `t > 1` and `ε ∈ (0, 1)`, this parameter satisfies
   `0 < n₂ < 1` (`Papers.arxiv_2502_15333.paper_lower_bound_n2_lt_one`) and cannot be realized as
   a positive integer count of elements. Furthermore, the claimed
   `Ω(n^(1 - 1/t) · ln (1 / δ) / ε²)` lower bound cannot be recovered by any valid integer
   construction in the proportional-sampling model (which returns sampled element identities
   together with their weights, as required by Algorithm 1 and its `[BT2022]` sum-estimation
   subroutine): the heavy-light estimator `Papers.arxiv_2502_15333.heavyLightMomentEstimator`
   splits elements at threshold `τ = ε^(2/t) · ŝ^(1/t)`, collects every heavy element
   (`w(a) ≥ τ`) exactly via coupon collection in `O((n^(1 - 1/t) / ε^(2/t)) · ln (1 / (ε² δ)))`
   samples, and estimates the truncated light contribution (`w(a) < τ`) via median-of-means in
   `O((n^(1 - 1/t) / ε^(2/t)) · ln (1 / δ))` samples. Combined with `O((√n / ε) · ln (1 / δ))`
   samples for `W̃`, this yields `o(n^(1 - 1/t) · ln (1 / δ) / ε²)` proportional (and hence also
   hybrid) samples, formally negating both Theorem 1.2 / 4.1
   (`Papers.arxiv_2502_15333.refute_theorem_lower_proportional_t_ge_two`, uniform over all `n ≥ max (N₀ ε) 1` for every `t ≥ 2`, and
   `Papers.arxiv_2502_15333.refute_theorem_lower_proportional`, for all `t > 1`) and Theorem 1.7 / 5.1
   (`Papers.arxiv_2502_15333.refute_theorem_lower_hybrid_t_ge_two`, uniform over all `n ≥ max (N₀ ε) 1` for every `t ≥ 2`, and
   `Papers.arxiv_2502_15333.refute_theorem_lower_hybrid`, for all `t > 1`), alongside the unconditional
   standing-hypothesis non-vacuity witness
   `Papers.arxiv_2502_15333.nonvacuity_standing_hypotheses`.
   Downstream results not formalized (depend on Theorem 1.2 / Theorem 4.1): the prose tightness claim `Θ(n^(1 - 1/t) · ln (1 / δ) / ε²)` for `t ≥ 2` (`main.tex:110, 150, 170`).
   Downstream results not formalized (depend on Theorem 1.7 / Theorem 5.1): None.
2. **Valid integer construction for Theorem 1.6 / Theorem 6.2 (`main.tex:191, 374, 380-381`, `arXiv:2502.15333`)**:
   The Section 6 proof (`main.tex:380-381`) likewise sets
   `n₂ = n · (3ε)^((2t - 1)/(t - 1)) / (n + (3ε)^((2t - 1)/(t - 1)))`, which satisfies
   `0 < n₂ < 1` for `ε ∈ (0, 1/3)` (`Papers.arxiv_2502_15333.paper_char_lower_n2_lt_one`).
   However, the theorem statement `Ω(ρ · ln (1 / δ) / ε)` itself is true. We prove it cleanly in
   `Papers.arxiv_2502_15333.theorem_char_lower` (and `theorem_char_lower_all_rho`) using valid
   integer counts `n₁ = ⌊ρ^(t/(t - 1)) / (2ε)⌋` of weight-`1` elements and `5` vs `1` elements of
   weight `d₂ = (2ε · n₁)^(1/t)` (plus `4` zero-weight elements in the second instance), which
   realizes moment densities in `[ρ / 8, ρ]` and yields `Ω(ρ · ln (1 / δ) / ε)` via the adaptive
   likelihood-ratio lemma `Papers.arxiv_2502_15333.propSample_subset_lower_bound`.
3. **Disjoint `(1 ± ε)` intervals in Theorem 1.4 / Theorem 7.2 (`main.tex:160, 432-435`, `arXiv:2502.15333`)**:
   In `main.tex:433`, the second instance uses light weights `ε^(1/t) / (n - 1)`, which gives a
   factor `1 + ε` between the two moments; for strict disjointness of the `(1 ± ε)` approximation
   intervals `[(1 - ε) S_t^{(1)}, (1 + ε) S_t^{(1)}]` and
   `[(1 - ε) S_t^{(2)}, (1 + ε) S_t^{(2)}]` across all `ε ∈ (0, 1)`, our formalization uses the
   rescaled constant `c = 3ε / (1 - ε)` (`Papers.arxiv_2502_15333.theorem_lower_t_le_half`,
   `theorem_lower_t_le_half_uniform`). Note also that `ε ∈ (0, 1)` (from Definition 1.1) is
   necessary since for `ε ≥ 1` outputting `0` always satisfies `(1 - ε) S_t ≤ 0 ≤ (1 + ε) S_t`.
4. **Sum estimation subroutine (`[BT2022]`) and `ln (1 / δ)` domain**:
   Step 2 of Algorithm 1 (`main.tex:226`) invokes Beretta and Tětek's `O((√n / ε) · ln (2 / δ))`
   proportional-sampling sum estimator. We give a complete self-contained proof in
   `Papers.arxiv_2502_15333.sumEstimator` using the pairwise-uncorrelated collision statistic
   `∑_{i < j} 1[a_i = a_j] / w(a_i)`. All upper bounds are stated with `ln (2 / δ)` for every
   `δ ∈ (0, 1)` (matching Algorithm 1's `log (2 / δ)` at `main.tex:226-227`) as well as with
   `ln (1 / δ)` for `δ ∈ (0, 1/2]`.

## Module Structure and Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2502_15333`) | Status |
| :--- | :--- | :--- |
| Def. 1.1 (`L129`): `(ε, δ)`-Moment Estimation | `totalWeight`, `moment`, `propSamplePMF`, `evalProp`, `IsMomentEstimator`, `IsMomentEstimatorOn`, `IsHybridMomentEstimator` (`Defs.lean`) | Formalized |
| Moment-density `ρ` (`L181, L354`) | `momentDensity`, `momentDensity_eq_max_mul`, `one_le_momentDensity`, `momentDensity_le_rpow` (`Defs.lean`, `Prelims.lean`) | Formalized |
| Fact 1 (`L209`): `ℓ_p` norm inequalities | `lpNormC`, `fact_norms` (`Prelims.lean`) | Formalized |
| Lemma 2.1 (`L211`): Chernoff lower tail | `chernoff_lower_tail` (`Prelims.lean`) | Formalized |
| `[BT2022]` Sum Estimation (`L226`) | `sumEstimator`, `sumEstimator_fail_le`, `sumEstimator_isQueryBounded`, `sumEstimator_query_le` (`Prelims.lean`) | Formalized |
| Algorithm 1 (`L221-238`) | `momentEstimatorAlg`, `momentEstimatorAlg_fail_le`, `momentEstimatorAlg_isQueryBounded` (`UpperBounds.lean`) | Formalized |
| Claim 3.1 (`L242`), Eq. (1) (`L247-253`), Claim 3.2 (`L260`) | `claim_prob`, `eqn_upper_sample`, `claim_variance_bound` (`UpperBounds.lean`) | Formalized |
| Thm. 1.1 & Thm. 3.1 (`L148, L150, L219`): upper bound `t > 1` | `theorem_upper_t_gt_one`, `theorem_upper_t_gt_one_log_inv`, `theorem_upper_t_ge_two` (`UpperBounds.lean`) | Formalized |
| Thm. 1.5 & Thm. 6.1 (`L187, L358`): upper bound via `ρ` | `theorem_char_upper`, `theorem_char_upper_log_inv` (`UpperBounds.lean`) | Formalized |
| Thm. 1.3 & Thm. 7.1 (`L156, L425, L427`): upper bound `1/2 < t < 1` | `theorem_upper_half_to_one_const`, `theorem_upper_half_to_one`, `theorem_upper_half_to_one_log_inv` (`UpperBounds.lean`) | Formalized |
| Thm. 1.4 & Thm. 7.2 (`L160, L432`): lower bound `0 < t ≤ 1/2` | `theorem_lower_t_le_half`, `theorem_lower_t_le_half_uniform` (`LowerBounds.lean`) | Formalized |
| Thm. 1.6 & Thm. 6.2 (`L191, L374`): lower bound via `ρ` | `theorem_char_lower`, `theorem_char_lower_all_rho`, `paper_char_lower_n2_lt_one` (`LowerBounds.lean`) | Formalized (integer repair) |
| Thm. 1.2 & Thm. 4.1 (`L152, L291`): lower bound `t > 1` (proportional) | `refute_theorem_lower_proportional_t_ge_two`, `refute_theorem_lower_proportional`, `paper_lower_bound_n2_lt_one` (`Refutations.lean`) | Refuted |
| Thm. 1.7 & Thm. 5.1 (`L198, L347`): lower bound `t > 1` (hybrid) | `refute_theorem_lower_hybrid_t_ge_two`, `refute_theorem_lower_hybrid` (`Refutations.lean`) | Refuted |
| Non-vacuity witness | `nonvacuity_standing_hypotheses` (`Refutations.lean`) | Verified |
