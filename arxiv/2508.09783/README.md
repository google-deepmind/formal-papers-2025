# Perfect Message Authentication Codes Are Robust to Small Deviations from Uniform Key Distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Boris Ryabko, *Perfect message authentication codes are robust to small deviations from uniform key distributions* (`arXiv:2508.09783v1`). All definitions, lemmas, theorems, and corollaries are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Perfect message authentication codes are robust to small deviations from uniform key distributions*
- **Author(s)**: Boris Ryabko
- **Copyright**: Copyright © 2025 Boris Ryabko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.09783v1 (`arXiv:2508.09783v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules and Mathematical Correspondence

All declarations live in `namespace Papers.arxiv_2508_09783` and are exported through `Papers/arxiv_2508_09783.lean`.

### `Papers/arxiv_2508_09783/Defs.lean`

- **Definition 1 (`main.tex:110-120`)**: `MACSystem` (probabilistic signing with acceptance correctness `MACSystem.map_verify_sign_true`) and `MACSystem.ofDeterministic` (deterministic equality verification).
- **Definition 2 (`main.tex:126-142`)**: `OneTimeAdversary`, `attackGame`, and `advantage`, bridged to upstream `Cslib.Crypto.oneTimeForgeExperiment` (`attackGame_ofDeterministic_eq_oneTimeForgeExperiment`) and `Cslib.Crypto.Protocols.CarterWegman.oneTimeGame` (`attackGame_carterWegman_eq_oneTimeGame`).
- **Section 2.3 (Eq. (1)) and Section 4 (Eq. (12)) (`main.tex:148-173`, `298-300`)**: `Message`, `msgPoly`, `polyHash`, `polySign`, `perfectMAC`, `perfectMACMod` (over `ZMod p`), `fixedLengthMAC` (on `Fin l → F`), and `fixedTopMAC` (literal fixed-top-exponent variant from Eq. (1)).
- **Definition 3 and Eq. (3) (`main.tex:178-184`)**: `statDist` (directly referencing `Cslib.Probability.PMF.instMetricSpace`) with `statDist_eq`.
- **Eq. (4) (`main.tex:190-192`)**: `maxFixedSubsetProb` (fixed-subset maximum) and `maxSubsetProb` (generalized to all `s : ℕ`).

### `Papers/arxiv_2508_09783/StatisticalDistance.lean`

- **Eq. (8) (`main.tex:219-223`)**: `sum_pos_sub_card_div_eq_statDist` and `sum_lt_sub_card_div_eq_neg_statDist`.
- **Achievable range of `Δ(P, U)`**: `exists_statDist_uniform_eq_iff` (`[0, 1 - 1 / |α|]`) and maximizer existence `isGreatest_fixedSubsetProb`, `isGreatest_subsetProb`.
- **Lemma 1 and Eq. (5) (`main.tex:195-204`)**: `lemma1_maxFixedSubsetProb`, `lemma1_maxSubsetProb`, and `maxFixedSubsetProb_eq_maxSubsetProb`.

### `Papers/arxiv_2508_09783/MainTheorem.lean`

- **Almost-Δ-universality**: `isDeltaUniversalHash_polyHash` (via `Cslib.Crypto.PolynomialEvaluation.isDeltaUniversalHash_of_polynomial`) and `carterWegman_polyHash_oneTimeGame_le` (via `Cslib.Crypto.Protocols.CarterWegman.oneTimeGame_le`).
- **Consistent key-pair cardinality (`main.tex:398`)**: `card_consistentKeys_eq` (`|Z_{a, t₀}| = |F|`) and `card_consistentKeys_le`.
- **Theorem 1, Eq. (10), and Eq. (11) (`main.tex:277-292`)**:
  - `theorem1_field_bound_pMax` and `theorem1_field_bound_explicit`: general finite-field versions over any `[Field F] [Fintype F] [DecidableEq F]` (reflecting the remark at `main.tex:172-173`).
  - `theorem1_eq_eps2` (Eq. (10)) and `theorem1_eq_eps3` (Eq. (11)): exact `ZMod p` specializations for prime `p`.
  - `theorem1_fixedLength_eq_eps2`: fixed-length message space `Fin l → ZMod p`.
- **Scaled-deviation corollary (`main.tex:406-410`)**: `corollary_scaled_deviation` for `δ₁ = μ₁ / |Z_p|`, `δ₂ = μ₂ / |Z_p|`.
- **Uniform-key perfect MAC security (Eq. (2), `main.tex:166-168`, `411-412`)**: `uniform_perfectMAC_advantage_le`.
- **Non-vacuity witness**: `theorem1_nonvacuity_witness` on `ZMod 11`, `l = 2`, with `δ₁ = δ₂ = 1 / 11`, positive adversary advantage, and sub-unit Theorem 1 bound `8 / 11 < 1`.

## Upstream Libraries Reused

- `Cslib.Probability.StatisticalDistance` (`Cslib.Probability.PMF.instMetricSpace`, `dist_eq`)
- `Cslib.Probability.PMF` (`PMF.uniformOfFintype`, `uniformOfFintype_apply`, `uniformOfFintype_prod`)
- `CslibFrontier.Probability.StatisticalDistance` (`dist_eq_sum_filter_lt`)
- `CslibFrontier.Crypto.Game.Forgery` (`Cslib.Crypto.oneTimeForgeExperiment`, `freshPair`)
- `CslibFrontier.Crypto.Protocols.MAC.CarterWegman` (`sign`, `OneTimeForger`, `oneTimeGame`, `oneTimeStrongGame_eq_oneTimeGame`, `oneTimeGame_le`)
- `CslibFrontier.Crypto.Protocols.MAC.PolynomialEvaluation` (`isDeltaUniversalHash_of_polynomial`)

## Formalization Notes

### Leading exponent in Eq. (1) vs. Eq. (12) (`arXiv:2508.09783v1`)

In Section 2.3 (`main.tex:154-158`), Eq. (1) writes the polynomial MAC on a message `m = (a₁, …, a_ν)` of length `ν ≤ l` with a fixed leading exponent `l + 1`:
$$S((k_1, k_2), m) = (k_1^{l+1} + a_1 k_1^\nu + a_2 k_1^{\nu-1} + \dots + a_\nu k_1) + k_2.$$
In Section 4 (`main.tex:298-300`), Eq. (12) (in the proof of Theorem 1) writes the leading term with the message-length exponent `ν + 1` (matching the standard Boneh–Shoup polynomial MAC construction):
$$f(a, k_1) = k_1^{\nu+1} + k_1 (a_1 k_1^{\nu-1} + a_2 k_1^{\nu-2} + \dots + a_\nu), \qquad g(a, k_1, k_2) = f(a, k_1) + k_2.$$

- When messages are restricted to fixed length `ν = l` (`Fin l → ZMod p`), Eq. (1) and Eq. (12) coincide identically (`Papers.arxiv_2508_09783.fixedTopPolySign_ofFixed_eq_polySign`), and Theorem 1 holds (`Papers.arxiv_2508_09783.theorem1_fixedLength_eq_eps2`).
- For variable-length messages (`1 ≤ ν ≤ l`, `l ≥ 2`), the literal fixed exponent `k₁^(l+1)` in Eq. (1) allows distinct zero messages of different lengths—such as `a = (0)` (`ν = 1`) and `b = (0, 0)` (`ν = 2`)—to collide for every key `(k₁, k₂)`. This gives an explicit adversary advantage of `1`, exceeding `(l + 1) / |Z_p|` (Eq. (2)) even under uniform keys. This discrepancy is witnessed by the compiling theorem `Papers.arxiv_2508_09783.counterexample_fixedTopExp_variableLength` (on `ZMod 5`, `l = 2`, uniform keys, advantage `1 > 3 / 5`), proved under standard Lean axioms.
- Using the length-dependent leading term `k₁^(ν+1)` from Eq. (12) restores injectivity across all variable-length messages `ν ≤ l` and yields Theorem 1 (Eq. (10) and Eq. (11)) and Eq. (2) unconditionally (`Papers.arxiv_2508_09783.theorem1_eq_eps2`, `theorem1_eq_eps3`, `uniform_perfectMAC_advantage_le`).
