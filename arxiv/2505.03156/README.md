# Formalization of *Soft Best-of-n Sampling for Model Alignment* (`arXiv:2505.03156v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, upper bounds, variational characterization, asymptotic limits, and additive-reward results of Claudio Mayrink Verdun, Alex Oesterling, Himabindu Lakkaraju, and Flavio P. Calmon, *"Soft Best-of-n Sampling for Model Alignment"* (`arXiv:2505.03156v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

**Important scope and refutation notice**: Theorem 2 (`guarantees.tex:54-60`, `appendix.tex:289-380`, `arXiv:2505.03156v1`) does not hold as stated because `TV(P^*_λ ‖ P_{n,λ}) = O(1/n)` and `KL(P^*_λ ‖ P_{n,λ}) = O(1/n^2)` universally over every finite alphabet. Accordingly, `Papers.arxiv_2505_03156.thm_KL_lowerbound_disproof` and `Papers.arxiv_2505_03156.thm_KL_lowerbound_witness_disproof` formally disprove Theorem 2 under standard Lean axioms (paired with the standing-hypothesis non-vacuity witness `Papers.arxiv_2505_03156.non_vacuity_tilted_softBon`), the dependent converse-tightness prose assertion in `additive_reward.tex:94` and `intro.tex:30` is omitted, and five local formula discrepancies in the paper are formalized via explicit counterexamples together with sharp repaired theorems (see `## Formalization Notes` below).

## Source & Attribution

- **Title**: *Soft Best-of-n Sampling for Model Alignment*
- **Author(s)**: Claudio Mayrink Verdun, Alex Oesterling, Himabindu Lakkaraju, Flavio P. Calmon
- **Copyright**: Copyright © 2025 Claudio Mayrink Verdun, Alex Oesterling, Himabindu Lakkaraju, Flavio P. Calmon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03156 (`arXiv:2505.03156v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Carriers & Imports

The formalization operates directly on canonical shared probability and information-theoretic objects:

- `InformationTheory.klDiv` (`Mathlib.InformationTheory.KullbackLeibler.Basic`) and finite singleton/product identities (`TauCeti.InformationTheory.KullbackLeibler.Finite`)
- `ProbabilityTheory.probTvDist` and Pinsker's inequality (`PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation`)
- `MeasureTheory.Measure.tilted` (`Mathlib.MeasureTheory.Measure.Tilted`), `MeasureTheory.Measure.pi` (`Mathlib.MeasureTheory.Constructions.Pi`), and `ProbabilityTheory.bernoulliMeasure` (`Mathlib.Probability.Distributions.Bernoulli`)
- `InformationTheory.gibbsFreeEnergy` and the Gibbs free-energy variational principle (`PaperLib.InformationTheory.KullbackLeibler.FreeEnergyVariational`)
- Donsker–Varadhan variational inequality (`TauCeti.InformationTheory.KullbackLeibler.Variational`)
- `ProbabilityTheory.sqCoeffOfVariation` and Bhatia–Davis inequality (`PaperLib.Probability.SobolSensitivity.BhatiaDavis`)
- `ProbabilityTheory.HasSubgaussianMGF` and Hoeffding's inequality (`Mathlib.Probability.Moments.SubGaussian`)
- Multiplicative Chernoff bound (`PaperLib.Probability.Concentration.MultiplicativeChernoff`)
- Binary Jeffreys KL lower bound (`PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys`)

## Module Overview & Source Correspondence

All declarations live in `namespace Papers.arxiv_2505_03156` and are re-exported by [Papers/arxiv_2505_03156.lean](Papers/arxiv_2505_03156/).

| Module | Source locations (`arXiv:2505.03156`) | Main formalizations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2505_03156/Defs.lean) | `intro.tex:15-18`, `problem_formulation.tex:6-28`, `additive_reward.tex:1-19,57-67` | `tiltedDist` (Eq. (2)), `softBonMeasure` (Definition 2), `bonMeasure` (Definition 1), `additiveReward`, `blockwiseTiltedDist`, `blockwiseSoftBonMeasure` (Definition 3), `blockwiseTiltedDist_eq_pi_tiltedDist` |
| [UpperBounds.lean](Papers/arxiv_2505_03156/UpperBounds.lean) | `guarantees.tex:3-38,74-100`, `appendix.tex:18-120,383-411` | Lemma 1 (`lem_p_char_eq`, `lem_p_char_lb`), Theorem 1 (`thm_KL_bound_cv`, `thm_KL_bound_sinh`), Corollary 1 (`cor_lambda_lower_bound`), Theorem 3 (`thm_relative_bound_mul`, `thm_relative_bound`), Donsker–Varadhan remark bounds (`donsker_varadhan_reward_gap_le`, `donsker_varadhan_reward_gap_unbounded_le`, `donsker_varadhan_reward_gap_bounded_le`) & literal counterexample (`remark_donsker_varadhan_literal_counterexample`) |
| [VariationalAndLimits.lean](Papers/arxiv_2505_03156/VariationalAndLimits.lean) | `intro.tex:7-18`, `problem_formulation.tex:29-30`, `additive_reward.tex:5-11`, `appendix.tex:389-411` | KL-constrained Gibbs variational optimality & uniqueness (`tiltedDist_maximizes_reward_sub_kl`, `eq_tiltedDist_of_reward_sub_kl_ge`, `tiltedDist_solves_kl_constrained_opt`, `blockwiseTiltedDist_solves_kl_constrained_opt`), asymptotic limits (`n → ∞`, `λ → ∞`, `λ → 0⁺`), `donsker_varadhan_rel_reward_gap_unbounded_le`, `donsker_varadhan_rel_reward_gap_bounded_le` |
| [AsymptoticsAndLowerBound.lean](Papers/arxiv_2505_03156/AsymptoticsAndLowerBound.lean) | `guarantees.tex:50,54-60`, `appendix.tex:124-380` | Universal `O(1/n)` TV (`probTvDist_tiltedDist_softBonMeasure_le`) and `O(1/n^2)` KL (`toReal_klDiv_tiltedDist_softBonMeasure_le_sq`), disproof of Theorem 2 (`thm_KL_lowerbound_disproof`, `thm_KL_lowerbound_witness_disproof`), non-vacuity (`non_vacuity_tilted_softBon`, `non_vacuity_upper_and_variational`), binary sharpness counterexample (`binary_sharpness_literal_counterexample`) & sharp `Θ(1/n)` TV / `Θ(1/n^2)` KL bounds (`binary_tv_lower_bound`, `binary_kl_lower_bound`) |
| [AdditiveBoN.lean](Papers/arxiv_2505_03156/AdditiveBoN.lean) | `additive_reward.tex:4-53` | Blockwise tilting identities (Section IV.A), Proposition 1 (`prop_blockwise_bon_hoeffding`) & three `n → ∞` limits, symbolwise BoN (`symbolwiseBonMeasure`, `integral_zero_one_bonMeasure`), literal Chernoff counterexample (`symbolwise_bon_chernoff_literal_counterexample`), three Chernoff repairs & sample complexity bounds |
| [AdditiveSoftBoN.lean](Papers/arxiv_2505_03156/AdditiveSoftBoN.lean) | `additive_reward.tex:68-94`, `appendix.tex:417-572` | Blockwise Soft BoN lemma (`lem_blockwise_softBon_eq`, `lem_blockwise_softBon_lb`), Theorem 4 counterexample (`thm_KL_additive_reward_literal_counterexample`) & repairs (`thm_KL_additive_reward_repaired_cv`, `thm_KL_additive_reward_repaired_cosh`, `cosh_blockwise_bound_le_sinh`), Corollary 2 & Eq. (20) counterexample (`cor_lambda_additive_reward_literal_counterexample`) & repairs (`cor_lambda_additive_reward_repaired`, `eq_lambda_match_repaired_iff`, `eq_lambda_match_repaired`) |

### Illustrative Figure & Expository Sections

- **Figure 1** (`guarantees.tex:40-46`, `figure1.pdf`): Numerical illustration on a 3-outcome alphabet (`P = [0.75, 0.2, 0.05]`, `r = [0.016, 0.164, 0.820]`) comparing Best-of-`n` points (`n = 1..50`) and Soft Best-of-`n` trajectories (varying `λ`) against the exponentially tilted Pareto frontier. No formal theorem depends on the empirical plot; the theoretical guarantees underlying it are formalized in `UpperBounds.lean` and `VariationalAndLimits.lean`.
- **Section V (`Future Work`, `future.tex:1-2`)**: Informal discussion of adaptive decoding and non-i.i.d./causal rewards (contains no mathematical definitions or theorems).

## Formalization Notes

Every disproof, counterexample, non-vacuity witness, and repaired theorem below is proved in `namespace Papers.arxiv_2505_03156` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Refutation of Theorem 2

- **Compiled source location**: `arxiv/guarantees.tex:54-60` and `arxiv/appendix.tex:289-380` (`arXiv:2505.03156v1`), with converse summary remarks in `intro.tex:30` and `additive_reward.tex:94`.
- **Source statement**: For `λ > 0` and integer `n ≥ 1`, `TV(P^*_λ ‖ P_{n,λ}) ≥ C' / √(n - 1)` (`guarantees.tex:57`), from which `appendix.tex:379` deduces `KL(P^*_λ ‖ P_{n,λ}) ≥ 2 [TV]^2 ≥ Ω(1/n)`.
- **Mathematical note**: Because the sample denominator `(1/n) exp(r(x)/λ) + ((n-1)/n) S_{n-1}` concentrates around `μ = E_P[exp(r(X)/λ)]` with first-order mean deviation `O(1/n)` and second-order variance `((n - 1) Var(exp(r/λ)) / n^2) = O(1/n)` after subtracting `1/μ`, the uniform denominator bias satisfies `|1 - μ E[1/Y_x]| ≤ 2 C_TV / n` (`AsymptoticsAndLowerBound.lean`). Hence for every finite alphabet `X`, probability measure `P`, reward `r`, and temperature `λ > 0`, the true asymptotic rates are `TV(P^*_λ ‖ P_{n,λ}) = O(1/n)` and `KL(P^*_λ ‖ P_{n,λ}) = O(1/n^2)`. In `appendix.tex:358-360`, substituting `δ = 4 C' / √(n - 1)` into `1 / (1 - δ + c)` treats `1 / (1 - δ)` as `1 - δ/2` rather than `1 + δ + O(δ^2)`.
- **Formal Lean disproofs & non-vacuity witness** (`AsymptoticsAndLowerBound.lean`):
  - `Papers.arxiv_2505_03156.probTvDist_tiltedDist_softBonMeasure_le` (`O(1/n)` TV upper bound) and `Papers.arxiv_2505_03156.toReal_klDiv_tiltedDist_softBonMeasure_le_sq` (`O(1/n^2)` KL upper bound).
  - `Papers.arxiv_2505_03156.thm_KL_lowerbound_disproof` (universal refutation for all finite `X`, `P`, `r`, `λ > 0`, `C' > 0`) and `Papers.arxiv_2505_03156.thm_KL_lowerbound_witness_disproof` (explicit `Bool` fair-coin witness with `0 ≤ r ≤ 1`, `λ = 1`, `Var_P(exp(r/λ)) > 0`).
  - `Papers.arxiv_2505_03156.non_vacuity_tilted_softBon` (joint inhabitation of all standing hypotheses, upper bounds, strict positivity of TV/KL at `n = 2`, and failure of both claimed lower bounds).
- **Dependent claims not formalized**: the converse optimality/tightness remark for Eq. (20) in `additive_reward.tex:94` (*"and this condition cannot be improved in general due to our lower bound"*) and the corresponding converse summary bullet in `intro.tex:30` (the algebraic equivalence and sufficient sample-count condition in Eq. (20) itself are repaired and proved in `Papers.arxiv_2505_03156.eq_lambda_match_repaired_iff` and `Papers.arxiv_2505_03156.eq_lambda_match_repaired`).

### 2. Local Statement Discrepancies & Sharp Repairs

1. **Binary sharpness `(1/n) CV^2` KL calculation** (`guarantees.tex:50`, `appendix.tex:124-286`, `arXiv:2505.03156v1`):
   - *Source statement*: For `X = {0, 1}`, `P(1) = p ∈ (0, 1)`, `r(x) = 1_{x=1}`, the text writes `KL(P^*_λ ‖ P_{n,λ}) = (1/n) p(1-p)(e^{1/λ} - 1)^2 / (p e^{1/λ} + 1 - p)^2` (and `= (1/n) CV^2 + O(1/n^2)` at `appendix.tex:279`).
   - *Mathematical note*: In `appendix.tex:192-211`, the second-order term `(n - 1) Var(e^{r/λ}) / (e^{1/λ} + (n - 1) μ)^3 = Θ(1/n^2)` gets multiplied by `n` in `P_{n,λ}(x)` (`appendix.tex:158`), contributing `+CV^2 / n` to `P_{n,λ}(x) / P^*_λ(x)` and cancelling the `+CV^2 / n` contribution from the first-order ratios (`appendix.tex:267-270`), leaving `KL(P^*_λ ‖ P_{n,λ}) = Θ(1/n^2)`.
   - *Lean counterexample & sharp repairs* (`AsymptoticsAndLowerBound.lean`): `Papers.arxiv_2505_03156.binary_sharpness_literal_counterexample` (`KL < (1/2) (1/n) CV^2` for all sufficiently large `n`), `Papers.arxiv_2505_03156.binary_tv_lower_bound` (`Ω(1/n)` TV), and `Papers.arxiv_2505_03156.binary_kl_lower_bound` (`Ω(1/n^2)` KL).

2. **Donsker–Varadhan sub-Gaussian reward-gap remark** (`appendix.tex:389-411`, `arXiv:2505.03156v1`):
   - *Source statement*: Under `σ^2`-sub-Gaussianity of `r_λ(X) - E_{P_{n,λ}}[r_λ]` under `P_{n,λ}`, the remark states `(E_{P^*_λ}[r_λ] - E_{P_{n,λ}}[r_λ]) / E_{P^*_λ}[r_λ] ≤ (λ + 1) sinh(1/(2λ)) σ / √(8n)`.
   - *Mathematical note*: Dividing by `E_{P^*_λ}[r_λ]` cannot be absorbed into `(λ + 1)` when `r` takes small values while keeping `0 ≤ r ≤ 1`, Donsker–Varadhan yields `√(2 σ^2 KL)` rather than `1 / √(8n)`, and the `sinh(1/(2λ))` KL bound requires `0 ≤ r ≤ 1`.
   - *Lean counterexample & sharp repairs* (`UpperBounds.lean`, `VariationalAndLimits.lean`): `Papers.arxiv_2505_03156.remark_donsker_varadhan_literal_counterexample` (fair coin on `Bool`, `r(false) = 0`, `r(true) = 1/100`, `λ = 1`, `n = 1`, `σ = 1/200`), `Papers.arxiv_2505_03156.donsker_varadhan_reward_gap_le`, `Papers.arxiv_2505_03156.donsker_varadhan_reward_gap_unbounded_le`, `Papers.arxiv_2505_03156.donsker_varadhan_rel_reward_gap_unbounded_le`, `Papers.arxiv_2505_03156.donsker_varadhan_reward_gap_bounded_le`, and `Papers.arxiv_2505_03156.donsker_varadhan_rel_reward_gap_bounded_le`.

3. **Symbolwise BoN Chernoff exponent** (`additive_reward.tex:51,53`, `arXiv:2505.03156v1`):
   - *Source statement*: For `{0, 1}`-valued rewards with `p_n = 1 - (1 - μ)^n`, line `51` writes `Pr((1/m) ∑ r(Y_i) ≤ p_n - δ/m) ≤ exp(-(δ^2 / 2) m p_n)`, and line `53` derives `m ≥ -2 log(1 - τ)/(δ^2 μ)`.
   - *Mathematical note*: The exponent `(δ^2 / 2) m p_n` corresponds to multiplicative deviation `(1 - δ) p_n`, whereas additive deviation `δ/m` gives `δ^2 / (2 m p_n)` (and additive `δ` gives `m δ^2 / (2 p_n)`). Likewise, `m ≥ -2 log(1 - τ)/(δ^2 μ)` holds for `(1 - δ) p_n` and `p_n - δ`, not `p_n - δ/m`.
   - *Lean counterexamples & sharp repairs* (`AdditiveBoN.lean`): `Papers.arxiv_2505_03156.symbolwise_bon_chernoff_literal_counterexample` and `Papers.arxiv_2505_03156.symbolwise_bon_sample_complexity_m_literal_counterexample` (fair coin, `m = 10`, `n = 1`, `δ = 1`, `τ = 4/5`), `Papers.arxiv_2505_03156.symbolwise_bon_chernoff_repaired_mul`, `Papers.arxiv_2505_03156.symbolwise_bon_chernoff_repaired_div_m`, `Papers.arxiv_2505_03156.symbolwise_bon_chernoff_repaired_additive`, `Papers.arxiv_2505_03156.symbolwise_bon_sample_complexity_m`, `Papers.arxiv_2505_03156.symbolwise_bon_sample_complexity_m_additive`, and `Papers.arxiv_2505_03156.symbolwise_bon_sample_complexity_n`.

4. **Blockwise Soft Best-of-`n` KL bound** (Theorem 4, `additive_reward.tex:68-75`, `appendix.tex:463-503`, `arXiv:2505.03156v1`):
   - *Source statement*: Prints `log(1 + (1/n)(A - 1)^m)` (with `E_{P_X^{\otimes m}}` over single-symbol factors in the main text, where `A = E_P[e^{2 r(X)/(mλ)}] / E_P[e^{r(X)/(mλ)}]^2`) and `KL(P^*_λ ‖ P_{n,λ}) ≤ (1/n) sinh(1/(mλ))^{2m}` for `0 ≤ r ≤ 1`.
   - *Mathematical note*: For `m` i.i.d. coordinates, `(A - 1)^m` mis-expands `A^m - 1` (`appendix.tex:493-494`), and under `0 ≤ r ≤ 1` one has `A ≤ cosh(1/(2mλ))^2`, giving `A^m - 1 ≤ cosh(1/(2mλ))^{2m} - 1` rather than `sinh(1/(mλ))^{2m}`. Both literal bounds fail when `A - 1 < 1` (`λ` large).
   - *Lean counterexample & sharp repairs* (`AdditiveSoftBoN.lean`): `Papers.arxiv_2505_03156.thm_KL_additive_reward_literal_counterexample` (fair coin, `m = 2`, `n = 1`, `λ = 10`), `Papers.arxiv_2505_03156.thm_KL_additive_reward_repaired_cv`, `Papers.arxiv_2505_03156.thm_KL_additive_reward_repaired_cosh`, and `Papers.arxiv_2505_03156.cosh_blockwise_bound_le_sinh`.

5. **Blockwise temperature lower bound & matching condition** (Corollary 2, Eq. (20), `additive_reward.tex:83-94`, `appendix.tex:509-572`, `arXiv:2505.03156v1`):
   - *Source statement*: Corollary 2 (`additive_reward.tex:85`) states `λ ≥ 2 / log(1 + 4 (n ε)^{1/m})` (while `appendix.tex:571` prints `2 / (m log(1 + 4 (n (e^ε - 1))^{1/m}))`), and Eq. (20) (`additive_reward.tex:91`) states `λ' = λ m ≥ 2 / log(1 + 4 (n ε)^{1/m}) ↔ n ≥ (1/ε)((e^{2/λ'} - 1)/4)^m`.
   - *Mathematical note*: The main-text statement omits `1/m` in `λ` (`additive_reward.tex:85`), both versions carry a factor `2` from the `e^{2/(mλ)} - 1` bound in `appendix.tex:520` instead of `cosh(1/(2mλ))^2 - 1 = (c - 1)^2 / (4 c) ≤ (c - 1)/4`, and replacing `(1 + n ε)^{1/m} - 1` by `(n ε)^{1/m}` swaps `A^m - 1` for `(A - 1)^m`.
   - *Lean counterexample & sharp repairs* (`AdditiveSoftBoN.lean`): `Papers.arxiv_2505_03156.cor_lambda_additive_reward_literal_counterexample` (fair coin, `m = 3`, `n = 1`, `ε = 1/10000`), `Papers.arxiv_2505_03156.cor_lambda_additive_reward_repaired`, `Papers.arxiv_2505_03156.eq_lambda_match_repaired_iff`, and `Papers.arxiv_2505_03156.eq_lambda_match_repaired`.

### 3. Minor Typographical Notes

- **Definition 3** (`arxiv/additive_reward.tex:58,65`): prints `"For a fixed integer k ≥ 1"` instead of `n ≥ 1`, and `"Return Y = X_Z"` instead of `Y^m = X^m_Z`.
- **Theorem 4 bounded-reward line** (`arxiv/additive_reward.tex:74`): prints `KL(P^*_λ ‖ P_{n,λ})` without the blockwise superscript `m` on `P^{*m}_λ` and `P^m_{n,λ}`.

## Verification

Build, lint, module-system, and metadata checks for the target umbrella:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2505_03156
```
