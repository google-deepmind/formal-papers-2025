# Formalization of `arXiv:2507.14626`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of *Elephant random walks with multiple extractions and general reinforcement functions* by Moumanti Podder and Archi Roy.

## Source & Attribution

- **Title**: *Elephant random walks with multiple extractions and general reinforcement functions*
- **Author(s)**: Moumanti Podder, Archi Roy
- **Copyright**: Copyright © 2026 Moumanti Podder, Archi Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14626 (`arXiv:2507.14626v2`); DOI: https://doi.org/10.1007/s10959-025-01471-4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `Revision_first_draft.tex` (1,072 compiled lines, `arXiv:2507.14626v2`).
- **Verification scope**: Every definition, main theorem (Theorems 4.1, 4.5–4.7, and 4.9–4.12), proposition (Propositions 4.2–4.4), corollary (Corollary 4.8), post-proposition example, probability-space construction, Section 5 approximation/martingale estimate, multivariate stochastic approximation theorem (Theorem 5.4), and non-vacuity witness in `Papers.arxiv_2507_14626` is proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **External textbook theorems**:
  - Duflo (2013) Proposition 1.2.3 (Theorem 5.1) is proved in `DeterministicSA.lean` (`duflo_prop_1_2_3_real`) for `d = 1` under standard Lean axioms.
  - Duflo (2013) Theorem 2.2.12 (Theorem 5.4) is proved in full `EuclideanSpace ℝ (Fin d)` generality in `MultivariateSA.lean` (`duflo_sa_a_s_converges`, `duflo_cov_posSemidef`, `duflo_sa_rate_ae_of_lt_half`) and `MultivariateSACLT.lean` (`duflo_sa_clt_of_eq_half`, `duflo_sa_clt_of_gt_half`, `duflo_thm_2_2_12`) under standard Lean axioms, alongside the direct 1-dimensional non-autonomous stochastic approximation rate and CLT engine (`StochasticApproxCore.sa_rate_ae_of_lt_half`, `StochasticApproxCLT.sa_clt_of_eq_half`, `StochasticApproxCLT.sa_clt_of_gt_half`).
  - Gonska–Tachev (2006) Theorem 5.7 is proved under standard Lean axioms in `HypergeometricApprox.lean` (`thm_approx_F_n_k_n_grows`) with the standard operator reproduction conditions `L(e_0) = e_0` and `L(e_1) = e_1` restored.

## Formalization Notes

During the formalization of `Revision_first_draft.tex` (`arXiv:2507.14626v2`), seven minor statement discrepancies were identified and resolved with explicit counterexamples on genuine mathematical carriers under standard Lean axioms together with sharp repaired theorems across the main pipeline:

1. **Swapped Examples and Range Bounds after Propositions 4.2 and 4.3 (`Revision_first_draft.tex:172, 182`)**:
   - *Source statement*: After Proposition 4.2, the text asserts that `f(x) = c x` with `0 < c < p / (2p - 1)` satisfies `(C1)` (`p > 1/2` and `f` decreasing) and `f(x) = c'(1 - x)` with `0 < c' < (1 - p) / (1 - 2p)` satisfies `(C2)` (`p < 1/2` and `f` increasing). After Proposition 4.3, the text asserts that `f(x) = c'' e^x` satisfies `f([0, 1]) ⊆ [0, 1]` and `(D1)` whenever `0 < c'' < p / (2p - 1)` (for `p > 1/2`) or `0 < c'' < (1 - p) / (1 - 2p)` (for `p < 1/2`).
   - *Discrepancy & Lean verification*: `c x` is increasing and `c'(1 - x)` is decreasing (so the two examples are swapped between `(C1)` and `(C2)`), and choosing `c > 1`, `c' > 1`, or `c'' > e⁻¹` violates `f([0, 1]) ⊆ [0, 1]`. Witnessed by `Papers.arxiv_2507_14626.post_prop_4_2_swapped_examples_counterexample` (`ErrataCounterexamples.lean`), with repaired lemmas `example_anti_linear_C1` (`f(x) = c(1 - x)`, `0 < c ≤ 1`), `example_linear_C2` (`f(x) = c' x`, `0 < c' ≤ 1`), and `example_exp_D1` (`f(x) = c'' exp(x)`, `0 < c'' ≤ exp(-1)`) in `WithReplacementConstantAS.lean`.

2. **Index Range and `k = 1` Case in Proposition 4.3 (`Revision_first_draft.tex:174–181`)**:
   - *Source statement*: Proposition 4.3 (conditions `(D1)` and `(D2)`) states conditions on second finite differences `f((j+2)/k) + f(j/k) ⋛ 2 f((j+1)/k)` for all `j ∈ [k] ∪ {0}` (`0 ≤ j ≤ k`), without restricting `k ≥ 2`.
   - *Discrepancy & Lean verification*: For `k = 1`, `H = driftPoly 1 p f` is affine on `ℝ` and never strictly convex or strictly concave on `[-1, 1]`; for `k ≥ 2` and `j ∈ {k - 1, k}`, `(j + 2) / k > 1` lies outside `[0, 1]`. Witnessed by `Papers.arxiv_2507_14626.prop_main_2_k_one_affine_counterexample` and `Papers.arxiv_2507_14626.prop_main_2_index_range_counterexample` (`ErrataCounterexamples.lean`), with repaired theorem `Papers.arxiv_2507_14626.prop_main_2` (`WithReplacementConstantAS.lean`) assuming `2 ≤ k` and summing over `0 ≤ j ≤ k - 2` (`Finset.range (k - 1)`).

3. **Derivative Contraction `τ = 1 - H'(x^*) > 0` in Theorems 4.5 and 4.11 (`Revision_first_draft.tex:194, 290, 483`)**:
   - *Source statement*: Theorems 4.5 and 4.11 assert that whenever `H` has a unique fixed point `x^*` in `[-1, 1]`, `τ = 1 - H'(x^*) > 0`.
   - *Discrepancy & Lean verification*: Uniqueness of `x^*` in `(-1, 1)` implies only `H'(x^*) ≤ 1` (`τ ≥ 0`), allowing an inflection fixed point with `H'(x^*) = 1` (`τ = 0`, e.g. `k = 3`, `p = 5/6`, `H(x) = x - x^3 / 3`). Witnessed by `Papers.arxiv_2507_14626.thm_main_2_inflection_fixedPoint_counterexample` (`ErrataCounterexamples.lean`), with repaired theorems `thm_main_2` (`WithReplacementCLT.lean`) and `thm_main_7` (`WithoutReplacementCLT.lean`) assuming `0 < 1 - deriv (driftPoly k p f) xStar`, while `thm_main_2_of_criteria` / `_of_C` / `_of_D` / `_of_E` and `thm_main_7_of_criteria` derive `τ > 0` unconditionally via `tau_pos_of_driftPoly_criteria` under `(B1)`–`(B3)` and `(C)`–`(E)`.

4. **Literal Second Conditions in Equations (4.7)–(4.9) (`Revision_first_draft.tex:237, 244, 251, 781–782, 785`)**:
   - *Source statement*: Equations (4.7)–(4.9) in Theorem 4.7 (and referenced in Theorem 4.12) pull `(i + 1)^{2κ}` outside the inner sum `∑_{t=1}^{i-1} (t + 1)^{-1} k(t)^{-1}`, requiring convergence or growth bounds on `∑ (i + 1)^{τ - 1} ∑_{t=1}^{i-1} (t + 1)^{-1} k(t)^{-1}`.
   - *Discrepancy & Lean verification*: For any `k(n) ≥ 1`, the inner sum is bounded below by `(2 k(1))⁻¹ > 0` for all `i ≥ 2`, so the literal outer series diverges across all three regimes `τ < 1/2`, `τ = 1/2`, and `τ > 1/2` for every schedule `k`. Witnessed by `Papers.arxiv_2507_14626.series_convergence_criterion_5_to_7_diverges` (`ErrataCounterexamples.lean`), with repaired condition `Papers.arxiv_2507_14626.DriftBiasDecay` (`StepProductAsymptotics.lean`) keeping `(t + 1)^{2κ - 1}` inside the inner sum as in the recurrence bound in the proof of Theorem 4.7 (Section 5.1), proved unconditionally for `k(n) = Θ(n^α)` in `driftBiasDecay_of_isTheta_rpow` and `cor_main_1`.

5. **Operator Reproduction Conditions in Theorem 5.7 (`Revision_first_draft.tex:848–857`)**:
   - *Source statement*: Theorem 5.7 (citing Gonska–Tachev 2006) states the second-order Voronovskaja inequality assuming only that `L : C([0, 1], ℝ) → C([0, 1], ℝ)` is a positive linear operator.
   - *Discrepancy & Lean verification*: Without `L(e_0) = e_0` (`L 1 = 1`) and `L(e_1) = e_1`, the inequality fails for `L = 0` (`f = 1`) and `L(φ)(x) = φ(0)` (`f(x) = x`). Witnessed by `Papers.arxiv_2507_14626.gonska_tachev_zero_operator_counterexample` (`ErrataCounterexamples.lean`) and `Papers.arxiv_2507_14626.thm_approx_F_n_k_n_grows_counterexample` (`HypergeometricApprox.lean`), with repaired theorem `thm_approx_F_n_k_n_grows` (`HypergeometricApprox.lean`) assuming `L 1 = 1` and `L unitCoord = unitCoord`.

6. **Off-Grid Behavior of `F_n(x)` (`Revision_first_draft.tex:825, 867`)**:
   - *Source statement*: The definition of `F_n(x)` in Section 5.2 (`Revision_first_draft.tex:825`) defines `F_n(x)` on `x ∈ [-1, 1]` using generalized binomial coefficients, and `Revision_first_draft.tex:867` derives `-1 ≤ F_n(x) ≤ 1` for all `x ∈ [-1, 1]`.
   - *Discrepancy & Lean verification*: Away from the lattice `{2m/n - 1 : 0 ≤ m ≤ n}`, generalized binomial coefficients can take negative values and `F_n(x)` can exceed `1` (`F_5(0) = 1617 / 1600 > 1`), witnessed by `Papers.arxiv_2507_14626.hypergeomDrift_off_grid_exceeds_one_counterexample` (`ErrataCounterexamples.lean`). On the lattice `{2m/n - 1 : 0 ≤ m ≤ n}` where `S_n / n` takes values, `abs_hypergeomDrift_grid_le_one` (`HypergeometricApprox.lean`) establishes `|F_n(2m/n - 1)| ≤ 1`. In addition, `StepProductAsymptotics.lean` starts `stepContractionProd` at `N_1 > 2τ - 1` so every factor `1 - τ / (i + 1)` is strictly positive.

7. **Conditional Covariance Transpose in Theorem 5.4 (`Revision_first_draft.tex:431, 435, 451`)**:
   - *Source statement*: Theorem 5.4 (Theorem 2.2.12 of Duflo 2013) writes `E[{B_{n+1} - F(A_n)}^T {B_{n+1} - F(A_n)} | G_n] = Γ(A_n)` in Equation (5.14) while stating `σ^2(x) = Trace(Γ(x))` in `(H2)` and multivariate normal limits in `ℝ^d`.
   - *Discrepancy & Lean verification*: With column vectors in `ℝ^d`, `v^T v` is a scalar inner product rather than a `d × d` matrix, whereas the covariance matrix in Duflo Theorem 2.2.12 is the outer product `v v^T` (`(B_{n+1, i} - F(A_n)_i)(B_{n+1, j} - F(A_n)_j)`). In addition, Equation (5.13) indexes `A_{n+1} = A_n + n^{-1} B_{n+1}` at `n ≥ 1`, and `(H3)` holds under conditional `(2 + a)`-th moment boundedness almost surely (`sup_{n ≥ 1} E[‖B_{n+1} - F(A_n)‖^{2+a} | G_n] < ∞` a.s., with `(2 + a)`-integrability). Formalized and proved in `EuclideanSpace ℝ (Fin d)` in `Papers.arxiv_2507_14626.duflo_thm_2_2_12` (`MultivariateSACLT.lean`).

## Module Map

Root import module: `Papers/arxiv_2507_14626.lean` (`namespace Papers.arxiv_2507_14626`).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core model predicates (`IsWithReplacementERW`, `IsWithoutReplacementERW`), `reinforcementProb` (`g`), `driftPoly` (`H`), `driftDiff` (`h`), `driftPolySeq` (`H_n`), `scaledReinforcement` (`ĝ`), `limitDrift` (`ĥ`), `hypergeomDrift` (`F_n`), `hypergeomDriftDiff` (`f_n`), `IsTheta`, and basic identities/moments |
| `DeterministicSA.lean` | 1D Proposition 1.2.3 of Duflo (Theorem 5.1, `duflo_prop_1_2_3_real`), unique fixed-point attractor lemmas (Lemmas 5.3 and 5.6), `(B1)`–`(B3)` and `(G1)`–`(G3)` uniqueness criteria, and step-product asymptotics |
| `StepProductAsymptotics.lean` | Contraction products `stepContractionProd`, `(n+1)^τ β_n → c`, Stolz–Cesàro variance limits (Section 5.1), and unified `DriftBiasDecay` criteria (Equations (4.7)–(4.9)) |
| `WithReplacementAS.lean` | With-replacement conditional expectation (`condExp_step_withReplacement`), weighted martingale noise convergence (Lemma 5.2, `ae_tendsto_weightedNoiseSum_withReplacement`, `ae_tendsto_noiseSeries_const_withReplacement`), and `L^2` martingale-noise SA engine (`ae_tendsto_sa_with_martingaleNoise`) |
| `WithReplacementConstantAS.lean` | Theorem 4.1 (`thm_main_1`, `thm_main_1_of_criteria`), Propositions 4.2–4.4 (`prop_main_1`, `prop_main_2`, `prop_main_3`), and repaired examples `example_anti_linear_C1`, `example_linear_C2`, `example_exp_D1` |
| `WithReplacementGrowingAS.lean` | Modulus equivalence (`modulusContUnit_eq_modulusOfContinuityOn`), quantitative Bernstein error rates (`(F1)`–`(F4)`), `GrowingSampleRegime`, Lemma 5.5 (`summable_step_mul_bernstein_bias`, `ae_tendsto_noiseSeries_growing_withReplacement`), and Theorem 4.6 (`thm_main_3`, `thm_main_3_of_criteria`) |
| `ErrataCounterexamples.lean` | Explicit counterexamples for the post-Proposition 4.2/4.3 examples, Proposition 4.3 (`k = 1` and `j ∈ [k] ∪ {0}`), inflection fixed points (`τ = 0`), divergence of literal Equations (4.7)–(4.9), zero-operator Theorem 5.7, and off-grid `F_n > 1` |
| `ERWConstructions.lean` | Explicit Ionescu–Tulcea trajectory-space realizations `exists_withReplacementERW` and `exists_withoutReplacementERW` |
| `HypergeometricApprox.lean` | Least concave majorant `ω̃(f, ε)`, repaired Gonska–Tachev Theorem 5.7 (`thm_approx_F_n_k_n_grows`) + `L(e_1) = e_1` counterexample, product-difference lemma (`abs_prod_sub_prod_le`), total-variation and `C^2` hypergeometric approximation bounds |
| `StochasticApproxCore.lean` | Second-order Taylor remainder, Duflo Lemma 2.2.13 (`duflo_lem_2_2_13`), stopped second-moment bounds, and subcritical (`0 < τ < 1/2`) a.s. convergence rate (`sa_rate_ae_of_lt_half`) |
| `StochasticApproxCLT.lean` | Critical (`τ = 1/2`, `sa_clt_of_eq_half`) and supercritical (`τ > 1/2`, `sa_clt_of_gt_half`) 1D central limit theorems via the martingale Lindeberg CLT |
| `MultivariateSA.lean` | Multivariate stochastic approximation in `EuclideanSpace ℝ (Fin d)`: automatic `B (n+1) ∈ L^1` and `Z_m ∈ L^2`, conditional trace/covariance identities, a.s. convergence `duflo_sa_a_s_converges`, positive semidefiniteness `duflo_cov_posSemidef`, stopped second-moment bounds, and subcritical rate `duflo_sa_rate_ae_of_lt_half` |
| `MultivariateSACLT.lean` | Critical (`duflo_sa_clt_of_eq_half`) and supercritical (`duflo_sa_clt_of_gt_half`) multivariate CLTs and full three-regime Duflo Theorem 2.2.12 (Theorem 5.4, `duflo_thm_2_2_12`) in `EuclideanSpace ℝ (Fin d)` |
| `WithReplacementCLT.lean` | Positive-contraction derivations (`tau_pos_of_driftPoly_criteria`, `_C`, `_D`, `_E`, `tau_pos_of_reinforcement_criteria`), Theorem 4.5 (`thm_main_2`, `thm_main_2_of_*`), Theorem 4.7 (`thm_main_4`, `thm_main_4_lt_half_of_decay`, `thm_main_4_of_criteria`), and Corollary 4.8 (`cor_main_1`) |
| `WithoutReplacementAS.lean` | Without-replacement conditional expectation (`condExp_step_withoutReplacement`), Theorem 4.9 (`thm_main_5`, `thm_main_5_of_criteria`), Theorem 4.10 (`thm_main_6`, `thm_main_6_of_criteria`), and Equation (4.11) (`criterion_8_of_isTheta_rpow`) |
| `WithoutReplacementCLT.lean` | Theorem 4.11 (`thm_main_7`, `thm_main_7_of_criteria`) and Theorem 4.12 (`thm_main_8`, `thm_main_8_lt_half_of_decay`, `thm_main_8_of_criteria`) |
| `NonVacuityWitnesses.lean` | `IsTheta` equivalence with `Asymptotics.IsTheta atTop` and joint non-vacuity witnesses on `exists_withReplacementERW`, `exists_withoutReplacementERW`, and `duflo_thm_2_2_12` (`d = 2`) across `τ < 1/2`, `τ = 1/2`, and `τ > 1/2` |

## Theorem & Construction Correspondence (`Revision_first_draft.tex`)

| Source item | Lines | Lean declaration(s) in `Papers.arxiv_2507_14626` |
| :--- | :--- | :--- |
| Section 2.1 model (with replacement) | 95–122 | `IsWithReplacementERW`, `samplePlusCount`, `walkPosition`, `exists_withReplacementERW` |
| Section 2.2 model (without replacement) | 123–130 | `IsWithoutReplacementERW`, `exists_withoutReplacementERW` |
| Theorem 4.1 | 147–162 | `thm_main_1`, `thm_main_1_of_criteria` |
| Proposition 4.2 & examples | 164–172 | `prop_main_1`, `example_anti_linear_C1`, `example_linear_C2` (and `post_prop_4_2_swapped_examples_counterexample`) |
| Proposition 4.3 & example | 174–182 | `prop_main_2`, `example_exp_D1` (and `prop_main_2_k_one_affine_counterexample`, `prop_main_2_index_range_counterexample`) |
| Proposition 4.4 | 184–190 | `prop_main_3` |
| Theorem 4.5 | 193–200 | `thm_main_2`, `thm_main_2_of_criteria`, `thm_main_2_of_C`, `thm_main_2_of_D`, `thm_main_2_of_E` (and `thm_main_2_inflection_fixedPoint_counterexample`) |
| Theorem 4.6 | 203–229 | `GrowingSampleRegime`, `thm_main_3`, `thm_main_3_of_criteria` |
| Theorem 4.7 & `τ < 1/2` remark | 231–262 | `thm_main_4`, `thm_main_4_lt_half_of_decay`, `thm_main_4_of_criteria` (using `DriftBiasDecay`; cf. `series_convergence_criterion_5_to_7_diverges`) |
| Corollary 4.8 & `Θ(·)` | 264–273 | `cor_main_1`, `IsTheta`, `IsTheta.asymptotics_isTheta`, `isTheta_iff_asymptotics_isTheta` |
| Theorem 4.9 | 276–278 | `thm_main_5`, `thm_main_5_of_criteria` |
| Theorem 4.10 & Equation (4.11) | 280–287 | `thm_main_6`, `thm_main_6_of_criteria`, `criterion_8_of_isTheta_rpow` |
| Theorem 4.11 | 289–291 | `thm_main_7`, `thm_main_7_of_criteria` |
| Theorem 4.12 | 293–295 | `thm_main_8`, `thm_main_8_lt_half_of_decay`, `thm_main_8_of_criteria` |
| Theorem 5.1 (Duflo Prop. 1.2.3) | 333–344 | `duflo_prop_1_2_3_real` |
| Lemma 5.2 (martingale noise series) | 360–362 | `ae_tendsto_weightedNoiseSum_withReplacement`, `ae_tendsto_noiseSeries_const_withReplacement`, `ae_tendsto_sa_with_martingaleNoise` |
| Lemma 5.3 | 378–380 | `driftDiff_attractor_of_unique_fixedPoint` |
| Theorem 5.4 (Duflo Thm. 2.2.12) | 428–459 | `duflo_sa_a_s_converges`, `duflo_cov_posSemidef`, `duflo_sa_rate_ae_of_lt_half`, `duflo_sa_clt_of_eq_half`, `duflo_sa_clt_of_gt_half`, `duflo_thm_2_2_12` (and 1D engine `sa_rate_ae_of_lt_half`, `sa_clt_of_eq_half`, `sa_clt_of_gt_half`) |
| Lemma 5.5 | 523–525 | `summable_step_mul_bernstein_bias`, `ae_tendsto_noiseSeries_growing_withReplacement`, `ae_tendsto_sa_with_martingaleNoise` |
| Lemma 5.6 | 599–601 | `limitDrift_attractor_of_unique_fixedPoint` |
| Theorem 5.7 (Gonska–Tachev) & `F_n` bounds | 834–896 | `leastConcaveMajorant`, `thm_approx_F_n_k_n_grows`, `abs_prod_sub_prod_le`, `abs_hypergeomDrift_sub_driftPoly_of_interior_le`, `abs_hypergeomDrift_sub_scaledReinforcement_grid_le`, `hypergeom_zero_moment`–`hypergeom_second_central_moment` |

## Upstream Dependencies

This formalization builds on `Mathlib`, `TauCeti` (`TauCeti.Data.Nat.Choose.Basic`, `TauCeti.Probability.Distributions.Hypergeometric.Basic`), and the following `PaperLib` modules:
- `PaperLib.Algebra.ConstructiveApproximationCarleman.BernsteinOperator`
- `PaperLib.Analysis.Approximation.Korovkin`
- `PaperLib.Analysis.Polynomial.Bernstein`
- `PaperLib.Analysis.SpecificLimits.StolzCesaro`
- `PaperLib.Probability.Distributions.HypergeometricSampling`
- `PaperLib.Probability.StochasticApproximation.{MartingaleDifference,MartingaleNoise,RobbinsSiegmund}`
- `PaperLib.Probability.CentralLimitTheorem.{MartingaleLindeberg,MultivariateDelta,PolyaSlutsky}`

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2507_14626
```
