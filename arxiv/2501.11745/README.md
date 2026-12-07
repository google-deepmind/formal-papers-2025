# Personalized Federated Learning for Cellular VR: Online Learning and Dynamic Caching (`arXiv:2501.11745v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, lemmas, and theorems in *Personalized Federated Learning for Cellular VR: Online Learning and Dynamic Caching* (`arXiv:2501.11745v2`), including verified repairs and formal counterexamples for statement and proof discrepancies documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Personalized Federated Learning for Cellular VR: Online Learning and Dynamic Caching*
- **Author(s)**: Krishnendu S. Tharakan, Hayssam Dahrouj, Nour Kouzayha, Hesham ElSawy, Tareq Y. Al-Naffouri
- **Copyright**: Copyright © 2025 Krishnendu S. Tharakan, Hayssam Dahrouj, Nour Kouzayha, Hesham ElSawy, Tareq Y. Al-Naffouri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11745 (`arXiv:2501.11745v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, lemmas, repaired statements, intended-domain non-vacuity witnesses, and source-discrepancy counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2501_11745`.

- **Formalized mathematical content (`single_main.tex`, `arXiv:2501.11745v2`)**:
  - **Section II & Section III**: MSE, logarithmic tile utility and cache hit objective, storage budget, simplex weights, three-tier temporal/intra-BS/inter-BS aggregation (`temporalStrategy`, `userStrategy`, `bsStrategy`), wireless multicast/unicast signals, SINR transmission rates, edge GPU rendering delay, compressed transmission/fronthaul delays, and delay-aware feasibility constraints (`SatisfiesDelayAwareConstraints`), together with **Definitions 1–4** (`disparity`/`bsDisparity`, `divergence`/`userDivergence`, `temporalVariance`/`historyShiftVariance`, `regret`).
  - **Section IV & Appendices A–C**:
    - **Theorem 1 (`pac_lower_bound_prob`, `pac_lower_bound_caching`)**: high-probability PAC lower bound on conditional average cache hit, proved via the Appendix A decomposition and Azuma–Hoeffding concentration (incorporating the sharp `√(2 log(1/δ))` Azuma radius, oriented disparity/divergence sign, and temporal variance conditioning repairs documented in [Formalization Notes](#formalization-notes)).
    - **Algorithms 1–2 (`dpflTrajectory`)**: four-block multi-BS DP-FL updates alternating simplex-weighted one-bit signSGD (`Real.sign`, `vecL1Norm`) on caching strategies `φ` with Euclidean projected gradient steps (`Optimization.convexProj`) on `(σ, ρ, υ)`.
    - **Assumptions 1–6 & Definition 5**: smoothness/bounded-variance assumptions (`TauCeti.HasLipschitzGrad` and coordinate-`L` smoothness) and projected gradient operators (`projectedGradient`, `scaledProjectedGradient`).
    - **Lemma 1 (`supermartingale_azuma_tail`)**: centered two-sided supermartingale Azuma tail bound via `PaperLib.Probability.Martingale.Azuma`.
    - **Lemma 2 (`inner_projectedGradient_ge_norm_sq`, `inner_scaledProjectedGradient_ge_norm_sq`)**: variational projected-gradient descent inequalities via `PaperLib.Optimization.FirstOrder.ConvexProjection`.
    - **Theorem 2 (`thm_guarant`, `thm_guarant_scaled_le`)**: `O(1 / √T)` convergence guarantee for multi-BS Algorithm 1, proved via Appendix B's one-bit Markov–Jensen mismatch bound (`integral_abs_mul_sign_mismatch_le`), multi-BS coordinate-smooth one-bit step (`coord_smooth_one_bit_step_multi`), smooth projected-gradient step (`proj_grad_smooth_step_bound`), and telescoping summation.
    - **Theorem 3 (`thm_guarant_delay`)**: delay-aware convergence guarantee for Algorithm 2 conditioned on the no-outage event via `ProbabilityTheory.cond`, proved with the sound `exp(-λ^2 / (2 T C^2))` Azuma delay factor.
- **Empirical and prose sections**: Section V (synthetic/head-tracking dataset simulation plots and Table 1) and Section VI (narrative conclusion) contain no mathematical theorems.

## Module Structure

- [`Papers/arxiv-2501.11745.lean`](Papers/arxiv_2501_11745/): root module exporting all eight formalization modules.
- [`Papers/arxiv-2501.11745/SystemModel.lean`](Papers/arxiv_2501_11745/SystemModel.lean): VR system model, tile MSE and log-MSE cache hit utilities, simplex weights, hierarchical DP-FL aggregation strategies, wireless SINR rates, and delay-aware constraints.
- [`Papers/arxiv-2501.11745/MetricsAndConcentration.lean`](Papers/arxiv_2501_11745/MetricsAndConcentration.lean): Definitions 1–5 (disparity, divergence, variance, regret, projected gradients), Lemma 1 (`supermartingale_azuma_tail`), and Lemma 2 (`inner_projectedGradient_ge_norm_sq`).
- [`Papers/arxiv-2501.11745/PacBound.lean`](Papers/arxiv_2501_11745/PacBound.lean): Theorem 1 (`pac_lower_bound_prob`, `pac_lower_bound_caching`) and Appendix A proofs.
- [`Papers/arxiv-2501.11745/OneBitStepDescent.lean`](Papers/arxiv_2501_11745/OneBitStepDescent.lean): elementwise sign quantization (`Real.sign`, `vecL1Norm`), Markov–Jensen sign-mismatch probability and expectation bounds, mini-batch variance reduction, and one-step descent bounds.
- [`Papers/arxiv-2501.11745/OptimizationConvergence.lean`](Papers/arxiv_2501_11745/OptimizationConvergence.lean): multi-BS DP-FL Algorithms 1–2 (`dpflTrajectory`) and Theorems 2–3 (`thm_guarant`, `thm_guarant_scaled_le`, `thm_guarant_delay`) with Appendix B and Appendix C proofs.
- [`Papers/arxiv-2501.11745/Witnesses.lean`](Papers/arxiv_2501_11745/Witnesses.lean): convexity and closedness of `delayAwareSet`, reuse of `Optimization.stdSimplex`, `ProbabilityTheory.bernoulliMeasure`, `MeasureTheory.fairCoinFiltration`, and `MeasureTheory.fairCoinWalk`, and self-certifying non-degenerate intended-domain joint witnesses (`systemModel_delayAware_witness`, `pac_lower_bound_caching_witness`, `thm_guarant_witness` with `B = 2` asymmetric base-station weights, and `thm_guarant_delay_witness`).
- [`Papers/arxiv-2501.11745/ErrataCounterexamples.lean`](Papers/arxiv_2501_11745/ErrataCounterexamples.lean): compiling standard-Lean-axioms counterexamples corresponding 1:1 to Items 1–3 of [Formalization Notes](#formalization-notes).
- [`Papers/arxiv-2501.11745/OptimizationErrata.lean`](Papers/arxiv_2501_11745/OptimizationErrata.lean): compiling standard-Lean-axioms counterexamples corresponding 1:1 to Items 4–8 of [Formalization Notes](#formalization-notes).
- [Formalization Notes](#formalization-notes): detailed documentation of source discrepancies, repairs, and counterexample declarations.

## Formalization Notes

### Source Notes and Discrepancy Analysis (`arXiv:2501.11745v2`)

This document records statement discrepancies, missing hypotheses, and proof-step gaps encountered when formalizing *Personalized Federated Learning for Cellular VR: Online Learning and Dynamic Caching* (`single_main.tex`, `arXiv:2501.11745v2`). Every item below is accompanied by a compiling formal counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv-2501.11745/ErrataCounterexamples.lean` (Items 1–3) or `Papers/arxiv-2501.11745/OptimizationErrata.lean` (Items 4–8), and by the repaired formal result in the corresponding `Papers.arxiv_2501_11745` module.

---

### 1. Theorem 1: Azuma Concentration Scaling and Window Length

- **Source location**: Section IV, Theorem 1 (Eq. (14)) and Appendix A (Eqs. (34)–(43)).
- **Discrepancy**:
  1. **Azuma scaling factor (`√(2/τ)` vs. `√2`)**: Eq. (14) and Appendix A Eq. (36) state the concentration radius as
     `C_max ‖σ_b^T‖_2 √((2 / τ) log(1 / δ))` (`pacAzumaRadiusPaper`).
     However, for the martingale difference sum
     `∑_{t = T - τ + 1}^T σ_b^t (Q(φ̃_b^t) - E[Q(φ̃_b^t) | D_b^{t-1}])`
     with per-step increment bounded by `|σ_b^t| C_max`, Azuma–Hoeffding produces the sum of squared bounds `C_max^2 ∑_t (σ_b^t)^2 = C_max^2 ‖σ_b^T‖_2^2`, giving the sharp concentration radius
     `C_max ‖σ_b^T‖_2 √(2 log(1 / δ))` (`pacAzumaRadius`).
     For uniform simplex weights `σ_b^t = 1 / τ`, `‖σ_b^T‖_2 = 1 / √τ` already contributes the `1 / √τ` factor; dividing by `τ` again inside the square root shrinks the radius by an extra `1 / √τ` factor and fails.
  2. **Window indexing and regret factor**: Eqs. (14) and (34)–(43) write `t = T - τ` to `T` (`τ + 1` terms) instead of `t = T - τ + 1` to `T` (`τ` terms as in Eq. (6)), and Eq. (41) doubles the normalized regret term (`2 * Reg / τ` vs. the sharp `Reg / τ` derived from `∑_{t} (1/τ)(Q^* - Q)`).
- **Formalization & Counterexamples** (`ErrataCounterexamples.lean`):
  - `Papers.arxiv_2501_11745.pac_lower_bound_prob` and `Papers.arxiv_2501_11745.pac_lower_bound_caching` formalize Theorem 1 with `pacErrorSharp` (which repairs `pacAzumaRadius` and the `τ`-slot window `T + 1 - τ, ..., T` while retaining Eq. (14)'s `2 * Reg / τ` factor under `0 ≤ Reg`), whereas `Papers.arxiv_2501_11745.pac_temporal_comparator_bound` directly proves the tighter `Reg / τ` comparator bound.
  - `Papers.arxiv_2501_11745.erratum_thm1_azuma_scale_pos_weights_false` gives an explicit counterexample to `pacAzumaRadiusPaper` with strictly positive weights (`τ = T = 9`, `C_max = 1`, `δ = exp(-1)`), where the tail probability equals `1 / 2 > δ`.
  - `Papers.arxiv_2501_11745.erratum_thm1_azuma_scale_uniform_weights_false` gives an explicit counterexample with exact uniform simplex weights `σ_t = 1 / 20` (`τ = T = 20`, `C_max = 1`, `δ = 1 / 4`), where the exceedance probability is at least `263950 / 2^20 ≈ 0.25172 > 1 / 4 = δ`.

---

### 2. Definitions 1–3 and Appendix A Steps (b), (d), (e): Orientation and Conditioning Indices

- **Source location**: Section III (Eqs. (7)–(8), Definitions 1–3, Eqs. (10)–(12)) and Appendix A (Eq. (34)).
- **Discrepancy**:
  1. **Sign of `S_b^{T+1}` and `H_b^{T+1}`**: Definition 1 (Eq. (10)) defines `Δ_b^{T+1} := E[Q(φ̄_{b'}^{T+1}) | D_b^T] - E[Q(φ̄_b^{T+1}) | D_b^T]` (neighbor BS minus reference BS `b`) and `S_b^{T+1} := ∑_{b'} ρ_{b'} Δ_b^{T+1}`, whereas Appendix A Eq. (34), Step (b) subtracts `S_b^{T+1}` from `E[Q(φ̄_b^{T+1}) | D_b^T]`, matching `-S_b^{T+1}` (`bsDisparity = -disparity`). Likewise, Definition 2 (Eq. (11)) defines `H_b^{T+1}` using `E[Q(φ̄_{i'}) | D_b^T] - E[Q(φ̃_i) | D_b^T]` (also mixing `φ̄` and `φ̃`), whereas Eq. (34), Step (d) subtracts the oriented divergence `userDivergence = -divergence` (with `qBar = qTilde`).
  2. **Temporal variance conditioning indices (Definition 3 vs. Step (e))**: Definition 3 (Eq. (12) and following display) defines `Δ Q̄(φ̃_b^t) := E[Q(φ̃_b^T) | D_b^T] - E[Q(φ̃_b^t) | D_b^t]`, which vanishes identically at `t = T` (`τ = 1`), whereas Appendix A Eq. (34), Step (e) bounds `∑ σ_b^t (E[Q(φ̃_b^t) | D_b^T] - E[Q(φ̃_b^t) | D_b^{t-1}])` (`historyShiftVariance`).
  3. **Weight-sum domain notation**: Section III (Eqs. (7)–(8)) writes `∑_{i' ∈ U_b^t} υ_{b,i',f}^t + υ_{b,i,f}^t = 1` and `∑_{b' ∈ N_b^t} ρ_{b',i,f}^{T+1} + ρ_{b,i,f}^{T+1} = 1`, whereas the Appendix A derivations following Eq. (34) use total weight `1` over the full neighbor-plus-self index set.
- **Formalization & Counterexamples** (`ErrataCounterexamples.lean`):
  - `MetricsAndConcentration.lean` formalizes both the literal definitions (`disparity`, `divergence`, `temporalVariance`) and the Appendix A penalties (`bsDisparity`, `userDivergence`, `historyShiftVariance`), proving `bsDisparity_eq_neg_disparity`, `userDivergence_eq_neg_divergence`, `condExp_bsStrategy_sub_bsDisparity`, `condExp_userStrategy_sub_userDivergence`, and `sum_condExp_sub_ge_sub_historyShiftVariance`.
  - `Papers.arxiv_2501_11745.erratum_disparity_sign_false` demonstrates that using the literal `disparity` sign reverses Appendix A Eq. (34), Step (b) strictly (`E[qAv | ℱ 0] < E[qBar 0 | ℱ 0] - disparity`).
  - `Papers.arxiv_2501_11745.erratum_divergence_sign_false` demonstrates that using the literal `divergence` sign (even after unifying `φ̄` and `φ̃`) reverses Appendix A Eq. (34), Step (d) strictly (`E[qTildeAv | ℱ 0] < E[qTilde 0 | ℱ 0] - divergence`).
  - `Papers.arxiv_2501_11745.erratum_temporal_variance_mismatch_false` demonstrates that for `τ = T = 1`, literal `temporalVariance = 0` identically while `E[q 1 | ℱ 1] false < E[q 1 | ℱ 0] false - temporalVariance`.

---

### 3. Lemma 1: Missing Baseline `Y_0 = 0` and Two-Sided Increment Bounds

- **Source location**: Section IV-C, Lemma 1 (Eq. (25)).
- **Discrepancy**: Lemma 1 states Azuma's inequality for a supermartingale `Y_b^t` under only the one-sided increment condition `Y_b^t - Y_b^{t-1} ≤ C`, omitting both the initialization `Y_b^0 = 0` (or centering `Y_b^T - Y_b^0`) and the two-sided bounded-difference condition `|Y_b^t - Y_b^{t-1}| ≤ C` (as well as `λ ≥ 0`).
- **Formalization & Counterexamples** (`ErrataCounterexamples.lean`):
  - `Papers.arxiv_2501_11745.supermartingale_azuma_tail` formalizes the standard centered two-sided supermartingale Azuma inequality (`Y 0 =ᵐ[P] 0`, `|Y (k + 1) - Y k| ≤ C`, `0 ≤ λ`).
  - `Papers.arxiv_2501_11745.erratum_lemma1_missing_y0_false` refutes Lemma 1 without `Y 0 = 0` using the constant supermartingale `Y t _ = 1`.
  - `Papers.arxiv_2501_11745.erratum_lemma1_one_sided_bound_false` refutes Lemma 1 when `Y 0 = 0` holds under `ProbabilityTheory.bernoulliMeasure true false (9 / 10)` and `MeasureTheory.fairCoinFiltration`, where only the one-sided upper increment bound `Y (k + 1) - Y k ≤ 1` holds (`Y 1 true = 1`, `Y 1 false = -9`), giving `P[Y 1 ≥ 1] = 9 / 10 > exp(-1 / 2)`.

---

### 4. Definition 5 and Lemma 2: Projected Gradient Scaling and Domain Hypothesis

- **Source location**: Section IV-C, Definition 5 (Eq. (24)) and Lemma 2 (Eq. (26)).
- **Discrepancy**:
  1. **Domain hypothesis (`x ∈ K`)**: Lemma 2 (Eq. (26)) asserts `⟪∇ f(x), ∇_{K, η} f(x)⟫ ≥ ‖∇_{K, η} f(x)‖^2` "for any `x ∈ ℝ`" (intended `x ∈ ℝ^n`), whereas the orthogonal projection variational inequality requires `x ∈ K` (and `K.Nonempty`).
  2. **Step-size factor (`π` vs. `1 / π`)**: Definition 5 (Eq. (24)) defines `∇_{K, π} f(x) = π (x - Π_K[x - π ∇ f(x)])` with prefactor `π` instead of the standard gradient mapping prefactor `1 / π`. For `x ∈ K`, the inequality `‖∇_{K, π} f(x)‖^2 ≤ ⟪∇ f(x), ∇_{K, π} f(x)⟫` holds for all `π > 0` with the `1 / π` prefactor (`projectedGradient`), whereas for the literal `π`-prefactor (`scaledProjectedGradient`) it holds when `0 < π ≤ 1` (yielding `π^2 ‖projectedGradient‖^2 ≤ ‖projectedGradient‖^2` and covering `π = 1 / √T` for `T ≥ 1`) and fails for `π > 1`.
- **Formalization & Counterexamples** (`OptimizationErrata.lean`):
  - `MetricsAndConcentration.lean` formalizes both `inner_projectedGradient_ge_norm_sq` (for all `η > 0`, `x ∈ K`) and `inner_scaledProjectedGradient_ge_norm_sq` (for `0 < π ≤ 1`, `x ∈ K`), plus `norm_sq_scaledProjectedGradient_le`.
  - `Papers.arxiv_2501_11745.erratum_lemma2_outside_domain_false` refutes Lemma 2 (Eq. (26)) when `x ∉ K`.
  - `Papers.arxiv_2501_11745.erratum_lemma2_scaled_pi_gt_one_false` refutes the literal Definition 5 (Eq. (24)) scaling in Lemma 2 (Eq. (26)) at `x = 1 ∈ K = [0, 1]` with `π = 2 > 1`.

---

### 5. Assumptions 1–6 and Optimization Direction: Lipschitz Continuity vs. Gradient Smoothness

- **Source location**: Section IV-C (Assumptions 1–6, Eq. (27)) and Appendix B (Eq. (44) and subsequent `(σ, ρ, υ)` descent steps).
- **Discrepancy**:
  1. **Lipschitz objective vs. Lipschitz gradient**: Assumptions 4–6 state only that the objective is Lipschitz continuous in `σ_b^t`, `ρ_b^t`, and `υ_b^t` with constants `δ`, `λ`, and `ζ`, respectively. However, the quadratic upper bounds in Appendix B for `σ`, `ρ`, and `υ` require `δ`-, `λ`-, and `ζ`-smoothness (Lipschitz continuous gradients, `TauCeti.HasLipschitzGrad`).
  2. **Sign/parameter typos in Appendix B**: Assumptions 1–6 are formulated for minimizing regret (`J ≥ J*`) with descent updates `x - η ∇`, whereas Eq. (27) and Appendix B switch between `Reg` and `Q` notation, Eq. (44) omits `sign` inside the quadratic term, and the `υ`-step bound in Appendix B writes `(-ζ^t + (λ/2)(ζ^t)^2)` instead of `(-ι^t + (ζ/2)(ι^t)^2)`.
  3. **Variance typo in Assumption 3**: Assumption 3 writes `E[ĝ_{uv} - g_{uv}] ≤ ω_{uv}^2` for the second moment `E[(ĝ_{uv} - g_{uv})^2] ≤ ω_{uv}^2`.
- **Formalization & Counterexample** (`OptimizationErrata.lean`):
  - `OptimizationConvergence.lean` (`thm_guarant`) formalizes the minimization descent convention cleanly with `TauCeti.HasLipschitzGrad` smoothness for `(σ, ρ, υ)` and coordinate-`L` smoothness for `φ`.
  - `Papers.arxiv_2501_11745.erratum_assumptions4_6_lipschitz_not_smooth_false` constructs a globally `C^1`, `1`-Lipschitz real function `f(x) = √(x^2 + (1/10)^2)` that fails `TauCeti.HasLipschitzGrad 1` and violates the Appendix B quadratic descent upper bound.

---

### 6. Appendix B: Multi-BS Algebra and Mini-Batch Variance Steps

- **Source location**: Section IV-B (Eq. (21)) and Appendix B (Eqs. (44)–(46) and subsequent telescoping steps).
- **Discrepancy**:
  1. **Multi-BS quadratic and heterogeneous gradient cross-terms (Eq. (45))**:
     Expanding `(∑_m σ_{mb} ρ_{mb} sign(g̃_{mb,i}))^2` as `∑_m (σ_{mb} ρ_{mb} sign(g̃_{mb,i}))^2` in Eq. (45) drops positive cross-terms (`1/2 < 1` at uniform weights `w = (1/2, 1/2)` and `sign = 1`); instead, convexity/triangle inequality under simplex weights `0 ≤ w_m`, `∑_m w_m = 1` directly yields `|∑_m w_m sign(g̃_{m,i})|^2 ≤ 1`.
     Furthermore, while Eq. (21) defines a single deterministic objective gradient `gφ = ∇_φ J` shared across the `B` base-station one-bit gradient estimators `gtilde m`, treating `g_m` as arbitrary independent per-BS vectors (`g_0 = 1`, `g_1 = -1`) introduces uncancelled linear cross-terms even at zero estimation noise (`gtilde = g`): `-(∑_m w_m ‖g_m‖_1) = -1 < 0 = (∑_m w_m g_m) · -(∑_{m'} w_{m'} sign(g_{m'}))`.
  2. **Mini-batch variance cancellation (Eq. (46))**: Writing `ω_{mb,i} / |g_{mb,i}^t| = ω_{mb,i} / √(θ^t)` in Eq. (46) implicitly assumes `|g_{mb,i}^t| = √(θ^t)`. Multiplying Eq. (46), step (a) by `|g_{mb,i}^t|` cancels `|g_{mb,i}^t|` directly without any assumption on gradient magnitude.
  3. **Simplex weight dropping in Appendix B**: Dropping simplex weights `w_m = σ_{mb} ρ_{mb}` from `-η ∑_m w_m ‖g_{mb}^t‖_1` to `-η ∑_m ‖g_{mb}^t‖_1` in the post-Eq. (46) descent step fails as an upper bound when `B ≥ 2` because `w_m ≤ 1` reverses the sign of `-η ∑_m w_m ‖g‖_1 ≥ -η ∑_m ‖g‖_1`; `thm_guarant` retains the exact simplex-weighted sum `∑_m w_m ‖gφ‖_1`.
  4. **Block-coordinate telescoping indices**: The block-coordinate telescoping order evaluates `(υ, ρ, σ, φ)` sequentially (`dpflStep` and `dpflIterStationarity`), whereas Eq. (27), Eq. (33), and Appendix B's telescoping steps have minor `(ρ, σ, υ)` superscript shifts and repeat `(Q_{σ^t, ρ^{t+1}, υ^{t+1}} - Q_{σ^t, ρ^{t+1}, υ^{t+1}})` in place of the `(ρ, υ)` telescoping increments.
- **Formalization & Counterexamples** (`OptimizationErrata.lean`):
  - `OneBitStepDescent.lean` proves the corrected multi-BS convex-combination quadratic bound (`coord_smooth_one_bit_step_multi`), the exact `|g|`-cancellation mini-batch bound (`abs_mul_sign_mismatch_minibatch_prob_le`, `integral_abs_mul_sign_mismatch_le`), and `coord_smooth_one_bit_step_agg`; `OptimizationConvergence.lean` wires `coord_smooth_one_bit_step_multi` directly into `thm_guarant` with shared `gφ` and per-BS estimators `gtilde m`.
  - `Papers.arxiv_2501_11745.erratum_eq844_simplex_weight_drop_false` exhibits two base stations with uniform simplex weights where `∑_m w_m ‖g_m‖_1 < ∑_m ‖g_m‖_1`.
  - `Papers.arxiv_2501_11745.erratum_eq819_heterogeneous_cross_terms_false` refutes both the Eq. (45) quadratic cross-term drop and heterogeneous per-BS `g_0 ≠ g_1` at zero noise.

---

### 7. Algorithm 1 and Theorem 2: `φ`-Projection, `ℓ₁` vs. `ℓ₂`, Nonnegativity Threshold, and `Q* - Q₀` Sign

- **Source location**: Section IV-A, Algorithm 1 (Eqs. (17)–(20)), Section IV-B (Eq. (23)), and Section IV-C, Theorem 2 (Eq. (27)).
- **Discrepancy**:
  1. **Algorithm 1 `φ`-projection vs. one-step `‖g_φ‖₁` descent**: Algorithm 1 (Eq. (17)) and Eq. (23) project `φ` back onto `Δ_N`, whereas Appendix B (Eq. (44)) uses the unprojected signSGD step `φ^{t+1} = φ^t - η ∇_{sign}` (`dpflSignStep`). Enforcing simplex projection on `φ` can block descent completely (`J(x) - J(φ_0) ≥ 0`) even on a smooth linear objective with nonzero gradient `‖g_φ‖₁ = 1` and zero noise.
  2. **Algorithm 1 `ℓ₁` `argmin` vs. `ℓ₂` `convexProj`**: Algorithm 1 (Eqs. (17)–(20)) writes `argmin_{x ∈ Δ_N} ‖x - ·‖_1`, whereas Definition 5 (Eq. (24)), Lemma 2 (Eq. (26)), and Appendix B use Euclidean orthogonal `ℓ₂` projection (`Optimization.convexProj`). Unlike `convexProj`, the `ℓ₁`-simplex projection is non-unique and can violate Lemma 2's variational descent inequality (`⟪g, x - y⟫ ≥ ‖x - y‖_2^2`).
  3. **Nonnegativity threshold `T ≥ (δ/2)^2`**: In Theorem 2 (Eq. (27)), the per-iteration stationarity term `Δ_b^t` multiplies `‖∇_{K, ·}‖_2^2` by `1 - c / (2√T)` (`c ∈ {δ, λ, ζ}`), which becomes negative whenever `T < (c / 2)^2`. Accordingly, `thm_guarant` and `thm_guarant_delay` require `delta, lam, zeta ≤ 2 * √T` (alongside simplex weights `0 ≤ w m`, `∑ m, w m = 1` so `w = 0` cannot trivialize the `φ`-gradient norm term), ensuring `0 ≤ Δ_b^t` (`dpflStationarityTerm_nonneg`).
  4. **`Q^* - Q_0` vs. `J_0 - J^*` sign and variance norm shorthand**: Eqs. (27) and (33) write `Q^* - Q_0` while using minimization gradient descent (`J_0 - J^*` under `J^* ≤ J`), and Eq. (27) writes `2 ∑_{m=1}^B |ω_{bm}||_1` as shorthand for `2 ∑_m w_m ∑_i ω_{m,i}`.
- **Formalization & Counterexamples** (`OptimizationErrata.lean`):
  - `OptimizationConvergence.lean` proves `dpflStationarityTerm_nonneg`, `thm_guarant`, and `thm_guarant_scaled_le` under `δ, λ, ζ ≤ 2√T` and `∑ m, w m = 1`.
  - `Papers.arxiv_2501_11745.erratum_alg1_phi_projection_breaks_descent_false` refutes `-η ‖g_φ‖₁` step descent for every projected `x ∈ Optimization.stdSimplex (Fin 2)` at `φ₀ = (1, 0)` on `J(φ) = -φ 0`.
  - `Papers.arxiv_2501_11745.erratum_alg1_l1_vs_l2_projection_mismatch` exhibits two distinct `ℓ₁`-minimizers `yA = (0, 1)` and `yB = (1/2, 1/2) = Optimization.convexProj (stdSimplex (Fin 2)) 0` with `yA` violating Lemma 2 (`1 < 2`).
  - `Papers.arxiv_2501_11745.erratum_thm2_negative_stationarity_coeff_false` exhibits `dpflStationarityTerm 1 4 0 0 0 1 0 0 < 0` when `T = 1 < (4 / 2)^2`.
  - `Papers.arxiv_2501_11745.erratum_thm2_qstar_minus_q0_sign_false` refutes literal `J* - J_0` on `J(φ) = (φ 0)^2 / 2` (`J* = 0`, `φ_0 = 1`, `B = 1`, `T = 1`, `ω = 0`).

---

### 8. Theorem 3 and Appendix C: Exponential Inequality Reversal and Convergence Rate

- **Source location**: Section IV-D, Theorem 3 (Eq. (33)) and Appendix C.
- **Discrepancy**:
  1. **Reversed inequality (`exp(-x) ≤ 1 - x`)**: Appendix C's delay-outage derivation bounds `(D_max / T) exp(-λ^2 / (2 T C^2))` above by `(D_max / T)(1 - λ^2 / (2 T C^2))`. In fact, `1 - x < exp(-x)` strictly for every `x > 0` (`λ > 0`, `C > 0`, `T ≥ 1`), so replacing `exp(-x)` by `1 - x` reverses the inequality and can even make the delay term negative when `λ^2 > 2 T C^2`.
  2. **Convergence rate order (`O(1 / T)` vs. `O(1 / √T)`)**: Even with the corrected `exp(-λ^2 / (2 T C^2))` delay term, the right-hand side of Theorem 3 (Eq. (33)) still adds the `(1 / √T)` variance/smoothness/initialization terms from Theorem 2, so the overall convergence rate remains `O(1 / √T)` rather than `O(1 / T)` (Section IV-D, prose following Eq. (33)).
- **Formalization & Counterexamples** (`OptimizationErrata.lean`):
  - `Papers.arxiv_2501_11745.thm_guarant_delay` formalizes Theorem 3 with the sound `(D_max / T) exp(-λ^2 / (2 T C^2))` factor by conditioning on the no-outage event via `ProbabilityTheory.cond`.
  - `Papers.arxiv_2501_11745.erratum_thm3_exp_ineq_reversed` proves `1 - x < Real.exp (-x)` for every `x > 0`.
  - `Papers.arxiv_2501_11745.erratum_thm3_literal_eq513_false` (using `B = 1`, `MeasureTheory.fairCoinWalk`, `MeasureTheory.fairCoinFiltration`, and `ProbabilityTheory.bernoulliMeasure`) and `Papers.arxiv_2501_11745.erratum_thm3_literal_eq513_nonempty_outage_false` refute the literal Eq. (33) bound under all standing hypotheses of `thm_guarant_delay`.
