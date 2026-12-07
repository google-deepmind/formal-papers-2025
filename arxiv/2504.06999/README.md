# Extremal Planar Matchings of Inhomogeneous Random Bipartite Graphs (`arXiv:2504.06999v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ghurumuruhan Ganesan, *Extremal Planar Matchings of Inhomogenous Random Bipartite Graphs* (`arXiv:2504.06999v1`, `min_plan_pap_rev_sub.tex`).

All definitions, intermediate combinatorial and probabilistic estimates, Theorems 1–3, the Appendix edge-count bound, the power-law example, Figure 1–2 geometry, and verified discrepancy counterexamples/repairs are proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Minor statement and proof-step discrepancies found in the compiled source (e.g., omitted `1 ≤ L ≤ n` bounds in Eq. (2.4), `2L` vs. `2⌊L⌋ + 1` vertex degrees, `ℝ≥0∞` quantile boundaries `t_n = ∞` for `τ ≥ n / 8` and `s_n = 0` without right-continuity, `1 < ρr < 2` in the strict upper bound of Theorem 3, and the `4en√p = 1/2` split in the Appendix) are formally disproved on genuine carriers, sharply repaired, and documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Extremal Planar Matchings of Inhomogenous Random Bipartite Graphs*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2025 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06999v1 (`arXiv:2504.06999v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2504_06999.lean`](Papers/arxiv_2504_06999/) | Umbrella module re-exporting all nine submodules |
| [`Defs.lean`](Papers/arxiv_2504_06999/Defs.lean) | Canonical planar matching definitions on `completeBipartiteGraph (Fin n) (Fin n)`, Figure 1 witness, `U_n(L)`, `M_n(τ)`, `Papers.arxiv_2504_06999.optPlanarMatching`, `Papers.arxiv_2504_06999.pivotalEdges`, and `ℝ≥0∞` quantiles `s_n`, `t_n`, `c_n` |
| [`Combinatorics.lean`](Papers/arxiv_2504_06999/Combinatorics.lean) | Exact `ζ_L` formula and bounds (Eq. (2.11)), diagonal-shift pigeonhole bound, Turán independent-set bound on `H_L` (Eq. (2.9)), conflict-degree bound `6L²`, block subadditivity (Eq. (3.25)), single-edge perturbations, and `(n.choose t)²` matching counts (Eq. (A.1)) |
| [`ProbabilityTools.lean`](Papers/arxiv_2504_06999/ProbabilityTools.lean) | Symmetric-copy Efron–Stein variance bounds (Eqs. (2.6)–(2.8), (3.17)–(3.20)), Alon–Spencer & Poissonian Chernoff bounds (Eqs. (2.5), (3.15)), Chatterjee–Dey fourth-moment bound (Eq. (3.32)), and continuous-CDF uniqueness |
| [`LengthConstrained.lean`](Papers/arxiv_2504_06999/LengthConstrained.lean) | Section 2 Theorem 1 (Eqs. (2.3)–(2.4): variance and concentration for `U_n(L)`), unconditional `n p_av / 3` lower bound, and post-Theorem 1 `L²` convergence |
| [`MinimumWeight.lean`](Papers/arxiv_2504_06999/MinimumWeight.lean) | Section 3 / Appendix bound (Eq. (3.10), Eq. (A.1)), standing CDF-envelope structure `Papers.arxiv_2504_06999.HasWeightCdfBounds` (Eq. (3.1)), and Theorem 2(a)–(b) (Eqs. (3.3)–(3.4)) |
| [`MinimumWeightVariance.lean`](Papers/arxiv_2504_06999/MinimumWeightVariance.lean) | Theorem 2(c) (Eq. (3.5)), combined Theorem 2, and the power-law example (Eq. (3.6) and `L²` convergence) |
| [`WeightSaturationLimit.lean`](Papers/arxiv_2504_06999/WeightSaturationLimit.lean) | Block subadditivity (Eq. (3.25)), Fekete limit `θ(ρ)`, monotonicity, convexity, `O(n)` variance (Eq. (3.24)), and `L²` / in-probability convergence |
| [`WeightSaturation.lean`](Papers/arxiv_2504_06999/WeightSaturation.lean) | Lower-tail Chernoff (Eq. (3.26)), exponential lower tail (Eq. (3.29)), `0 < θ(ρ) < μ ρ`, fourth-moment bound (Eqs. (3.32)–(3.33)), a.s. convergence, combined Theorem 3, and `K_{tot}` non-vacuity witness |
| [`Errata.lean`](Papers/arxiv_2504_06999/Errata.lean) | Standing Section 2/3 non-vacuity checks plus verified counterexamples and sharp repairs for all source discrepancies |

## Result Correspondence

| Paper Reference (`arXiv:2504.06999v1`) | Lean Declaration(s) |
| :--- | :--- |
| Section 2, edge length & planar matchings (`K_{n,n}`) | `Papers.arxiv_2504_06999.edgeLength`, `Papers.arxiv_2504_06999.PlanarCompatible`, `Papers.arxiv_2504_06999.IsPlanarMatching`, `Papers.arxiv_2504_06999.toBipartiteSubgraph`, `Papers.arxiv_2504_06999.IsPlanarMatching.subgraph_isMatching`, `Papers.arxiv_2504_06999.isPlanarMatching_iff_exists_orderEmbedding` |
| Section 2, Definition 1 & Figure 1 | `Papers.arxiv_2504_06999.IsLengthConstrainedPlanarMatching`, `Papers.arxiv_2504_06999.figureOneMatching_isLengthConstrainedPlanarMatching` |
| Section 2, Eq. (2.2) & `U_n(L)` | `Papers.arxiv_2504_06999.constrainedEdges`, `Papers.arxiv_2504_06999.constrainedEdgeCount`, `Papers.arxiv_2504_06999.avgEdgeProb`, `Papers.arxiv_2504_06999.maxConstrainedPlanarMatchingSize` |
| Section 2, Theorem 1, Eq. (2.3) (variance bound) | `Papers.arxiv_2504_06999.variance_maxConstrainedPlanarMatchingSize_le` |
| Section 2, Theorem 1, Eq. (2.4) (concentration bound) | `Papers.arxiv_2504_06999.measureReal_maxConstrainedPlanarMatchingSize_between` |
| Section 2, post-Theorem 1 expectation & `L²` convergence | `Papers.arxiv_2504_06999.integral_maxConstrainedPlanarMatchingSize_ge`, `Papers.arxiv_2504_06999.integral_div_expectation_sub_one_sq_le`, `Papers.arxiv_2504_06999.tendsto_l2_maxConstrainedPlanarMatchingSize` |
| Section 2, Eq. (2.5) (Alon–Spencer Cor. A.1.14) | `Papers.arxiv_2504_06999.iIndepFun_bernoulli_chernoff_twoSided` |
| Section 2, Efron–Stein & `H_L` intersection graph (Eqs. (2.6)–(2.13), Figure 2) | `Papers.arxiv_2504_06999.iIndepFun_variance_le_two_sum_efronStein_bound`, `Papers.arxiv_2504_06999.intersectGraph`, `Papers.arxiv_2504_06999.turan_maxPlanarMatchingSize_ge`, `Papers.arxiv_2504_06999.constrainedEdgeCount_formula`, `Papers.arxiv_2504_06999.twice_card_edges_intersectGraph_le` |
| Section 3, Definition 2, `W(P)`, `M_n(τ)`, pivotal edges | `Papers.arxiv_2504_06999.matchingWeight`, `Papers.arxiv_2504_06999.minWeightPlanarMatching`, `Papers.arxiv_2504_06999.optPlanarMatching`, `Papers.arxiv_2504_06999.pivotalEdges`, `Papers.arxiv_2504_06999.numPivotalEdges` |
| Section 3, Eqs. (3.1)–(3.2) | `Papers.arxiv_2504_06999.HasWeightCdfBounds`, `Papers.arxiv_2504_06999.minWeightLowerQuantile`, `Papers.arxiv_2504_06999.minWeightUpperQuantile`, `Papers.arxiv_2504_06999.minWeightVarianceScale` |
| Section 3, Theorem 2(a), Eq. (3.3) | `Papers.arxiv_2504_06999.minWeightPlanarMatching_upper_tail_and_expectation_of_lt_top`, `Papers.arxiv_2504_06999.minWeightPlanarMatching_upper_tail_and_expectation_ennreal` |
| Section 3, Theorem 2(b), Eq. (3.4) | `Papers.arxiv_2504_06999.minWeightPlanarMatching_expectation_ge`, `Papers.arxiv_2504_06999.minWeightPlanarMatching_lower_tail_and_expectation` |
| Section 3, Theorem 2(c), Eq. (3.5) & combined Theorem 2 | `Papers.arxiv_2504_06999.minWeightPlanarMatching_variance_le`, `Papers.arxiv_2504_06999.minWeightPlanarMatching_theorem_two` |
| Section 3, power-law example & Eq. (3.6) | `Papers.arxiv_2504_06999.powerLawCDF`, `Papers.arxiv_2504_06999.powerLaw_concentration`, `Papers.arxiv_2504_06999.powerLaw_expectation_bounds`, `Papers.arxiv_2504_06999.powerLaw_variance_and_l2`, `Papers.arxiv_2504_06999.tendsto_l2_powerLaw_minWeightPlanarMatching` |
| Section 3, subadditivity (Eq. (3.25)) & Fekete limit `θ(ρ)` | `Papers.arxiv_2504_06999.expectedMinWeight`, `Papers.arxiv_2504_06999.expectedMinWeight_add_le`, `Papers.arxiv_2504_06999.weightSaturationLimit`, `Papers.arxiv_2504_06999.tendsto_expectedMinWeight_div`, `Papers.arxiv_2504_06999.monotoneOn_weightSaturationLimit`, `Papers.arxiv_2504_06999.convexOn_weightSaturationLimit` |
| Section 3, Theorem 3(a)–(b) & Eqs. (3.26)–(3.33) | `Papers.arxiv_2504_06999.planarMatchingWeight_lower_chernoff`, `Papers.arxiv_2504_06999.minWeightPlanarMatching_exp_neg_tail`, `Papers.arxiv_2504_06999.weightSaturationLimit_pos`, `Papers.arxiv_2504_06999.expectedMinWeight_one_lt_mean`, `Papers.arxiv_2504_06999.weightSaturationLimit_lt_mul`, `Papers.arxiv_2504_06999.tendstoInMeasure_minWeightPlanarMatching_saturation`, `Papers.arxiv_2504_06999.minWeightPlanarMatching_fourth_moment_le`, `Papers.arxiv_2504_06999.tendsto_ae_minWeightPlanarMatching_saturation`, `Papers.arxiv_2504_06999.minWeightPlanarMatching_theorem_three` |
| Section 3, joint `K_{tot}` witness | `Papers.arxiv_2504_06999.nonvacuity_theorem_three_uniformMeasure` |
| Section 3, Eq. (3.10) & Appendix Eq. (A.1) | `Papers.arxiv_2504_06999.card_planarMatchingsOfCard`, `Papers.arxiv_2504_06999.choose_le_mul_exp_div_pow`, `Papers.arxiv_2504_06999.measureReal_maxPlanarMatchingSize_ge_le`, `Papers.arxiv_2504_06999.integral_maxPlanarMatchingSize_le` |

## Formalization Notes

This section records minor mathematical discrepancies and unstated side conditions observed in `arXiv:2504.06999v1` (`min_plan_pap_rev_sub.tex`), together with their Lean-verified counterexamples in [`Errata.lean`](Papers/arxiv_2504_06999/Errata.lean) and sharp repairs used in the main theorems (all proved strictly under standard Lean axioms).

1. **Theorem 1, Eq. (2.4): symbol typo and unstated bounds `1 ≤ L ≤ n`**
   - *Source statement*: Eq. (2.4) writes `M_n` in the concentration event instead of `U_n` (the `L`-constrained maximum matching size defined just prior to Eq. (2.2)), and Theorem 1 omits the condition `1 ≤ L ≤ n` used in Eq. (2.11) (where `ζ_L ≤ 3 n L` requires `1 ≤ L` and the exact formula requires `L ≤ n`) and in Eq. (2.13).
   - *Counterexamples*:
     - When `L > n` (`n = 1`, `L = 1000`, `p ≡ 1/2`), `Papers.arxiv_2504_06999.counterexample_mn_inhom_L_gt_n` verifies `P(n p_av / (28 L) ≤ U_1 ≤ 9 n p_av L / 2) = 1 / 2 < 1 - 2 exp(-n p_av L / 16)`.
     - When `0 < L < 1` (`n = 10^7`, `L = 10^{-5}`, `p ≡ 1/2`), `Papers.arxiv_2504_06999.counterexample_mn_inhom_L_lt_one` verifies `U_n ≤ n < n p_av / (28 L)` everywhere, so the concentration event has probability `0 < 1 - 2 exp(-n p_av L / 16)`.
   - *Repair*: `Papers.arxiv_2504_06999.measureReal_maxConstrainedPlanarMatchingSize_between` makes `1 ≤ n` and `1 ≤ L ≤ n` explicit for `U_n(L)`.

2. **Proof of Theorem 1: symmetric-copy Efron–Stein factor (Eqs. (2.6)–(2.8)) and post-Theorem 1 exponent**
   - *Source text*: In the proof of Eq. (2.3), Eq. (2.6) omits the `1 / 2` factor in the symmetric-copy Efron–Stein inequality, obtaining `var(U_n) ≤ 4 E[U_n]` after Eq. (2.8) despite Eq. (2.3) stating `var(U_n) ≤ 2 E[U_n]`. Immediately after Theorem 1, the expectation lower bound also writes `exp(-3 n p_av L / 32)` where Eq. (2.4) provides `2 exp(-n p_av L / 16)`.
   - *Repair*: Applying the standard `1 / 2` factor in `Papers.arxiv_2504_06999.iIndepFun_variance_le_two_sum_efronStein_bound` recovers the stated `2 E[U_n]` bound directly in `Papers.arxiv_2504_06999.variance_maxConstrainedPlanarMatchingSize_le`. For `E[U_n]`, `Papers.arxiv_2504_06999.integral_maxConstrainedPlanarMatchingSize_ge_div_three` proves the stronger deterministic lower bound `n p_av / 3 ≤ E[U_n]`, yielding `Papers.arxiv_2504_06999.integral_maxConstrainedPlanarMatchingSize_ge`.

3. **Proof of Theorem 1: vertex incidence count `≤ 2L` (after Figure 2)**
   - *Source text*: In the edge-count estimate for `H_L` following Figure 2, the text states that any vertex in `K_{n,n}` is adjacent to at most `2L` edges of length at most `L`.
   - *Counterexample & repair*: Because zero-length and both endpoint directions are included, a vertex can be incident to up to `2 ⌊L⌋ + 1` edges of length at most `L` (`Papers.arxiv_2504_06999.counterexample_adjacent_constrainedEdges_gt_two_mul` shows vertex `u_1` in `K_{3,3}` with `L = 1` has `3 > 2 · 1` incident constrained edges, and `Papers.arxiv_2504_06999.card_constrainedEdges_fst_le` proves the sharp bound `2 ⌊L⌋ + 1`). Nevertheless, the final conflict-degree estimate `6 L^2` (and `2m ≤ 6 Q L^2`) remains valid for all `L ≥ 0` via the exact quadrant bound `2 ⌊L⌋^2 + 3 ⌊L⌋ ≤ 6 L^2` (`Papers.arxiv_2504_06999.card_planarConflict_constrainedEdges_le` and `Papers.arxiv_2504_06999.twice_card_edges_intersectGraph_le`).

4. **Section 3, Eq. (3.1): CDF envelope monotonicity typo**
   - *Source text*: The sentence introducing Eq. (3.1) writes `"non-increasing functions 0 ≤ F_{low}(x) ≤ F_{up}(x) ≤ 1"` where non-decreasing cumulative distribution bounds are intended.
   - *Repair*: `Papers.arxiv_2504_06999.HasWeightCdfBounds` requires `Monotone F_low` and `Monotone F_up`.

5. **Section 3, Eq. (3.2) and power-law example: quantile boundaries `t_n = ∞` (`τ ≥ n / 8`) and `s_n = 0`**
   - *Source text*: Eq. (3.2) defines `s_n = inf {x > 0 : F_up(x) ≥ (τ / (64 n))^2}` and `t_n = sup {x > 0 : F_low(x) ≤ (8 τ / n)^2}` over `(0, ∞)` and uses both as finite positive reals throughout Theorem 2 and the power-law example (`t_n = (8τ/n)^{2/α}` before Eq. (3.6)).
   - *Counterexamples*:
     - Whenever `τ ≥ n / 8` and `F_low ≤ 1`, `(8 τ / n)^2 ≥ 1 ≥ F_low(x)` for all `x > 0`, so `t_n = ∞` (`Papers.arxiv_2504_06999.minWeightUpperQuantile_eq_top_of_ge_div_eight` and `Papers.arxiv_2504_06999.counterexample_minWeightUpperQuantile_uniform_eq_top` at `n = 8`, `τ = 1`).
     - Without right-continuity of `F_up` at `0` (`F_up(x) → 0` as `x → 0^+`), taking `F_up(0) = 0` and `F_up(x) = 1` for `x > 0` satisfies every stated Section 3 condition for `TauCeti.Probability.uniformMeasure 0 1` yet yields `s_n = 0` (`Papers.arxiv_2504_06999.counterexample_minWeightLowerQuantile_eq_zero`).
   - *Repair*: Formalizing `s_n`, `t_n`, and `c_n` in `ℝ≥0∞` avoids real-division/supremum totalization artifacts: `Papers.arxiv_2504_06999.minWeightPlanarMatching_upper_tail_and_expectation_ennreal` covers all `1 ≤ τ ≤ n` (while `Papers.arxiv_2504_06999.minWeightPlanarMatching_upper_tail_and_expectation_of_lt_top` handles `t_n < ∞`), `Papers.arxiv_2504_06999.powerLaw_concentration` and `Papers.arxiv_2504_06999.powerLaw_expectation_bounds` handle `τ ≥ n / 8` directly via `w(e) ≤ 1` a.s. (yielding `M_n(τ) ≤ n ≤ 8 τ ≤ 8^{1+2/α} τ (τ/n)^{2/α}`), and `Papers.arxiv_2504_06999.minWeightLowerQuantile_pos_of_tendsto_zero` establishes `0 < s_n` under right-continuity at `0`.

6. **Theorem 2(a) ceiling rounding and Theorem 2(c) finite-`n` estimate (Eqs. (3.3), (3.5), (3.22)–(3.23))**
   - *Source text*: The proof of Theorem 2(a) treats `n / (4τ)` and `τ` as integers and concludes `M_n(τ) ≤ 2 τ t_n`; the end of the proof of Theorem 2(c) (after Eq. (3.23)) assumes `n P(E_count^c) ≤ 1` for large `n`.
   - *Repair*: With `k = ⌊n / ⌈2τ⌉⌋` blocks of size `k × k`, extracting `⌈τ⌉ < 2 τ` good segments gives the valid upper constant `4 τ t_n` (paired with `max 4 √M₂` in `Papers.arxiv_2504_06999.minWeightPlanarMatching_upper_tail_and_expectation_of_lt_top`). In Theorem 2(c), using explicit tail exponents `α₂ = 31 / 1024` and `β₂ = 1 / 4`, we verify `n (exp(-α₂ (log n)^6) + exp(-β₂ (log n)^2)) ≤ 30` for every `n ≥ 1`, so `Var[M_n(τ)] ≤ γ c_n` holds unconditionally for all `n ≥ 1` (`Papers.arxiv_2504_06999.minWeightPlanarMatching_variance_le`).

7. **Theorem 3 proof details (Eqs. (3.24)–(3.25) and Eq. (3.30))**
   - *Source text*:
     - Eq. (3.24) invokes Theorem 2 (`s_n, t_n`) for `τ = ρ n` (`0 < ρ ≤ 1`) even though `t_n = ∞` for `ρ ≥ 1 / 8`; the paragraph before Eq. (3.25) writes `"maximum weight planar matching"` in `K_2` instead of minimum weight; the paragraph after Eq. (3.25) picks `ρ n` diagonal edges without ceiling rounding.
     - Just before Eq. (3.30), the proof selects integer `r` with `1 / r ≤ ρ < 1 / (r - 1)`, notes `1 ≤ ρ r < 2`, and claims that `M_r(ρ r)` is the minimum weight of a single edge in `K_{r,r}`.
   - *Counterexample & repair*: Whenever `1 < ρ r < 2`, any planar matching of size at least `ρ r` must contain at least `⌈ρ r⌉ = 2` edges, so `M_r(ρ r)` is strictly larger than the minimum single-edge weight (`Papers.arxiv_2504_06999.counterexample_line_748_not_single_edge` for `ρ = 3/4, r = 2`, `w ≡ 1`, and `Papers.arxiv_2504_06999.minWeightPlanarMatching_one_lt_of_pos` for all strictly positive edge weights).
     - `Papers.arxiv_2504_06999.variance_minWeightPlanarMatching_linear_le` proves `Var[M_n(ρ n)] ≤ 2 M₂ n` directly via Efron–Stein without quantiles;
     - `Papers.arxiv_2504_06999.expectedMinWeight_le_ceil_mul` uses `⌈ρ n⌉ ≤ n` diagonal edges (`E[M_n(ρ n)] ≤ (ρ n + 1) μ`, whence `θ(ρ) ≤ μ ρ`);
     - `Papers.arxiv_2504_06999.weightSaturationLimit_lt_mul` chooses `r := ⌊1 / ρ⌋ + 1 ≥ 2` so that `1 / r < ρ < 1`, applies `Papers.arxiv_2504_06999.expectedMinWeight_one_lt_mean` to `M_r(1)` (`< μ`), and uses `Papers.arxiv_2504_06999.convexOn_weightSaturationLimit` between `1 / r` and `1` to prove `θ(ρ) < μ ρ` cleanly for all `0 < ρ < 1`.

8. **Section 3, Eq. (3.10) & Appendix proof (Eq. (A.1))**
   - *Source text*: In the Appendix proof of Eq. (3.10) (after Eq. (A.1)), the expectation bound prints `M_n` inside `E[M_n] ≤ 1 + ∑_{t ≥ 1} P(M_n ≥ t)` where `R_n` is meant, and assumes `4 e n √p + 2 ≤ 16 e n √p` whenever `4 e n √p ≥ 1 / 2`.
   - *Counterexample & repair*: `Papers.arxiv_2504_06999.counterexample_line_790_arithmetic` verifies `16 e n √p = 2 < 5 / 2 = 4 e n √p + 2` at `4 e n √p = 1 / 2`. Splitting instead at `4 e n √p = 1` proves `E[R_n] ≤ 16 e n √p` uniformly across all `n` and `p_up ≥ 0` in `Papers.arxiv_2504_06999.integral_maxPlanarMatchingSize_le`.
