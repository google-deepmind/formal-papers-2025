# Efficiency of Constant Log Utility Market Makers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Efficiency of Constant Log Utility Market Makers* (`arXiv:2510.12952v1`) by Maneesha Papireddygari, Xintong Wang, Bo Waggoner, and David M. Pennock.

All sound mathematical results from the paper's Background, Section 2 (`#P`-hardness for CLUM and general symmetric CUMMs), Section 3 (randomized multiplicative approximation of the CLUM cost function `C(q)`), Section 4 (`Ω(N)` exact-pricing query lower bound and `O(log k)` AVL interval-market oracle), and Appendix A (Lemma 5 and the sharp repair of Lemma 7) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three compiled claims in Appendix A (Lemma 4, Lemma 6, and Theorem 2 for the WISH algorithm) are refuted on CLUM-realizable instances by explicit counterexample theorems documented in [Formalization Notes](#formalization-notes).

All declarations live in `namespace Papers.arxiv_2510_12952`.

## Source & Attribution

- **Title**: *Efficiency of Constant Log Utility Market Makers*
- **Author(s)**: Maneesha Papireddygari, Xintong Wang, Bo Waggoner, David M. Pennock
- **Copyright**: Copyright (c) 2025 the author(s) (`arXiv:2510.12952v1` preprint; the AAMAS 2026 LaTeX template in the source archive lists copyright year 2026)
- **Source**: https://arxiv.org/abs/2510.12952v1 (`arXiv:2510.12952v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2510_12952/CLUM.lean` | §1.1 Background, §3 Proposition 3 | CLUM & CUMM cost existence/uniqueness, worst-case loss, convexity, price derivative `∂C/∂q_j = p_j`, cost bounds |
| `Papers/arxiv_2510_12952/BooleanMarket.lean` | §2.1–2.2 | Boolean betting markets (`IsTwoClauseDistinct`, `k < 2^n`), Lemma 1, Proposition 1, parsimonious `2-CNF` normalization `toBooleanMarketCNF` |
| `Papers/arxiv_2510_12952/Complexity.lean` | §2.2–2.3 | `CLUMIndicatorQuery`, Algorithm 1 `#P`-hardness of CLUM pricing, general CUMM `#P`-hardness (Proposition 2) |
| `Papers/arxiv_2510_12952/Approximation.lean` | §3 | Algorithms 2 & 3, Lemma 2, Lemma 3, Theorem 1 |
| `Papers/arxiv_2510_12952/IntervalTree.lean` | §4.3 (Algorithm 4 & supporting functions) | Augmented AVL interval tree with lazy range updates, splitting, merging, and visit bounds |
| `Papers/arxiv_2510_12952/IntervalMarket.lean` | §4.1–4.3 | `Ω(N)` exact-pricing query lower bound (Proposition 4, sharpness at `N = 1`) and end-to-end `O(log k)` (`k ≤ 2U + 1`) AVL oracle theorem |
| `Papers/arxiv_2510_12952/WishAppendix.lean` | Appendix A | Lemma 5, counterexample + sharp repair of Lemma 7, refutations of Lemma 4, Lemma 6, and Theorem 2 |

## Statement Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2510_12952.*`) | Status |
| :--- | :--- | :--- |
| Background Equation (1) (`main.tex:326`) | `existsUnique_clumCost`, `clumCost`, `clumCost_worst_case_loss`, `clumCost_convex` | Formalized |
| Instantaneous & security prices (`main.tex:331–341`) | `clumPrice`, `clumSecurityPrice`, `hasDerivAt_clumCost_update`, `clumPrice_ne_neg_deriv` | Formalized (sign noted) |
| Algorithm 1 & Proposition 1 (`main.tex:381, 402`) | `clumPrice_inv_gap`, `modelCount_eq_floor_inv_clumPrice_of_le`, `modelCount_eq_floor_inv_clumPrice`, `toBooleanMarketCNF`, `CLUMIndicatorQuery`, `clumIndicatorPriceApprox`, `clumIndicatorPriceApprox_reductionQuery`, `countingTuringReducible_SharpTwoSAT_clum`, `countingTuringReducible_SharpSAT_clum`, `clumIndicatorPriceApprox_countingTuringHard`, `clumIndicatorInvPriceFloor`, `clumIndicatorInvPriceFloor_reductionQuery`, `clumIndicatorInvPriceFloor_countingTuringHard` | Formalized |
| Lemma 1 (`main.tex:439`) | `clumCost_sub_mul_lt`, `clumCost_sub_mul_lt_of_twoClauseDistinct` | Formalized |
| §2.3 Proposition 2 (`main.tex:456`) | `existsUnique_cummCost`, `cummCost_sub_mul_lt`, `cummPrice_inv_gap`, `modelCount_eq_floor_inv_cummPrice`, `cummIndicatorPriceApprox`, `cummIndicatorPriceApprox_countingTuringHard`, `cummIndicatorInvPriceFloor`, `cummIndicatorInvPriceFloor_countingTuringHard`, `cumm_general_hypotheses_inhabited`, `cumm_non_inada_no_global_cost` | Formalized |
| Proposition 3 (`main.tex:549`) | `clumCost_bounds` | Formalized |
| Algorithm 2 & Algorithm 3 (`main.tex:574, 599`) | `approxU2`, `costApproxStep`, `costApproxLoop`, `costApprox` | Formalized |
| Lemma 2 (`main.tex:614`) | `costApprox_terminates_in_T_rounds`, `costApproxLoop_stationary` | Formalized |
| Lemma 3 (`main.tex:637`) | `approxU2_abs_gt_le`, `costApprox_accurate_and_contains_cost` | Formalized |
| Theorem 1 (`main.tex:668`) | `costApprox_multiplicative_approx` | Formalized |
| §4.2 Proposition 4 (`main.tex:741`) | `intervalPrice_query_complexity_ge_N`, `intervalPrice_N_one_zero_queries`, `intervalPrice_all_outcomes_eq_one`, `readAllAlgorithm_spec` | Formalized (proof note) |
| §4.3 AVL Interval-Market Oracle (`main.tex:779–925`) | `IntervalTree.init`, `IntervalTree.intervalPurchase`, `IntervalTree.intervalPurchase_spec`, `IntervalTree.height_le_two_mul_log`, `IntervalTree.applyPurchases`, `IntervalTree.applyPurchases_spec` | Formalized |
| Appendix A Lemma 4 (`main.tex:1101`) | `not_lemma_unequal_limits_negS` | Refuted |
| Appendix A Lemma 5 (`main.tex:1147`) | `wishU'_le_two_pow_mul_wishL'` | Formalized |
| Appendix A Lemma 6 (`main.tex:1167`) | `not_lemma_unequal_limits_S` | Refuted |
| Appendix A Lemma 7 (`main.tex:1175`) | `not_wishU_le_two_pow_succ_mul_wishL`, `wishU_le_two_pow_add_two_mul_wishL` | Repaired (`2^(c+2)`) |
| Appendix A Theorem 2 (WISH) (`main.tex:1180`) | `not_wish_sixtyfour_approx`, `wish_standing_hypotheses_inhabited` | Refuted |

## Formalization Notes

1. **Instantaneous price derivative sign (`main.tex:331`, `arXiv:2510.12952v1`)**: The displayed equation writes `p_j = -∂C/∂q_j`, whereas implicit differentiation of the CLUM invariant yields `∂C/∂q_j = p_j > 0`. `Papers.arxiv_2510_12952.hasDerivAt_clumCost_update` proves the exact positive derivative identity, and `Papers.arxiv_2510_12952.clumPrice_ne_neg_deriv` witnesses that `p_j ≠ -∂C/∂q_j`.
2. **Section 2.1–2.2 Boolean betting-market oracle & dyadic precision (`main.tex:367–404`, `arXiv:2510.12952v1`)**: `Papers.arxiv_2510_12952.CLUMIndicatorQuery` subtypes queries to distinct-variable 2-clause formulas (`IsTwoClauseDistinct`) satisfying `k < 2 ^ n` together with a nonnegative rational trade size `q ≥ 0`, an `n`-bit indicator outcome, and a bit-precision `prec : ℕ`. For any initial reserve `C₀ > 0`, the oracle `Papers.arxiv_2510_12952.clumIndicatorPriceApprox` returns the `prec`-bit dyadic approximation `⌊2 ^ prec * p_ω⌋` of the instantaneous price `p_ω` (without hardcoding `C₀ = 1`, `q = 2^n - 1`, or `⌊1 / p_ω⌋`); the reciprocal-floor oracle `clumIndicatorInvPriceFloor` (`clumIndicatorInvPriceFloor_reductionQuery`, `clumIndicatorInvPriceFloor_countingTuringHard`) is also preserved on `CLUMIndicatorQuery`. Algorithm 1 normalizes arbitrary `2-CNF` formulas into `IsTwoClauseDistinct` formulas with `k < 2 ^ n` via `Papers.arxiv_2510_12952.toBooleanMarketCNF` (proved parsimonious in `toBooleanMarketCNF_modelCount`), queries `q = ⌈C₀⌉ · 2^n` at precision `3n + 1`, and recovers the exact model count via `2^(3n + 1) / ⌊2^(3n + 1) · p_ω⌋` (`clumIndicatorPriceApprox_reductionQuery`).
3. **General CUMM regularity conditions & Inada necessity (Proposition 2, `main.tex:456–515`, `arXiv:2510.12952v1`)**: In `Papers.arxiv_2510_12952.cummIndicatorPriceApprox`, `cummIndicatorPriceApprox_countingTuringHard`, `cummIndicatorInvPriceFloor`, and `cummIndicatorInvPriceFloor_countingTuringHard`, `φ'` is explicitly tied to `φ` via `∀ x > 0, HasDerivAt φ (φ' x) x` (deriving continuity and strict monotonicity on `(0, ∞)` from `φ' > 0`), `cummIndicatorPriceApprox` takes parametric `C₀ > 0` and rational `(φf, q, bits, prec)` queries returning `⌊2 ^ prec * p_ω⌋`, and global cost existence invokes the standard Inada boundary condition `Tendsto φ (𝓝[>] 0) atBot`. Joint satisfiability for both CLUM (`φ(x) = log x`) and CRRA (`φ(x) = -x⁻¹`) is witnessed by `Papers.arxiv_2510_12952.cumm_general_hypotheses_inhabited`, while `Papers.arxiv_2510_12952.cumm_non_inada_no_global_cost` proves that `φ(x) = 2√x` satisfies Conditions (1)–(4) yet violates Inada and admits no global cost `C > max q_i` for `C₀ = 1` and `q = (1000, 0)`.
4. **Section 4.2 & 4.3 Proposition 4 sharpness and AVL node bound (`main.tex:741–825`, `arXiv:2510.12952v1`)**:
   - Proposition 4 holds for every `N ≥ 2` (`Papers.arxiv_2510_12952.intervalPrice_query_complexity_ge_N`), and `N ≥ 2` is mathematically sharp: when `N = 1`, the sole nonempty interval security `J = {0}` covers all outcomes and has constant CLUM price `1`, priced with `0` queries (`Papers.arxiv_2510_12952.intervalPrice_N_one_zero_queries`). The paper's proof sketch selects `J = {1, ..., N}` and invokes strict concavity of `C`; however, purchasing one share of every outcome shifts `q` by the all-ones vector, so `C(q + 1) - C(q) = 1` identically (`intervalPrice_all_outcomes_eq_one`), and `C` is convex rather than concave (`clumCost_convex`). Our proof establishes the proposition using the singleton interval `J = {0}`.
   - In Section 4.3, `IntervalTree` tracks explicit closed-open intervals `[key, endKey)` initialized with the single-node tree `init N` covering `[0, N)`, giving `numNodes ≤ 2 * U + 1` after `U` interval purchases (`1` initial node at `U = 0` vs `k ≤ 2 * U` in `main.tex:820`), which yields the same `O(k)` space and `O(log k)` update height bounds (`applyPurchases_spec`).
5. **Appendix A `S`-side ratio lemma (Lemma 7, `main.tex:1175–1177`, `arXiv:2510.12952v1`)**: The paper states `U ≤ 2^(c+1) L` for `L = b_0 + ∑_{i=0}^{n-1} b_{min(i+2, n)} 2^i` and `U = b_0 + ∑_{i=0}^{n-1} b_{max(i-c, 0)} 2^i`. Because the `S`-side lower bound shifts indices by `+2` rather than `+1`, the factor `2^(c+1)` is off by a factor of `2`: `Papers.arxiv_2510_12952.not_wishU_le_two_pow_succ_mul_wishL` gives a concrete non-negative antitone counterexample (`c = 2`, `n = 4`, `b = [1, 1, 1/100, 1/100, 1/100]` where `U > 8 L`), and `Papers.arxiv_2510_12952.wishU_le_two_pow_add_two_mul_wishL` proves the sharp bound `U ≤ 2^(c+2) L` for all `n, c` and all non-negative antitone `b`.
6. **Appendix A probabilistic lemmas and 64-approximation theorem (Lemma 4, Lemma 6, and Theorem 2, `main.tex:1101–1106, 1167–1172, 1180–1182`, `arXiv:2510.12952v1`)**:
   - In Lemma 4 (`main.tex:1101`) and Lemma 6 (`main.tex:1167`), the quantile vector `b_i` is indexed over the *global* ordering of all `2^n` outcomes, whereas `M_i'` and `M_i` take maxima restricted to `Sᶜ` and `S` respectively. When the heaviest global outcomes lie entirely in `S` (or entirely in `Sᶜ`), the level-`0` median `M_0'` (or `M_0`) deterministically stays strictly below `b_{c}` (or `b_1`), violating the claimed lower tail bound with probability `1`. `Papers.arxiv_2510_12952.not_lemma_unequal_limits_negS` (where `M_0' ≤ 1 < 100 = b_2`) and `Papers.arxiv_2510_12952.not_lemma_unequal_limits_S` (where `M_0 ≤ 1 < 100 = b_1`) formally disprove both statements on CLUM-realizable `n = 4` instances (for both filtered `k`-MAP and constrained MAP semantics).
   - In Theorem 2 for the WISH algorithm (`main.tex:1180`), because the algorithm filters the *global* top-`k` outcomes in each random hash slice through `S` and `Sᶜ`, a heavy `Sᶜ` can starve `S` out of the top `k = 12` elements at level `0` and with high probability at all levels `i ≥ 1`. `Papers.arxiv_2510_12952.not_wish_sixtyfour_approx` constructs a CLUM-realizable `n = 7` market (`S = {ω | ω 0 = 1 ∨ ω 1 = 1}`, `k = 12`, `δ = 1/2`, `α = 762 / 1000000`) and proves via pairwise independence and Hoeffding's inequality that the WISH algorithm outputs a 64-approximation of `p_S` with probability strictly below `1 / 4 < 1 / 2` (refuting both `≥ δ` and `≥ 1 - δ`).
   - Standing-hypothesis non-vacuity is witnessed by `Papers.arxiv_2510_12952.wish_standing_hypotheses_inhabited`, and no further compiled results depend on these three claims.

## Reused Upstream Declarations

- **Complexity (`CslibFrontier`)**: `Cslib.Complexity.{SharpTwoSAT,TwoSAT,SharpSAT,CountingTuringReducible,CountingTuringHard,SharpSAT_sharpPHard,countingTuringReducible_trans,ComputableInPolyTime}` and `Cslib.Logic.PL.{CNF,Clause,Literal}` from `CslibFrontier.Computability.Complexity.*` and `CslibFrontier.Logics.Propositional.CNF.*`.
- **Probability & Hashing (`CslibFrontier`)**: `Cslib.median`, `Cslib.median_le`, `Cslib.Probability.affineHash`, `Cslib.Probability.isPairwiseIndependentHash_affineHash`, and `Cslib.Probability.PMF.{uniformOfFintype,pi,pi_map_eval,pi_sum_ge_mean_add_card_mul}` from `CslibFrontier.Foundations.Data.Finset.Median`, `CslibFrontier.Probability.PairwiseIndependentHash.Affine`, `CslibFrontier.Probability.Concentration`, `CslibFrontier.Probability.Product`, and `CslibFrontier.Probability.PMF.*`.
- **Analysis & Combinatorics (`Mathlib`)**: `Real.log`, `HasDerivAt`, `ConvexOn`, `intermediate_value_Icc`, `Nat.fib`, `ZMod 2`, `PMF`, `Finset`.
