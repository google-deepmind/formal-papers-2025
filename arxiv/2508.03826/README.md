# Identity Testing for Stochastic Languages (`arXiv:2508.03826`)

Lean 4 (`v4.36.0`) formalization of Smayan Agarwal, Shobhit Singh, and Aalok Thakkar, *Identity Testing for Stochastic Languages* (`arXiv:2508.03826`), developed under `namespace Papers.arxiv_2508_03826` using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, examples, lemmas, theorems, and algorithms of `arXiv:2508.03826` are addressed: every valid result is proved in full, the irreparably false appendix lemma (`thrm:app:kl`, `main.tex:808-824`) is formally refuted under all standing and local hypotheses in both forward and reverse Kullback–Leibler divergence (see [Refuted Key Results](#refuted-key-results)), and three repairable claims are accompanied by counterexamples to their literal formulations together with sharp repaired theorems (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Identity Testing for Stochastic Languages*
- **Author(s)**: Smayan Agarwal, Shobhit Singh, Aalok Thakkar
- **Copyright**: Copyright © 2025 Smayan Agarwal, Shobhit Singh, Aalok Thakkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.03826v1 (`arXiv:2508.03826v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

Modules directory: [`Papers/arxiv_2508_03826/`](Papers/arxiv_2508_03826/) (`Papers.arxiv_2508_03826.*`).

| Module | Summary |
| :--- | :--- |
| `Papers.arxiv_2508_03826.Defs` | `NonemptyWord` (`Σ⁺`), `FormalSeries`, Cauchy product (`cauchyProd`, `cauchyPowSucc`), `StochasticLanguage` (`equivPMF`), `diracDist`, `convexComb`, `cauchyProdDist`, `l1Dist`, `linftyDist`, `tailMass`, `IsSubexponentialDist`, `klDivergence`, and the zeta and Poisson examples (`zetaDist`, `poissonDist`). |
| `Papers.arxiv_2508_03826.Automata` | `CostRegisterAutomaton`, `AffineCRA`, `LinearCRA`, `WeightedAutomaton`, expressiveness equivalences (`affineCRA_expressive_equiv_linearCRA`, `linearCRA_equiv_weightedAutomaton`), and strict inclusions `nonnegRational_ssubset_rational` and `rational_ssubset_stochastic`. |
| `Papers.arxiv_2508_03826.Undecidability` | Undecidability of total-weight-one (`cra_totalWeight_eq_one_undecidable`) and stochasticity (`cra_isStochastic_undecidable`) for CRAs, and undecidability of non-negativity for linear CRAs (`linearCRA_nonneg_undecidable`) via Post's Correspondence Problem. |
| `Papers.arxiv_2508_03826.LinearSystems` | Total-weight linear systems for non-negative linear CRAs (`nonnegLinearCRA_totalWeight_of_unique_nonneg_solution`, `nonnegLinearCRA_totalWeight_nonempty_system`), Example `ex:count-as` (`countAsCRA`), counterexamples to the literal system statement, DFA product (`LinearCRA.prodDFA`), and cubic-time Gaussian elimination (`gaussElim`, `regularWeight_gaussElim_cubic`). |
| `Papers.arxiv_2508_03826.Approximation` | `geometricDist`, `geometricDist_isNonnegRational`, Dirac approximation (`l1Dist_dirac_geometric`, `exists_geometric_l1Dist_dirac_lt`), universal `ℓ₁`/`ℓ∞` approximation (`universal_approximation_l1`, `universal_approximation_linfty`), and formal refutations of Lemma `thrm:app:kl`. |
| `Papers.arxiv_2508_03826.SRE` | Associativity and fixpoint uniqueness in the Cauchy algebra (`cauchyProd_assoc`, `unique_cauchy_fixpoint`), discounted Kleene star closure (`discountedKleeneStar_isStochastic`, `geometricDist_eq_discountedKleeneStar_dirac`), inductive `SRE` syntax and semantics (`SRE.eval`), and soundness into non-negative rational stochastic languages (`SRE.eval_isNonnegRational`). |
| `Papers.arxiv_2508_03826.KleeneSchutzenberger` | Live-state trimming and Cauchy-algebra state elimination (`exists_sre_of_isNonnegRational`), full stochastic Kleene–Schützenberger equivalence (`kleene_schutzenberger_stochastic`), and `ℓ₁`/`ℓ∞` density of SREs (`sre_dense_l1`, `sre_dense_linfty`). |
| `Papers.arxiv_2508_03826.Truncation` | Recursive tail-mass bounds (`tailMass_convexComb`, `tailMass_cauchyProdDist_le`, `tailMass_discountedKleeneStar_le`), sub-exponential threshold (`subexponential_tailMass_lt`), counterexample to literal SRE rule (c) (`paperSRETruncLen_counterexample`), repaired truncation (`sreTruncLen`, `tailMass_sreTruncLen_lt`), `SRE.isSubexponential`, finite sink-collapsed domain `TruncDomain`, and `ℓ₁` truncation distortion bounds (`two_mul_dist_truncPMF_le_l1Dist`, `l1Dist_le_two_mul_dist_truncPMF_add_two_tail`). |
| `Papers.arxiv_2508_03826.TolerantL1Jackson` | Chebyshev–Jackson polynomial approximation of `x ↦ |x - q|` on `[0, 4 Δ]` (`exists_abs_sub_poly_small`) and `t ↦ |t|` on `[-1, 1]` (`exists_abs_poly_unit`) with explicit degree and power-basis coefficient bounds. |
| `Papers.arxiv_2508_03826.TolerantL1Poisson` | Poisson distribution and Chernoff tail bounds (`poissonPMF`, `poissonPMF_upper_tail_le_of_le`, `poissonPMF_upper_tail_le_of_ge`, `poissonPMF_lower_tail_le`), unbiased falling-factorial polynomial estimators (`shiftedDescEst`, `tsum_shiftedDescEst`, `tsum_shiftedDescEst_sq`), and the Poissonization coupling (`poissonCounts`, `bind_poissonCounts_some`). |
| `Papers.arxiv_2508_03826.TolerantL1Moments` | Finite-domain empirical `ℓ₁` fallback (`empL1Tester`, `empL1Tester_tolerant`), symmetric clamping (`clamp`), Poisson polynomial-estimator moments (`tsum_polyDescEst_eq`, `var_polyDescEst_le`), and product-Poisson variance decoupling (`piFin_pair_var_sum_le`). |
| `Papers.arxiv_2508_03826.TolerantL1Tails` | Numeric growth bounds, hybrid bin estimators (`smallBinPoly`, `unitAbsPoly`, `smallBinEst`, `largeBinEst`, `binEst`), and conditional Poisson tail/moment bounds (`small_S_compl_prob_le`, `small_S_mem_prob_le`, `large_S_compl_prob_le`, `large_S_mem_prob_le`, `large_emp_flip_prob_le`). |
| `Papers.arxiv_2508_03826.TolerantL1SmallBin` | Clamping bias helper (`clamp_bias_le_of_mean`) and small-bin (`q₀ ≤ Δ₀`) conditional bias/variance bounds (`smallBinEst_moments`). |
| `Papers.arxiv_2508_03826.TolerantL1Bins` | Per-bin bias and variance bounds for large-`q₀` bins (`largeBinEst_moments`, unified `binEst_moments`). |
| `Papers.arxiv_2508_03826.TolerantL1` | Unconditional sublinear `O(k / ((ε₂ - ε₁)² log k))` finite-domain tolerant `ℓ₁` tester (`valiantSamples`, `valiantSamples_le`, `valiantL1Tester`, `valiantL1Tester_tolerant`). |
| `Papers.arxiv_2508_03826.Testing` | Zero-gap `ℓ₁` impossibility (`no_zero_gap_l1_identity_tester_strict`, `no_zero_gap_l1_identity_tester`), tail-mass `ℓ₁` counterexample (`tail_l1_exceeds_max_counterexample`), truncation lifting (`isTolerantL1Tester_liftTrunc`), majority amplification (`majorityTester`), exact `O(√k / ε²)` SRE identity tester (`sreExactIdentityTester_correct`), and `(ε, 5ε / 3)`-tolerant `O(k / (ε² log k))` SRE identity tester (`sreTolerantSamples_le`, `sreTolerantIdentityTester_correct`). |
| `Papers.arxiv_2508_03826.LinftyTesting` | Heavy-hitter coverage (`heavyHitters_covered_prob_ge`), uniform `ℓ∞` empirical concentration (`empirical_linfty_error_prob_le`), two-stage `ℓ∞` identity tester (`linfty_twoStage_tester_correct`), and concrete binary-alphabet joint non-vacuity witnesses (`witness_kleene_schutzenberger`, `witness_sre_testing`, `witness_linfty_testing`). |

## Mapping to `main.tex`

All Lean identifiers below live in `namespace Papers.arxiv_2508_03826`.

| Paper item (`main.tex` location) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Def. Semiring (`main.tex:172-180`) | Mathlib `Semiring` | Reused |
| Def. Formal Power Series (`main.tex:182-185`) | `NonemptyWord`, `FormalSeries`, `cauchyProd` | Faithful |
| Def. `def:stochastic-language` (`main.tex:189-193`) | `IsStochasticLanguage`, `StochasticLanguage`, `StochasticLanguage.equivPMF` | Faithful |
| Ex. `ex:zeta-example` (`main.tex:201-207`) | `zetaDist`, `zetaSeries_totalWeight`, `zetaDist_not_summable_length`, `zetaDist_not_subexponential` | Faithful |
| Ex. `ex:poisson-power-series` (`main.tex:209-217`) | `poissonDist`, `poissonSeries_totalWeight`, `poissonDist_isSubexponential` | Faithful |
| Def. Dirac Distribution (`main.tex:221-230`) | `diracDist`, `finiteSupport_eq_convexCombination_dirac` | Faithful |
| Def. Cost Register Automata (`main.tex:238-257`) | `CostRegisterAutomaton`, `AffineCRA`, `LinearCRA` | Faithful |
| Lemma `lem:cra-undecidability` (`main.tex:310-318`) | `cra_totalWeight_eq_one_undecidable`, `cra_isStochastic_undecidable` | Faithful |
| Def. `def:weighted` & equivalence (`main.tex:323-342`) | `WeightedAutomaton`, `linearCRA_equiv_weightedAutomaton` | Faithful |
| Def. `def:stochastic-rational` (`main.tex:346-355`) | `IsRationalStochasticLanguage`, `IsNonnegRationalStochasticLanguage` | Faithful |
| Lemma `thm:lin-cra-undecidability` (`main.tex:360-362`) | `linearCRA_nonneg_undecidable` | Faithful |
| Remark strict hierarchy (`main.tex:366-368`) | `nonnegRational_ssubset_rational`, `rational_ssubset_stochastic` | Faithful |
| Ex. `ex:count-as` (`main.tex:458-471`) | `countAsCRA`, `countAsCRA_unique_sol`, `countAsCRA_hasSum_of_two_lt`, `countAsCRA_four_isStochastic`, `countAsCRA_not_summable_of_le_two` | Faithful |
| Thm. `thm:linear-system-convergence` (`main.tex:485-495`) | `linearSystem_unique_not_implies_summable`, `linearSystem_sum_nonempty_shift_counterexample`, `nonnegLinearCRA_totalWeight_of_unique_nonneg_solution`, `nonnegLinearCRA_totalWeight_nonempty_system` | Counterexamples + sharp repairs (see Formalization Notes) |
| Thm. Regular-language weight (`main.tex:501-517`) | `LinearCRA.prodDFA`, `gaussElim`, `gaussElim_ops_le_cubic`, `regularWeight_gaussElim_cubic` | Faithful |
| Def. `def:kleene-dist` (`main.tex:531-541`) | `geometricDist`, `geometricDist_isNonnegRational` | Faithful |
| Lemma `thm:dirac-approx` (`main.tex:545-558`) | `l1Dist_dirac_geometric`, `exists_geometric_l1Dist_dirac_lt` | Faithful |
| Thm. `thm:universal-sup-approx` (`main.tex:562-583`) | `universal_approximation_l1`, `universal_approximation_linfty` | Faithful |
| Def. `def:discounted-kleene` (`main.tex:591-600`) | `discountedKleeneStar`, `geometricDist_eq_discountedKleeneStar_dirac` | Faithful |
| Def. SRE syntax & semantics (`main.tex:605-611`) | `SRE`, `SRE.eval` | Faithful |
| Thm. `thm:sre-equivalence` & density (`main.tex:616-623`) | `SRE.eval_isNonnegRational`, `exists_sre_of_isNonnegRational`, `kleene_schutzenberger_stochastic`, `sre_dense_l1`, `sre_dense_linfty` | Faithful |
| Exponential decay of SREs (`main.tex:523, 659`) | `SRE.isSubexponential`, `subexponential_tailMass_lt` | Faithful |
| SRE truncation rules (a)–(d) (`main.tex:652-660`) | `paperSRETruncLen_counterexample`, `sreTruncLen`, `tailMass_sreTruncLen_lt` | Counterexample + sharp repair (see Formalization Notes) |
| Def. Identity Testing (`main.tex:629-636`), Alg. `alg:l1-identity-tester` (`main.tex:665-692`), Thm. `thm:correctness` (`main.tex:699-716`) | `no_zero_gap_l1_identity_tester_strict`, `no_zero_gap_l1_identity_tester`, `tail_l1_exceeds_max_counterexample`, `isTolerantL1Tester_liftTrunc`, `sreExactIdentityTester_correct`, `valiantL1Tester_tolerant`, `valiantSamples_le`, `sreTolerantSamples_le`, `sreTolerantIdentityTester_correct` | Counterexamples + sharp repairs (see Formalization Notes) |
| Def. `def:subexp` (`main.tex:761-767`) | `IsSubexponentialDist` | Faithful |
| Def. KL Divergence (`main.tex:771-783`) | `klDivergence` (via `InformationTheory.klDiv`) | Faithful |
| Thm. `thrm:app:affine` (`main.tex:788-806`) | `affineCRA_expressive_equiv_linearCRA` | Faithful |
| Lemma `thrm:app:kl` (`main.tex:808-824`) | `not_kl_dense_geometric_of_nontrivial`, `refutation_thrm_app_kl_forward`, `not_reverse_kl_dense_geometric`, `refutation_thrm_app_kl_nonvacuous` | Refuted (see Refuted Key Results) |
| Lemma `thrm:app:sre` (`main.tex:826-871`) | `discountedKleeneStar_isStochastic` | Faithful |
| Alg. `alg:linfty` (`main.tex:873-903`) | `linftyTwoStageTester`, `linfty_twoStage_tester_correct` | Faithful (see Formalization Notes) |
| Lemma `lemma:infity-1` (`main.tex:905-915`) | `heavyHitters_covered_prob_ge` | Faithful |
| Lemma `lemma:infity-2` (`main.tex:917-929`) | `empirical_linfty_error_prob_le` | Faithful |

## Upstream Reuse (`Mathlib`, `Cslib`, `CslibFrontier`, `PaperLib`)

- **`Mathlib`**: `PMF` (`Mathlib.Probability.ProbabilityMassFunction.Basic`), `InformationTheory.klDiv` (`Mathlib.InformationTheory.KullbackLeibler.Basic`), `DFA` (`Mathlib.Computability.DFA`), `Matrix`, `Computable`/`ComputablePred`, `hasSum_zeta_two`, `Real.exp_eq_exp_ℝ`, and `Summable`/`HasSum` infrastructure.
- **`Cslib`**: `Cslib.Probability.StatisticalDistance` (total variation metric on `PMF` via `Cslib.Probability.PMF.instMetricSpace`).
- **`CslibFrontier`**:
  - `CslibFrontier.Computability.PostCorrespondence.{Basic, Undecidable}`: PCP undecidability (`Cslib.Computability.PCP.not_decidable`) used for both `lem:cra-undecidability` and `thm:lin-cra-undecidability`.
  - `CslibFrontier.Computability.PropertyTesting.Distribution.{Basic, IdentityReduction}`: `DistributionTester`, `acceptProb`, `IsTester`, `identityTester`, and `isTester_identityTester` (finite-domain `O(√k / ε²)` identity testing) lifted to infinite stochastic languages via `truncPMF`.
  - `CslibFrontier.Probability.{Concentration, IID, IID.Occurrence}`: `iid`, `occurrenceCount`, `iid_card_ge_le` (for `majorityTester` amplification to confidence `0.8`), and `pi_sum_abs_sub_mean_ge_card_mul` (Hoeffding concentration used for `empiricalProb_hoeffding`; `occurrenceCount` is used in `empL1Tester_tolerant`).
- **`PaperLib`**:
  - `PaperLib.Analysis.Approximation.{ChebyshevJackson, Jackson.Direct}` and `PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis`: Jackson kernel (`AddCircle.circleJacksonMean`), Chebyshev coefficient bounds (`abs_coeff_T_le_three_pow`), and unit-interval approximation (`exists_chebyshevJackson_poly_unit`) used in `TolerantL1Jackson` for the `O(k / (ε² log k))` tolerant `ℓ₁` tester.

## Refuted Key Results

- **Lemma 4 (`thrm:app:kl`, `main.tex:808`, `arXiv:2508.03826`)** — claims that finite convex combinations of geometric distributions are dense in the space of sub-exponential distributions with respect to Kullback–Leibler divergence (`main.tex:808-824`). Formally refuted in forward KL for every finite nontrivial alphabet (`[Finite A] [Nontrivial A]`, i.e., `|A| ≥ 2`) by `Papers.arxiv_2508_03826.refutation_thrm_app_kl_forward` and `Papers.arxiv_2508_03826.not_kl_dense_geometric_of_nontrivial` (showing `D_KL(uniformGeomDist ‖ q) = ⊤` for every finite convex combination `q` of geometric distributions), and in reverse KL for every countable alphabet `[Countable A]` and any word `w : NonemptyWord A` (even on a singleton alphabet) by `Papers.arxiv_2508_03826.not_reverse_kl_dense_geometric` (showing `D_KL(q ‖ diracDist w) = ⊤`), with concrete standing-hypothesis non-vacuity on `Bool` witnessed by `Papers.arxiv_2508_03826.refutation_thrm_app_kl_nonvacuous`.

Downstream results not formalized (depend on refuted Lemma 4, `thrm:app:kl`): none.

## Formalization Notes

1. **Theorem `thm:linear-system-convergence` (`main.tex:485-495`, `arXiv:2508.03826`) and Theorem 2 (`main.tex:501-517`, `arXiv:2508.03826`)**:
   - The literal statement of Theorem 1 (`thm:linear-system-convergence`) asks only that `{s_q}` be the unique solution to `s_q = μ_q + ∑_σ A_{q,σ}ᵀ s_{q'}` and concludes `∑_{w ∈ Σ⁺} ⟦A⟧(w) = s_{q₀}ᵀ x_init`. Two subtle issues arise:
     1. *Non-negativity of the solution*: Even for a non-negative linear CRA, uniqueness of a real solution does not guarantee convergence when the spectral radius exceeds `1` (as in `ex:count-as` with `k = 2`, where `I - M` is invertible with a negative solution while the series diverges). Witnessed in `Papers.arxiv_2508_03826.linearSystem_unique_not_implies_summable`.
     2. *Empty-word offset*: The system `s_q = μ_q + ∑_σ A_{q,σ}ᵀ s_{q'}` includes the length-0 term `μ_q`, so when convergent its value is `μ_{q₀}ᵀ x_init + ∑_{w ∈ Σ⁺} ⟦A⟧(w)` rather than `∑_{w ∈ Σ⁺} ⟦A⟧(w)`. Witnessed in `Papers.arxiv_2508_03826.linearSystem_sum_nonempty_shift_counterexample`.
   - **Sharp repairs**: For a non-negative linear CRA whose linear system admits a unique non-negative solution `s ≥ 0` (the condition discussed in prose immediately after `thm:linear-system-convergence` at `main.tex:497`), the series over all words `List A` converges to `s_{q₀}ᵀ x_init` (`Papers.arxiv_2508_03826.nonnegLinearCRA_totalWeight_of_unique_nonneg_solution`), and the shifted system `t_q = ∑_σ A_{q,σ}ᵀ (μ_{q'} + t_{q'})` computes `∑_{w ∈ Σ⁺} ⟦A⟧(w)` directly (`Papers.arxiv_2508_03826.nonnegLinearCRA_totalWeight_nonempty_system`).
   - **Theorem 2 (`Papers.arxiv_2508_03826.regularWeight_gaussElim_cubic`, `main.tex:501-517`)** reduces regular-language weight computation to the synchronized product `M.prodDFA B` and pivoted Gaussian elimination (`gaussElim`), and accordingly inherits the Theorem 1 repairs: non-negativity of the CRA (`M.IsNonneg`), nonsingularity of `1 - (M.prodDFA B).stepMatrix` (`IsUnit (Matrix.reindex e e (1 - (M.prodDFA B).stepMatrix)).det`), non-negativity of the linear-system solution (`hsol_nn`), and subtraction of the empty-word term `(M.prodDFA B).finVec (M.q₀, B.start) i` from `x`.

2. **Lemma 4 (`thrm:app:kl`, `main.tex:808-824`, `arXiv:2508.03826`)**:
   - The proof sketch in `main.tex:814-821` truncates `D` to finite support `D_L` and invokes Pinsker's inequality in the reverse direction as well as a triangle inequality for KL divergence. As formalized in [Refuted Key Results](#refuted-key-results) (`Papers.arxiv_2508_03826.not_kl_dense_geometric_of_nontrivial`, `Papers.arxiv_2508_03826.refutation_thrm_app_kl_forward`, `Papers.arxiv_2508_03826.not_reverse_kl_dense_geometric`, `Papers.arxiv_2508_03826.refutation_thrm_app_kl_nonvacuous`), the statement is false in both forward and reverse KL divergence.

3. **SRE truncation rule (c) (`main.tex:656`, `arXiv:2508.03826`) and sub-exponential threshold (`main.tex:660` vs. `main.tex:723`)**:
   - Rule (c) sets `θ(r₁ · r₂) = θ(r₁) + θ(r₂)` using the same tail budget `ε / 3` on both operands. By the union bound, `tailMass(r₁ · r₂, θ₁ + θ₂) ≤ tailMass(r₁, θ₁) + tailMass(r₂, θ₂)`, which can exceed `ε / 3` when each operand has tail mass slightly below `ε / 3`. `Papers.arxiv_2508_03826.paperSRETruncLen_counterexample` exhibits a concrete SRE `r = (δ_a)^*_{1/2} · (δ_a)^*_{1/2}` at `ε = 39 / 50` where `paperSRETruncLen r ε = 4` gives tail mass `5 / 16 > 13 / 50 = ε / 3`.
   - **Sharp repair**: Passing a budget parameter `η > 0` recursively and splitting `η / 2` across each operand of concatenation (`Papers.arxiv_2508_03826.sreTruncLen`) guarantees `tailMass r.eval (sreTruncLen r η) < η` for every `η > 0` (`Papers.arxiv_2508_03826.tailMass_sreTruncLen_lt`), yielding `< ε / 3` at `η = ε / 3`.
   - In `main.tex:660`, the sub-exponential length threshold is written `⌈log(ε / C) / log β⌉` (missing the factor `3`), which is written as `⌈log(ε / (3C)) / log β⌉` in `main.tex:723`. `Papers.arxiv_2508_03826.subexponential_tailMass_lt` proves the sharp bound with the factor `3`.

4. **Identity testing specification (`main.tex:629-636`), Theorem `thm:correctness` (`main.tex:699-708`), and tail-mass `ℓ₁` bound (`main.tex:716`, `arXiv:2508.03826`)**:
   - *Zero-gap `ℓ₁` impossibility*: The definition at `main.tex:632-633` (`‖P - Q‖₁ < ε` vs `‖P - Q‖₁ > ε`) and Theorem `thm:correctness` at `main.tex:703-704` (`‖P - Q‖₁ < ε` vs `‖P - Q‖₁ ≥ ε`) have no separation gap between completeness and soundness (in contrast to `main.tex:645-646` and Algorithm `alg:l1-identity-tester` line `675`, which state `‖P - Q‖₁ < ε` vs `‖P - Q‖₁ ≥ 5ε / 3`). Because acceptance probability is Lipschitz in `‖P - Q‖₁` (`Papers.arxiv_2508_03826.abs_acceptProb_sub_le_mul_l1Dist`), no finite-sample tester can satisfy a zero-gap `ℓ₁` specification at confidence `> 1 / 2`. Proved in `Papers.arxiv_2508_03826.no_zero_gap_l1_identity_tester_strict` and `Papers.arxiv_2508_03826.no_zero_gap_l1_identity_tester`.
   - *Tail `ℓ₁` inequality*: The proof sketch at `main.tex:716` bounds `∑_{|x| > θ} |P(x) - Q(x)|` by `max(P_{> θ}, Q_{> θ})`. When `P` and `Q` have disjoint supports above `θ`, this tail `ℓ₁` sum equals `P_{> θ} + Q_{> θ}`, which strictly exceeds `max(P_{> θ}, Q_{> θ})` even when `‖P - Q‖₁ < ε`. Witnessed in `Papers.arxiv_2508_03826.tail_l1_exceeds_max_counterexample`.
   - **Sharp repairs**: Using the sink-collapsed finite-domain map `truncPMF` (which preserves total tail mass as a single symbol `none`, avoiding mass loss when discarding samples), `Papers.arxiv_2508_03826.two_mul_dist_truncPMF_le_l1Dist` and `Papers.arxiv_2508_03826.l1Dist_le_two_mul_dist_truncPMF_add_two_tail` give clean distortion bounds (`isTolerantL1Tester_liftTrunc`). Together with majority amplification (`majorityTester`), we prove:
     - `Papers.arxiv_2508_03826.sreExactIdentityTester_correct`: exact `ℓ₁` identity testing (`P = Q` vs `‖P - Q‖₁ ≥ ε`) at confidence `0.8` with `O(√k / ε²)` samples (reusing `Cslib.DistributionTesting.identityTester`).
     - `Papers.arxiv_2508_03826.sreTolerantIdentityTester_correct` and `Papers.arxiv_2508_03826.sreTolerantSamples_le`: tolerant `ℓ₁` identity testing (`‖P - Q‖₁ < ε` vs `‖P - Q‖₁ ≥ 5ε / 3`, matching `main.tex:645-646, 675`) at confidence `0.8` with `O(k / (ε² log k))` samples via the Valiant–Valiant / Jiao–Han–Weissman Poissonized Chebyshev–Jackson polynomial-approximation estimator on `TruncDomain A θ` (`valiantL1Tester`). Note that `main.tex:684, 706` suppresses the `1 / ε²` dependence in `O(k / log k)` for fixed `ε > 0`; `sreTolerantSamples_le` proves the full `O(k / (ε² log k))` bound explicit in `ε` and `k`.

5. **Two-stage `ℓ∞` identity tester (`alg:linfty`, `main.tex:873-903`) and finite-alphabet convention (`main.tex:129, 183, 326`)**:
   - In `alg:linfty`, sampling only from `Q` to form `H` could miss an `ε`-heavy element of the known distribution `P` when `Q` puts small mass on it; `Papers.arxiv_2508_03826.linftyTwoStageTester` sets `H = H_samp ∪ heavyHitters P ε` (computable from the known `P`), and `Papers.arxiv_2508_03826.linfty_twoStage_tester_correct` proves completeness (`linftyDist P Q ≤ ε / 2`) and soundness (`linftyDist P Q ≥ 2ε`) at confidence `1 - δ` over arbitrary alphabets.
   - Following the paper's standing finite-alphabet convention (`main.tex:129, 183, 326`), `kleene_schutzenberger_stochastic` and `exists_sre_of_isNonnegRational` take `[Finite A]`, while `SRE.eval_isNonnegRational`, `universal_approximation_l1`, `universal_approximation_linfty`, and `linfty_twoStage_tester_correct` hold over arbitrary alphabets.
