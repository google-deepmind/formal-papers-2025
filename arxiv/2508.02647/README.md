# Optimal Adjustment and Combination of Independent Discrete $p$-Values (`arXiv:2508.02647v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, theorems, lemmas, and analytic UMP and
symmetry results from Gonzalo Contador and Zheyang Wu, *"Optimal Adjustment and Combination of
Independent Discrete $p$-Values"*, `arXiv:2508.02647v1`, proved completely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2508_02647`.

## Formalization Notes

All references below refer to the compiled source `main.tex`
(`arXiv:2508.02647v1`).

---

### 1. Unshifted Gaussian-Surrogate Upper Bounds for George's and Edgington's Statistics in Lemma 4

- **Source location**: `arXiv:2508.02647v1`, Section 3, Lemma 4 (`main.tex:395–400`) and its
  proof in Appendix A (`main.tex:926–932, 935–957, 959–960`), read together with the surrogate
  prescriptions in Table 3 (`main.tex:288–303`) and Eq. (7d)–(7e) (`main.tex:324–328`).
- **Note**: Lemma 4 states that for every adjusted statistic $Z$ in Table 2, its continuous
  counterpart $Y = G^{-1}(U)$, and its surrogate $\tilde{Y}$ from Eq. (7a)–(7e), there exists a
  universal constant $C > 0$ independent of the discrete $p$-value distribution $P$ such that
  $$W_2(Z, \tilde{Y}) \le C \sqrt{\Var(Y) - \Var(Z)}.$$
  In Appendix A (`main.tex:937–955`), the proof establishes this inequality (with $C = 2$) when $Y$
  and $\tilde{Y}$ belong to the **same location-scale family**: namely, $\tilde{Y} \sim \mathcal{N}(0, \nu_S)$
  for Stouffer, $\tilde{Y} \sim \mathrm{Logistic}(0, \sqrt{3\nu_G}/\pi)$ for George, and
  $\tilde{Y} \sim \mathrm{Uniform}(1/2 - \sqrt{3\nu_E}, 1/2 + \sqrt{3\nu_E})$ for Edgington.
  However, Table 3 and Eq. (7d)–(7e) specify **Gaussian** surrogates $\tilde{Y}_G \sim \mathcal{N}(0, \nu_G)$
  and $\tilde{Y}_E \sim \mathcal{N}(1/2, \nu_E)$ for George and Edgington. Along uniform $M$-atom
  grids $F_k^{(M)} = \min(k/M, 1)$ as $M \to \infty$, one has $Z^{(M)} \to_{W_2} Y$ and
  $\Var(Z^{(M)}) \to \Var(Y)$, so the right-hand side $C \sqrt{\Var(Y) - \Var(Z^{(M)})}$ converges
  to $0$, whereas the Gaussian surrogate $\tilde{Y}^{(M)}$ converges to $\mathcal{N}(\E[Y], \Var(Y))$
  and thus $W_2(Z^{(M)}, \tilde{Y}^{(M)}) \to W_2(Y, \mathcal{N}(\E[Y], \Var(Y))) > 0$. Consequently,
  no universal constant $C > 0$ satisfies $W_2(Z, \tilde{Y}) \le C\sqrt{\Var(Y) - \Var(Z)}$ across
  all discrete $p$-value distributions when $\tilde{Y}$ is the Gaussian surrogate.
- **Counterexamples**:
  - `Papers.arxiv_2508_02647.not_exists_mul_sqrt_bound_edgingtonNormalSurrogate`
    (`RepresentativeLaws.lean`) proves that no $C > 0$ satisfies
    $W_2(Z_E, \mathcal{N}(1/2, \nu_E)) \le C \sqrt{1/12 - \nu_E}$ for all discrete $p$-value
    sequences `IsDiscretePValueSeq F` with `F 1 < 1` (using `uniformGridSeq (M + 2)` and
    `wasserstein2Dist_uniform_gaussian_pos`).
  - `Papers.arxiv_2508_02647.not_exists_mul_sqrt_bound_georgeNormalSurrogate`
    (`RepresentativeLaws.lean`) proves that no $C > 0$ satisfies
    $W_2(Z_G, \mathcal{N}(0, \nu_G)) \le C \sqrt{\pi^2/3 - \nu_G}$ for all discrete $p$-value
    sequences `IsDiscretePValueSeq F` with `F 1 < 1` (using `uniformGridSeq (M + 2)` and
    `wasserstein2Dist_logistic_gaussian_pos`).
- **Amended statements**:
  - Location-scale surrogates (`C = 2`): `wasserstein2Dist_stoufferZMap_centeredNormalSurrogate_le`,
    `wasserstein2Dist_georgeZMap_georgeLogisticSurrogate_le`,
    `wasserstein2Dist_edgingtonZMap_edgingtonUniformSurrogate_le`,
    `wasserstein2Dist_fisherZMap_chiSqGammaSurrogate_le`, and
    `wasserstein2Dist_pearsonZMap_chiSqGammaSurrogate_le` (`WassersteinBounds.lean`).
  - Sharp Gaussian-surrogate bounds with additive distribution-mismatch floor:
    `wasserstein2Dist_georgeZMap_centeredNormalSurrogate_le` and
    `wasserstein2Dist_edgingtonZMap_edgingtonNormalSurrogate_le` (`WassersteinBounds.lean`).

---

### 2. Minor Notational Notes and Standing Conventions in Section 2, Section 3, and Appendix A

1. **Order-preserving / order-reversing class in Theorem 1 (`main.tex:243–253`)**: In our
   formalization of Theorem 1 (`wasserstein2Dist_optLowerMap_le` and
   `wasserstein2Dist_optUpperMap_le` in `MinimumDistance.lean`), $W_2$-optimality is established
   over order-preserving (`IsMonotoneCellSeq`) and order-reversing (`IsAntitoneCellSeq`) cell
   adjustments, respectively. This makes explicit the paper's implicit convention inherited from
   Contador and Wu (2023), without which optimality over arbitrary permutations of the cell values
   fails for asymmetric continuous laws (such as $\chi^2_2$) and uniqueness fails on symmetric
   grids.
2. **Quantile endpoints inside Eq. (8) (`main.tex:382`)**: In the display of Eq. (8), the
   integral limits are written $\tilde{G}^{-1}(\P(Z < z_i))$ and $\tilde{G}^{-1}(\P(Z \le z_i))$
   (which would take infinite/undefined endpoints at $0$ and $1$); as shown in the proof
   (`main.tex:917`), the canonical representation is the $L^2(0,1)$ integral over
   $(\P(Z < z_i), \P(Z \le z_i))$ (`cellWassersteinSq` and `quantileInterval` in
   `WassersteinBounds.lean`).
3. **Lemma 3 (`main.tex:345–351`) and Lemma 4 proof typos (`main.tex:950`)**: In Lemma 3
   (`main.tex:345–351`), the conclusion writes $\P(S_n < q_{p,n,G})$ whereas
   $T_{n,G} = \sum_{j=1}^n Z_j$ is the adjusted sum and $S_n = \sum_{j=1}^n \tilde{Y}_j$ is the
   surrogate sum (the proof at `main.tex:886–894` confirms $\P(T_{n,G} < q_{p,n,G}) \to p$); our
   formalization (`tendsto_prob_lt_quantile_optLowerMap_of_lyapunov` and
   `tendsto_prob_lt_quantile_optUpperMap_of_lyapunov`) proves the intended limit for $T_{n,G}$.
   In the proof of Lemma 4 (`main.tex:950`), `ν_S` appears in place of `ν_G` and `ν_E`, and
   `(1 - \nu_G \sqrt{3}/\pi)^2` / `0.5 - \sqrt{3\nu_E}` omit square roots or carry flipped shift
   signs before taking absolute value; `wasserstein2Dist_map_location_scale`
   (`WassersteinBounds.lean`) proves the exact formula $W_2((1 - s)\mu + s Y, Y) =
   (1 - s)\,\mathrm{SD}(Y) = \sqrt{\Var(Y)} - \sqrt{\nu}$ for every location-scale family.
4. **Additional standing assumptions made explicit**: Non-triviality (`F 1 < 1`, or `∃ j₀, F j₀ 1 < 1`
   in the non-i.i.d. setting) is assumed wherever strict positivity `0 < Var(Z)` is required (for
   degenerate single-atom $p$-values `F k = 1` for all `k ≥ 1`, one has `Var(Z) = 0`), and explicit
   second-moment (`MemLp id 2 μ`) and CDF-continuity (`Continuous (cdf μ)`) assumptions are stated
   in the general theorems of `MinimumDistance.lean`, `AsymptoticControl.lean`, and
   `WassersteinBounds.lean`. In Lemma 3, the surrogate sequence $\tilde{Y}_j$ is instantiated from
   a location-scale family $\eta$ with mean $0$, variance $1$, and $\E[\tilde{Y}_j] = \E[Y]$,
   $\Var(\tilde{Y}_j) = \Var(Z_j)$, ensuring that the Lyapunov Lindeberg condition holds for both
   $\sum_{j=1}^n Z_j$ and $\sum_{j=1}^n \tilde{Y}_j$.

## Source & Attribution

- **Title**: *Optimal Adjustment and Combination of Independent Discrete $p$-Values*
- **Author(s)**: Gonzalo Contador, Zheyang Wu
- **Copyright**: Copyright © 2025 Gonzalo Contador, Zheyang Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02647 (`arXiv:2508.02647v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2508_02647`:

- **Section 1 & Section 2.1 (Optimal Transport Adjustment — Theorem 1, Tables 1–2)**:
  - Discrete $p$-value cumulative probability sequences $0 = F_0 < F_1 < \dots \le 1$
    (`IsDiscretePValueSeq`), canonical discrete laws (`discretePValueMeasure`), measurable step
    functions (`stepFromSeq`), and general additive statistics (`combStatLower`, `combStatUpper`).
  - Classical Fisher, Pearson, George, Stouffer, and Edgington statistics (`fisherStat`,
    `pearsonStat`, `georgeStat`, `stoufferStat`, `edgingtonStat`), their continuous null laws
    ($\chi^2_{2n}$, $\mathcal{N}(0, n)$, and $\mathrm{Irwin\text{-}Hall}(n)$), and closed-form
    adjusted cells (`fisherCell`, `pearsonCell`, `georgeCell`, `stoufferCell`, `edgingtonCell`).
  - **Theorem 1**: Pythagorean $L^2$ optimality, active-atom uniqueness, strict monotonicity /
    antitonicity, and unbiasedness of `optLowerMap` and `optUpperMap` (`MinimumDistance.lean`),
    together with closed-form cell identifications for all five methods (`ClassicalMoments.lean`).
- **Section 2.2–2.3 (Moment Matching & Asymptotic Type I Error Control — Lemmas 1–3, Table 3, Eq. (7))**:
  - **Lemma 1**: exact variance-Wasserstein orthogonal identity
    $\Var(Y) = \Var(Z) + W_2(Z, Y)^2$ and strict variance reduction $\Var(Z) < \Var(Y)$
    (`MinimumDistance.lean`), plus closed-form variance series (`fisherNu`, `pearsonNu`,
    `georgeNu`, `stoufferNu`, `edgingtonNu`), strict variance bounds, surrogate moment matching,
    and $n$-fold independent Gamma and Gaussian sum laws (`ClassicalMoments.lean`).
  - **Lemma 3** and **Lemma 2**: standardized-normal quantile convergence, moment monotonicity,
    non-i.i.d. asymptotic Type I error control under Lyapunov's condition, i.i.d. asymptotic Type I
    error control under finite second moments, and concrete asymptotic Type I error control for all
    five combination tests in Eq. (7a)–(7e) (`AsymptoticControl.lean`).
- **Section 3 (Type I Error Control Bounds — Eq. (8), Lemma 4, Table 4)**:
  - Scale and affine equivariance of $W_2$ and cell projections, the quantile-interval density lower
    bound Eq. (8), explicit $C = 2$ variance-difference upper bounds (**Lemma 4**) for Stouffer,
    George (Logistic surrogate), Edgington (Uniform surrogate), and Fisher / Pearson (Gamma
    surrogate), and sharp additive-floor upper bounds for George's and Edgington's Gaussian
    surrogates (`WassersteinBounds.lean`).
  - Edgington's cubic-mass identity, uniform $M$-atom fine-grid $W_2$ and variance consistency,
    genuine-carrier counterexamples showing that unshifted $C\sqrt{\Var(Y) - \nu}$ bounds fail for
    Gaussian surrogates of non-Gaussian laws (`## Formalization Notes`), and reversal/self-duality variance
    identities for the representative distributions $P_L, P_R, P_C, P_S$ (`RepresentativeLaws.lean`).
- **Section 4 & Appendices B, E (UMP Optimality, Sided $p$-Values, and Binomial Symmetry)**:
  - Monotone likelihood ratio and uniformly most powerful (`UMP`) optimality of Fisher's and
    Pearson's combination tests for geometric data (`isUMPTest_fisherStat_geomRightPVal`,
    `isUMPTest_neg_pearsonStat_geomLeftPVal`), and of Edgington's combination test for circular
    wrapped-exponential data (`isUMPTest_neg_edgingtonStat_circPVal`).
  - Iterative minimum-mass peeling algorithm for two-sided discrete $p$-values (**Algorithm 1**,
    `twoSidedPVal`, `twoSidedCdfSeq`, `map_twoSidedPVal_eq_discretePValueMeasure`, and the
    $\mathrm{Binomial}(2k, 1/2)$ specialization `binomHalf_twoSided_properties`), plus finite-support
    reversal duality and $\mathrm{Binomial}(m, \theta) \leftrightarrow \mathrm{Binomial}(m, 1 - \theta)$
    variance symmetries (`PowerAndSidedTests.lean`).
- **Non-Deductive Scope**: Empirical Monte Carlo rejection-rate and power simulation plots, as well
  as numerical CRAN/`DPComb` case-study tables in Sections 3–5 and Appendices C–E, are numerical
  simulations outside the formal deductive scope.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2.1 (Discrete `p`-Values & `W_2`) | `Papers/arxiv_2508_02647/Defs.lean` | `IsDiscretePValueSeq`, `discretePValueMeasure`, `stepFromSeq`, `combStatLower`, `combStatUpper`, `wasserstein2Dist`, `optLowerCell`, `optUpperCell`, `optLowerMap`, `optUpperMap` |
| Sec. 1–2.2 (Tables 1–3 & Eq. (7)) | `Papers/arxiv_2508_02647/ClassicalStats.lean` | `fisherStat`, `pearsonStat`, `georgeStat`, `stoufferStat`, `edgingtonStat`, `gaussianQuantileDensity`, `fisherCell`, `pearsonCell`, `georgeCell`, `stoufferCell`, `edgingtonCell`, `fisherNu`, `pearsonNu`, `georgeNu`, `stoufferNu`, `edgingtonNu`, `chiSqGammaSurrogate`, `centeredNormalSurrogate`, `edgingtonNormalSurrogate`, `georgeLogisticSurrogate`, `edgingtonUniformSurrogate` |
| Sec. 2.1–2.2 (Theorem 1, Lemma 1) | `Papers/arxiv_2508_02647/MinimumDistance.lean` | `optLowerCell_strictMono`, `optUpperCell_strictAnti`, `integral_optLowerMap`, `integral_optUpperMap`, `wasserstein2Dist_optLowerMap_le`, `wasserstein2Dist_optUpperMap_le`, `variance_eq_variance_optLowerMap_add_wasserstein2Dist_sq`, `variance_optLowerMap_lt`, `variance_optUpperMap_lt`, `nonvacuity_twoAtom_uniformMeasure` |
| Sec. 1–2.2 (Closed-Form Cells & Moments) | `Papers/arxiv_2508_02647/ClassicalMoments.lean` | `hasLaw_fisherStat`, `hasLaw_pearsonStat`, `hasLaw_stoufferStat`, `hasLaw_edgingtonStat`, `optUpperCell_chiSquared_two_eq_fisherCell`, `optLowerCell_chiSquared_two_eq_pearsonCell`, `optLowerCell_logistic_eq_georgeCell`, `optLowerCell_gaussian_eq_stoufferCell`, `optLowerCell_uniform_eq_edgingtonCell`, `variance_fisherZMap`, `variance_pearsonZMap`, `variance_georgeZMap`, `variance_stoufferZMap`, `variance_edgingtonZMap`, `hasLaw_sum_chiSqGammaSurrogate`, `hasLaw_sum_centeredNormalSurrogate`, `hasLaw_sum_edgingtonNormalSurrogate` |
| Sec. 4 & App. B, E (UMP, Sided & Binomial) | `Papers/arxiv_2508_02647/PowerAndSidedTests.lean` | `isUMPTest_fisherStat_geomRightPVal`, `isUMPTest_neg_pearsonStat_geomLeftPVal`, `isUMPTest_neg_edgingtonStat_circPVal`, `twoSidedPVal`, `twoSidedCdfSeq`, `isDiscretePValueSeq_twoSidedCdfSeq`, `map_twoSidedPVal_eq_discretePValueMeasure`, `binomHalf_twoSided_properties`, `revCdfSeq`, `nu_revCdfSeq_identities`, `pearsonNu_binomLeftCdfSeq_eq_fisherNu_one_sub` |
| Sec. 2.2–2.3 (Lemmas 2–3) | `Papers/arxiv_2508_02647/AsymptoticControl.lean` | `tendsto_prob_lt_quantile_optLowerMap_of_lyapunov`, `tendsto_prob_lt_quantile_optUpperMap_of_lyapunov`, `tendsto_prob_lt_quantile_iid_optLowerMap`, `tendsto_prob_lt_quantile_iid_optUpperMap`, `tendsto_fisher_iid_surrogate`, `tendsto_pearson_iid_surrogate`, `tendsto_stouffer_iid_surrogate`, `tendsto_george_iid_surrogate`, `tendsto_edgington_iid_surrogate`, `tendsto_fisher_noniid_surrogate`, `nonvacuity_twoAtom_iid_asymptotic_control` |
| Sec. 3 & App. A (Eq. (8), Lemma 4) | `Papers/arxiv_2508_02647/WassersteinBounds.lean` | `wasserstein2Dist_map_const_mul`, `scaled_wasserstein2Dist_optLowerMap_ge_sqrt_sSup_density`, `scaled_wasserstein2Dist_optUpperMap_ge_sqrt_sSup_density`, `wasserstein2Dist_stoufferZMap_centeredNormalSurrogate_le`, `wasserstein2Dist_georgeZMap_georgeLogisticSurrogate_le`, `wasserstein2Dist_edgingtonZMap_edgingtonUniformSurrogate_le`, `wasserstein2Dist_fisherZMap_chiSqGammaSurrogate_le`, `wasserstein2Dist_pearsonZMap_chiSqGammaSurrogate_le`, `wasserstein2Dist_georgeZMap_centeredNormalSurrogate_le`, `wasserstein2Dist_edgingtonZMap_edgingtonNormalSurrogate_le` |
| Sec. 3 (Table 4, Fine-Grid Consistency & Formalization Notes) | `Papers/arxiv_2508_02647/RepresentativeLaws.lean` | `edgingtonNu_eq_one_sub_tsum_cube`, `tendsto_wasserstein2Dist_optLowerMap_uniformGridSeq`, `not_exists_mul_sqrt_bound_edgingtonNormalSurrogate`, `not_exists_mul_sqrt_bound_georgeNormalSurrogate`, `pValLeftSeq`, `pValRightSeq`, `pValCenterSeq`, `pValSplitSeq`, `nu_pValRightSeq_identities`, `fisherNu_eq_pearsonNu_center_split`, `edgingtonNu_pVal_comparisons` |
