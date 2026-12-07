# The Conditional Regret-Capacity Theorem for Batch Universal Prediction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Bondaschi and Michael Gastpar, *"The Conditional Regret-Capacity
Theorem for Batch Universal Prediction"* (`arXiv:2508.10282v1`).

## Source & Attribution

- **Title**: *The Conditional Regret-Capacity Theorem for Batch Universal Prediction*
- **Author(s)**: Marco Bondaschi, Michael Gastpar
- **Copyright**: Copyright © 2025 Marco Bondaschi, Michael Gastpar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.10282 (`arXiv:2508.10282v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate calculations, lemmas, and theorems in Sections II–V of
`arXiv:2508.10282v1` (Definitions 1–2 and Theorems 1–4, together with their proofs and bridges to
measure-theoretic Kullback–Leibler and Rényi divergences) are formalized inside
`namespace Papers.arxiv_2508_10282` over unconstrained conditional predictors
$\hat{p} : X^n \to \mathrm{PMF}(X)$ without artificial positivity restrictions.

## Formalization Notes

1. **Missing $(\alpha - 1)^{-1}$ prefactor in Eq. (68) (`ITW25_final.tex:350`, `arXiv:2508.10282v1`)**:
   In the proof of Theorem 4 (`ITW25_final.tex:348-351`), the right-hand derivative of
   $f_\alpha(t) = I_\alpha^{w_t}(\theta, Y \mid X^n)$ at $t = 0$ is displayed as
   $$f'_\alpha(0) = \frac{\exp\{(\alpha - 1) D_\alpha(Y \Vert \hat{Y} \mid X^n)\}}{\exp\{(\alpha - 1) I_\alpha^{w^*}(\theta, Y \mid X^n)\}} - 1.$$
   Dividing Eq. (66) (`ITW25_final.tex:338-343`) at $t = 0$ by
   $Z_\alpha(0) = (\alpha - 1)\exp((\alpha - 1) I_\alpha^{w^*}(\theta, Y \mid X^n))$ (Eq. (67),
   `ITW25_final.tex:345-347`) retains the prefactor $(\alpha - 1)^{-1}$:
   $$f'_\alpha(0) = \frac{1}{\alpha - 1}\left(\frac{\exp\{(\alpha - 1) D_\alpha(Y \Vert \hat{Y} \mid X^n)\}}{\exp\{(\alpha - 1) I_\alpha^{w^*}(\theta, Y \mid X^n)\}} - 1\right).$$
   A concrete counterexample to the unscaled formula (with $\Theta = \{0, 1, 2\}$, $X = \{0, 1\}$,
   $n = 0$, $\alpha = 3$, strictly positive Bernoulli family, capacity-achieving prior
   $w^* = \tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_1$, and $\tilde{\theta} = 2$, yielding
   $f'_3(0) = -3/14 \ne -3/7$) is proved under standard Lean axioms in
   `Papers.arxiv_2508_10282.eq68_missing_prefactor_counterexample`. The corrected identity is
   proved in `Papers.arxiv_2508_10282.hasDerivWithinAt_perturbedCondSibsonMutualInfo_zero` and
   `Papers.arxiv_2508_10282.hasDerivWithinAt_perturbedCondSibsonClosedForm_zero`; since
   $\alpha > 1$ implies $(\alpha - 1)^{-1} > 0$, the sign conclusion and **Theorem 4**
   (`Papers.arxiv_2508_10282.alpha_regret_capacity`) hold in full.

2. **Bayes-posterior denominator support in Theorem 1 (Eqs. (10)–(11), `ITW25_final.tex:115-122`)
   and Theorem 4 (Eqs. (56)–(57), `ITW25_final.tex:305-312`, `arXiv:2508.10282v1`)**:
   In both **Theorem 1** and **Theorem 4**, the minimax regret-capacity equalities (Eq. (9) and
   Eq. (55)) hold unconditionally without any positivity hypothesis on $p_{w^*}(x^n) =
   \int_\Theta w^*(\theta) p_\theta(x^n)\,d\theta$, as proved via Sion's minimax theorem in
   `Papers.arxiv_2508_10282.minimaxBatchRegret_eq_condMutualInfoENN` (and without assuming
   existence of $w^*$ in `minimaxBatchRegret_eq_iSup_condMutualInfoENN`) and
   `Papers.arxiv_2508_10282.minimaxBatchAlphaRegret_eq_condSibsonMutualInfoENN` (and
   `minimaxBatchAlphaRegret_eq_iSup_condSibsonMutualInfoENN`).
   However, the explicit Bayes-posterior predictor formulas Eqs. (10)–(11) (`condMixturePredictor`)
   and Eqs. (56)–(57) (`condAlphaNMLPredictor`) divide by $\int_\Theta w^*(\theta)
   p_\theta(x^n)\,d\theta$, which vanishes on observable training batches $x^n$ outside the
   support of $w^*$. Concrete positive-capacity counterexamples (on $\Theta = \{0, 1, 2\}$,
   $X = \{0, 1, 2\}$, $n = 1$, $p_0 = (3/4, 1/4, 0)$, $p_1 = (1/4, 3/4, 0)$, $p_2 = (0, 0, 1)$,
   where every capacity-achieving prior places mass $0$ on $\theta = 2$ so $p_{w^*}(2) = 0$ despite
   $p_2(2) = 1$, and the uniform fallback incurs regret $\log 3 > C$) are proved under standard Lean
   axioms in `Papers.arxiv_2508_10282.thm1_condMixture_fails_without_hbatch_pos` and
   `Papers.arxiv_2508_10282.thm4_condAlphaNML_fails_without_hbatch_pos` (for $\alpha = 2$).
   Accordingly, `cond_regret_capacity` and `alpha_regret_capacity` retain the sharp
   well-definedness hypothesis `hbatch_pos : ∀ θ x, iidBatchPMF n (p θ) x ≠ 0 → 0 < priorBatchProb n p wStar x`
   for the Bayes-posterior predictor optimality claims.

3. **Common-support hypothesis in the worst-case minimax equivalence (Eq. (49),
   `ITW25_final.tex:259`) and limiting regimes ($\alpha \to 1^+, \infty$, `ITW25_final.tex:254,
   258`)**:
   For a batch-independent predictor $\hat{p}(\cdot \mid x^n) = \hat{q}$,
   `Papers.arxiv_2508_10282.worstCaseBatchRegretENN_const` proves that the `ℝ≥0∞`-valued
   worst-case batch and non-batched regrets coincide unconditionally. At the minimax level (Eq.
   (49)), `Papers.arxiv_2508_10282.minimaxWorstCaseBatchRegret_eq_nonBatched` proves
   $\inf_{\hat{p}} \sup_\theta D_\infty(Y \Vert \hat{Y} \mid X^n) = \inf_{\hat{q}} \sup_\theta
   D_\infty(Y \Vert \hat{Y})$ under the common-support hypothesis
   `hsupp : ∃ x₀ : Fin n → X, ∀ θ : Θ, iidBatchPMF n (p θ) x₀ ≠ 0`. Without `hsupp`, the minimax
   equivalence fails: on $\Theta = \mathrm{Bool}$, $X = \mathrm{Bool}$, $n = 1$, and
   $p_\theta = \delta_\theta$, the batch predictor $\hat{p}(\cdot \mid x^1) = \delta_{x_1}$ achieves
   worst-case batch regret $0$, whereas every non-batched predictor incurs worst-case regret at
   least $\log 2 > 0$ (`Papers.arxiv_2508_10282.minimaxWorstCaseBatchRegret_eq_nonBatched_fails_without_hsupp`).
   For the pointwise limits as $\alpha \to 1^+$ (`ITW25_final.tex:254`) and $\alpha \to \infty$
   (Eq. (48), `ITW25_final.tex:258`), the real-valued versions `tendsto_batchAlphaRegret_nhdsNE_one`
   and `tendsto_batchAlphaRegret_atTop` retain strict positivity (weakened to support dominance in
   `tendsto_batchAlphaRegret_nhdsNE_one_of_support`), while the canonical `ℝ≥0∞`-valued limits
   `tendsto_batchAlphaRegretENN_nhdsWithin_one` and `tendsto_batchAlphaRegretENN_atTop` hold
   unconditionally for all families $p$, predictors $\hat{p}$, and parameters $\theta$.

4. **Finite alphabet assumption (`[Fintype X]`, Section II `ITW25_final.tex:65` vs. Theorems 1, 3,
   and 4 `ITW25_final.tex:106, 272, 293`)**:
   Section II (`ITW25_final.tex:65`) explicitly specifies "a finite input alphabet $\mathcal{X}$",
   whereas Theorems 1, 3, and 4 (`ITW25_final.tex:106, 272, 293`) refer to $\mathcal{X}$ as "a
   discrete alphabet set". Following Section II (`ITW25_final.tex:65`), the formalization assumes
   `[Fintype X]` throughout (with an arbitrary measurable parameter space `[MeasurableSpace Θ]`). On
   a countably infinite discrete alphabet such as $\mathcal{X} = \Theta = \mathbb{N}$ with $n = 0$
   and $p_\theta = \delta_\theta$, the capacity $\sup_w I_w(\theta; Y \mid X^n)$ diverges to
   $+\infty$ and no capacity-achieving prior $w^*$ exists.

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Formalized Content |
| :--- | :--- | :--- |
| Section II & Section III Eq. (7) | `Papers/arxiv_2508_10282/Defs.lean` | Pointwise and cumulative logarithmic loss (Eqs. (1)–(2)), sequential predictors (`sequentialPredictor`), pointwise/average/maximal regret (Eqs. (3)–(5)), product batch distributions (`iidBatchPMF`), **Definition 1** (`batchRegret`, `batchRegretENN`, `maxBatchRegretENN`, `minimaxBatchRegret`, Eq. (6)), and conditional KL divergence bridges (`batchRegret_eq_sum_pmfKLDiv`, `batchRegretENN_eq_sum_klDiv`, `ofReal_batchRegret_eq_klDiv`, Eq. (7)) |
| Section III (Part 1) | `Papers/arxiv_2508_10282/ConditionalMixture.lean` | Prior batch and joint marginals (`priorBatchProb`, `priorJointProb`), Bayes posterior density and measure (`posteriorDensity`, `posteriorMeasure`, Eq. (11)), conditional mixture estimator (`condMixturePredictor`, Eq. (10)), conditional mutual information (`condMutualInfo`, `condMutualInfoENN`), bridge to `InformationTheory.channelMutualInfo`, exact Pythagorean decomposition (`lintegral_batchRegretENN_eq_condMutualInfoENN_add_klDiv`, `integral_batchRegret_eq_condMutualInfo_add_klDiv`, Eqs. (15)–(18)), and weak duality (`condMutualInfoENN_le_maxBatchRegretENN`, Eqs. (12)–(14)) |
| Section III (Part 2) | `Papers/arxiv_2508_10282/ConditionalRegretCapacity.lean` | Mixture perturbation derivative at $t = 0$ (`hasDerivWithinAt_perturbedCondMutualInfo_zero`, Eqs. (19)–(21)), **Theorem 1** (`cond_regret_capacity`, Eqs. (8)–(11)) over all conditional predictors, and interior/boundary non-vacuity witnesses (`exists_cond_regret_capacity_witness`, `exists_cond_regret_capacity_boundary_witness`) |
| Section IV (Part 1) | `Papers/arxiv_2508_10282/BinaryIIDDefs.lean` | Binary count statistics (`onesCount`, `zerosCount`, `batchOnesCount`, `batchZerosCount`), memoryless binary i.i.d. sources (`binaryBatchPMF`, `binaryIIDFamily`, Eq. (22)), count-grouped batch regret (`batchRegret_binaryBatchPMF_eq_sum_counts`, Eq. (23)), conditional add-$\beta$ sequential predictor (`condAddBetaPredictor`, Eqs. (24)–(25)), symmetric Dirichlet($\beta$) density and prior via `ProbabilityTheory.betaPDFReal`/`ProbabilityTheory.betaMeasure` (`betaPDFReal_symm_eq`, Eq. (26)), general Dirichlet($\beta$)/add-$\beta$ mixture identity (`condMixturePredictor_betaMeasure_eq_condAddBetaPredictor`), and Beta/Laplace integral identity (Eq. (32)) |
| Section IV (Part 2) | `Papers/arxiv_2508_10282/BinaryIIDLowerBound.lean` | Cubic lower bound on binary KL divergence (`InformationTheory.binaryKLDiv`, `binaryKLDiv_ge_quadratic_sub_cubic`), binomial central moments (`binomExpect_sq_sub_mean`, `binomExpect_cube_sub_mean`), stepwise chain-rule decomposition of batch regret (`batchRegret_condMixturePredictor_uniformUnitPrior_eq_sum_binomExpect`), pointwise lower bound (`batchRegret_condMixturePredictor_uniformUnitPrior_ge`, Eq. (33)), integral bounds (Eqs. (29)–(31), (34)–(43)), and **Theorem 2** (`minimaxBatchRegret_binaryIID_lower_bound`, `minimaxBatchRegret_binaryIID_asymptotic_lower_bound`, Eq. (28)) over all predictors on $\Theta = [0, 1]$ |
| Section V (Part 1a) | `Papers/arxiv_2508_10282/BatchAlphaRegret.lean` | Discrete Rényi divergence and non-batched $\alpha$-regret (`pmfRenyiDiv`, `nonBatchedAlphaRegret`, Eqs. (44)–(45)), batch $\alpha$-regret and conditional Rényi divergence bridges (`batchAlphaRegret`, `batchAlphaRegretENN`, `minimaxBatchAlphaRegret`, `ofReal_batchAlphaRegret_eq_renyiDiv`, Eqs. (46)–(47)), unconditional `ℝ≥0∞` and support-general limits as $\alpha \to 1^+$ (`ITW25_final.tex:254`) and $\alpha \to \infty$ (`tendsto_batchAlphaRegretENN_nhdsWithin_one`, `tendsto_batchAlphaRegretENN_atTop`, `tendsto_batchAlphaRegret_nhdsNE_one_of_support`, `tendsto_batchAlphaRegret_nhdsNE_one`, `tendsto_batchAlphaRegret_atTop`, `worstCaseBatchRegret_const`, `minimaxWorstCaseBatchRegret_eq_nonBatched`, `minimaxWorstCaseBatchRegret_eq_nonBatched_fails_without_hsupp`, Eqs. (48)–(49)) |
| Section V (Part 1b) | `Papers/arxiv_2508_10282/ConditionalSibson.lean` | General **Definition 2** (`genCondSibsonMutualInfo`, Eq. (50)), exact instantiation bridge (`condRenyiDivENN_eq_renyiDiv_compProd`, `genCondSibsonMutualInfo_eq_condSibsonMutualInfoENN`), canonical `ℝ≥0∞`-valued conditional Rényi divergence and Sibson mutual information (`condRenyiDivENN`, `condSibsonMutualInfoENN`), conditional $\alpha$-NML predictor (`condAlphaNMLPredictor`, Eq. (52)), **Theorem 3** (`condSibsonMutualInfoENN_eq_closedForm`, `condSibsonMutualInfoENN_eq_condRenyiDivENN_condAlphaNMLPredictor`, Eqs. (51)–(53)), and weak duality (`condSibsonMutualInfoENN_le_maxBatchAlphaRegretENN`, Eqs. (58)–(62)) |
| Section V (Part 2) | `Papers/arxiv_2508_10282/AlphaRegretCapacity.lean` | Perturbation function and derivative (`perturbedCondSibsonMutualInfo_eq_closedForm`, `hasDerivWithinAt_perturbedCondSibsonMutualInfo`, `hasDerivWithinAt_perturbedCondSibsonMutualInfo_zero`, Eqs. (63)–(68)) and **Theorem 4** (`alpha_regret_capacity`, Eqs. (54)–(57)) over all conditional predictors |
| Section V (Part 3) | `Papers/arxiv_2508_10282/AlphaRegretExamples.lean` | Counterexample to the missing $(\alpha - 1)^{-1}$ prefactor in Eq. (68) (`eq68_missing_prefactor_counterexample`) and interior/boundary non-vacuity witnesses for Theorem 4 (`exists_alpha_regret_capacity_witness`, `exists_alpha_regret_capacity_boundary_witness`) |
| Sections III & V (Unconditional Minimax) | `Papers/arxiv_2508_10282/MinimaxDuality.lean` | Unconditional minimax regret-capacity equalities via Sion's minimax theorem without posterior-support hypotheses (`minimaxBatchRegret_eq_iSup_condMutualInfoENN`, `minimaxBatchRegret_eq_condMutualInfoENN`, Eq. (9); `minimaxBatchAlphaRegret_eq_iSup_condSibsonMutualInfoENN`, `minimaxBatchAlphaRegret_eq_condSibsonMutualInfoENN`, Eq. (55)) |
| Sections III & V (Boundary Necessity) | `Papers/arxiv_2508_10282/BoundaryCounterexamples.lean` | Positive-capacity counterexamples showing necessity of `hbatch_pos` for the Bayes-posterior predictor formulas Eqs. (10)–(11) (`thm1_condMixture_fails_without_hbatch_pos`) and Eqs. (56)–(57) (`thm4_condAlphaNML_fails_without_hbatch_pos`) |
