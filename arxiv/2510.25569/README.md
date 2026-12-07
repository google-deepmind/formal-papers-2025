# A Framework for Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Benjamin Leblanc and Pascal Germain, *"A Framework for Bounding
Deterministic Risk with PAC-Bayes: Applications to Majority Votes"* (`arXiv:2510.25569`). All 19
compiled definitions, lemmas, propositions, corollaries, and theorems in
`main.tex` are formalized without `sorry` under standard Lean axioms,
with sharp repairs and compiling counterexamples for four localized source discrepancies.

## Source & Attribution

- **Title**: *A Framework for Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes*
- **Author(s)**: Benjamin Leblanc, Pascal Germain
- **Copyright**: Copyright © 2026 Benjamin Leblanc, Pascal Germain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25569 (`arXiv:2510.25569`); arXiv:2510.25569
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2510_25569` across the modules below (import concrete
leaf modules directly):

| Module | Contents |
| --- | --- |
| `Defs.lean` | Risks (`Cslib.MachineLearning.{trueRisk, empiricalRisk}`), bound predicates, conditional risks/counts, Partition Problem, and Categorical / Dirichlet / Gaussian majority-vote carriers |
| `GeneralBounds.lean` | Proposition 1 (`prop:general`), factor-2 specialization, outer-measure complement helper (`prob_compl_ge_one_sub_of_le`), Corollary 1 (`cor:triple-single`), repaired Corollary 2 (`cor:triple`) + counterexample |
| `Maurer.lean` | Lemma 1 (`lem:exp_to_sum`), Stirling upper bound, `2 * arcsin √t` Riemann bound, Maurer's sharp `2√m` binomial bound for all `m ≥ 1`, and a.e.-boundary `binaryKL` Jensen inequality |
| `CategoricalDirichlet.lean` | Propositions 2–3 (Categorical), Gamma-coupling monotonicity of `TauCeti.regularizedIncompleteBeta`, repaired Propositions 4–5 (Dirichlet) + counterexamples |
| `Gaussian.lean` | Propositions 6–8 (Binary Gaussian), Lemma 2 (`lem:gaussian_multi_1`), repaired Proposition 9 (Multiclass Gaussian) + counterexamples |
| `PacBayes.lean` | Theorem 2 (`theo:classical_kl`) and Theorem 1 (`prop:conditional_PB`) on arbitrary measurable hypothesis spaces (both failure-event and `1 - δ` probability forms) |
| `DataDependentPacBayes.lean` | Repaired Theorem 3 (`theo:data-dependent_kl`) for fixed priors and data-dependent Markov-kernel priors (both failure-event and `1 - δ` probability forms) + three counterexamples |
| `Witnesses.lean` | Concrete, non-degenerate joint-hypothesis non-vacuity witnesses for all headline results |

## Theorem Map (1:1 with `main.tex`)

| Paper Item | Source Location | Lean 4 Declaration(s) |
| --- | --- | --- |
| Definition (Deterministic & Stochastic bounds) | `main.tex:266-271` | `IsDeterministicBound`, `IsStochasticBound` |
| Definition (S2D bound) | `main.tex:277-282` | `IsS2DBound` |
| Proposition 1 (`prop:general`) | `main.tex:293-299` | `stochasticRisk_eq_errorCondRisk_mul_add`, `stochastic_deterministic_relation`, `deterministicRisk_le_div_of_bounds`, `isS2DBound_of_condRisk_bounds`, `deterministicRisk_le_two_mul_stochasticRisk` |
| Theorem 1 (`prop:conditional_PB`) | `main.tex:313-322` | `conditional_pacBayes_event`, `conditional_pacBayes_correct`, `conditional_pacBayes_error`, `conditional_pacBayes`, `conditional_pacBayes_event_prob`, `conditional_pacBayes_correct_prob`, `conditional_pacBayes_error_prob`, `conditional_pacBayes_prob` |
| Corollary 1 (`cor:triple-single`) | `main.tex:326-339` | `triple_bound_single_compl`, `triple_bound_single_of_compl`, `triple_bound_single` |
| Corollary 2 (`cor:triple`) | `main.tex:348-363` | `triple_bound` (repaired; see Formalization Notes) |
| Proposition 2 (`prop:categorical`) | `main.tex:385-402` | `categorical_stochastic_pointwise`, `categorical_correctCondRisk`, `categorical_errorCondRisk`, `categorical_factor_two_bound` |
| Definition (The Partition Problem) | `main.tex:412-418` | `partitionDiff`, `IsOptimalPartition`, `partitionMaxSum`, `exists_isOptimalPartition` |
| Proposition 3 (`prop:partition_categorical`) | `main.tex:420-425` | `partition_lower_bound_categorical` |
| Proposition 4 (`prop:dirichlet`) | `main.tex:443-451` | `dirichlet_stochastic_pointwise`, `dirichlet_correctCondRisk`, `dirichlet_errorCondRisk`, `dirichlet_factor_two_bound` (repaired) |
| Proposition 5 (`prop:partition_dirichlet`) | `main.tex:455-460` | `partition_lower_bound_dirichlet` (repaired) |
| Proposition 6 (`prop:gaussian_binary`) | `main.tex:476-484` | `gaussian_binary_stochastic_pointwise`, `gaussian_binary_errorCondRisk`, `gaussian_binary_correctCondRisk`, `gaussian_binary_factor_two_bound`, `norm_voteVec_eq_sqrt` |
| Proposition 7 (`prop:partition_binary_gaussian`) | `main.tex:489-494` | `partition_lower_bound_binary_gaussian` |
| Proposition 8 (`prop:max_binary_gaussian`) | `main.tex:497-502` | `max_lower_bound_binary_gaussian` |
| Proposition 9 (`prop:gaussian_multi`) | `main.tex:508-544` | `gaussian_multi_nonstrict_risk`, `gaussian_multi_strict_risk`, `gaussian_multi_accuracy` (repaired) |
| Theorem 2 (`theo:classical_kl`) | `main.tex:805-810` | `classical_pacBayes_kl`, `classical_pacBayes_kl_prob` |
| Theorem 3 (`theo:data-dependent_kl`) | `main.tex:817-823` | `dataDependent_pacBayes_kl_general`, `dataDependent_pacBayes_kl_proportional`, `dataDependent_pacBayes_kl_cross`, `dataDependent_pacBayes_kl_cross_proportional`, `dataDependent_pacBayes_kl_general_prob`, `dataDependent_pacBayes_kl_proportional_prob`, `dataDependent_pacBayes_kl_cross_prob`, `dataDependent_pacBayes_kl_cross_proportional_prob` (repaired) |
| Lemma 1 (`lem:exp_to_sum`) | `main.tex:846-851` | `lintegral_convex_empiricalRisk_le_binomial_sum`, `integral_convex_empiricalRisk_le_binomial_sum` |
| Lemma 2 (`lem:gaussian_multi_1`) | `main.tex:1055-1061` | `gaussian_linear_projection_law` |

## Formalization Notes

During formalization of `arXiv:2510.25569` (`main.tex`), four
localized discrepancies between the printed formulas and their intended mathematical statements were
identified, witnessed by compiling counterexamples under standard Lean axioms, and paired with sharp
repaired theorems, alongside explicit domain guards and dual probability/failure-event statements:

1. **Corollary 2 (`cor:triple`, `main.tex:352`)**: The third premise is printed as
   $\tilde{c}_S^Q(\mathbf{h}) \ge \tilde{c}_S^Q(\mathbf{h})$ (a tautology) rather than the lower
   bound $c_{\mathcal{D}}^Q(\mathbf{h}) \ge \tilde{c}_S^Q(\mathbf{h})$ on the population
   conditional risk. Without the population hypothesis, arbitrarily large $\tilde{c}_S^Q$ yields an
   arbitrarily small ratio, refuting the literal statement (`triple_bound_literal_counterexample`).
   Restoring $c_{\mathcal{D}}^Q(\mathbf{h}) \ge \tilde{c}_S^Q(\mathbf{h})$ yields the sharp
   probabilistic bound `triple_bound` (proved without dividing by $c_{\mathcal{D}}^Q -
   b_{\mathcal{D}}^Q$, so the inequality holds without requiring $c_{\mathcal{D}}^Q >
   b_{\mathcal{D}}^Q$).

2. **Propositions 4 and 5 (`prop:dirichlet`, `prop:partition_dirichlet`, `main.tex:439, 447-448,
   964, 969-970, 981-993`)**: The Dirichlet majority-vote rule and conditioning events omit the
   factor $1/2$ before $\|\mathbf{p}\|_1$, writing the threshold as $\|\mathbf{p}\|_1$ rather than
   $\|\mathbf{p}\|_1 / 2$ (and applying the unscaled threshold $\|\mathbf{p}\|_1$ to simplex samples
   $\mathbf{w} \sim D(\mathbf{p})$ with $\|\mathbf{w}\|_1 = 1$). On $n = 2$, $\mathbf{p} = (1, 1)$,
   every simplex draw satisfies $w_F \le 1 < 2 = \|\mathbf{p}\|_1$, refuting both the expected-loss
   identity (`dirichlet_literal_threshold_counterexample`) and the partition-minimum identity at
   `main.tex:987` (`partition_dirichlet_literal_min_counterexample`). Using the half-$L^1$ threshold
   $\|\mathbf{w}\|_1 / 2$ (which equals $1/2$ a.s. on the simplex and $\|\mathbf{p}\|_1 / 2$ for
   unnormalized $\mathbf{p} \in \mathbb{R}_{>0}^n$) restores Propositions 4 and 5 in full generality,
   including the boundary cases $p_{\mathcal{F}} = 0$ and $p_{\mathcal{F}} = \|\mathbf{p}\|_1$
   (`dirichlet_stochastic_pointwise`, `dirichlet_correctCondRisk`, `dirichlet_errorCondRisk`,
   `dirichlet_factor_two_bound`, `partition_lower_bound_dirichlet`).

3. **Proposition 9 (`prop:gaussian_multi`, `main.tex:508-544, 1065-1097`)**:
   - *Risk vs. accuracy sign (`main.tex:511, 1070`)*: The proof step at `main.tex:1070` equates the
     0–1 loss $\mathbb{1}[\mathbf{y} \neq \operatorname{hmax}(\cdot)]$ with the hard-max accuracy
     $\mathbf{y} \cdot \operatorname{hmax}(\cdot)$, so the printed expression $\sum_i \mathbb{1}[y_i
     = 1] F_{Z_i}(\mathbf{0})$ equals the expected accuracy $1 - \mathbb{E}\ell$ rather than the
     expected risk $\mathbb{E}\ell$ (`gaussian_multi_literal_counterexample`).
   - *Strict-to-nonstrict tie boundary (`main.tex:1093`)*: For $k \ge 3$ classes, replacing strict
     inequality in $\operatorname{hmax}$ with non-strict inequality $Z_i \le \mathbf{0}$ requires
     that no competing class column coincide identically with the true class column
     (`classDiffColumn f x y j ≠ 0`); otherwise the zero-variance tie event has positive Gaussian
     probability and $\mathbb{E}[\operatorname{hmax}_y] \neq F_{Z_y}(\mathbf{0})$
     (`gaussian_multi_tie_counterexample`).
   - Both the non-strict risk identity (`gaussian_multi_nonstrict_risk`) and the strict-margin risk
     and accuracy identities under non-degeneracy (`gaussian_multi_strict_risk`,
     `gaussian_multi_accuracy`) are proved.

4. **Theorem 3 (`theo:data-dependent_kl`, `main.tex:815-823`)**: Three issues occur in the printed
   right-hand side at `main.tex:821`:
   - *Unbalanced log-term denominator*: Dividing the log complexity term by $m$ rather than
     $\max(\alpha / (m - j), (1 - \alpha) / j)$ fails with probability $1$ even for singleton
     hypothesis spaces ($m = 5, j = 4, \alpha = 1, \delta = 1/2$;
     `dataDependent_pacBayes_kl_literal_counterexample_denom`).
   - *Swapped $\alpha$ and $1 - \alpha$ KL coefficients*: Pairing $\alpha$ with
     $\mathrm{KL}(Q_{>j} \| P_{>j}) / j$ and $1 - \alpha$ with
     $\mathrm{KL}(Q_{\le j} \| P_{\le j}) / (m - j)$ gives zero penalty to the active posterior on
     balanced splits ($m = 2, j = 1, \alpha = 1, \delta = 1/2$;
     `dataDependent_pacBayes_kl_literal_counterexample_swapped_kl`).
   - *Data-dependent priors and $1/\delta$ vs. $1/\delta^2$*: Even on a balanced proportional split
     ($m = 2, j = 1, \alpha = 1/2$), cross-dependent split priors $P_{\le 1}(S_{\le 1}) =
     \delta_{S_0}$ and $P_{> 1}(S_{> 1}) = \delta_{S_1}$ can correlate the two exponential moments,
     refuting the $1/\delta$ constant at $\delta = 1/32$ on $Z = \mathrm{Fin}\ 16$
     (`dataDependent_pacBayes_kl_literal_counterexample_data_dep`).
   - We prove the sharp fixed-prior bounds for arbitrary $\alpha \in [0, 1]$
     (`dataDependent_pacBayes_kl_general`) and proportional $\alpha = (m - j)/m$ recovering
     $4\sqrt{j(m - j)}/\delta$ (`dataDependent_pacBayes_kl_proportional`), as well as the sharp
     Markov-kernel data-dependent bounds via Young's inequality (`dataDependent_pacBayes_kl_cross`
     and `dataDependent_pacBayes_kl_cross_proportional`, giving $4\sqrt{j(m - j)}/\delta^2$ without
     extra measurability assumptions).

5. **Implicit domain guards and outer-measure probability forms**: Standard implicit side
   conditions are stated explicitly to prevent Lean totalizations (`/ 0`, `ENNReal.toReal ⊤ = 0`,
   zero-measure conditioning `D[|E] = 0`): nonzero conditioning-event measure `D(E) ≠ 0`, `m ≥ 1`,
   `δ > 0`, `[NeZero n]` (for `n`-voter Dirichlet/Gaussian denominators), `voteVec f x ≠ 0`
   (when dividing by `‖f(x)‖`), `klDiv Q P ≠ ⊤` (infinite KL renders the bound vacuous), and
   `0 < condCount` in quotient forms of Theorem 1 (while `conditional_pacBayes_event` and
   `conditional_pacBayes_event_prob` also provide the un-divided product form without assuming
   `0 < condCount`). Every PAC-Bayes theorem and Corollary 1 is formalized in both outer-measure
   failure-event form (`ℙ(bad) ≤ δ`) and unconditional `1 - δ` probability form
   (`ENNReal.ofReal (1 - δ) ≤ ℙ(good)` via `prob_compl_ge_one_sub_of_le`, requiring no
   measurability assumption on the bad/good sets).

## Upstream Libraries Reused

- **Mathlib**: `MeasureTheory`, `ProbabilityTheory.cond`, `InformationTheory.klDiv`,
  `ProbabilityTheory.Kernel`, `ProbabilityTheory.multivariateGaussian`, `Stirling`,
  `ENNReal.young_inequality`, `ENNReal.lintegral_mul_le_Lp_mul_Lq`.
- **CslibFrontier**: `Cslib.MachineLearning.{trueRisk, empiricalRisk}`,
  `Cslib.MachineLearning.PACBayes`, `Cslib.Probability.{binaryKL, BinaryKL, BernoulliComparison,
  ChangeOfMeasure}`.
- **TauCeti**: `TauCeti.Real.{erf, erfc}`, `TauCeti.regularizedIncompleteBeta`,
  `TauCeti.Probability.{dirichletMeasure, betaMeasure, gammaMeasure,
  map_affine_multivariateGaussian, measureReal_le_of_hasLaw_gaussianReal}`.
