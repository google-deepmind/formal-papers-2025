# Epsilon-Optimal Policies for Average-Cost Separable MDPs with Perturbations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Source Reference

- **Title**: *Epsilon-Optimal Policies for Average-Cost Separable MDPs with Perturbations*
- **Author(s)**: Dhairya Kantawala
- **Source**: https://arxiv.org/abs/2510.23335 (`arXiv:2510.23335v1`, 2025-10-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode; disclaimer of warranties in Section 5). Adapted Formalization Notes; no endorsement by the original authors is implied.

---

All main theorem statements in `arXiv:2510.23335v1` (Theorem 1 and Theorem 2) hold as stated. One
sign discrepancy in an intermediate display inside the proof of Theorem 2 was noted and repaired
during formalization:

#### 1. Sign of the First-Order Stationary Correction in the Proof of Theorem 2 (`template.tex`, Section 4, lines 252–260)

- **Source location (`arXiv:2510.23335v1`)**: `template.tex`, Section 4, Proof of Theorem 2, Step 1,
  lines 252–260:
  > the invariant distribution admits a regular expansion:
  > $$\pi^\varepsilon = \pi^0 + \varepsilon \pi^1 + O(\varepsilon^2),$$
  > where the first-order correction is given by
  > $$\pi^1 = -\pi^0 Q_\pi (I - P_\pi^0)^\#,$$
  > and $(I - P_\pi^0)^\#$ is the group inverse of $(I - P_\pi^0)$.

- **Statement note**: Because $P_\pi^\varepsilon = P_\pi^0 + \varepsilon Q_\pi$, the singular
  matrix $A_\pi^\varepsilon := I - P_\pi^\varepsilon = (I - P_\pi^0) - \varepsilon Q_\pi$ has
  first-order increment $\Delta(I - P_\pi) = -Q_\pi$. Expanding the invariance relation
  $\pi^\varepsilon (I - P_\pi^\varepsilon) = 0$ to first order in $\varepsilon$ gives
  $\pi^1 (I - P_\pi^0) - \pi^0 Q_\pi = 0$, so multiplying on the right by the group inverse
  $(I - P_\pi^0)^\#$ yields a plus sign:
  $$\pi^1 = +\pi^0 Q_\pi (I - P_\pi^0)^\#.$$
  Because Step 2 immediately applies the triangle inequality to bound $|g_\pi^\varepsilon - g_\pi^0|
  \le C_\pi \varepsilon$, the sign of $\pi^1$ does not affect the truth or constants of Theorem 2.

- **Lean counterexample on genuine MDP carriers**:
  In `Papers/arxiv_2510_23335/MarkovPerturbation.lean` (`errataBaseMatrix`, `errataPerturbMatrix`,
  `not_exists_sq_bound_neg_stationaryFirstOrderCorrection`,
  `not_hasDerivAt_perturbedStationary_neg_errata`) and lifted to a two-state, two-action nearly
  separable MDP in `Papers/arxiv_2510_23335/NearlySeparableWitnesses.lean` (`errataMDP_P_A`,
  `errataMDP_Q`, `isUnichainMDP_errataMDP`, `not_exists_sq_bound_neg_errataMDP`), take
  $\mathcal{S} = \mathcal{A} = \mathrm{Fin}\, 2$, baseline distribution
  $P_A(\cdot \mid a) = (1/2, 1/2)$, and zero-sum perturbation $Q(\cdot \mid s, a) = (-1, 1)$. Every
  standing assumption of Section 2 holds on $\varepsilon \in [0, 1/2)$ (finite state and action
  spaces, bounded rewards, zero-sum $Q$, and strictly positive—hence irreducible and unichain—policy
  transition matrices). Here $I - P_\pi^0 = \frac{1}{2}\begin{pmatrix} 1 & -1 \\ -1 & 1
  \end{pmatrix}$ is idempotent, so $(I - P_\pi^0)^\# = I - P_\pi^0$, $\pi^\varepsilon = (1/2 -
  \varepsilon, 1/2 + \varepsilon)$, and $+\pi^0 Q_\pi (I - P_\pi^0)^\# = (-1, 1)$, whereas the
  negated vector $\pi^1_{\mathrm{neg}} = (1, -1)$ gives
  $\|\pi^\varepsilon - (\pi^0 + \varepsilon \pi^1_{\mathrm{neg}})\|_1 = 4\varepsilon \notin
  \mathcal{O}(\varepsilon^2)$.

- **Amended Lean statements**:
  `Papers.arxiv_2510_23335.stationaryFirstOrderCorrection`,
  `Papers.arxiv_2510_23335.stationary_eq_add_firstOrder_add_sq_rem`,
  `Papers.arxiv_2510_23335.l1VecNorm_stationary_secondOrder_rem_le`,
  `Papers.arxiv_2510_23335.hasDerivAt_perturbedStationary_of_pos`
  (`Papers/arxiv_2510_23335/MarkovPerturbation.lean`), and
  `Papers.arxiv_2510_23335.stationary_errataMDP_perturbed_eq`
  (`Papers/arxiv_2510_23335/NearlySeparableWitnesses.lean`).

## Source & Attribution

- **Title**: *Epsilon-Optimal Policies for Average-Cost Separable MDPs with Perturbations*
- **Author(s)**: Dhairya Kantawala
- **Copyright**: Copyright © 2025 Dhairya Kantawala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23335 (`arXiv:2510.23335v1`, 2025-10-27); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete Lean 4 formalization of `arXiv:2510.23335v1` proved under
standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with no imported external
megatheorem axioms and no unproven conditional hypotheses.

## Overview & Main Results

The paper studies infinite-horizon average-reward Markov Decision Processes (MDPs) on finite
nonempty state and action spaces whose reward and transition structures decompose into an additive
state-action baseline plus an $\varepsilon$-perturbation:

$$r(s, a) = r_S(s) + r_A(a) + \varepsilon\, r_\varepsilon(s, a), \qquad P(s' \mid s, a) = P_A(s' \mid a) + \varepsilon\, Q(s' \mid s, a).$$

1. **Totally separable baseline ($\varepsilon = 0$, Theorem 1)**: When each baseline action
   distribution $P_A(\cdot \mid a)$ induces an irreducible Markov chain with invariant distribution
   $\pi_a$, the state-independent constant stationary policy $\pi^*(s) = a^*$ with
   $a^* \in \arg\max_{a \in \mathcal{A}} (\pi_a^\top r_S + r_A(a))$ is globally average-optimal
   across all deterministic stationary, randomized stationary, and nonstationary Markov strategies,
   achieves optimal average reward $g^* = \max_{a \in \mathcal{A}} (\pi_a^\top r_S + r_A(a))$, and
   together with the centered bias $h^*(s) = r_S(s) - \pi_{a^*}^\top r_S$ satisfies the
   Average-Cost Optimality Equation (ACOE) $B(g^*, h^*) = 0$ and the policy Poisson equation
   (uniquely up to an additive constant).
2. **Nearly separable regime ($\varepsilon > 0$, Theorem 2)**: Under zero-sum transition
   perturbations $\sum_{s'} Q(s' \mid s, a) = 0$ and bounded reward/transition perturbations, there
   exist explicit positive constants $C > 0$ and $\varepsilon_0 > 0$ such that for all
   $0 \le \varepsilon < \varepsilon_0$, every stationary policy induces an irreducible unichain
   Markov chain and the baseline constant policy $\pi^*$ satisfies
   $0 \le g_\varepsilon^* - g_{\pi^*, \varepsilon} \le C \varepsilon$. Both fixed perturbation
   kernels $(r_{\mathrm{pert}}, Q)$ and uniformly bounded $\varepsilon$-indexed families
   $(r_\varepsilon, Q_\varepsilon)$ are covered.

## Section-to-Module Mapping

| Source section (`template.tex`, `arXiv:2510.23335v1`) | Lean module | Principal declarations (in `namespace Papers.arxiv_2510_23335`) |
|:--- |:--- |:--- |
| Section 1 & Section 2: Model Setup, Cesàro Ergodicity, and Separable Structure (lines 54–143) | `Papers/arxiv_2510_23335/TotallySeparable.lean` | `policyTransitionMatrix`, `detPolicyAverageReward`, `tendsto_cesaro_pow_detPolicyAverageReward`, `tendsto_cesaro_integral_markovChainLaw_detPolicyAverageReward`, `optimalAverageReward`, `bellmanResidual`, `separableReward`, `separableKernel`, `separableActionMatrix`, `isIrreducible_separableActionMatrix_iff`, `isUnichainMDP_separableKernel` |
| Section 3: Baseline Totally Separable MDP, Theorem 1 & Proof Steps 1–7 (lines 147–234) | `Papers/arxiv_2510_23335/TotallySeparable.lean` | `separableOptimalAction`, `separableOptimalPolicy`, `separableOptimalGain`, `separableOptimalBias`, `separable_bellman_max_decomp`, `isRewardPolicyPoisson_separableOptimal`, `eq_add_const_of_isRewardPolicyPoisson_separable`, `bellmanResidual_separableOptimal_eq_zero`, `totallySeparable_optimal_policy`, `totallySeparable_optimal_of_isMaxOn`, `totallySeparable_optimal_of_stationary`, `benchmark_totallySeparable_verification` |
| Section 4: Group-Inverse Markov Perturbation Theory, Proof Steps 1–2 (lines 249–276) | `Papers/arxiv_2510_23335/MarkovPerturbation.lean` | `isGroupInvertible_one_sub_of_isUnichain`, `drazinInverse_one_sub_eq_deviationMatrix`, `stationaryFirstOrderCorrection`, `stationary_sub_eq_smul_vecMul_drazinInverse`, `stationary_eq_add_firstOrder_add_sq_rem`, `l1VecNorm_stationary_sub_le`, `l1VecNorm_stationary_secondOrder_rem_le`, `abs_stationary_dotProduct_perturbed_sub_le`, `hasDerivAt_perturbedStationary_of_pos` |
| Section 4: Nearly Separable MDPs, Theorem 2 & Proof Steps 1–6 (lines 236–303) | `Papers/arxiv_2510_23335/NearlySeparable.lean` | `perturbedReward`, `perturbedKernel`, `perturbedRewardFamily`, `perturbedKernelFamily`, `separablePerturbRadius`, `isUnichainMDP_perturbedKernel`, `hasDerivAt_perturbedDetPolicyAverageReward`, `uniformPolicyPerturbConst`, `abs_detPolicyAverageReward_perturbed_sub_le_uniform`, `nearlySeparable_epsilon_optimal`, `nearlySeparable_epsilon_optimal_of_isMaxOn`, `nearlySeparable_epsilon_optimal_of_stationary`, `nearlySeparable_epsilon_optimal_family` |
| Section 4: Concrete Benchmarks and Hypothesis Sharpness | `Papers/arxiv_2510_23335/NearlySeparableWitnesses.lean` | `stationary_errataMDP_perturbed_eq`, `not_exists_sq_bound_neg_errataMDP`, `coupledBench_nontrivial_coupling`, `coupledBench_epsilon_optimal`, `not_nearlySeparable_epsilon_optimal_family_without_bounded_reward` |

Umbrella entry point: `Papers/arxiv_2510_23335.lean`. See `## Formalization Notes` for a
minor sign note on an intermediate display in the proof of Theorem 2.
