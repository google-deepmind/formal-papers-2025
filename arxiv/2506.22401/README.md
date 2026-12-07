# Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for Sample-Efficient Online RL (`arXiv:2506.22401v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the finite-horizon episodic (linear and general function approximation) and infinite-horizon discounted Value-Incentivized Actor-Critic (VAC) theory from Tong Yang, Bo Dai, Lin Xiao, and Yuejie Chi, `arXiv:2506.22401v1`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `axiom` declarations, and zero external megatheorems.

## Source & Attribution

- **Title**: *Exploration from a Primal-Dual Lens: Value-Incentivized Actor-Critic Methods for Sample-Efficient Online RL*
- **Author(s)**: Tong Yang, Bo Dai, Lin Xiao, Yuejie Chi
- **Copyright**: Copyright © 2025 Tong Yang, Bo Dai, Lin Xiao, Yuejie Chi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22401 (`arXiv:2506.22401v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate lemmas, regret bounds, complexity corollaries, statement repairs, counterexamples, and non-degenerate joint witnesses in `arXiv:2506.22401v1` are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). The source manuscript contains no empirical tables or experimental figures; every compiled mathematical theorem and appendix proof (`abstract.tex`, `introduction.tex`, `background.tex`, `onlineRL.tex`, `conclusion.tex`, `appendix_prelim.tex`, `appendix_proof_RL_finite.tex`, `appendix_general_fa.tex`, `onlineRL_infinite.tex`, and `appendix_proof_RL_infinite.tex`) is accounted for.

Five mathematical discrepancies found during formalization—a sign error in the Dai–Baird reparameterization identity (`eq:reparam_lol_finite`), an omitted square on the Mahalanobis norm in the elliptical potential lemma (`lm:potential`), pointwise vs. `ρ`-integrated behavior of a `ρ`-argmax comparator outside `supp(ρ)` (`lm:V_opt_diff_finite`, `lm:V_opt_diff_general_fa`, `lm:V_opt_diff`), small-`(T, δ)` sign failure of the unshifted regret logarithm (`thm:Q_opt_regret_finite`, `thm:Q_opt_regret_infinite`), and unbound covering scale / unclipped zero GEC dimension (`thm:Q_opt_regret_general_fa`)—are documented in [Formalization Notes](#formalization-notes) with compiling counterexamples and proved repairs alongside verbatim threshold corollaries.

Harmless typographic normalizations in the source text are handled directly in the definitions without affecting truth:
- `background.tex:18` defines `V^\pi_H(s) := 0` where Bellman recursion and `Q^\pi_{H+1} := 0` require `V^\pi_{H+1}(s) := 0` (`episodicVVal_last`).
- `onlineRL_infinite.tex:47` writes `\min_\rho` inside the reparameterized supremum where `g \in \mathcal{Q}` is intended (`discountedPopReparamObj`).
- `appendix_proof_RL_finite.tex:613` and `appendix_proof_RL_infinite.tex:584` invoke `lm:potential` without the square on `‖x‖_{Λ⁻¹}`; downstream bounds `lm:V_diff_finite` and `lm:V_diff_infinite` hold via the repaired squared potential lemma `elliptical_potential_bound`.

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [Papers/arxiv-2506.22401.lean](Papers/arxiv_2506_22401/) | Umbrella export for all formalization modules |
| [TechnicalLemmas.lean](Papers/arxiv_2506_22401/TechnicalLemmas.lean) | `appendix_prelim.tex`: Freedman inequality (`lm:Freedman`), `ℓ₂`-ball covering (`lm:covering`), repaired squared elliptical potential & Erratum 2 counterexample (`lm:potential`), log-det information gain (`lm:information_gain`), softmax `ℓ₁`–`ℓ_∞` Lipschitz & Boltzmann gap (`lm:softmax_smooth`) |
| [EpisodicDefs.lean](Papers/arxiv_2506_22401/EpisodicDefs.lean) | `background.tex`, `onlineRL.tex` §3.1: `EpisodicMDP`, visitations, Bellman operators/values, MEX/VAC Lagrangians, repaired Dai–Baird identity & Erratum 1 counterexample (`eq:reparam_lol_finite`), `EpisodicVACRun` |
| [EpisodicLinearDefs.lean](Papers/arxiv_2506_22401/EpisodicLinearDefs.lean) | `onlineRL.tex` §3.2, `appendix_proof_RL_finite.tex`: `IsEpisodicLinearMDP`, `linearQClass`, `logLinearPolicyClass`, `lm:bellman_completeness_finite`, `lm:V_opt_diff_finite` + Erratum 3 counterexample, `lm:V_diff_finite` |
| [GeneralFADefs.lean](Papers/arxiv_2506_22401/GeneralFADefs.lean) | `appendix_general_fa.tex`: `IsGeneralFAQClass`, `generalFAPolicyClass`, `HasLowGEC`, `gecDimension`, `HasFiniteSupCovering`, `lm:V_opt_diff_general_fa` |
| [EpisodicLossEngine.lean](Papers/arxiv_2506_22401/EpisodicLossEngine.lean) | `appendix_general_fa.tex`: finite-net Freedman loss-difference engine (`episodic_finite_net_loss_diff_uniform`), `lm:loss_diff_general_fa` (`general_fa_loss_diff_bound`, `general_fa_loss_diff_bound_of_one_le`) |
| [GeneralFA.lean](Papers/arxiv_2506_22401/GeneralFA.lean) | `appendix_general_fa.tex`: `thm:Q_opt_regret_general_fa` (`general_fa_vac_regret_bound`, `general_fa_vac_regret_bound_of_one_le_gec`) and Erratum 5 counterexample (`exists_zero_gec_positive_regret_counterexample`) |
| [EpisodicLinearRegret.lean](Papers/arxiv_2506_22401/EpisodicLinearRegret.lean) | `onlineRL.tex` §3.2, `appendix_proof_RL_finite.tex`: Linear→GeneralFA bridge, `lm:loss_diff_finite`, `thm:Q_opt_regret_finite` (`episodic_linear_vac_regret_bound`, `episodic_linear_vac_regret_bound_of_exp_le`), Erratum 4 counterexample |
| [InfiniteHorizonDefs.lean](Papers/arxiv_2506_22401/InfiniteHorizonDefs.lean) | `onlineRL_infinite.tex`: `DiscountedMDP`, `geometricStopMeasure`, `samplerOutputMeasure` (`alg:sample`), `discountedRegLagrangian` reparameterization, `DiscountedVACRun` |
| [InfiniteHorizonLinear.lean](Papers/arxiv_2506_22401/InfiniteHorizonLinear.lean) | `onlineRL_infinite.tex`, `appendix_proof_RL_infinite.tex`: `IsDiscountedLinearMDP`, `lm:bellman_completeness_infinite`, `lm:V_opt_diff` + Erratum 3 counterexample, `lm:V_diff_infinite` |
| [InfiniteHorizonLoss.lean](Papers/arxiv_2506_22401/InfiniteHorizonLoss.lean) | `appendix_proof_RL_infinite.tex`: discounted finite-net Freedman loss-difference engine, `lm:loss_diff_infinite` (`discounted_linear_loss_diff_bound`, `discounted_linear_loss_diff_bound_of_one_le`) |
| [InfiniteHorizonRegret.lean](Papers/arxiv_2506_22401/InfiniteHorizonRegret.lean) | `onlineRL_infinite.tex`, `appendix_proof_RL_infinite.tex`: `thm:Q_opt_regret_infinite`, unshifted corollary, `discounted_linear_vac_min_suboptimality`, `discounted_linear_vac_sample_complexity`, `exists_discounted_vac_polylog_horizon`, Erratum 4 counterexample |
| [JointWitnesses.lean](Papers/arxiv_2506_22401/JointWitnesses.lean) | Non-degenerate `S = Bool`, `A = Bool`, `H = 2`, `T = 2` joint non-vacuity witnesses (`exists_general_fa_joint_witness`, `exists_episodic_linear_vac_joint_witness`, `exists_discounted_linear_vac_joint_witness`) with nontrivial empirical history `D₁ = [ξ₀]`, data-dependent updates, and strictly positive TD loss |

## Formalization Notes

The following discrepancies in `arXiv:2506.22401v1` were identified and resolved during formalization, each verified by a compiling counterexample and a proved repair under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Dai–Baird Reparameterization Identity Missing Leading Minus Sign (`eq:reparam_lol_finite`)

- **Source location**: `background.tex:96-103` (`eq:reparam_lol_finite`), also invoked in `onlineRL.tex:39-44` and `onlineRL_infinite.tex:43-48`.
- **Discrepancy**: For $\lambda = (q - g) / \beta$ with $\beta > 0$, the manuscript writes
  $$\lambda (\delta - q) + \frac{\beta}{2}\lambda^2 = \frac{1}{2\beta}\bigl[(\delta - q)^2 - (\delta - g)^2\bigr],$$
  omitting the leading minus sign on the right-hand side. Setting $\beta = 1$, $\delta = 0$, $q = 0$, $g = 1$ gives $\lambda = -1$, so the left-hand side evaluates to $1/2$ whereas the unnegated right-hand side evaluates to $-1/2$. Notice that the subsequent population objectives `eq:mex_pop_finite` (`background.tex:106-113`), `eq:max_Q_pi_finite` (`onlineRL.tex:40-44`), and `eq:max_Q_pi` (`onlineRL_infinite.tex:45-48`) subtract the $\sup_{g}$ term and are therefore consistent with the negated identity.
- **Counterexample & Repair (`EpisodicDefs.lean`, `InfiniteHorizonDefs.lean`)**: `exists_reparam_sign_counterexample` refutes the unnegated identity; `dualReparameterization_quad_eq`, `mexPopLagrangian_eq_mexPopReparamObj`, `vacPopLagrangian_eq_vacPopReparamObj`, `daiBaird_reparam_identity`, and `discountedRegLagrangian_reparam_eq` prove the exact identities with leading coefficient $-(1 / (2\beta))$.

### 2. Elliptical Potential Lemma Missing Square on Mahalanobis Norm (`lm:potential`)

- **Source location**: `appendix_prelim.tex:18-23` (`lm:potential`, citing Abbasi-Yadkori et al. 2011, Lemma 11), also referenced in `appendix_proof_RL_finite.tex:613` and `appendix_proof_RL_infinite.tex:584`.
- **Discrepancy**: The lemma writes $\sum_{s=1}^T \min\{1, \lVert x_s \rVert_{\Lambda_{s-1}^{-1}}\} \le 2 \log(\det \Lambda_T / \det \Lambda_0)$, omitting the square on the Mahalanobis norm. In dimension $d = 1$ with $\Lambda_0 = I_1$, $T = 1$, and $x_0 = 1/10$, the unsquared left-hand side equals $1/10$ while $2 \log(\det \Lambda_1 / \det \Lambda_0) = 2 \log(101/100) \le 1/50 < 1/10$.
- **Counterexample & Repair (`TechnicalLemmas.lean`, `EpisodicLinearDefs.lean`, `InfiniteHorizonLinear.lean`)**: `exists_unsquared_potential_counterexample` disproves the unsquared inequality; `elliptical_potential_bound`, `elliptical_potential_ridge_bound`, and `sum_min_one_mahalanobisSq_ridge_le` formalize the exact squared potential bound, which suffices for all downstream value-difference bounds (`episodic_linear_value_diff_bound`, `discounted_linear_value_diff_bound`) without changing their final constants.

### 3. Uniform Pointwise Suboptimality of `ρ`-Argmax Policies Outside `supp(ρ)` (`lm:V_opt_diff_finite`, `lm:V_opt_diff_general_fa`, `lm:V_opt_diff`)

- **Source location**: `appendix_proof_RL_finite.tex:39-48` (`eq:tilde_pi_star_finite_main`, `lm:V_opt_diff_finite`), `appendix_general_fa.tex:66-76` (`eq:tilde_pi_star_general_fa`, `lm:V_opt_diff_general_fa`), and `appendix_proof_RL_infinite.tex:31-39` (`eq:tilde_pi_star`, `lm:V_opt_diff`).
- **Discrepancy**: Defining $\widetilde{\pi}^\star$ as a maximizer of the $\rho$-expected proxy value $V^\pi_{f^\star}(\rho)$ over $\mathcal{P}$ constrains $\widetilde{\pi}^\star$ only on $\operatorname{supp}(\rho)$. When $\mathcal{S} = \{\mathsf{false}, \mathsf{true}\}$, $\rho = \delta_{\mathsf{false}}$, and rewards at $s = \mathsf{false}$ vanish identically while actions at $s = \mathsf{true}$ differ in value, a valid $\rho$-argmax policy (such as the uniform policy induced by parameter $w = 0$) violates the uniform pointwise bound $V^\star(s) - V^{\widetilde{\pi}^\star}_{f^\star}(s) \le \log|\mathcal{A}| / B$ at $s = \mathsf{true}$ for $B = 10$.
- **Counterexamples & Repairs (`EpisodicLinearDefs.lean`, `GeneralFADefs.lean`, `InfiniteHorizonLinear.lean`)**: `exists_episodic_rho_argmax_pointwise_counterexample` and `exists_discounted_rho_argmax_pointwise_counterexample` refute the uniform pointwise claim for arbitrary $\rho$-argmax policies. We prove both (a) the uniform pointwise bound for the explicit Boltzmann comparator $\operatorname{softmax}(B Q^\star)$ (`episodic_boltzmann_opt_value_gap`, `general_fa_opt_value_diff_stage`, `discounted_boltzmann_opt_value_gap`) and pointwise $\sup$ (`episodic_sSup_logLinear_opt_value_gap`, `discounted_sSup_opt_value_gap`), and (b) the $\rho$-integrated bound (`episodic_rho_argmax_init_value_gap`, `general_fa_opt_value_diff_rho_argmax`, `discounted_rho_argmax_opt_value_gap`) for any $\rho$-argmax policy, which is all the downstream regret proofs require.

### 4. Unshifted Regret Logarithm Nonpositivity at Small `(T, δ)` (`thm:Q_opt_regret_finite`, `thm:Q_opt_regret_infinite`)

- **Source location**: `onlineRL.tex:128-139` (`thm:Q_opt_regret_finite`, `eq:alpha_finite`, `eq:regret_finite`), `appendix_proof_RL_finite.tex:131-137`, `onlineRL_infinite.tex:129-140` (`thm:Q_opt_regret_infinite`, `eq:alpha`, `eq:regret_infinite`), and `appendix_proof_RL_infinite.tex:109-116`.
- **Discrepancy**: Both linear-MDP regret theorems choose $\alpha$ with $\log(\log|\mathcal{A}| \cdot T / \delta)$ in the denominator and state a high-probability bound proportional to $\sqrt{\log(\log|\mathcal{A}| \cdot T / \delta)}$. Whenever $|\mathcal{A}| = 2$, $T = 1$, and $\delta \in [\log 2, 1)$, $\log(\log 2 / \delta) \le 0$: the square-root regret bound collapses to $0$ (by non-positive real square-root totalization, or fails to be a well-defined positive bound), while every VAC run over the bounded log-linear policy class incurs strictly positive regret ($1/3$ episodic, $2/3$ discounted) with probability $1 > 1 - \delta$.
- **Counterexamples & Repairs (`EpisodicLinearRegret.lean`, `InfiniteHorizonRegret.lean`)**: `exists_episodic_linear_unshifted_log_counterexample` and `exists_discounted_linear_unshifted_log_counterexample` refute the unshifted bound for every $C \in \mathbb{R}$ and $\delta \in [\log 2, 1)$. The main theorems `episodic_linear_vac_regret_bound` and `discounted_linear_vac_regret_bound` use the shifted logarithm $\log(e + \log|\mathcal{A}| \cdot T / \delta)$ for all $\delta \in (0, 1)$, paired with verbatim unshifted-logarithm corollaries `episodic_linear_vac_regret_bound_of_exp_le` and `discounted_linear_vac_regret_bound_of_exp_le` whenever $e \le \log|\mathcal{A}| \cdot T / \delta$.

### 5. Unbound Covering Scale and Zero GEC Dimension in General FA Regret (`thm:Q_opt_regret_general_fa`)

- **Source location**: `appendix_general_fa.tex:49-57` (`thm:Q_opt_regret_general_fa`, `eq:regret_general_fa`).
- **Discrepancy**: The theorem leaves the covering scale $\epsilon$ unbound in $\alpha$ and the regret bound (the proof uses $\epsilon = 1/T$, yielding covering evaluation at $1 / (T \max\{1, B\})$), and writes $\dgec(\sqrt{H/T})$ directly without clipping away from $0$. On a genuine $1$-step, $2$-action bandit with singleton $\mathcal{Q}_0 = \{Q^\star_0\}$ satisfying all assumptions of Theorem 2 (`IsGeneralFAQClass`, `HasLowGEC`, `HasFiniteSupCovering`), $\dgec(\sqrt{1/1}) = 0$, collapsing the stated regret bound to $0$ while every VAC run incurs constant regret $1/3 > 0$.
- **Counterexample & Repair (`GeneralFA.lean`)**: `exists_zero_gec_positive_regret_counterexample` refutes the unclipped bound for all $\alpha, C \in \mathbb{R}$ and $\delta \in (0, 1)$. Theorem `general_fa_vac_regret_bound` binds $\varepsilon_B = 1 / (T \max\{1, B\})$, shifts the log factor to $\log(e + T H / \delta)$, and uses $\max\{1, \dgec(\sqrt{H/T})\}$, accompanied by the verbatim unshifted/unclipped corollary `general_fa_vac_regret_bound_of_one_le_gec` when $1 \le \dgec(\sqrt{H/T})$, $1 \le B$, and $e \le T H / \delta$.
