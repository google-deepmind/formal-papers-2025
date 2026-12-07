# Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov Data

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Policy Mirror Descent with Temporal Difference Learning: Sample Complexity
under Online Markov Data* by Wenye Li, Hongxu Chen, Jiacai Liu, and Ke Wei (`arXiv:2512.24056v1`).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing *Policy Mirror Descent
with Temporal Difference Learning: Sample Complexity under Online Markov Data* by Wenye Li, Hongxu
Chen, Jiacai Liu, and Ke Wei (`arXiv:2512.24056v1`, `manuscript.tex`),
together with their Lean 4 counterexamples and amended statements.

---

### 1. Unbound State Variable $s$ in Policy-Shift Bound (`\label{lem:policy-shift}`, `manuscript.tex` line 439)

- **Source statement** (`manuscript.tex`, Lemma 3.5, lines 432–442):
  Under Assumption 3.4 (`\label{ass:h}`, $\lambda$-strong convexity of the mirror map $h$ with
  respect to the $\ell_p$ norm on $\Delta(\mathcal{A})$), for the PMD policy update
  $\pi_{k+1}(\cdot \mid s) = \arg\max_{p \in \Delta(\mathcal{A})} \{\eta_k \langle p, Q^k(s, \cdot) \rangle - D^p_{\pi_k}(s)\}$,
  the lemma displays
  $$\|\pi_{k+1} - \pi_k\|_\infty \le \frac{\|Q^k(s, \cdot)\|_1}{\lambda} \eta_k,$$
  where $\|\pi_{k+1} - \pi_k\|_\infty = \max_{(s', a) \in \mathcal{S} \times \mathcal{A}} |\pi_{k+1}(a \mid s') - \pi_k(a \mid s')|$
  ranges over all states $s' \in \mathcal{S}$ while $s$ on the right-hand side is unbound.
- **Analysis**:
  In the proof (`manuscript.tex`, line 457), Hölder's inequality and the three-point descent lemma
  establish the statewise bound
  $$\|\pi_{k+1}(\cdot \mid s) - \pi_k(\cdot \mid s)\|_p \le \frac{\|Q^k(s, \cdot)\|_1}{\lambda} \eta_k$$
  at each state $s \in \mathcal{S}$. Taking the supremum over $(s, a) \in \mathcal{S} \times \mathcal{A}$
  requires $\max_{s \in \mathcal{S}} \|Q^k(s, \cdot)\|_1$ on the right-hand side; if $Q^k(s_0, \cdot) = 0$
  at one state $s_0$ while $Q^k(s_1, \cdot)$ is non-constant at another state $s_1$, then
  $\|\pi_{k+1} - \pi_k\|_\infty > 0 = \frac{\|Q^k(s_0, \cdot)\|_1}{\lambda} \eta_k$. Downstream
  results in the paper are unaffected because they bound $\|Q^k(s, \cdot)\|_1 \le \frac{|\mathcal{A}|}{1 - \gamma}$
  uniformly across all $s \in \mathcal{S}$.
- **Counterexample**:
  `Papers.arxiv_2512_24056.policyShift_raw_counterexample` (`Papers/arxiv_2512_24056/MirrorMap.lean`)
  constructs a 2-state, 2-action `FiniteMDP (Fin 2) (Fin 2)` satisfying behavior exploration,
  primitive state transitions, $1$-strong convexity (`euclideanMirrorMap (Fin 2)`), and iterate
  boundedness $0 \le Q \le (1 - \gamma)^{-1}$ for which
  $\frac{\|Q(0, \cdot)\|_1}{\lambda} \eta < \|\pi^+ - \pi_0\|_\infty$.
- **Amended statements**:
  `Papers.arxiv_2512_24056.lpNorm_pmdUpdate_sub_le` (pointwise $\ell_p$ bound at each state $s$)
  and `Papers.arxiv_2512_24056.norm_policyMirrorStep_sub_le` (global $\ell_\infty$ bound with
  $\max_{s \in \mathcal{S}} \|Q(s, \cdot)\|_1$) in `Papers/arxiv_2512_24056/MirrorMap.lean`.

---

### 2. Unclamped Mixing-Threshold Term $\lceil \log_\kappa m^{-1} \rceil$ for $0 < m < 1$ (`\label{lem:perturbated-chain-stationary-diff}`, `manuscript.tex` line 1092, and Downstream Sensitivity Constant $L$ in Section 4.1)

- **Source statements**:
  1. Lemma 4.4 (`\label{lem:perturbated-chain-stationary-diff}`, `manuscript.tex` lines 1085–1095,
     citing Mitrophanov 2005, Corollary 3.1) assumes geometric mixing with $m > 0$ and
     $\kappa \in (0, 1)$,
     $$d_{\mathrm{TV}}\bigl(\nu, \mathbb{P}(X_{n+t} = \cdot \mid X_n = x)\bigr) \le m \kappa^t \qquad (\forall x \in \mathcal{X},\; t \ge 0),$$
     and states
     $$d_{\mathrm{TV}}(\nu, \tilde\nu) \le \left(\lceil \log_\kappa m^{-1} \rceil + \frac{1}{1 - \kappa}\right) \|P - \tilde P\|_\infty.$$
  2. Lemma 4.9 (`\label{lem:approximated-Ejk-bound}`, `manuscript.tex` lines 1194–1201; proof at
     lines 1632–1637) and Theorem 4.11 (`\label{thm:Approximated-TD-AC-PMD:constant-step-size}`,
     `manuscript.tex` lines 1215–1226) propagate the sensitivity constant
     $$L := |\mathcal{A}| \left(\lceil \log_\kappa m^{-1} \rceil + (1 - \kappa)^{-1}\right)$$
     into the drift bound $\sum_{j=1}^k |E_j^{(k)}| \le \frac{2 |\mathcal{A}|^2 (2 L + 1)}{\alpha \lambda \tilde\sigma^2 (1 - \gamma)^4} \eta$
     and into the factor $(6 + 4 L)$ inside the square-root step size $\eta$ and convergence bound.
- **Analysis**:
  In Mitrophanov (2005, *Journal of Applied Probability* 42(3), Corollary 3.1), the bound splits by
  whether $m > 1$ or $0 < m \le 1$: when $0 < m \le 1$, the crossover index where $m \kappa^t \le 1$
  is $t_0 = 0$ (yielding $(1 - \kappa)^{-1} \|P - \tilde P\|_\infty$), whereas $\lceil \log_\kappa m^{-1} \rceil + (1 - \kappa)^{-1}$
  applies for $m > 1$. Combining both regimes gives the nonnegative multiplier
  $$\max\bigl(0, \lceil \log_\kappa m^{-1} \rceil\bigr) + \frac{1}{1 - \kappa}.$$
  Without clamping $\lceil \log_\kappa m^{-1} \rceil$ at $0$, when $0 < m < 1$ we have
  $\log_\kappa m^{-1} < 0$:
  - Even on a 2-state chain (`Fin 2`, where $d_{\mathrm{TV}}((P^0)_x, \nu) \le m$ permits $m = 1/2$),
    the negative ceiling term strictly undercuts $(1 - \kappa)^{-1}$ and can make
    $(\lceil \log_\kappa m^{-1} \rceil + (1 - \kappa)^{-1}) \|P - \tilde P\|_\infty < d_{\mathrm{TV}}(\nu, \tilde\nu)$.
  - When $m \in (0, 1)$ is small enough that $2 L + 1 < 0$ and $6 + 4 L < 0$ (for example on a
    1-state, 2-action MDP where every transition matrix mixes immediately and any $m > 0$ is
    admissible), the right-hand side of Lemma 4.9 becomes strictly negative while
    $\sum_{j=1}^k |E_j^{(k)}| \ge 0$, and the radicand in Theorem 4.11 becomes negative.
  Whenever $m \ge 1$ (the standard normalization of geometric mixing constants, and the one produced
  by Proposition 4.2 via `exists_uniform_ergodicity_comp`), $\lceil \log_\kappa m^{-1} \rceil \ge 0$
  and the clamped and unclamped formulas coincide identically.
- **Counterexamples**:
  - `Papers.arxiv_2512_24056.mitrophanov_raw_counterexample`
    (`Papers/arxiv_2512_24056/MarkovMixing.lean`) exhibits two ergodic 2-state stochastic matrices
    $P, \tilde P$ on `Fin 2` with stationary distributions $\nu = (1/2, 1/2)$ and
    $\tilde\nu = (3/5, 2/5)$, geometric mixing parameters $m = 1/2$ and $\kappa = 9/10$,
    $\|P - \tilde P\|_\infty = 1/50$, and
    $(\lceil \log_{9/10} 2 \rceil + 10) \|P - \tilde P\|_\infty \le 2/25 < 1/10 = d_{\mathrm{TV}}(\nu, \tilde\nu)$.
  - `Papers.arxiv_2512_24056.approxBiasE_raw_counterexample`
    (`Papers/arxiv_2512_24056/ApproxConstant.lean`) instantiates all assumptions of Lemma 4.9 with
    $m = 1/16$ and $\kappa = 1/2$, giving $L_{\mathrm{raw}} = -4$, $2 L_{\mathrm{raw}} + 1 = -7 < 0$,
    $6 + 4 L_{\mathrm{raw}} = -10 < 0$, and a strictly negative right-hand side below
    $\sum_{j=1}^k |E_j^{(k)}|$.
- **Amended statements**:
  - `Papers.arxiv_2512_24056.mitrophanov_stationary_tv_le` (`MarkovMixing.lean`) proves Lemma 4.4
    for all $m > 0$ with $\max(0, \lceil \log_\kappa m^{-1} \rceil) + (1 - \kappa)^{-1}$.
  - `Papers.arxiv_2512_24056.approxPerturbConst`,
    `Papers.arxiv_2512_24056.sum_abs_approxBiasE_le`, and
    `Papers.arxiv_2512_24056.approx_td_pmd_constant_step_size` (`ApproxConstant.lean`) prove
    Lemma 4.9 and Theorem 4.11 for all $m > 0$ using the clamped constant
    $L = |\mathcal{A}| (\max(0, \lceil \log_\kappa m^{-1} \rceil) + (1 - \kappa)^{-1})$.
  - `Papers.arxiv_2512_24056.sum_abs_approxBiasE_le_of_one_le` and
    `Papers.arxiv_2512_24056.approx_td_pmd_constant_step_size_of_one_le` (`ApproxConstant.lean`)
    recover the exact uncurtailed formula $L = |\mathcal{A}| (\lceil \log_\kappa m^{-1} \rceil + (1 - \kappa)^{-1})$
    whenever $m \ge 1$.

## Source & Attribution

- **Title**: *Policy Mirror Descent with Temporal Difference Learning: Sample Complexity under Online Markov Data*
- **Author(s)**: Wenye Li, Hongxu Chen, Jiacai Liu, Ke Wei
- **Copyright**: Copyright © 2025 Wenye Li, Hongxu Chen, Jiacai Liu, Ke Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.24056 (`arXiv:2512.24056v1`, `arXiv:2512.24056v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers/arxiv_2512_24056/` are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture
hypotheses, inside `namespace Papers.arxiv_2512_24056`.

- **Formalized mathematical scope**: Every definition, assumption, algorithm (`Algorithms 1–3`),
  lemma, proposition, theorem, and corollary in Sections 2–5 of `manuscript.tex` (`arXiv:2512.24056v1`),
  built on canonical shared carriers for finite discounted MDPs, probability mass functions,
  finite-state Markov chain mixing and stationary perturbations, Bregman divergences, and Kullback–Leibler
  Pinsker inequalities.
- **Schematic figures and minor notation normalizations**: Figures 1 and 2 (`manuscript.tex` lines
  336–341 and 1025–1030) are schematic illustrations of Expected TD-PMD and Approximate TD-PMD whose
  exact Markov transition kernels and critic-actor update laws are formalized via `expectedRollout`,
  `approxRollout`, `expectedTracePMF`, and `approxTracePMF`. Two minor typographical slips in
  `manuscript.tex` — the omitted `=` in $\eta_k = \eta = \sqrt{\dots}$ in Theorem 4.11 (line 1218,
  matching Theorem 3.13 line 661) and the lowercase subscript in $\mathbb{E}[\|Q^* - Q^{\pi_K}\|_\infty]$
  in Theorem 4.15 (line 1319, matching Theorem 3.17 line 803) — follow their intended mathematical
  meanings. Statement discrepancies requiring mathematical repairs are documented with compiling
  counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2512_24056/MDP.lean` | Discounted `FiniteMDP`, state/action Bellman operators $\mathcal{T}^\pi, \mathcal{F}^\pi, \mathcal{T}, \mathcal{F}$, value functions $V^\pi, Q^\pi, V^*, Q^*$, visitation distributions $d^\pi_\mu, d^\pi_\rho$, Performance Difference Lemma (`perfDiffV`, `perfDiffQ`), and $Q$-value Lipschitz continuity (`norm_policyQ_sub_le`). |
| `Papers/arxiv_2512_24056/MirrorMap.lean` | Probability simplex $\Delta(\mathcal{A})$, $\ell_p$ norms, `MirrorMap`, Bregman divergence $D_h$, PMD update `pmdUpdate`/`policyMirrorStep`, three-point descent (`three_point_descent`), strong convexity (`IsStronglyConvexMirrorMap`), policy-shift bounds (`lpNorm_pmdUpdate_sub_le`, `norm_policyMirrorStep_sub_le`, and `policyShift_raw_counterexample`), `euclideanMirrorMap`, `negEntropyMirrorMap` (via Pinsker's inequality), and simplex projection characterization (`simplexProj_eq_zero_on_compl_iff`). |
| `Papers/arxiv_2512_24056/MarkovMixing.lean` | Dobrushin contraction, stationary uniqueness and geometric mixing of primitive Markov chains (`existsUnique_stationary_of_isPrimitive`, `exists_geom_mixing_of_isPrimitive`), uniform ergodicity of mixed-policy chains over compact $\Pi$ (`exists_uniform_ergodicity_comp`), and Mitrophanov's perturbation bound (`mitrophanov_stationary_tv_le` and `mitrophanov_raw_counterexample`). |
| `Papers/arxiv_2512_24056/WeightedBellman.lean` | Behavior exploration (`HasBehaviorExploration`), stationary state-action distributions $\sigma^{\pi_b}$ and $\sigma^{\pi_b \circ \pi}$, uniform lower bounds $\tilde\sigma_b, \tilde\sigma > 0$, contraction of weighted Bellman operators (`weightedBellmanOp`, `weightedBellmanMatrix`), and state-slice matrices $E_s, J_s$. |
| `Papers/arxiv_2512_24056/Rollouts.lean` | Finite-support `PMF` expectation calculus (`expVal`), off-policy and mixed-policy online Markov rollouts (`expectedRollout`, `approxRollout`), and conditional expectation identities. |
| `Papers/arxiv_2512_24056/Algorithms.lean` | Exponential batch weights `avgWeight`, trace distributions for Expected TD-PMD (`expectedTracePMF`), Batch Q-learning (`batchQTracePMF`), and Approximate TD-PMD (`approxTracePMF`), and critic boundedness $0 \le Q^k \le (1 - \gamma)^{-1}$. |
| `Papers/arxiv_2512_24056/NoiseControl.lean` | Stochastic noise vectors $\bar\omega_k$, mixing-error function `errorControlPsi` ($\Psi$), conditional bias bounds, and $L^2$ Markov covariance bounds (`expVal_norm_expectedStochNoise_le`, `expVal_norm_approxStochNoise_le`). |
| `Papers/arxiv_2512_24056/MirrorDecomposition.lean` | Maximum Bregman divergence `maxBregmanDiv` ($\|D^\pi_{\pi'}\|_\infty$), Lan–Xiao decompositions (`expected_lan_xiao_bound`, `approx_lan_xiao_bound`), and zero-step stability (`pmdUpdate_zero_eq_self`). |
| `Papers/arxiv_2512_24056/ExpectedBias.lean` | Telescoping bias decomposition into $B_0^{(k)}, C_j^{(k)}, D_j^{(k)}, E_j^{(k)}, F_j^{(k)}$ (`expected_bias_decomposition`) and geometric decay of $|B_0^{(k)}|$. |
| `Papers/arxiv_2512_24056/ExpectedConstant.lean` | Bounds on $\sum_j |C_j^{(k)}|$, $\sum_j |D_j^{(k)}|$, $\sum_j |E_j^{(k)}|$, and $\sum_j |\mathbb{E}[F_j^{(k)}]|$, and the constant-step-size convergence theorem for Expected TD-PMD (`expected_td_pmd_constant_step_size`). |
| `Papers/arxiv_2512_24056/ExpectedAdaptive.lean` | Greedy policies, adaptive-step trace semantics, linear critic and actor convergence lemmas, and the last-iterate adaptive-step-size theorem for Expected TD-PMD (`expected_td_pmd_adaptive_step_size`). |
| `Papers/arxiv_2512_24056/BatchQLearning.lean` | Bregman upper bounds, action-value gaps (`actionValueGap`, `invActionValueGap`), finite-step equivalence between Euclidean Expected TD-PMD and Batch Q-learning (`expectedAdaptiveQ_eq_batchQQ_of_stepsize`, `map_expectedAdaptiveQ_eq_map_batchQQ_of_stepsize`), and last-iterate convergence of Batch Q-learning (`batch_q_learning_convergence`, `batch_q_learning_greedyPolicy_convergence`). |
| `Papers/arxiv_2512_24056/ApproxBias.lean` | Telescoping bias decomposition for time-varying contraction matrices $A_j = A^{\pi_b \circ \pi_j}$ (`approx_bias_decomposition`) and bounds on $|B_0^{(k)}|$, $\sum_j |C_j^{(k)}|$, and $\sum_j |D_j^{(k)}|$. |
| `Papers/arxiv_2512_24056/ApproxConstant.lean` | Clamped Mitrophanov sensitivity constant `approxPerturbConst` ($L$), stationary-drift and contraction-matrix perturbation bounds, bounds on $\sum_j |E_j^{(k)}|$ and $\sum_j |\mathbb{E}[F_j^{(k)}]|$ (`sum_abs_approxBiasE_le`, `sum_abs_approxBiasE_le_of_one_le`, `approxBiasE_raw_counterexample`, `sum_abs_expVal_approxBiasF_le`), and constant-step-size convergence of Approximate TD-PMD (`approx_td_pmd_constant_step_size`, `approx_td_pmd_constant_step_size_of_one_le`). |
| `Papers/arxiv_2512_24056/ApproxAdaptive.lean` | Adaptive-step trace semantics for Approximate TD-PMD, linear critic and actor convergence lemmas, adaptive-trace noise control, and last-iterate convergence (`approx_td_pmd_adaptive_step_size`). |
| `Papers/arxiv_2512_24056/TabularInstance.lean` | Canonical adaptive step-size schedules (`canonicalExpectedAdaptiveEta`, `canonicalApproxAdaptiveEta`, `canonicalEuclideanBatchQEta`) and joint convergence instantiations on a concrete 2-state, 2-action MDP (`tabularBenchmarkMDP`) for both TD-NPG (`tabular_joint_td_npg_convergence`) and TD-PQA / Batch Q-learning (`tabular_joint_td_pqa_and_batch_q_convergence`). |
| `Papers/arxiv_2512_24056.lean` | Top-level export module importing all 16 leaf modules above. |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2512_24056'
lake exe axioms --module 'Papers.arxiv_2512_24056'
```
