# Semismooth Newton Methods for Risk-Averse Markov Decision Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record literal statement discrepancies encountered in the compiled LaTeX source `autosam.tex` (`arXiv:2501.13612v1`, dated `2025-01-23`), together with compiling Lean counterexamples on canonical objects and the repaired Lean theorems proved in this formalization.

---

### 1. Theorem 3.1: Arbitrary Neighborhood Containment

- **Source location**: Section 3 (Semismooth Newton Methods), `autosam.tex`, lines 273–313.
- **Note**: Theorem 3.1 assumes strong semismoothness $\|r(v) + \xi(v, v^* - v) - r(v^*)\| \le C_\Xi \|v - v^*\|^2$ on an arbitrary neighborhood $\mathcal{U}_{v^*}'$ of $v^*$ and defines
  $$\mathcal{U}_{v^*}'' = \left\{ v \in \mathcal{U}_{v^*}' \,\mid\, \|v - v^*\| < \frac{1}{L_\Xi C_\Xi} \right\},$$
  concluding that $v_0 \in \mathcal{U}_{v^*}''$ ensures $v_1 \in \mathcal{U}_{v^*}'$ (line 302) and Q-quadratic convergence of $\{v_k\}$ to $v^*$. However, $\mathcal{U}_{v^*}''$ only restricts the norm $\|v - v^*\|$ inside $\mathcal{U}_{v^*}'$; if $\mathcal{U}_{v^*}'$ does not contain the open ball $B(v^*, \|v_0 - v^*\|)$ (for instance, when $\mathcal{U}_{v^*}'$ is asymmetric about $v^*$), then $v_1$ can satisfy $\|v_1 - v^*\| \le \delta_\Xi \|v_0 - v^*\| < \|v_0 - v^*\|$ while leaving $\mathcal{U}_{v^*}'$, after which strong semismoothness no longer applies and the iteration may diverge. (Separately, the division $1 / (L_\Xi C_\Xi)$ is avoided in the inequality form by writing $L_\Xi C_\Xi \|v_0 - v^*\| < 1$, which covers the exact piecewise-affine case $C_\Xi = 0$.)
- **Lean counterexample**: `Papers.arxiv_2501_13612.exists_literal_theorem3_counterexample_fin_two` in [`NewtonApproximations.lean`](Papers/arxiv_2501_13612/NewtonApproximations.lean). On a 2-state risk-neutral MDP (`expectedRisk`, $\gamma = 1/2$, $v^* = 0$, $r(v) = \tfrac{1}{2} v$), taking the open convex neighborhood $\mathcal{U}' = \{v \in \mathbb{R}^2 \mid -1/100 < v_0 \text{ and } \|v\| < 1\}$, $C_\Xi = 5/6$, $L_\Xi = 4$, and a uniform Lipschitz homeomorphism family $\xi(v, d) = c(v) d$ ($1/4 \le |c(v)| \le 1/2$), starting at $v_0 = (1/10, 0) \in \mathcal{U}''$ yields $v_1 = (-1/50, 0) \notin \mathcal{U}'$ and $\|v_k\| = 3^{k-1}/50 \to \infty$.
- **Amended Lean theorems**: `Papers.arxiv_2501_13612.newtonApprox_quadratic_convergence` and `Papers.arxiv_2501_13612.existsUnique_newtonApprox_quadratic_convergence` in [`NewtonApproximations.lean`](Papers/arxiv_2501_13612/NewtonApproximations.lean), which include the open-ball containment `Metric.ball vStar ρ ⊆ U'`, `v 0 ∈ Metric.ball vStar ρ`, and `L_Ξ * C_Ξ * ‖v 0 - vStar‖ < 1`.

---

### 2. Theorem 6.1: Sequence Non-Uniqueness Under Greedy Policy Ties

- **Source location**: Section 6 (SNM III), `autosam.tex`, lines 678–703.
- **Note**: The first sentence of Theorem 6.1 states: *"For every $v_0 \in \mathbb{R}^n$ there exists a unique sequence $\{v_k\}_{k=0}^\infty$ satisfying the iteration of Algorithm 4."* In Algorithm 4 (lines 654–668), any greedy policy $\pi_{k+1}$ satisfying $D_{\pi_{k+1}} v_k = D v_k$ (and any maximizing distribution $P_{\pi_{k+1}}^{v_k}$ in `(26)`) is permitted. Although each fixed linear system $(I - \gamma P_{\pi_{k+1}}^{v_k}) v_{k+1} = g_{\pi_{k+1}}$ has a unique solution once $\pi_{k+1}$ and $P_{\pi_{k+1}}^{v_k}$ are chosen, ties in $\arg\min_\pi D_\pi v_k$ or $\arg\max_{p} \langle p, v_k \rangle$ can produce distinct valid iterates $v_{k+1}$ and hence multiple distinct Algorithm 4 trajectories from the same $v_0$.
- **Lean counterexample**: `Papers.arxiv_2501_13612.exists_literal_theorem8_nonunique_fin_two` in [`Algorithms.lean`](Papers/arxiv_2501_13612/Algorithms.lean). On a 2-state, 2-action risk-neutral MDP (`expectedRisk`, which is affine and everywhere $\mathrm{PC}^1$, $\gamma = 1/2$, $g(0, \cdot) = 0$, $g(1, \cdot) = 1$, deterministic transitions $P(0,0)=\delta_0$, $P(0,1)=P(1,\cdot)=\delta_1$), both actions tie at $v_0 = (0, 0)$, producing two distinct Algorithm 4 sequences $v_A$ (with $v_{A,1} = (0, 2)$) and $v_B$ (with $v_{B,1} = (1, 2)$).
- **Amended Lean theorem**: `Papers.arxiv_2501_13612.snm3_local_q_superlinear` in [`Algorithms.lean`](Papers/arxiv_2501_13612/Algorithms.lean), which proves that when every transition risk map $v \mapsto \chi(v, P(s, a))$ ($a \in \mathcal{A}(s)$) is locally $\mathrm{PC}^1$ at $v^*$, there exists $\rho > 0$ such that **every** sequence satisfying Algorithm 4 starting in `Metric.ball vStar ρ` remains in `Metric.ball vStar ρ` and converges Q-superlinearly to $v^*$ (uniformly over tie-breaking selections).

---

### 3. Equation (65): Multiplicative Perturbation Range `[1, 1/ζ]^n`

- **Source location**: Section 8 (Numerical Evaluation), `autosam.tex`, lines 744–748.
- **Note**: The dual representation of the CVaR risk-transition map `(64)` at confidence level $\zeta \in (0, 1)$ is written in `(65)` as
  $$\mathcal{P}_\chi(P(s, a)) = \left\{ \tilde{p} \in \mathbb{S}^n \mid \tilde{p} = P(s, a) \odot \xi,\; \xi \in [1, 1/\zeta]^n \right\}.$$
  With lower bound $\xi_i \ge 1$ rather than $\xi_i \ge 0$, every feasible vector satisfies $\tilde{p}_i = P(s, a)_i \xi_i \ge P(s, a)_i$ for all $i$. Since $\sum_i \tilde{p}_i = 1 = \sum_i P(s, a)_i$, this forces $\tilde{p} = P(s, a)$, collapsing `(65)` to the singleton $\{P(s, a)\}$ (the risk-neutral expectation) instead of the LP dual polytope $\{\tilde{p} \in \mathbb{S}^n \mid 0 \le \tilde{p} \le P(s, a)/\zeta\}$ stated immediately below in `(66)` (lines 750–757).
- **Lean counterexample**: `Papers.arxiv_2501_13612.exists_literal_eq_65_counterexample_fin_two` in [`CVaR.lean`](Papers/arxiv_2501_13612/CVaR.lean). For $\zeta = 1/2$, uniform $q = (1/2, 1/2)$ on $\mathrm{Fin}\;2$, and $v = (0, 1)$, the literal set `cvarLiteralPerturbedSet ζ q` reduces to $\{q\}$ with supremum $1/2 \neq 1 = \mathrm{cvarRiskMap}\;\zeta\;v\;q$.
- **Amended Lean theorems**: `Papers.arxiv_2501_13612.cvarRepairedPerturbedSet` (using $\xi \in [0, 1/\zeta]^n$) and `Papers.arxiv_2501_13612.cvarRepairedPerturbedSet_eq_cvarDualSet` in [`CVaR.lean`](Papers/arxiv_2501_13612/CVaR.lean), proving exact equality with the LP dual polytope `(66)` (`cvarDualSet ζ q`) for all $\zeta > 0$ and $q \in \mathrm{PMF}(S)$.

## Source & Attribution

- **Title**: *Semismooth Newton Methods for Risk-Averse Markov Decision Processes*
- **Authors**: Matilde Gargiani, Francesco Micheli, Anastasios Tsiamis, and John Lygeros
- **Copyright**: Copyright © 2025 the author(s), retained under the source license (no separate copyright notice appears in `autosam.tex`)
- **Source**: [https://arxiv.org/abs/2501.13612](https://arxiv.org/abs/2501.13612) (`arXiv:2501.13612v1`, dated `2025-01-23`, math.OC; LaTeX source in `autosam.tex`, provenance in `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original material is provided as-is without warranties of any kind.
- **Adaptation & Non-Endorsement Notice**: The Lean 4 formalization under `Papers/arxiv_2501_13612.lean` and `Papers/arxiv_2501_13612/`, together with this `README.md`, is an AI-generated adaptation translated from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This directory formalizes the discounted infinite-horizon finite-state, finite-action risk-averse Markov decision process (MDP) theory and semismooth Newton algorithms developed in Sections 2–6 and the Conditional Value-at-Risk (CVaR) formulation in Section 8 of `arXiv:2501.13612v1` (`2025-01-23`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

### Scope Details

- **Covered**: All formalizable mathematical definitions, lemmas, propositions, theorems, and algorithmic recursions across Sections 2–6 and `(64)`–`(66)` of Section 8 (`autosam.tex`), including:
  - Coherent risk-transition maps, credal dual representation `(5)`, risk-averse Bellman operators `D` and `D_π` (`(6)`–`(7)`), nested finite-horizon Markov risk `(2)`–`(4)`, contraction and fixed-point existence (`Lemma 2.1`), constant-shift equivariance (`Lemma 2.2`, `(8)`–`(9)`), value iteration `(11)`–`(12)`, and the risk-neutral MDP bridge `(1)`.
  - The Bellman residual equation `(15)`, general semismooth Newton convergence (repaired `Theorem 3.1` + `Fin 2` counterexample), worst-case transition kernels `(26)`, auxiliary risk-neutral operators `T^v` and `T^v_π` (`(25)`–`(28)`, `Lemma 3.2`, resolvent `(1 - γ • M)⁻¹` bound), and the three Newton approximation families `Ξ₁`, `Ξ₂`, `Ξ₃` (`(29)`–`(31)`, `Lemma 3.3`).
  - Semismooth Newton Method I (`Algorithm 1`, `(33)`, global monotone convergence in `Theorem 4.1`, `(40)`), Method II (`Algorithm 2`, antitone policy iteration `(13)`–`(14)`, `(42)`, Ruszczyński inner loop `(43)`, `(56)`), Risk-Averse Optimistic Policy Iteration (`Algorithm 3`, `(44)`, global convergence in `Theorem 5.1` for arbitrary `v₀` and `w_k > 0`), and Method III (`Algorithm 4`, `(57)`–`(58)`, `Fin 2 × Fin 2` tie counterexample + repaired local Q-superlinear convergence in `Theorem 6.1`).
  - Conditional Value-at-Risk (CVaR) MDPs (`(64)`–`(66)`), discrete uniform Rockafellar–Uryasev specialization, counterexample and repair for `(65)`, greedy vertex representation `(63)` and local `PC¹` regularity (`Proposition 6.2`), exact local Q-quadratic and Q-superlinear convergence for SNMI–III on CVaR MDPs, and a joint `Fin 2 × Fin 2` witness exercising all algorithms on a concrete CVaR MDP.
- **Not formalized**: Section 7 (*Computational Considerations*), the empirical Python/`cvxopt` CPU runtime comparisons and convergence plots in Section 8 (Figure 1 `(a)`–`(b)` and Tables 1–2), and Section 9 (*Conclusions & Future Work*) are narrative computational commentary and experimental timing benchmarks rather than formal mathematical theorems.
- **Formalization notes**: Literal statements of `Theorem 3.1`, `Theorem 6.1`, and `(65)` require minor repairs documented with compiling Lean counterexamples and proved repairs in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section / result | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2501_13612.lean`](Papers/arxiv_2501_13612/) | Exports all four modules below |
| §2 (`(1)`–`(12)`, `Lemma 2.1`, `Lemma 2.2`) | [`RiskAverseMDP.lean`](Papers/arxiv_2501_13612/RiskAverseMDP.lean) | `IsRiskTransitionMap`, `dualRiskSet`, `supportRiskMap`, `RiskPolicy`, `policyRiskOp`, `optRiskOp`, `trajRisk`, `policyRiskValue`, `optRiskValue`, `iterate_optRiskOp_add_const`, `optRiskValue_expectedRisk_univ` |
| §3 (`(15)`, `Theorem 3.1`, `(25)`–`(31)`, `Lemma 3.2`, `Lemma 3.3`) | [`NewtonApproximations.lean`](Papers/arxiv_2501_13612/NewtonApproximations.lean) | `riskBellmanResidual`, `newtonApprox_quadratic_convergence`, `exists_literal_theorem3_counterexample_fin_two`, `IsWorstCaseKernel`, `auxOptRiskOp`, `auxPolicyRiskOp`, `auxPolicyRiskValue_eq_inv_one_sub_smul_mulVec`, `newtonApproxSet1`..`3`, `newtonApproxSet1_spec`..`3_spec` |
| §4 (`Algorithm 1`, `(33)`, `Theorem 4.1`, `(40)`) | [`Algorithms.lean`](Papers/arxiv_2501_13612/Algorithms.lean) | `IsSNMISeq`, `exists_isSNMISeq`, `snm1_convergence`, `norm_residual_add_newtonApproxMap1_eq`, `snm1_local_quadratic_convergence` |
| §5 (`(13)`–`(14)`, `Algorithms 2–3`, `(42)`–`(44)`, `Theorem 5.1`, `(56)`) | [`Algorithms.lean`](Papers/arxiv_2501_13612/Algorithms.lean) | `IsSNMIISeq`, `snm2_convergence`, `IsSNMIIInnerSeq`, `snm2_inner_convergence`, `snm2_local_quadratic_convergence`, `IsRiskOPISeq`, `riskOPI_eq_vi_of_const_one`, `riskOPI_convergence` |
| §6 (`Algorithm 4`, `(57)`–`(58)`, `Theorem 6.1`) | [`Algorithms.lean`](Papers/arxiv_2501_13612/Algorithms.lean) | `IsSNMIIISeq`, `isSNMIIISeq_iff_linearSystem`, `snm3_local_quadratic_convergence`, `exists_literal_theorem8_nonunique_fin_two`, `snm3_local_q_superlinear` |
| §6 (`Proposition 6.2`) & §8 (`(64)`–`(66)`) | [`CVaR.lean`](Papers/arxiv_2501_13612/CVaR.lean) | `cvarRUObj`, `cvarRiskMap`, `cvarDualSet`, `cvarRiskMap_eq_supportRiskMap`, `cvarRiskMap_uniform`, `cvarRepairedPerturbedSet_eq_cvarDualSet`, `exists_literal_eq_65_counterexample_fin_two`, `cvarGreedyVertex`, `cvarRiskMap_eq_sup'_greedyVertex`, `isPiecewiseC1At_cvarRiskMap`, `snm1_cvar_local_quadratic`, `snm2_cvar_local_quadratic`, `snm3_cvar_local_quadratic`, `snm3_cvar_local_q_superlinear`, `cvar_mdp_joint_nonvacuity_fin_two` |

### Reusable Mathematical Infrastructure Used

Supporting domain-general results imported by this formalization reside in reusable `PaperLib` modules:
- `PaperLib.Optimization.FirstOrder.PiecewiseSmooth`: locally $\mathrm{PC}^1$ functions (`IsPiecewiseC1On`, `IsPiecewiseC1At`), closure under algebraic operations, finite `inf'`/`sup'`, and product maps, local Lipschitz continuity, right directional differentiability, Clarke Jacobian inclusion, and semismoothness.
- `PaperLib.Optimization.TrustRegion.ConvergenceRate`: `ConvergesQSuperlinearlyTo` and Q-quadratic convergence criteria.
- `PaperLib.LinearAlgebra.Matrix.DobrushinSpan`: resolvent positivity and $(1 - \gamma)^{-1}$ inverse bounds for row-stochastic matrices.
- `PaperLib.Optimization.PiecewiseLinear.BoxMinCost`: strong LP duality and complementary slackness for box-constrained linear minimization (`boxMinLine`, `boxMinCost`).
- `PaperLib.Probability.Decision.MarkovDecisionProcess.Basic` and `SpectralRiskMeasure`: finite discounted MDP value functions and discrete Rockafellar–Uryasev CVaR identities (`discreteRUObj`, `discreteCVaR`).
- `PaperLib.Probability.SublinearExpectation.Duality`: credal representation of finite-state coherent risk measures.
