# Queue or Lounge: Strategic Design for Strategic Customers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Riya Sultana, Khushboo Agarwal, and Veeraruna Kavitha, *Queue or lounge: strategic design for strategic customers* (`arXiv:2504.19889v1`).

## Formalization Notes

The following notes document statement discrepancies observed while formalizing the compiled body of Riya Sultana, Khushboo Agarwal, and Veeraruna Kavitha, *Queue or lounge: strategic design for strategic customers* (`arXiv:2504.19889v1`, `main.tex`, lines `182–1517`). Each entry includes a verified Lean 4 counterexample satisfying all standing assumptions of the paper together with the sharp repaired Lean theorem.

### 1. Integer discretization of customer-choice thresholds (Section 3, `main.tex` lines `765–768`)

- **Compiled statement**: Following Theorem 1, which characterizes lounge entry by the real thresholds $A = \frac{\mu\beta}{\alpha\nu}$ and $B = \frac{\mu-\lambda}{\nu} - A$ (`a^* = 2 ↔ Q > A ∧ L < B`), the text remarks that one may without loss of generality take integer thresholds
  $$A_{\mathbb{Z}} = \lfloor \mu\beta / (\nu\alpha) \rfloor, \qquad B_{\mathrm{paper}} = \lceil (\mu - \lambda)/\nu - A_{\mathbb{Z}} \rceil.$$
- **Note**: Substituting the floored integer $A_{\mathbb{Z}} = \lfloor A \rfloor$ inside the formula for $B$ shifts $\frac{\mu-\lambda}{\nu} - A_{\mathbb{Z}} = B_{\mathbb{R}} + \{A\}$ upward by the fractional part $\{A\} \in [0, 1)$, which can increase its ceiling by $1$ relative to $\lceil B_{\mathbb{R}} \rceil$ and thereby classify states $(Q, L)$ with $L = \lceil B_{\mathbb{R}} \rceil$ as $L < B_{\mathrm{paper}}$ even though $L \ge B_{\mathbb{R}}$.
- **Counterexample (`Papers/arxiv_2504_19889/CustomerChoice.lean`)**: `Papers.arxiv_2504_19889.exists_counterexample_paperIntThreshold` exhibits $\lambda = 2$, $\mu = 5$, $\nu = 2$, $\alpha = 10$, $\beta = 3$, and $(Q, L) = (1, 1)$, satisfying all standing hypotheses ($0 < \lambda < \mu$, $0 < \beta < \alpha$, $\nu > 0$, $\rho = 2/5 < \Delta = 7/10$), where $A_{\mathbb{Z}} = \lfloor 3/4 \rfloor = 0 < 1 = Q$ and $L = 1 < \lceil 3/2 - 0 \rceil = 2$, yet $a^* = 1$ (join queue directly) because $B_{\mathbb{R}} = 3/4 \le 1 = L$.
- **Adjusted formulation (`Papers/arxiv_2504_19889/CustomerChoice.lean`)**: `Papers.arxiv_2504_19889.customerAction_eq_lounge_iff_int` establishes the exact integer equivalence
  $$\mathrm{customerAction}\ \lambda\ \mu\ \nu\ \alpha\ \beta\ Q\ L = 2 \iff A_{\mathbb{Z}} < Q \;\wedge\; L < \lceil B_{\mathbb{R}} \rceil$$
  using `sharpIntLoungeThreshold = ⌈(μ - λ)/ν - A_ℝ⌉`.

### 2. Boundary balance equations (19) and (21) at $A = 0$ (Section 4.3, `main.tex` lines `1158–1160`)

- **Compiled statement**: For the small-$\nu$ approximating chain on $\mathbb{S}^{(0)} = \{0, \dots, A + 1\} \times \mathbb{Z}_{\ge 0}$, the text states the balance equations
  $$(\lambda + \mu)\pi_{1,l} = \mu(\pi_{2,l} + \pi_{1,l+1}) + \lambda\pi_{0,0}\mathbf{1}_{\{l = 0\}} \quad \text{and} \quad (\lambda + \mu)\pi_{A+1,l} = \lambda\pi_{A,l} + \lambda\pi_{A+1,l-1}\mathbf{1}_{\{l > 0\}}.$$
- **Note**: Both equations implicitly assume $A \ge 1$ so that columns $q = 1$ and $q = A + 1$ are distinct and $(2, l) \in \mathbb{S}^{(0)}$. When $A = 0$ (as occurs whenever $\eta\mu/\alpha < 1$, including the high-load optimal parameter $A^* = 0$ in Section 5.1), $q = 1 = A + 1$: state $(1, l)$ has no right neighbor $(2, l)$, receives downward service transitions from $(1, l+1)$ for all $l \ge 0$, and receives vertical lounge arrivals from $(1, l-1)$ when $l > 0$. The closed-form stationary distribution (28) remains valid for $A = 0$ as well.
- **Counterexample (`Papers/arxiv_2504_19889/SmallNuApproximation.lean`)**: `Papers.arxiv_2504_19889.exists_counterexample_approxBalance_A0` checks $(\lambda, \mu) = (1, 2)$ at $A = 0$, verifying that literal equation (21) fails at $l = 0$ (missing the $\mu \widetilde{\pi}_{1,1}$ term) and literal equation (19) fails at $l = 1$ (missing the $\lambda \widetilde{\pi}_{1,0}$ term, with $\widetilde{\pi}_{2,1} = 0$).
- **Adjusted formulation (`Papers/arxiv_2504_19889/SmallNuApproximation.lean`)**: `Papers.arxiv_2504_19889.approx_balance_one` and `Papers.arxiv_2504_19889.approx_balance_boundary` explicitly assume `1 ≤ A`, while `Papers.arxiv_2504_19889.approx_balance_A0` establishes the exact $A = 0$ balance law
  $$(\lambda + \mu)\widetilde{\pi}_{1,l} = \mu\widetilde{\pi}_{1,l+1} + \begin{cases} \lambda\widetilde{\pi}_{0,0}, & l = 0, \\ \lambda\widetilde{\pi}_{1,l-1}, & l > 0. \end{cases}$$

### 3. Non-convexity and non-uniqueness of minimizers of the approximating cost $G(A)$ (Section 5.2, `main.tex` lines `1398–1402`)

- **Compiled statement**: Discussing the approximating congestion cost $G(A) = \sum_{q,l} (q^2 + \omega l^2)\widetilde{\pi}_{q,l}$ in Section 5.2, the text states that *"the function $G(A)$ is convex for all values of $\rho$ and thus, has a unique minimizer $A^*$ at which it achieves the value $G^*$."*
- **Note**: For every $0 < \rho < 1$ and $\omega > 0$, $G(A)$ approaches the $M/M/1$ limit $G_o = \rho(1+\rho)/(1-\rho)^2$ from below as $A \to \infty$, so $G(A)$ cannot remain discretely convex ($G(A+2) - 2G(A+1) + G(A) \ge 0$) for all $A \in \mathbb{N}$—indeed, even at the Section 5.2 benchmark parameters $\rho = 2/5$, $\omega = 6/5$, its second difference is strictly negative at $A = 2$. Furthermore, adjacent thresholds $A$ and $A+1$ tie as global minimizers whenever $\omega\frac{1+\rho}{1-\rho}$ equals the transition threshold $R(A, \rho)$.
- **Verified counterexamples (`Papers/arxiv_2504_19889/LoungeDesign.lean`)**:
  - `Papers.arxiv_2504_19889.exists_counterexample_approxCost_nonconvex` verifies $G(4) - 2G(3) + G(2) = -950192 / 40812135 < 0$ at the Section 5.2 benchmark $\rho = 2/5, \omega = 6/5$, as well as $G(2) - 2G(1) + G(0) = -2/155 < 0$ at $\rho = 1/5, \omega = 6/5$.
  - `Papers.arxiv_2504_19889.exists_counterexample_approxCost_nonunique_minimizer` exhibits $\lambda = 1, \mu = 5/2, \nu = 1/10$ ($\rho = 2/5$) and $\omega = 9/7 > 0$, where both $A = 0$ and $A = 1$ lie in `admissibleQueueThresholds` and globally minimize $G(A)$ with $G(0) = G(1) = 6/5 < G(A)$ for all $A \ge 2$ (and $6/5 < 14/9 = G_o$).
- **Sharp structural replacement (`Papers/arxiv_2504_19889/LoungeDesign.lean`)**: `Papers.arxiv_2504_19889.approxCongestionCost_unimodal` proves that for all $0 < \rho < 1$ and $\omega \in \mathbb{R}$, $A \mapsto G(A)$ is strictly discretely unimodal: if $G(A+1) \le G(A)$ then $G(k+1) < G(k)$ for all $k < A$, and if $G(A) \le G(A+1)$ then $G(k) < G(k+1)$ for all $k > A$. In particular, the global minimizer set is always either a unique point $\{A^*\}$ or an adjacent pair $\{A^*, A^*+1\}$.

## Source & Attribution

- **Title**: *Queue or lounge: strategic design for strategic customers* (`SOURCE_LICENSE.txt` records the singular variant *"Queue or lounge: strategic design for strategic customer"*).
- **Authors**: Riya Sultana, Khushboo Agarwal, and Veeraruna Kavitha.
- **Copyright**: Copyright © 2025 Riya Sultana, Khushboo Agarwal, and Veeraruna Kavitha (retained under the source license).
- **Source**: [https://arxiv.org/abs/2504.19889](https://arxiv.org/abs/2504.19889) (`arXiv:2504.19889v1`, published 2025-04-28, `math.OC`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical deed at [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) and full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The underlying preprint and this adapted Lean 4 formalization are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2504.19889/` (together with `Papers/arxiv-2504.19889.lean`) and the accompanying documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint `arXiv:2504.19889v1`, translating its definitions, Markov-chain constructions, theorem statements, and proofs into Lean 4 and documenting compiled-source statement discrepancies. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This formalization covers all formalizable definitions, Markov-chain constructions, theorems, corollaries, and balance/moment equations from the compiled body of `main.tex` (lines `182–1517`, ignoring hidden `\hide{...}` blocks, `%`-comments, and un-`\input`ed draft files).

- **Axiom footprint**: Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.
- **Open conjecture disclosure**: Section 4.3 **Conjecture 1** (uniform $\ell^\infty$ convergence $\sup_{q,l} |\pi^{(\nu)}_{q,l} - \widetilde{\pi}_{q,l}| \to 0$ as $\nu \to 0^+$ with $\beta/\nu = \eta$), which the preprint itself states without proof, is formalized faithfully as an explicit `Prop` predicate `Papers.arxiv_2504_19889.SmallNuConvergenceConjecture` rather than asserted as an axiom, accompanied by the uniform $\ell^\infty$ boundedness theorem `Papers.arxiv_2504_19889.bddAbove_abs_stateProb_sub_approx` and the complete exact stationary analysis of the $\nu = 0$ approximating chain.
- **Numerical Section 5.2 scope**: The exact rational congestion-cost benchmarks at $\rho \in \{2/5, 11/20, 7/10\}$ and $\omega = 6/5$, Topkis $\omega$-monotonicity of global minimizers, and universal strict discrete unimodality of $A \mapsto G(A)$ are formally proved; empirical curve observations regarding non-monotone variation of $A^*$ with respect to $\rho$ are illustrated via the verified optimal thresholds (`A* = 0, 1, 4`) and high-load collapse to `{0}`.
- **Compiled-source discrepancies**: Three statement discrepancies in `arXiv:2504.19889v1` are documented in `## Formalization Notes`, each accompanied by a verified Lean counterexample on genuine parameters satisfying all standing assumptions and a sharp amended theorem.

## Module Map

| Source section | Lean module | Key formalized items |
|:--- |:--- |:--- |
| Sections 2–3 (`main.tex` lines 345–768) | `Papers/arxiv-2504.19889/CustomerChoice.lean` | `queueWaitCost`, `loungeWaitCost`, `customerAction`, Theorem 1 (`customerAction_eq_lounge_iff`, `customerAction_eq`), Corollary 1 (`customerAction_eq_queue_of_comfortThreshold_le`), `exists_counterexample_paperIntThreshold`, `customerAction_eq_lounge_iff_int` |
| Section 4–4.1 (`main.tex` lines 806–885) | `Papers/arxiv-2504.19889/QueueLoungeChain.lean` | `ActiveState` (`A.1`), `queueLoungeRate`, uniformized `queueLoungeKernel`, `isIrreducible_queueLoungeKernel`, Foster–Lyapunov positive recurrence (`existsUnique_stationary_queueLoungeKernel`), exact $M/M/1$ total-occupancy law (`levelMass_stationary_eq`, `sum_stationary_level_eq`) |
| Section 4.2 (`main.tex` lines 889–977) | `Papers/arxiv_2504_19889/StationaryB1.lean` | Homogeneous recurrence `b1Seq` and root formula (`b1Seq_closed_form`), tail balance & ratio (9) (`stateProb_b1_tail_balance_*`, `stateProb_b1_ratio_eq`, `stateProb_b1_tail_eq`), interior `l = 1` balance & recurrence (`stateProb_b1_l1_balance_*`, `stateProb_b1_pi_one_one_eq`, `stateProb_b1_l1_recurrence_eq`, `stateProb_b1_l0_sub_eq`), closed-form `B = 1` stationary distribution (`b1StationaryDist`, `b1StationaryDist_invariant`, `stationaryMeasure_b1_eq`, `stateProb_stationaryMeasure_b1_eq`) |
| Section 4.3 (`main.tex` lines 1152–1160) | `Papers/arxiv_2504_19889/SmallNuChain.lean` | Approximating state space `ApproxState`, `approxRate`, uniformized `approxKernel`, `isIrreducible_approxKernel`, `approxKernel_tsum_total`, `existsUnique_stationary_approxKernel`, `stationaryApproxMeasure` |
| Section 4.3 (`main.tex` lines 1015–1236) | `Papers/arxiv_2504_19889/SmallNuApproximation.lean` | Small-$\nu$ scaling (`queueThreshold_scaling`, `loungeThreshold_tendsto_atTop`, `eventually_customerAction_scaling_eq`), `approxStationaryDist`, `stationaryApproxMeasure_eq`, balance equations (18)–(21) (`approx_balance_*`, `approx_balance_A0`, `exists_counterexample_approxBalance_A0`), layer recursions (`approx_layer0_sum_formula`, `approx_layer_succ_sum_formula`), `approx_lounge_entry_prob`, `SmallNuConvergenceConjecture` |
| Section 5 (`main.tex` lines 1241–1430) | `Papers/arxiv-2504.19889/LoungeDesign.lean` | `mm1CongestionCost`, `exactCongestionCost`, `exactCongestionCost_b0_eq_mm1`, `loungeOccupancyPosProb_pos`, `loungeOccupancyPosProb_b0_eq_zero`, `admissibleQueueThresholds`, `loungeThreshold_pos_eta_iff`, `highLoadEtaThresholds`, Theorem 2 (`criticalLoungeWeight`, `exactCongestionCost_b1_zero_sub_mm1`, `exactCongestionCost_b1_zero_lt_mm1_iff`, `optimalHighLoad_design_decision`), `approxCongestionCost_eq_tsum`, `approxOptimalA_monotone_omega`, `approxCongestionCost_unimodal`, `benchmark_mm1CongestionCost_values`, `benchmark_optimal_thresholds`, `benchmark_admissible_mem`, `exists_counterexample_approxCost_nonconvex`, `exists_counterexample_approxCost_nonunique_minimizer`, `joint_intended_domain_nonvacuity` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2504_19889'
```
