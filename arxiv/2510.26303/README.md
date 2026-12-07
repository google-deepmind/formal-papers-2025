# Implicit Bias of Per-sample Adam on Separable Data: Departure from the Full-batch Regime

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Beomhan Baek, Minhak Song, and Chulhee Yun,
*Implicit Bias of Per-sample Adam on Separable Data: Departure from the Full-batch Regime*
(`arXiv:2510.26303v3`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Implicit Bias of Per-sample Adam on Separable Data: Departure from the Full-batch Regime*
- **Author(s)**: Beomhan Baek, Minhak Song, Chulhee Yun
- **Copyright**: Copyright © 2026 Beomhan Baek, Minhak Song, Chulhee Yun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26303 (`arXiv:2510.26303v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, standing assumptions, algorithms,
lemmas, propositions, theorems, corollaries, and analytic examples in Sections 2–5 and Appendices A.2
and D–I of `arXiv:2510.26303v3`, proved under standard Lean axioms without additional axioms.
Empirical simulations and numerical plots (Section 4 Example 2 and Appendices A.1, B, and C) are
experimental validations and are outside the scope of formal proof.

- **Canonical carriers**: Feature and weight vectors live in `EuclideanSpace ℝ (Fin d)`,
  probability simplices use `Convex.probSimplex (Fin N)`, and the parametric Mahalanobis quadratic
  program $P_{\mathrm{Adam}}(\mathbf{c})$ is instantiated directly on `Optimization.NonlinearProgram`
  with its KKT/LICQ theory. Stolz–Cesàro and Brouwer fixed-point arguments call
  `Filter.tendsto_stolz_cesaro_atTop` and `TauCeti.brouwerFixedPoint_compactConvex_continuousOn`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2510.26303v3`) | Key Source Items | Lean Module |
| :--- | :--- | :--- |
| Sec. 2 (`0_main_iclr2026.tex:129-215`), Sec. 3–4 defs, App. D–G defs | Losses, Algorithms 1–2 & 4, Assumptions 1–3 & 5, Definitions 1–3 (SR data, `AdamProxy`, $P_{\mathrm{Adam}}(\mathbf{c})$) | `Papers/arxiv_2510_26303/Defs.lean` |
| App. I (`1_appendix.tex:1136-1239`), App. E.2 (`1_appendix.tex:403-408`) | Lemmas I.1–I.9 (proxy bounds, small-loss separability, loss properties, logistic bound, Zhang Lemma C.1, Bernoulli inequalities, Stolz–Cesàro, Brouwer), $\ell_2$/$\ell_\infty$ max-margin properties | `Papers/arxiv_2510_26303/TechnicalLemmas.lean` |
| Sec. 4 (`0_main_iclr2026.tex:336-415`), App. F.4–F.5 (`1_appendix.tex:748-835`) | Primal/dual uniqueness of $P_{\mathrm{Adam}}(\mathbf{c})$, Theorem 2 (a)–(c), Algorithm 3 (Fixed-Point Iteration), Example 1 (SR data), Example 3 (Shifted-diagonal data) | `Papers/arxiv_2510_26303/FixedPoint.lean` |
| Sec. 2 (`0_main_iclr2026.tex:223-229`), App. D (`1_appendix.tex:127-291`) | Lemma D.1, Zhang Lemma 6.1, Proposition 1, Lemma D.2 | `Papers/arxiv_2510_26303/ApproxAdam.lean` |
| Sec. 2 (`0_main_iclr2026.tex:231-238`), Sec. 4 (`0_main_iclr2026.tex:293-299`), App. D & F.1 (`1_appendix.tex:293-345, 519-541`) | Proposition 2 (`prop_approxAdam`, `prop_approxAdam_polyLR`), Proposition 3 (`prop_approxAdamProxy`) | `Papers/arxiv_2510_26303/IncAdamApprox.lean` |
| Sec. 4 (`0_main_iclr2026.tex:301-320`), App. F.2 (`1_appendix.tex:543-617`) | Lemma F.1 (steepest descent & uniform Mahalanobis norm equivalence), Proposition 4 (loss minimization), Assumption 4 (`IsAdamProxyAssump`) | `Papers/arxiv_2510_26303/AdamProxy.lean` |
| Sec. 4 (`0_main_iclr2026.tex:322-359, 387-393`), App. F.3–F.4 (`1_appendix.tex:619-746, 800-809`) | Lemma F.2, Lemma 1, Theorem 2 (part (d) & full assembly), Example 1 convergence, `nonvacuity_adamProxy_thm_fixed_pt` | `Papers/arxiv_2510_26303/AdamProxyBias.lean` |
| Sec. 5 (`0_main_iclr2026.tex:429-451`), App. G (`1_appendix.tex:837-1111`) | Lemma G.1, Lemma G.2, Corollary G.3, Proposition G.4, Proposition G.5, Theorem 3 | `Papers/arxiv_2510_26303/Signum.lean` |
| Sec. 3 (`0_main_iclr2026.tex:245-277`), App. E (`1_appendix.tex:347-517`) | Corollary 1, `weightedRegSol`, Lemma E.2, Lemma E.3, Theorem 1 | `Papers/arxiv_2510_26303/StructuredData.lean` |
| App. A.2 (`1_appendix.tex:38-58`), App. H (`1_appendix.tex:1113-1135`) | Lemma A.1 (epoch-recurrence and actual `Inc-Adam` with $\beta_1 = 0$) | `Papers/arxiv_2510_26303/GeneralBeta2.lean` |
| Discrepancy counterexamples & non-vacuity checks | Compiling counterexamples (`erratum_*`) for Items 1–8 in `## Formalization Notes` below and intended-domain witnesses (`nonvacuity_*`) | `Papers/arxiv_2510_26303/Errata.lean` |
| Umbrella export | Public re-export of all modules | `Papers/arxiv_2510_26303.lean` |

## Formalization Notes

All source-paper locations below refer to the compiled TeX of `arXiv:2510.26303v3`
(`0_main_iclr2026.tex` and `1_appendix.tex`). Each source-paper discrepancy is accompanied by a
compiling counterexample on genuine `EuclideanSpace ℝ (Fin d)` carriers in
`Papers/arxiv_2510_26303/Errata.lean` and a proved sharp repaired statement in the corresponding
module.

### Routine Implicit Hypotheses and Totalization Guards

- **Nonempty dataset and positive dimension**: Statements involving $1/N$, coordinatewise maxima or
  minima, or step-size bounds carry `[NeZero N]` ($N \ge 1$) and `[NeZero d]` ($d \ge 1$) explicitly.
- **Mini-batch divisibility in `Inc-Signum`**: In Section 5 and Appendix G (`Inc-Signum`,
  `Papers/arxiv_2510_26303/Signum.lean`), the batch size $b$ is explicitly required to satisfy
  $0 < b$ and $b \mid N$ (matching the source paper's epoch-partitioning notation $m := N / b$).
- **Non-zero gradient and step-size guards on normalized updates**: In `prop_approxDeterAdam`
  (`Papers/arxiv_2510_26303/ApproxAdam.lean`), the eventual nonvanishing hypothesis `hgrad_ne`
  (`∀ᶠ t in atTop, empGrad ℓ x (detAdamW ℓ x η β₁ β₂ w₀ t) k ≠ 0`) guards the coordinate
  denominator `|empGrad ℓ x (detAdamW ...) k|` against Lean's totalized division `a / 0 = 0`, under
  which the limit hypothesis would otherwise hold vacuously whenever the coordinate gradient vanishes.
  In `prop_approxAdam` and `prop_approxAdamProxy` (`Papers/arxiv_2510_26303/IncAdamApprox.lean`),
  `HasNonzeroCoords x` guarantees nonvanishing sample gradients and positive cyclic denominators,
  while `IsAdmissibleLR η` ensures $\eta_t > 0$ so `(η (r * N))⁻¹` in the epoch-residual
  normalization never produces `0 / 0`.
- **Weakened hypotheses where proofs do not need them**: `cor_approxGRdata`, `thm_GR_data`
  (`Papers/arxiv_2510_26303/StructuredData.lean`), and `lemma_direction_newproxy`
  (`Papers/arxiv_2510_26303/GeneralBeta2.lean`) are proved directly under `IsAdmissibleLR η`
  without requiring `HasAsymptoticLRRatio η`. Moreover, `lemma_direction_newproxy` derives
  `IsLinearlySeparable x` automatically from vanishing empirical loss
  (`isLinearlySeparable_of_tendsto_empLoss_zero`).

### Source-Paper Discrepancies

1. **Strict inequality $\beta_1^2 < \beta_2$ in Lemma D.1**
   - **Source location**: Lemma D.1 (`1_appendix.tex:136-138`, citing Lemma A.2 of Zou et al., 2023)
     and proof (`1_appendix.tex:150-152`), `arXiv:2510.26303v3`.
   - **Explanation**: The lemma states $\beta_1^2 \le \beta_2$ and defines
     $\alpha = \sqrt{\frac{\beta_2(1-\beta_1)^2}{(1-\beta_2)(\beta_2-\beta_1^2)}}$. When
     $\beta_1^2 = \beta_2$ (for example $\beta_1 = 1/2, \beta_2 = 1/4$), the denominator
     $\beta_2 - \beta_1^2$ vanishes and the geometric series
     $\sum_{\tau=0}^\infty (\beta_1^2/\beta_2)^\tau$ diverges; moreover, no finite constant $\alpha$
     bounds $\mathbf{m}_t[k]/\sqrt{\mathbf{v}_t[k]}$ uniformly in $t$.
   - **Counterexample**: `Papers.arxiv_2510_26303.erratum_update_bound_counterexample`
     (`Papers/arxiv_2510_26303/Errata.lean`) with $N = d = 1$, $\mathbf{x}_0 = (-1)$,
     $\ell = \ell_{\exp}$, $\beta_1 = 1/2$, $\beta_2 = 1/4$, and
     $\eta_t = \sqrt{3}\log 2 / \sqrt{t + 1}$ (which satisfies Assumptions 1–3 and
     $\eta_{t+1}/\eta_t \to 1$), where $\mathbf{m}_t[0] / \sqrt{\mathbf{v}_t[0]} = \sqrt{(t+1)/3} \to \infty$
     for both `Det-Adam` and `Inc-Adam`.
   - **Sharp repaired formulation**: `lemma_update_bound_detAdam` and `lemma_update_bound_incAdam`
     (`Papers/arxiv_2510_26303/ApproxAdam.lean`) assume strict $\beta_1^2 < \beta_2$ (which holds
     automatically whenever $0 \le \beta_1 \le \beta_2 < 1$ and $0 < \beta_2$), alongside the
     elementary base case $\beta_1 = \beta_2 = 0$ with constant $1$.

2. **Asymptotic learning-rate ratio $\eta_{t+1}/\eta_t \to 1$ in Proposition 2 and Proposition 3**
   - **Source location**: Proposition 2 (`0_main_iclr2026.tex:231-238`), proof
     (`1_appendix.tex:318-323`), and Proposition 3 (`0_main_iclr2026.tex:293-299`),
     `arXiv:2510.26303v3`.
   - **Explanation**: Factoring $\eta_{rN}$ out of the epoch-wise sum
     $\sum_{s=0}^{N-1} \eta_{rN+s} (p(s) + \boldsymbol{\epsilon}_{rN+s})$ introduces the relative
     error $(\eta_{rN+s} - \eta_{rN})/\eta_{rN}$. The proof at `1_appendix.tex:322` cites only
     $\lim_{t\to\infty} \eta_t = 0$, which does not prevent $(\eta_{rN+s} - \eta_{rN})/\eta_{rN}$
     from remaining bounded away from $0$ along a schedule satisfying Assumption 3.
   - **Counterexample**: `Papers.arxiv_2510_26303.erratum_approxAdam_lr_ratio_counterexample` and
     `Papers.arxiv_2510_26303.erratum_approxAdamProxy_lr_ratio_counterexample`
     (`Papers/arxiv_2510_26303/Errata.lean`) with $N = 2, d = 1$, $\mathbf{x}_0 = \mathbf{x}_1 = (1)$,
     $\ell = \ell_{\exp}$, and a piecewise-constant dyadic schedule satisfying `IsAdmissibleLR`
     whose step drops from $2^{-(m-1)}$ to $2^{-m}$ mid-epoch at $t = 2 r_m + 1$: the epoch residual
     for Proposition 2 remains at distance $1/2$ from $0$, and even after restoring the factor $N$
     in Proposition 3 (Item 4), the $\limsup$ residual satisfies
     $\limsup_{r\to\infty} \|\boldsymbol{\epsilon}_{\beta_2}(r)\|_\infty \ge \sqrt{2(1+\beta_2)} - 3/2 \to 1/2 > 0$
     as $\beta_2 \to 1^-$.
   - **Sharp repaired formulation**: `prop_approxAdam` and `prop_approxAdamProxy`
     (`Papers/arxiv_2510_26303/IncAdamApprox.lean`) add `HasAsymptoticLRRatio η`
     ($\eta_{t+1}/\eta_t \to 1$). Polynomial schedules $\eta_t = (t+2)^{-a}$ satisfy this condition
     automatically (`hasAsymptoticLRRatio_polyLR` in `TechnicalLemmas.lean`, yielding
     `prop_approxAdam_polyLR` in `IncAdamApprox.lean`), while `cor_approxGRdata`, `thm_GR_data`, and
     `lemma_direction_newproxy` hold directly under `IsAdmissibleLR η` without
     `HasAsymptoticLRRatio η`.

3. **Positivity $\beta_2 > 0$ in Corollary 1, Theorem 1, and Lemma A.1**
   - **Source location**: Corollary 1 and Theorem 1 (`0_main_iclr2026.tex:256-272`, with
     $\beta_1, \beta_2 \in [0, 1)$ from Algorithm 2 at `0_main_iclr2026.tex:168`) and Lemma A.1
     (`1_appendix.tex:48-54`), `arXiv:2510.26303v3`.
   - **Explanation**: When $\beta_1 = \beta_2 = 0$, `Inc-Adam` reduces to per-sample SignSGD
     ($\mathbf{m}_t / \sqrt{\mathbf{v}_t} = -\mathrm{sign}(\mathbf{x}_{t \bmod N})$), which ignores
     loss magnitudes and does not converge to the $\ell_2$-max-margin direction on SR data or satisfy
     the support-vector characterization in Lemma A.1.
   - **Counterexample**: `Papers.arxiv_2510_26303.erratum_beta2_zero_counterexample`
     (`Papers/arxiv_2510_26303/Errata.lean`) on the SR dataset $N = d = 2$, $\mathbf{x}_0 = (1, 1)$,
     $\mathbf{x}_1 = (2, -2)$ with $\ell = \ell_{\exp}$, $\beta_1 = \beta_2 = 0$, and
     $\eta_t = (t+2)^{-1}$: the loss tends to $0$ and the iterates converge directionally to $(1, 0)$
     with convergent offset $\boldsymbol{\rho}(r)$, whereas
     $\hat{\mathbf{w}}_{\ell_2} = (3/\sqrt{10}, 1/\sqrt{10}) \ne (1, 0)$, the weighted-GD
     representation of Corollary 1 does not hold, and the sole support vector $S = \{0\}$ yields
     $(1, 1) \not\propto (1, 0)$.
   - **Sharp repaired formulation**: `cor_approxGRdata` and `thm_GR_data`
     (`Papers/arxiv_2510_26303/StructuredData.lean`) and `lemma_direction_newproxy`
     (`Papers/arxiv_2510_26303/GeneralBeta2.lean`) require $0 < \beta_2 < 1$ (while keeping
     $0 \le \beta_1 \le \beta_2$, including $\beta_1 = 0$).

4. **Missing factor $N$ in Proposition 3**
   - **Source location**: Proposition 3 (`0_main_iclr2026.tex:293-299`) and proof
     (`1_appendix.tex:525-540`), `arXiv:2510.26303v3`.
   - **Explanation**: Because $\mathcal{L}(\mathbf{w}) = \frac{1}{N} \sum_{j \in [N]} \mathcal{L}_j(\mathbf{w})$,
     one has $\sum_{j \in [N]} \nabla \mathcal{L}_j(\mathbf{w}) = N \nabla \mathcal{L}(\mathbf{w})$.
     The simplification at `1_appendix.tex:526` omits this factor of $N$, leaving the main term
     scaled by $\sqrt{(1-\beta_2^N)/(1-\beta_2)}$ instead of
     $N\sqrt{(1-\beta_2^N)/(1-\beta_2)}$.
   - **Counterexample**: `Papers.arxiv_2510_26303.erratum_approxAdamProxy_missing_N_counterexample`
     (`Papers/arxiv_2510_26303/Errata.lean`) with $N = 2, d = 1$, $\mathbf{x}_0 = \mathbf{x}_1 = (1)$,
     $\ell = \ell_{\exp}$, $\beta_1 = 0$, $\eta_t = (t+2)^{-1}$: for every $\beta_2 \in (0, 1)$, the
     residual against the printed formula without the factor $N$ converges in $\ell_\infty$-norm to
     $2 - \sqrt{(1+\beta_2)/2}$, which approaches $1 \ne 0$ as $\beta_2 \to 1^-$.
   - **Sharp repaired formulation**: `prop_approxAdamProxy`
     (`Papers/arxiv_2510_26303/IncAdamApprox.lean`) restores the factor $N$ in front of
     $\sqrt{(1-\beta_2^N)/(1-\beta_2)}$.

5. **Sign of $\mathrm{Prx}(\mathbf{w})$ in Lemma F.1(a)**
   - **Source location**: Lemma F.1(a) (`1_appendix.tex:546-556`) vs. Definition 2
     (`0_main_iclr2026.tex:305-306`), `arXiv:2510.26303v3`.
   - **Explanation**: Definition 2 sets
     $\mathrm{Prx}(\mathbf{w}) = +\nabla \mathcal{L}(\mathbf{w}) / \sqrt{\sum_i \nabla \mathcal{L}_i(\mathbf{w})^2}$
     with descent step $\mathbf{w}_{t+1} = \mathbf{w}_t - \eta_t \mathrm{Prx}(\mathbf{w}_t)$, so
     $\langle \nabla \mathcal{L}(\mathbf{w}), \mathrm{Prx}(\mathbf{w}) \rangle > 0$. Thus
     $-\mathrm{Prx}(\mathbf{w})$ is the minimizer (`argmin`) of
     $\langle \nabla \mathcal{L}(\mathbf{w}), \mathbf{v} \rangle$ over
     $\|\mathbf{v}\|_{\mathbf{P}(\mathbf{w})} = 1$, while $+\mathrm{Prx}(\mathbf{w})$ is the
     maximizer (`argmax`).
   - **Counterexample**: `Papers.arxiv_2510_26303.erratum_AdamProxy_property_sign_counterexample`
     (`Papers/arxiv_2510_26303/Errata.lean`) with $N = d = 1$, $\mathbf{x}_0 = (1)$,
     $\ell = \ell_{\exp}$, $\mathbf{w} = 0$, verifying $\|-\mathrm{Prx}(0)\|_{\mathbf{P}(0)} = 1$ and
     $\langle \nabla \mathcal{L}(0), -\mathrm{Prx}(0) \rangle < \langle \nabla \mathcal{L}(0), \mathrm{Prx}(0) \rangle$.
   - **Sharp repaired formulation**: `lemma_AdamProxy_property_a`
     (`Papers/arxiv_2510_26303/AdamProxy.lean`) proves that $-\mathrm{Prx}(\mathbf{w})$ is the
     unique minimizer and $+\mathrm{Prx}(\mathbf{w})$ is the unique maximizer over
     $\{\mathbf{v} \mid \|\mathbf{v}\|_{\mathbf{P}(\mathbf{w})} = 1\}$.

6. **Assumption 2 (Nonzero coordinates) required for primal uniqueness in Theorem 2**
   - **Source location**: First sentence of Theorem 2 (`0_main_iclr2026.tex:352`) and proof
     (`1_appendix.tex:751`), `arXiv:2510.26303v3`.
   - **Explanation**: The first sentence asserts unique primal and dual solutions of
     $P_{\mathrm{Adam}}(\mathbf{c})$ under Assumptions 1 and 5 alone (introducing Assumption 2 only
     in the second sentence). Without Assumption 2, $\mathbf{M}(\mathbf{c})$ can
     have zero diagonal entries, making the quadratic objective merely positive semidefinite rather
     than strictly convex and allowing non-unique primal minimizers.
   - **Counterexample**: `Papers.arxiv_2510_26303.erratum_fixed_pt_missing_nonzero_counterexample`
     (`Papers/arxiv_2510_26303/Errata.lean`) with $N = 1, d = 2$, $\mathbf{x}_0 = (1, 0)$: both
     `IsLinearlySeparable` and `HasAdamLICQ` hold, yet for $\mathbf{c} = (1) \in \Delta^0$ both
     $(1, 0)$ and $(1, 1)$ are global primal minimizers of $P_{\mathrm{Adam}}(\mathbf{c})$.
   - **Sharp repaired formulation**: `existsUnique_mem_adamPrimalSet`,
     `existsUnique_mem_adamDualSet` (`Papers/arxiv_2510_26303/FixedPoint.lean`), and `thm_fixed_pt`
     (`Papers/arxiv_2510_26303/AdamProxyBias.lean`) include `HasNonzeroCoords x`.

7. **Reversed inequality sign in Proposition G.5**
   - **Source location**: Proposition G.5 (`1_appendix.tex:1053-1059`, display
     `1_appendix.tex:1056`) vs. proof (`1_appendix.tex:1076-1079`), `arXiv:2510.26303v3`.
   - **Explanation**: The proposition titled *Unnormalized margin lower bound* prints $\le$ instead
     of $\ge$ in its displayed inequality, whereas the proof at `1_appendix.tex:1076-1079`
     establishes the lower bound $\min_{i \in [N]} \mathbf{w}_t^\top \mathbf{x}_i \ge \mathrm{RHS}$.
   - **Counterexample**: `Papers.arxiv_2510_26303.erratum_unnormalized_margin_ineq_counterexample`
     (`Papers/arxiv_2510_26303/Errata.lean`) with $N = d = 1$, $\mathbf{x}_0 = (1)$, $b = 1$,
     $\beta = 1/2$, $\eta_t = (t+2)^{-1}$, $\mathbf{w}_0 = 0$, $\ell = \ell_{\exp}$: the margin is
     nonnegative at every $t \ge 0$, whereas at $t = t_s$ the right-hand side equals
     $-2 C_2 \eta_0 / (1 - \beta) < 0$, contradicting the printed $\le$ bound for all
     $t_s \in \mathbb{N}$ and all $C_1, C_2 > 0$.
   - **Sharp repaired formulation**: `prop_unnormalized_margin`
     (`Papers/arxiv_2510_26303/Signum.lean`) proves the lower bound
     $\mathrm{RHS} \le \min_{i \in [N]} \langle \mathbf{w}_t, \mathbf{x}_i \rangle$.

8. **Non-vanishing limit update in Lemma A.1**
   - **Source location**: Lemma A.1 (`1_appendix.tex:43-54`) and Stolz–Cesàro step
     (`1_appendix.tex:1133`), `arXiv:2510.26303v3`.
   - **Explanation**: For $\beta_2 \in (0, 1)$, unlike the $\beta_2 = 1$ proxy where a single diagonal
     matrix $\mathbf{M}(\mathbf{c})$ prevents cancellation, the sample-dependent denominators in
     $(\spadesuit)$ can cancel identically on a linearly separable dataset with nonzero coordinates,
     yielding $\lim_{r\to\infty} \boldsymbol{\delta}_r = \mathbf{0}$. In that regime the
     Stolz–Cesàro limit $(\|\mathbf{w}_r\|_2 / \sum_{s < r} \eta_s)\hat{\mathbf{w}} \to \mathbf{0}$
     leaves the direction $\hat{\mathbf{w}}$ undetermined, and the epoch-wise recurrence at
     `1_appendix.tex:43-45` can diverge along $\hat{\mathbf{w}}$ with
     $\mathbf{0} = \lim_{r\to\infty} \boldsymbol{\rho}(r)$ even when no $\mathbf{c} \in \Delta^{N-1}$
     yields a vector positively proportional to $\hat{\mathbf{w}}$.
   - **Counterexample**: `Papers.arxiv_2510_26303.erratum_direction_newproxy_vanishing_limit_counterexample`
     (`Papers/arxiv_2510_26303/Errata.lean`) with $N = d = 3$, $\beta_2 = 1/4$, cyclic rows
     $(t^*, -1, -1), (-1, t^*, -1), (-1, -1, t^*)$ (where $t^* \in (4, 5)$ is the unique root making
     $(\spadesuit)$ vanish on $\mathbb{R}_{>0}(1, 1, 1)$), $\eta_r = (r+2)^{-1}$, and
     $\boldsymbol{\epsilon}_r = -(\log(r+2))^{-1}(1, 1, 1) \to \mathbf{0}$: the epoch recurrence
     satisfies Assumptions 1–3, $\mathcal{L}(\mathbf{w}_r) \to 0$, and $\boldsymbol{\rho}(r) \equiv \mathbf{0}$,
     yet no $\mathbf{c} \in \Delta^2$ satisfies
     $\hat{\mathbf{w}} \propto \sum_i c_i \mathbf{x}_i / \sqrt{\sum_j \beta_2^{(i,j)} c_j^2 \mathbf{x}_j^2}$.
   - **Sharp repaired formulation**: `Papers/arxiv_2510_26303/GeneralBeta2.lean` proves both the
     unconditional dichotomy (`lemma_direction_newproxy_epoch_dichotomy`,
     `lemma_direction_newproxy_incAdam_dichotomy`, establishing
     $(\|\mathbf{w}_r\|_2 / \sum_{s < r} \eta_s)\hat{\mathbf{w}} \to \mathbf{v}^*(\mathbf{c})$) and
     the sharp proportionality characterization under a non-vanishing limit update
     (`lemma_direction_newproxy_epoch`, `lemma_direction_newproxy`).

### Intended-Domain Non-Vacuity Witnesses

Joint satisfiability of all standing hypotheses on concrete, non-degenerate datasets is verified in:

- `Papers.arxiv_2510_26303.nonvacuity_sr_dataset` (`Papers/arxiv_2510_26303/Errata.lean`):
  2D Scaled Rademacher dataset `sr2Data` with $\beta_1 = 1/4, \beta_2 = 1/2$, and
  $\eta = \mathrm{polyLR}\,1$.
- `Papers.arxiv_2510_26303.nonvacuity_shiftedDiag_fixed_pt`
  (`Papers/arxiv_2510_26303/Errata.lean`): 4D shifted-diagonal dataset $a = (1, 2, 4, 8)$,
  $\delta = 1/10$, verifying linear separability, nonzero coordinates, LICQ, positive
  `adamProxyStepBound`, and exact fixed point `basisZero` with primal solution `shiftedDiagSol`.
- `Papers.arxiv_2510_26303.nonvacuity_signum` (`Papers/arxiv_2510_26303/Errata.lean`):
  mini-batch `Inc-Signum` (`thm_signum`) on `sr2Data` ($N = d = 2$) with $b = 1 < N$, $b \mid N$,
  $\delta = 1/2$, $\eta = \mathrm{polyLR}\,1$, and explicit margin lower bound
  $5/6 \le \liminf_t \min_i \langle w_t, x_i \rangle / \|w_t\|_\infty$.
- `Papers.arxiv_2510_26303.nonvacuity_adamProxy_thm_fixed_pt`
  (`Papers/arxiv_2510_26303/AdamProxyBias.lean`): joint intended-domain witness on the 2D
  Scaled Rademacher dataset $x_0 = (1, 1)$, $x_1 = (1, -1)$ ($N = d = 2$) with exponential loss,
  $\eta_t = 1/16$, $w_0 = 0$, limit directions $\hat{w} = (1, 0)$ and $\hat{\delta} = (-1, 0)$,
  and interior fixed point $c^\star = (1/2, 1/2) \in \Delta^1$, verifying `IsScaledRademacher`,
  `IsLinearlySeparable`, `HasNonzeroCoords`, `HasAdamLICQ`, `IsAdamProxyAssump`, and
  `adamFixedPointMap` / `PosProp` fixed-point alignment.
