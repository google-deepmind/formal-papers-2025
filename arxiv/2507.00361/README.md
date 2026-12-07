# Affine-Invariant Global Non-Asymptotic Convergence Analysis of BFGS under Self-Concordance

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qiujiang Jin and Aryan Mokhtari, *Affine-Invariant Global Non-Asymptotic
Convergence Analysis of BFGS under Self-Concordance* (`arXiv:2507.00361v2`).

## Source & Attribution

- **Title**: *Affine-Invariant Global Non-Asymptotic Convergence Analysis of BFGS under Self-Concordance*
- **Author(s)**: Qiujiang Jin, Aryan Mokhtari
- **Copyright**: Copyright © 2025 Qiujiang Jin, Aryan Mokhtari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00361 (`arXiv:2507.00361v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, assumptions, lemmas, propositions, theorems, corollaries, and iteration/line-search
complexity analyses in `main.tex` (`arXiv:2507.00361v2`) are
formalized inside `namespace Papers.arxiv_2507_00361` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

- **Proposition 5.1 repair**: An algebraic error at `main.tex:1256-1260`
  yields a false iterated-logarithm dependence on `Ψ(B̃₀) / t` (and `Δ₂ / t`). Both a numerical
  counterexample (`line1240_ineq_counterexample`) and genuine-carrier counterexamples on
  `f(x) = (1/2) ‖x‖²` in `ℝ²` (`prop_line_search_log_log_counterexample` for `B₀ = a I` and
  `prop_line_search_general_log_log_counterexample` for general `B₀ ∈ 𝕊ᵈ₊₊`) are proved, together
  with the sharp repaired single-logarithm bounds (`prop_line_search_repaired`,
  `coro_line_search_repaired`). See [Formalization Notes](#formalization-notes) for details.
- **Empirical & prose sections**: Section 6 (Figures 1–4) and Appendix G (Figures 5–10) present
  numerical experiments, Section 7 contains concluding remarks, and Appendix F
  contains informal prose examples of strongly self-concordant
  functions with no numbered theorem statements; joint non-vacuity of all standing assumptions is
  additionally verified on a genuinely non-quadratic two-dimensional strongly self-concordant
  objective (`logCoshQuad2D` in `nonQuadratic_joint_nonvacuity_2D`).

## Module Map

| Module | Contents & Source Correspondence |
| --- | --- |
| `Papers/arxiv_2507_00361.lean` | Top-level umbrella re-exporting all paper modules. |
| `Papers/arxiv_2507_00361/Defs.lean` | Section 2 & Appendix A: BFGS trajectory, Armijo–Wolfe conditions, Proposition 2.1 (`bfgs_affine_invariance`), Assumption 2.1 (`IsStrictlyConvexStronglySelfConcordant`), potential `Ψ`, matrix reweighting, `ω⁻¹`, `C_t`, `D_t`, `B̄₀`, `B̃₀`, `Δ₁`, `Δ₂`, `ρ_t`, `δ₁`–`δ₈`, `t₀`. |
| `Papers/arxiv_2507_00361/SelfConcordantLemmas.lean` | Appendix B Lemmas B.3 (`lemma_omega`), B.4 (`lemma_concordance`), B.5 (`lemma_Hessian`), B.7 (`lemma_g`), and B.8 (`lemma_eigenvalue`). |
| `Papers/arxiv_2507_00361/BFGSDescent.lean` | Appendix B Lemma B.1 (`lemma_line_search`), Propositions B.2 (`lemma_BFGS`) and B.6 (`lemma_bound`), and Algorithm 1 (`algo_wolfe`) log-bisection state machine and bracketing invariants. |
| `Papers/arxiv_2507_00361/BFGSPotentialLemmas.lean` | Appendix B Lemmas B.9 (`lemma_decrease`) and B.10 (`lem:lower_bound`), Proposition B.11 (`lemma_BFGS_superlinear`), and positivity bounds for `δ₁`–`δ₈` and `t₀`. |
| `Papers/arxiv_2507_00361/StepSizeBound.lean` | Termination of Algorithm 1 (`logBisectionSeq_terminates`) and Appendix E Proposition E.1 (`proposition_stepsize`, `proposition_stepsize_trajectory`). |
| `Papers/arxiv_2507_00361/LinearConvergence.lean` | Section 3 Theorem 3.1 (`first_linear_rate`, `first_linear_rate_simplified`), Corollary 3.2 (`coro_first_linear_rate`, `coro_first_linear_rate_simplified`), cumulative gap bound `sum_scaledGap_le`, Theorem 3.3 (`second_linear_rate`), and Corollary 3.4 (`coro_second_linear_rate`). |
| `Papers/arxiv_2507_00361/SuperlinearConvergence.lean` | Section 4 Lemma 4.1 (`lem_unit_step_size`), Lemma 4.2 (`lem_bad_set`), Theorem 4.3 (`superlinear_rate`, `superlinear_rate_mul`), and Corollary 4.4 (`coro_superlinear_rate`). |
| `Papers/arxiv_2507_00361/LineSearchComplexity.lean` | Executable log-bisection BFGS trajectory (`bfgsLogBisectionTraj`), repaired Proposition 5.1 (`prop_line_search_repaired`, `coro_line_search_repaired`), and Proposition 5.1 counterexamples (`line1240_ineq_counterexample`, `prop_line_search_log_log_counterexample`, `prop_line_search_general_log_log_counterexample`). |
| `Papers/arxiv_2507_00361/IterationComplexity.lean` | Section 5 & Appendix D iteration complexity bounds `T₁`, `T₂`, `T₃`, `min {T₁, T₂, T₃}` (`exists_unique_superlinear_threshold`, `iteration_complexity_T1`–`iteration_complexity_min_abs`, `coro_iteration_complexity_*`) and non-quadratic 2D joint non-vacuity witness (`nonQuadratic_joint_nonvacuity_2D`). |

## Formalization Notes

Reference source: `main.tex` (`arXiv:2507.00361v2`,
Qiujiang Jin and Aryan Mokhtari, *Affine-Invariant Global Non-Asymptotic Convergence Analysis of
BFGS under Self-Concordance*).

### 1. Proposition 5.1 (`main.tex:428-434`, proof `main.tex:1256-1260`)

**Claimed statement.** For any initial point $x_0 \in \mathbb{R}^d$ and initial positive-definite
Hessian approximation $B_0 \in \mathbb{S}^d_{++}$, the average number $\Lambda_t$ of function and
gradient evaluations per iteration in Algorithm 1 after $t \ge 1$ iterations
satisfies
$$\Lambda_t = \mathcal{O}\!\left(1 + \log\!\left(1 + \frac{\Gamma}{t}\right) + \log\!\left(1 + \log\!\left(1 + \frac{\Psi(\tilde{B}_0) + \Gamma}{t}\right)\right)\right)$$
with $\Gamma = \mathcal{O}(D_0(\Psi(\bar{B}_0) + (1 + D_0)^2))$, and similarly with $\Delta_1, \Delta_2$
and $\tilde{\Gamma} = \mathcal{O}(D_0(\Delta_1 + (1 + D_0)^2))$ when $B_0 = a I$ (while the
Appendix E proof summary at `main.tex:1268` still writes
$\mathcal{O}(\log(1 + \Gamma/t) + \log\log(1 + (\Psi(\tilde{B}_0) + \Gamma)/t))$).

**Discrepancy.** In the final algebraic step of the Appendix E proof (`main.tex:1256-1260`), the
valid bound (`main.tex:1256-1257`)
$$2 + \log_2\!\left(1 + \frac{1-\beta}{\beta-\alpha} + \frac{2(1-\beta)}{\beta-\alpha}\frac{S}{t}\right) + 2\log_2\!\left(\log_2(16(1-\alpha)) + \log_2\!\left(1 + \frac{S}{t}\right) + \frac{6\Psi(\tilde{B}_0) + 12S}{t}\right)$$
(where $S = \sum_{i=0}^{t-1} D_i$) is rewritten by replacing the linear term
$(6\Psi(\tilde{B}_0) + 12S)/t$ inside the outer $\log_2$ with
$\log_2(1 + (6\Psi(\tilde{B}_0) + 14S)/t)$. Because $\log_2(1 + u) < u$ for $u > 0$, this step is
reversed in direction (`Papers.arxiv_2507_00361.line1240_ineq_counterexample` at
$\alpha = 1/4$, $\beta = 1/2$, $\Psi = 1$, $S = 0$, $t = 1$).

More strongly, even with the `v2` shifts `1 + ...` inside and outside the iterated logarithm, the
claimed double-logarithmic dependence on $\Psi(\tilde{B}_0) / t$ (and $\Delta_2 / t$) is false on
genuine BFGS trajectories satisfying all standing hypotheses. In
`Papers.arxiv_2507_00361.prop_line_search_log_log_counterexample` (and its general-$B_0$
corollary `Papers.arxiv_2507_00361.prop_line_search_general_log_log_counterexample`), for the
strictly convex and $1$-strongly self-concordant quadratic $f(x) = \frac{1}{2}\|x\|_2^2$ on
$\mathbb{R}^2$ ($\alpha = 1/4$, $\beta = 1/2$, $t = 1$), choosing $B_0 = a I$ with $a = 2^{-2^N}$
and $x_0$ having scaled gap $D_0 = 2^{-N}$ yields $\Gamma = \tilde{\Gamma} \le 4$ and
$\Psi(\tilde{B}_0) = \Delta_2 \le 2^{N+1}$, so the claimed
$1 + \log(1 + K\Gamma/1) + \log(1 + \log(1 + (\Psi(\tilde{B}_0) + K\Gamma)/1))$ bound grows only as
$\mathcal{O}(\log N)$, whereas Algorithm 1 requires at least $N + 1$ Armijo rejections at step $0$
($\Lambda_1 \ge N + 1$), violating the claimed bound for every pair of universal constants
$C, K > 0$.

**Sharp repair.** Retaining `main.tex:1256-1257` directly yields the sharp single-logarithm bound
$$\Lambda_t \le 2 + \log_2\!\left(1 + \frac{1-\beta}{\beta-\alpha} + \frac{2(1-\beta)}{\beta-\alpha}\frac{\Gamma}{t}\right) + 2\log_2\!\left(\log_2(16(1-\alpha)) + \log_2\!\left(1 + \frac{\Gamma}{t}\right) + \frac{6\Psi(\tilde{B}_0) + 12\Gamma}{t}\right),$$
which is $\mathcal{O}(1 + \log(1 + (\Psi(\tilde{B}_0) + \Gamma)/t))$ and preserves the paper's
qualitative corollary that $\Lambda_t = \mathcal{O}(1)$ whenever
$t = \Omega(\Psi(\tilde{B}_0) + \Gamma)$. This repaired bound is formalized for general
$B_0 \succ 0$ in `Papers.arxiv_2507_00361.prop_line_search_repaired` and for $B_0 = a I$ in
`Papers.arxiv_2507_00361.coro_line_search_repaired`.
