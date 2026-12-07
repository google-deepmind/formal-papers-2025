# Formalization of *Optimization via First-Order Switching Methods: Skew-Symmetric Dynamics and Optimistic Discretization*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source formalized: `main.tex` (`arXiv:2505.09146v1`, submitted 2025-05-14).

### Note

#### 1. Index shift in SSPPM convergence (Section 5, Theorem 5; Appendix D)

**Source statement and proof step.**
Theorem 5 considers the Soft Switching Proximal Point Method (SSPPM),
$$w_{t+1} = w_t - \eta F(w_{t+1}),$$
for $1$-based iterates starting at $w_1$ with $D := \Vert w_1 - w^\ast \Vert$, $\epsilon = D^2 / (\eta T)$, $\beta = 2/\epsilon$, active index set $\mathcal{A} = \{t \in [T] \mid g(w_t) < \epsilon\}$, and weighted average $\bar{w} = \sum_{t \in \mathcal{A}} \alpha_t w_t$, asserting that $\mathcal{A}$ is nonempty and $\bar{w}$ is an $\epsilon$-solution.

In Appendix D (`main.tex`, lines 742–752), the one-step identity gives
$$\langle F(w_{t+1}), w_{t+1} - w^\ast \rangle \le \frac{\Vert w_t - w^\ast \Vert^2 - \Vert w_{t+1} - w^\ast \Vert^2}{2\eta}.$$
The proof then sets $w_0 = w_1$, sums from $t = 0$ to $T - 1$, and reindexes the sum to claim $\sum_{t=1}^T \langle F(w_t), w_t - w^\ast \rangle \le D^2 / (2\eta)$. However, applying the one-step identity at $t = 0$ requires $w_1 = w_0 - \eta F(w_1)$; combined with $w_0 = w_1$, this would force $F(w_1) = 0$. Without $F(w_1) = 0$, summing the $1$-based recurrence $w_{t+1} = w_t - \eta F(w_{t+1})$ for $t = 1, \dots, T$ yields
$$\sum_{t=1}^T \langle F(w_{t+1}), w_{t+1} - w^\ast \rangle \le \frac{\Vert w_1 - w^\ast \Vert^2}{2\eta} = \frac{D^2}{2\eta},$$
controlling the shifted iterates $\{w_{t+1}\}_{t=1}^T = \{w_2, \dots, w_{T+1}\}$ rather than $\{w_1, \dots, w_T\}$.

**Formal counterexamples (under all standing paper assumptions).**
Both counterexamples below live on `EuclideanSpace ℝ (Fin 1)` with convex, globally differentiable, $G$-Lipschitz, $0$-smooth affine $f$ and $g$, unique constrained minimizer $w^\ast = 0$ (`IsConstrainedOpt f g wStar`), $w_1 \ne w^\ast$, $\eta = 1 > 0$, and a **unique** global SSPPM trajectory $w$ satisfying $w(0) = w(1) = w_1$ and $w(t+1) = w(t) - \eta F(w(t+1))$ for every $t \ge 1$ (proved via monotonicity and the intermediate value theorem):

1. `Papers.arxiv_2505_09146.ssppm_thm5_counterexample_T1_empty` (`OptimisticMethods.lean`):
   $T = 1$, $f(w) = 2 w_0$, $g(w) = -w_0$, $w^\ast = 0$, $w_1 = -e_0$, $\eta = 1$, giving $D = 1$, $\epsilon = 1$, $\beta = 2$. Then $g(w_1) = 1 = \epsilon$, so $\mathcal{A} = \{t \in [1] \mid g(w_t) < \epsilon\} = \emptyset$.
2. `Papers.arxiv_2505_09146.ssppm_thm5_counterexample_T2_not_isEpsSolution` (`OptimisticMethods.lean`):
   $T = 2$, $f(w) = 100 w_0$, $g(w) = -w_0$, $w^\ast = 0$, $w_1 = e_0$, $\eta = 1$, giving $D = 1$, $\epsilon = 1/2$, $\beta = 4$. A unique SSPPM trajectory exists with $w_2 = -\frac{40}{81} e_0$, so $g(w_1) = -1 < \frac{1}{2}$ and $g(w_2) = \frac{40}{81} < \frac{1}{2}$, making $\mathcal{A} = \{1, 2\}$ nonempty and $\bar{w} = \frac{6481}{6723} e_0$ well-defined with strictly positive weight denominator $\frac{83}{81}$, yet
   $$f(\bar{w}) - f(w^\ast) = \frac{648100}{6723} > \frac{1}{2} = \epsilon,$$
   so $\bar{w}$ is not an $\epsilon$-solution.

**Sharp amended statements.**
- `Papers.arxiv_2505_09146.ssppm_convex_complexity_repaired` (`OptimisticMethods.lean`): retains $1$-based initialization $w_1$ with $D = \Vert w_1 - w^\ast \Vert$ and evaluates the active set $\mathcal{A}' = \{t \in [T] \mid g(w_{t+1}) < \epsilon\}$ and weighted average over the shifted iterates $v_t = w_{t+1}$ ($t \in [T]$).
- `Papers.arxiv_2505_09146.ssppm_convex_complexity_of_zero_indexed` (`OptimisticMethods.lean`): keeps the unshifted active set $\{t \in [T] \mid g(w_t) < \epsilon\}$ under $0$-based indexing where $w_0 = w_1$ is the starting point and $w_1 = w_0 - \eta F(w_1)$ is already the first implicit proximal step.

### Formalization Notes (Routine Domain Hypotheses)

The following standard hypotheses are made explicit in the Lean signatures to match the paper's standing setting and avoid totalized arithmetic degeneracies; they are not source discrepancies:

- **Non-degenerate initialization ($w_1 \ne w^\ast$) in Theorems 3–6**: Soft-switching active sets require strict inequality $g(w_t) < \epsilon$ with $\epsilon > 0$ and $\beta = 2/\epsilon > 0$. If $w_1 = w^\ast$ and $g(w^\ast) = 0$, then $D = 0$, $\epsilon = 0$, and $g(w_1) < 0$ is false. Requiring `w₁ ≠ wStar` (alongside `0 < T`, `0 < G`, `0 < L`, `0 < eta`) ensures `0 < D`, `0 < eps`, and `0 < β`.
- **$\Delta_{\max} = 0$ guard in Theorems 2 and 4**: When $\Delta_{\max} = \max\{f(w^\ast) - \inf f,\, g(w^\ast) - \inf g\} = 0$, the expression $\sqrt{D^2 / (2 L \Delta_{\max} T)}$ divides by zero; the Lean step size sets $\eta = 1/(2L)$ when $\Delta_{\max} = 0$ and $\min\{1/(2L), \sqrt{D^2/(2 L \Delta_{\max} T)}\}$ otherwise, matching the analytical case split in Appendix B (`main.tex`, lines 686–697).
- **Proposition 2 constant**: Both the sharp bound $L + 2 G^2 \beta$ (`Papers.arxiv_2505_09146.lipschitzWith_switchingField_trimmedHinge`) and the displayed paper bound $2(L + G^2 \beta)$ (`Papers.arxiv_2505_09146.lipschitzWith_two_mul_switchingField_trimmedHinge`) are formalized.

## Source & Attribution

- **Title**: *Optimization via First-Order Switching Methods: Skew-Symmetric Dynamics and Optimistic Discretization*
- **Authors**: Antesh Upadhyay, Sang Bin Moon, and Abolfazl Hashemi (School of Electrical and Computer Engineering, Purdue University)
- **Copyright**: Copyright © 2025 Antesh Upadhyay, Sang Bin Moon, and Abolfazl Hashemi (retained under the Creative Commons Attribution 4.0 International license; no separate copyright notice appears in `main.tex`).
- **Source**: [https://arxiv.org/abs/2505.09146](https://arxiv.org/abs/2505.09146) (`arXiv:2505.09146v1`, submitted 2025-05-14).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source preprint and derivative formalization are provided without warranties as set forth in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2505_09146.lean`, `Papers/arxiv_2505_09146/*.lean`), `README.md` are an AI-generated adaptation of the mathematical definitions, propositions, theorems, and proofs from `main.tex`, including an explicit index-shift analysis and repaired statements for Theorem 5 in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, propositions, and theorems from Sections 1–5 and Appendices A–F of `main.tex` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms, exported through [Papers/arxiv_2505_09146.lean](Papers/arxiv_2505_09146/) inside `namespace Papers.arxiv_2505_09146`.

- **Carrier generality**: Convergence guarantees, proximal calculus, and operator Jacobian theorems are proved over arbitrary complete real inner product spaces (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`), adding `[ProperSpace H]` where Cauchy–Peano local compactness is required and `EuclideanSpace ℝ (Fin d)` for finite-dimensional matrix Jacobians and explicit non-vacuity witnesses.
- **Theorem 5 discrepancy & repair**: The unshifted `[1, T]` formulation of Theorem 5 has a minor index-shift discrepancy in its telescoping argument; literal `EuclideanSpace ℝ (Fin 1)` counterexamples (`T = 1` and `T = 2`) and the sharp amended statements are formalized in `OptimisticMethods.lean` and documented in `## Formalization Notes`.
- **Unformalized empirical/conjectural material**: Section 6 (numerical simulations on random convex quadratics in $\mathbb{R}^{10}$, Fig. 1, Table 1 log-log rate regressions) and Section 7 (open problem on eliminating $T$-dependence in $\beta$) are outside the formal scope.

## Section-to-Module Mapping

| Source section / result | Module | Key Lean declarations (`Papers.arxiv_2505_09146.*`) |
|:--- |:--- |:--- |
| Sec. 1 (Problem (P), Def. 1) | `Defs.lean` | `IsConstrainedOpt`, `IsEpsSolution` |
| Sec. 2 (Eq. (2), Def. 2) | `Defs.lean` | `posIndicator`, `lipschitzWith_iff_norm_gradient_le` |
| Sec. 3.4 & 4 (Eq. (20), Eq. (SSGM)) | `Defs.lean` | `scaledSigmoid`, `trimmedHinge`, `switchingField`, `iterFromOne` |
| App. A–B (Lemma 1, Lemma 2) | `Defs.lean` | `inner_eq_norm_add_sq_sub`, `inner_step_eq_norm_sq_sub_div`, `norm_grad_sq_le_two_mul_sub_of_bddBelow` |
| Sec. 3.1 (Eq. (SGM), Theorem 1) | `HardSwitching.lean` | `sgmDir`, `sgmIter`, `sgmActiveSet`, `uniformAvg`, `sgm_convex_lipschitz_complexity` |
| Sec. 3.2 (Theorem 2) | `HardSwitching.lean` | `sgm_convex_smooth_complexity`, `sgm_convex_smooth_complexity_of_isMinOn`, `sgm_fin2_witness` |
| Sec. 3.4 (Eq. (20), Cauchy–Peano, Picard–Lindelöf) | `Dynamics.lean` | `sigmoidODE_exists_local_sol`, `lipschitzWith_switchingField_scaledSigmoid`, `sigmoidODE_existsUnique_global_sol` |
| Sec. 3.4 (Proposition 1) | `Dynamics.lean` | `hasFDerivAt_switchingField_scaledSigmoid`, `not_isSymmetric_fderiv_switchingField_scaledSigmoid`, `jacobianMatrix_switchingField_scaledSigmoid`, `not_isSymm_jacobianMatrix_switchingField_scaledSigmoid_of_contDiffAt`, `dynamics_fin2_witness` |
| Sec. 4 (Eq. (SSGM), Theorem 3, Theorem 4) | `SoftSwitching.lean` | `ssgmStep`, `ssgmIter`, `ssgmActiveSet`, `ssgmWeights`, `ssgmAvg`, `weighted_isEpsSolution_of_sum_le`, `ssgm_convex_lipschitz_complexity`, `ssgm_convex_smooth_complexity`, `ssgm_fin2_witness` |
| Sec. 5 (Eq. (SSPPM), Theorem 5) | `OptimisticMethods.lean` | `IsSSPPMTraj`, `ssppm_thm5_counterexample_T1_empty`, `ssppm_thm5_counterexample_T2_not_isEpsSolution`, `ssppm_convex_complexity_repaired`, `ssppm_convex_complexity_of_zero_indexed` |
| Sec. 5.1 (Proposition 2, Banach & Browder–Göhde–Kirk existence) | `OptimisticMethods.lean` | `lipschitzWith_switchingField_trimmedHinge`, `lipschitzWith_two_mul_switchingField_trimmedHinge`, `ssppmStep_existsUnique_of_contraction`, `ssppmStep_exists_of_nonexpansive`, `ssppm_complexity_of_lipschitz_smooth` |
| Sec. 5.2 (Eq. (SSPPM-E), Theorem 6) | `ProximalMethods.lean` | `ssppmEObj`, `ssppmEStep`, `ssppmEIter`, `ssppmE_convex_lipschitz_complexity`, `ssppmE_convex_lipschitz_complexity_of_isMinOn` |
| Sec. 5.2 (Eq. (SPPM), Theorem 7) | `ProximalMethods.lean` | `sppmObj`, `sppmStep`, `sppmIter`, `sppm_convex_lipschitz_complexity`, `sppm_convex_lipschitz_complexity_of_isMinOn`, `optimistic_fin2_witness` |
