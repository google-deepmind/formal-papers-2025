# Formalization of `arXiv:2503.06628`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in *On Solving Minimization and Min-Max Problems by First-Order Methods with Relative Error in Gradients* (`arXiv:2503.06628`).

## Source & Attribution

- **Title**: *On Solving Minimization and Min-Max Problems by First-Order Methods with Relative Error in Gradients*
- **Author(s)**: Artem Vasin, Valery Krivchenko, Dmitry Kovalev, Fedyor Stonyakin, Nazarii Tupitsa, Pavel Dvurechensky, Mohammad Alkousa, Nikita Kornilov, Alexander Gasnikov
- **Copyright**: Copyright © 2025 Artem Vasin, Valery Krivchenko, Dmitry Kovalev, Fedyor Stonyakin, Nazarii Tupitsa, Pavel Dvurechensky, Mohammad Alkousa, Nikita Kornilov, Alexander Gasnikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.06628 (`arXiv:2503.06628v3`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All theoretical results from Sections 2–4 and Appendices A–C (Assumptions 1–7, Algorithms 1–4, Corollary 1, Theorems 1–8, Remark 2, and Lemmas A.1–A.7, B.1–B.3, C.1) are proved inside `namespace Papers.arxiv_2503_06628` on real inner product spaces (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`) and `L²` product Hilbert spaces (`WithLp 2 (E₁ × E₂)`).
- Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.
- A domain/boundary discrepancy in Lemma A.4 (largest root `a_k < 1` stated for all `α ∈ [0, 1)` and `μ ≤ L`) is documented in [Formalization Notes](#formalization-notes) with explicit counterexamples and the sharp repair (`α ∈ [0, 1/2)`, `0 < μ < L`); all downstream theorems (Theorems 1 and 2) hold as stated.
- Section 5 and Appendix D (numerical experiments, Performance Estimation Problem plots, Lyapunov stability plots, and the experimental STM baseline Algorithm 5) as well as expository Remarks 1, 3, and 4 (commentary on relative-error models, cited gradient-free estimators, and stochastic optimization literature) are outside the formal proof scope.

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2503_06628.lean`](Papers/arxiv_2503_06628/) | Top-level umbrella re-exporting all modules below |
| [`Papers/arxiv_2503_06628/Defs.lean`](Papers/arxiv_2503_06628/Defs.lean) | Assumptions 1–7, Corollary 1 (`growth_condition`), estimating-sequence quadratics (`QuadFunc`), Algorithms 1–4 (`reAgmX`/`reAgmU`/`reAgmY`, `simGdaSeq`, `altGdaSeq`, `egSeq`) |
| [`Papers/arxiv_2503_06628/Minimization.lean`](Papers/arxiv_2503_06628/Minimization.lean) | Lemmas A.1–A.7 (plus Lemma A.4 counterexamples & repaired bounds), Theorems 1 & 2, Remark 2, minimization non-vacuity witness |
| [`Papers/arxiv_2503_06628/SaddleSimGDA.lean`](Papers/arxiv_2503_06628/SaddleSimGDA.lean) | Lemmas B.1 & B.2, Theorems 3, 4, and 7 for Inexact Sim-GDA, saddle-point non-vacuity witness |
| [`Papers/arxiv_2503_06628/SaddleAltGDA.lean`](Papers/arxiv_2503_06628/SaddleAltGDA.lean) | Lemma B.3, Theorems 5 and 6 for Inexact Alt-GDA, alternating-GDA non-vacuity witness |
| [`Papers/arxiv_2503_06628/NonlinearEquations.lean`](Papers/arxiv_2503_06628/NonlinearEquations.lean) | Lemma C.1, Theorem 8 for Inexact ExtraGradient (and saddle-point specialization), nonlinear-equations non-vacuity witness |

## Statement Correspondence

| Paper Reference (`sn-article.tex`) | Lean Declaration (`Papers.arxiv_2503_06628`) | Module |
| :--- | :--- | :--- |
| Assumption 1 (`as:Lsmooth+muConv`, L453) | `IsSmoothStronglyConvex` | `Defs.lean` |
| Assumption 2 (`as:noise`, L464) | `HasRelativeError` | `Defs.lean` |
| Corollary 1 (`growth condition a`, L471) | `growth_condition` | `Defs.lean` |
| Algorithm 1 (`alg:nesterov corrected`, L492) | `reAgmStep`, `reAgmState`, `reAgmX`, `reAgmU`, `reAgmY` | `Defs.lean` |
| Theorem 1 (`nesterov acc corrected convergence`, L552) | `nesterov_acc_corrected_convergence` | `Minimization.lean` |
| Theorem 2 (`nesterov acc corrected convergence tau`, L561) | `nesterov_acc_corrected_convergence_tau` | `Minimization.lean` |
| Remark 2 (`nesterov conv tau remark`, L570) | `nesterov_conv_tau_remark_zero`, `nesterov_conv_tau_remark_half` | `Minimization.lean` |
| Assumption 3 (`as:conv-conc`, L706) | `IsStronglyMonotoneLipSaddle`, `saddleOp` | `Defs.lean` |
| Assumption 4 (`as:conv-conc-inexact`, L716) | `HasPartialRelativeError`, `hasPartialRelativeError_iff_hasRelativeError` | `Defs.lean` |
| Algorithm 2 (`alg:sim`, L736) | `simGdaStep`, `simGdaSeq` | `Defs.lean` |
| Algorithm 3 (`alg:alt`, L757) | `altGdaStep`, `altGdaSeq` | `Defs.lean` |
| Theorem 3 (`corollary:upper_bound_stongly_monotone_Lipshitz`, L778) | `simGda_contraction_opt_step`, `simGda_upper_bound_strongly_monotone_lip` | `SaddleSimGDA.lean` |
| Theorem 4 (`teo:sim_gda_lower_bound_alpha`, L809) | `simGda_lower_bound_alpha`, `simGda_lower_bound_alpha_no_linear_convergence` | `SaddleSimGDA.lean` |
| Theorem 5 (`corollary:upper_bound_stongly_monotone_Lipshitz_ALT`, L815) | `altGda_contraction_explicit_step`, `altGda_upper_bound_strongly_monotone_lip` | `SaddleAltGDA.lean` |
| Theorem 6 (`teo:alt_gda_lower_bound_alpha`, L823) | `altGda_lower_bound_alpha`, `altGda_lower_bound_alpha_no_linear_convergence` | `SaddleAltGDA.lean` |
| Assumption 5 (`as:long`, L829) | `IsSCSCSmooth` | `Defs.lean` |
| Theorem 7 (`corollary:upper_bound_scsc_smooth`, L875) | `simGda_upper_bound_scsc_smooth` | `SaddleSimGDA.lean` |
| Assumption 6 (`as:lipqsm`, L894) | `IsQuasiStronglyMonotoneLip` | `Defs.lean` |
| Assumption 7 (`as:ne-inexact`, L905) | `HasRelativeError` | `Defs.lean` |
| Algorithm 4 (`alg:eg`, L928) | `egMid`, `egStep`, `egSeq`, `egMidSeq` | `Defs.lean` |
| Theorem 8 (`teo:eg_alpha_upper_bound`, L952) | `eg_alpha_upper_bound_explicit`, `eg_alpha_upper_bound`, `eg_alpha_upper_bound_saddle` | `NonlinearEquations.lean` |
| Lemma A.1 (`psi comb`, L1337) | `psi_comb` | `Minimization.lean` |
| Lemma A.2 (`conv lemma`, L1350) | `conv_lemma` | `Minimization.lean` |
| Lemma A.3 (`lower bound`, L1367) | `lower_bound_psi`, `lower_bound_psi_sharpened` | `Minimization.lean` |
| Lemma A.4 (`a_k correctness`, L1459) | `reAgmA_quad_eq`, `reAgmA_pos`, `reAgmA_lt_one`, `reAgmA_ge_sqrt`, `reAgmA_ge_rpow` (counterexamples: `reAgmA_counterexample_large_alpha`, `reAgmA_counterexample_eq_mu_L`) | `Minimization.lean` |
| Lemma A.5 (`gd step alpha`, L1598) | `gd_step_alpha` | `Minimization.lean` |
| Lemma A.6 (`c > f lemma`, L1647) | `reAgm_c_ge_f` | `Minimization.lean` |
| Lemma A.7 (`upper bound for lemma`, L1771) | `reAgm_psi_upper_bound` | `Minimization.lean` |
| Lemma B.1 (`lem:contraction_scsc_smooth`, L1891) | `simGda_contraction_scsc_smooth` | `SaddleSimGDA.lean` |
| Lemma B.2 (`lem:contraction_stongly_monotone_Lipshitz`, L2032) | `simGda_contraction_strongly_monotone_lip` | `SaddleSimGDA.lean` |
| Lemma B.3 (`lem:contraction_stongly_monotone_Lipshitz_ALT`, L2131) | `altGda_contraction_strongly_monotone_lip` | `SaddleAltGDA.lean` |
| Lemma C.1 (`lem:eg_contraction_stongly_monotone_Lipshitz`, L2273) | `eg_contraction_qsm_lip` | `NonlinearEquations.lean` |
| Non-vacuity witnesses | `minimization_nonvacuity_witness`, `simGda_scsc_nonvacuity_witness`, `altGda_nonvacuity_witness`, `nonlinearEquations_nonvacuity_witness` | All four proof modules |

## Formalization Notes

Source: Artem Vasin, Valery Krivchenko, Dmitry Kovalev, Fedyor Stonyakin, Nazarii Tupitsa, Pavel Dvurechensky, Mohammad Alkousa, Nikita Kornilov, Alexander Gasnikov, *On Solving Minimization and Min-Max Problems by First-Order Methods with Relative Error in Gradients* (`arXiv:2503.06628`, `sn-article.tex`).

### 1. Domain and Boundary Conditions in Lemma A.4 (`a_k correctness`)

- **Location**: Lemma A.4 ( / , `sn-article.tex:1459-1479`, proof formula  at `sn-article.tex:1484`, `arXiv:2503.06628`).
- **Source statement**: For $\alpha \in [0, 1)$, $m = 1 - 2\alpha$, $s = 1 + 2\alpha + 2\alpha^2$, $\widehat{L} = \frac{1 + \alpha}{(1 - \alpha)^3} L$, and $q = \frac{\mu}{\widehat{L}} = \frac{\mu}{L} \frac{(1 - \alpha)^3}{1 + \alpha}$, the lemma defines $a_k$ to be the **largest root** of the quadratic equation $m a_k^2 + (s - m) a_k - q = 0$ and claims $a_k < 1$ for all $k \geqslant 0$ (the proof at `sn-article.tex:1484` writes the explicit formula $a_k = \frac{(m - s) + \sqrt{(s - m)^2 + 4 m q}}{2 m}$ and assumes $0 < m = 1 - 2\alpha$ and $\mu < L$).
- **Discrepancies**:
  1. **Large $\alpha \in [1/2, 1)$**: When $\alpha = 1/2$, $m = 0$, so the equation degenerates to linear and the proof formula `\eqref{eq:quadsol}` divides by zero. When $\alpha \in (1/2, 1)$, $m = 1 - 2\alpha < 0$, while $p(0) = -q < 0$ and $p(1) = s - q > 0$ for $0 < \mu \le L$; hence the quadratic has one root in $(0, 1)$ (returned by `\eqref{eq:quadsol}` / `reAgmA`) and its **largest root** strictly exceeds $1$, contradicting Lemma A.4's claim that the largest root satisfies $a_k < 1$. The formal counterexample `Papers.arxiv_2503_06628.reAgmA_counterexample_large_alpha` in `Minimization.lean` verifies that at $\alpha = 3/4, \mu = 1/2, L = 1$, $m = -1/2 < 0$ and the largest root is $a = (33 + \sqrt{7619/7})/8 > 1$.
  2. **Boundary $\mu = L$ with $\alpha = 0$**: Even under $\alpha \in [0, 1/2)$, when $\mu = L$ and $\alpha = 0$, we have $m = s = q = 1$, so the largest root is $a_k = 1$, contradicting strict $a_k < 1$. The formal counterexample `Papers.arxiv_2503_06628.reAgmA_counterexample_eq_mu_L` in `Minimization.lean` proves `reAgmA 1 1 0 = 1 ∧ ¬ reAgmA 1 1 0 < 1`.
- **Sharp repair & downstream impact**: Restricting to $\alpha \in [0, 1/2)$ and $0 < \mu < L$ guarantees $m > 0$, $q < 1 \le s$, and hence that the largest root `reAgmA L μ α` lies strictly in $(0, 1)$ (`Papers.arxiv_2503_06628.reAgmA_quad_eq`, `reAgmA_pos`, `reAgmA_lt_one`). Both quantitative lower bounds in Lemma A.4 (Items 1 and 2) are proved under their stated hypotheses (`reAgmA_ge_sqrt`, `reAgmA_ge_rpow`), where $\alpha \le 1/3 < 1/2$ holds automatically. In Theorems 1 and 2, Algorithm 1 is run with strong-convexity parameter $\mu / 2 < L$ and $\alpha \le 1/3 < 1/2$, so both strict conditions $\mu / 2 < L$ and $\alpha < 1/2$ are satisfied automatically and Theorems 1 and 2 hold as stated without additional assumptions.
