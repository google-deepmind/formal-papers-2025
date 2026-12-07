# Formalization of *Accelerated primal dual fixed point algorithm* (`arXiv:2511.00385v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The compiled LaTeX source (`main.tex`, `arXiv:2511.00385v1`, dated 2025-11-01) contains a pair of typographical coefficient discrepancies in the statement of Lemma 6.2, Eq. (6.3).

### 1. Quadratic Coefficients in Lemma 6.2, Eq. (6.3)

- **Source location**: `main.tex` (`arXiv:2511.00385v1`), Lemma 6.2, Eq. (6.3) (lines 760–769).
- **Literal printed statement**: Eq. (6.3) prints the coefficients $\frac{\theta_k}{2\gamma_k}$ on the primal Bregman-distance difference $(\|x_k - x\|_2^2 - \|x_{k+1} - x\|_2^2 - \|x_{k+1} - x_k\|_2^2)$ and $\frac{\theta_k}{2}$ on the dual metric difference $(\|y_k - y\|_M^2 - \|y_{k+1} - y\|_M^2 - \|y_{k+1} - y_k\|_M^2)$:
  $$f(x_{k+1}^{\text{ag}}) - (1 - \theta_k) f(x_k^{\text{ag}}) - \theta_k f(x) + g^*(y_{k+1}^{\text{ag}}) - (1 - \theta_k) g^*(y_k^{\text{ag}}) - \theta_k g^*(y) \le \theta_k (x - x_{k+1})^T B^T y_{k+1} - \theta_k (y - y_{k+1})^T B x_{k+1} + \frac{\theta_k}{2\gamma_k}(\|x_k - x\|_2^2 - \|x_{k+1} - x\|_2^2 - \|x_{k+1} - x_k\|_2^2) + \frac{\theta_k^2 L_f}{2}\|x_{k+1} - x_k\|_2^2 + \frac{\theta_k}{2}(\|y_k - y\|_M^2 - \|y_{k+1} - y\|_M^2 - \|y_{k+1} - y_k\|_M^2).$$
- **Actual mathematical behavior**:
  1. Both the paper's own derivation in Eqs. (6.6), (6.9), and (6.10) (`main.tex`, lines 800–847) and the downstream restatement in Lemma 6.3, Eq. (6.11) (`main.tex`, lines 850–858) use $\frac{\theta_k^2}{2\gamma_k}$ and $\frac{\gamma_k}{2}$ instead of $\frac{\theta_k}{2\gamma_k}$ and $\frac{\theta_k}{2}$.
  2. With $\frac{\theta_k}{2\gamma_k}$ in place of $\frac{\theta_k^2}{2\gamma_k}$ (`literalLemma2RHS`), the inequality fails under every standing and local assumption of the paper:
     - **Primal counterexample** (`lemma2_literal_primal_counterexample` in [`ErrataAndModels.lean`](Papers/arxiv_2511_00385/ErrataAndModels.lean)): take $d = r = 1$, $B = 1 \neq 0$, $\lambda = 1$, $f(x) = \frac{1}{2}\|x\|_2^2$ ($L_f = 1$), $g \equiv 0$, initial point $x_1 = 2e_0$, $y_1 = 0$, parameters $\theta_1 = 1$, $\gamma_1 = 1/2$, $\theta_2 = 1/2$, $\gamma_2 = 1$, and test point $z = (0, 0) \in \mathbb{R} \times \mathrm{dom}(g^*)$. At step $k = 2$, $(x_2, y_2, x_2^{\text{ag}}, y_2^{\text{ag}}) = (e_0, 0, e_0, 0)$ and $(x_3, y_3, x_3^{\text{ag}}, y_3^{\text{ag}}) = (-e_0, 0, 0, 0)$, so the left-hand side of Eq. (6.3) equals $-\frac{1}{4}$ whereas `literalLemma2RHS` evaluates to $-\frac{1}{2} < -\frac{1}{4}$.
     - **Dual counterexample** (`lemma2_literal_dual_counterexample` in [`ErrataAndModels.lean`](Papers/arxiv_2511_00385/ErrataAndModels.lean)): take $d = r = 1$, $B = \frac{1}{2} \neq 0$, $\lambda = 1 \le \frac{1}{\rho_{\max}(BB^T)} = 4$, $f \equiv 0$ ($L_f = 1$), $g(y) = \|y\|_2$ ($1$-Lipschitz convex), $\theta_1 = 1$, $\gamma_1 = 1/4$, $(x_1, y_1) = (e_0, 0)$, and $z = (0, 0) \in \mathbb{R} \times \mathrm{dom}(g^*)$. At step $k = 1$, $(x_2, y_2, x_2^{\text{ag}}, y_2^{\text{ag}}) = (\frac{7}{8}e_0, e_0, \frac{7}{8}e_0, e_0)$, so the left-hand side of Eq. (6.3) equals $0$ whereas `literalLemma2RHS` evaluates to $-\frac{39}{128} < 0$.
- **Amended formalization**: `lemma2_primal_dual_estimate` in [`Convergence.lean`](Papers/arxiv_2511_00385/Convergence.lean) formalizes the inequality matching Eq. (6.10) (`main.tex`, lines 840–847) with coefficients $\frac{\theta_k^2}{2\gamma_k}$ and $\frac{\gamma_k}{2}$, from which `lemma3_combined_estimate`, `theorem1_apdfp_convergence` (Theorem 3.2, `main.tex`, lines 434–456), and `corollary1_apdfp_rate` (Corollary 3.3, `main.tex`, lines 458–469) follow cleanly.

### 2. Explicit Parameter, Effective-Domain, and Multiplication-Form Guards

- **One-step parameter and effective-domain conditions (`Lemma 6.2`, `main.tex:760-770`; `Lemma 6.3`, `main.tex:850-859`)**: `lemma2_primal_dual_estimate` and `lemma3_combined_estimate` make explicit the implicit Algorithm 13 and convexity conditions $0 < \theta_k \le 1$, $0 < \gamma_k$, $y \in \mathrm{dom}(g^*)$ (`y ∈ conjDom g`), and the one-step effective-domain condition $\theta_k = 1 \lor y_k^{\text{ag}} \in \mathrm{dom}(g^*)$ (`θ k = 1 ∨ s.yAg ∈ conjDom g`). The latter is needed for the convexity step in Eq. (6.8) (`main.tex`, lines 820–828) under the real-valued representative `conjReal g`, and is automatically discharged by induction from $\theta_1 = 1$ inside `theorem1_apdfp_convergence` and `corollary1_apdfp_rate`.
- **Multiplication-form upper bounds and dimension handling (`Theorem 3.2`, `main.tex:434-456`; `Corollary 3.3`, `main.tex:458-469`)**: The step-size bounds $\lambda \le \frac{1}{\rho_{\max}(BB^T)}$ and $\gamma_k \le \frac{1}{L_f}$ are stated in multiplication form ($\lambda \rho_{\max}(BB^T) \le 1$ and $\gamma_k L_f \le 1$) to avoid division-by-zero totalization when $B = 0$ or $L_f = 0$, and `rhoMax` returns $0$ when $r = 0$ so all convergence statements hold for arbitrary $d, r \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Accelerated primal dual fixed point algorithm*
- **Author(s)**: Ya-Nan Zhu
- **Copyright**: Copyright © 2025 Ya-Nan Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00385 (`arXiv:2511.00385v1`, dated 2025-11-01); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the definitions, algorithmic reductions, theoretical convergence analysis, and Section 4 objective models of Ya-Nan Zhu's *Accelerated primal dual fixed point algorithm* (`arXiv:2511.00385v1`) in Lean 4, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live under namespace `Papers.arxiv_2511_00385` across the modules in [`Papers/arxiv_2511_00385/`](Papers/arxiv_2511_00385/).

Specifically, the formalization covers:
- **Section 2**: the APDFP iteration (`apdfpStep`, `apdfpIter`), its primal Moreau-decomposition equivalence with Nesterov's Accelerated Gradient when $B = I$ and $\lambda = 1$ (`apdfpStep_y_eq_of_one`, `apdfpStep_x_eq_proximalMap_of_one`), and its reduction to PDFP when $\theta_k = 1$, $\gamma_k = \gamma$ (`apdfpStep_one_eq_pdfp`).
- **Section 3 & Appendix (Section 6)**: the partial primal–dual gap (Definition 3.1: `primalDualQ`, `partialPrimalDualGap`, `partialPrimalDualGap_eq_sub`), saddle-point nonnegativity (`IsSaddlePoint.primalDualQ_nonneg`), one-step estimates (Lemmas 6.1–6.3: `lemma1_gap_identity`, `lemma2_primal_dual_estimate`, `lemma3_combined_estimate`), and the $\mathcal{O}(1/k^2)$ convergence theorem and explicit step-size corollary (Theorem 3.2 and Corollary 3.3: `IsAdmissibleAPDFPParams`, `theorem1_apdfp_convergence`, `corollary1_apdfp_rate`), together with the conjugate-domain boundedness lemma for globally Lipschitz convex functions (`fenchelConjugate_coe_eq_top_of_lt_norm`, `norm_le_of_fenchelConjugate_coe_ne_top`).
- **Section 4**: mathematical objectives and key convexity/Lipschitz/smoothness properties for the graph-guided logistic regression objective (`gglrObj`, `convexOn_gglrNonsmooth`, `lipschitzWith_gglrNonsmooth`) and the 2D CT isotropic TV-$L_2$ reconstruction objective (`discreteGrad2D`, `isotropicTV`, `tvL2Smooth`, `tvL2Obj`, `convexOn_isotropicTV`, `hasLipschitzGrad_tvL2Smooth`), as well as a concrete `Fin 2` non-vacuity witness (`intendedDomain_fin2_witness`). Empirical Python experiments, timing comparisons, and LIBSVM/CT dataset evaluations are out of scope.
- **Formalization notes**: formal disproofs (`lemma2_literal_primal_counterexample`, `lemma2_literal_dual_counterexample`) and analysis of two typographical coefficient discrepancies in the literal printed statement of Lemma 6.2; see [Formalization Notes](#formalization-notes).

## Module Map

| File | Contents |
|:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2511_00385/Basic.lean) | Symmetric matrix metric `M = λ⁻¹ (I - λ B Bᵀ)`, conjugate-domain boundedness, `APDFPState`, `apdfpStep`, `apdfpIter`, NAG & PDFP reductions |
| [`Convergence.lean`](Papers/arxiv_2511_00385/Convergence.lean) | Partial primal–dual gap, saddle points, one-step estimates, `IsAdmissibleAPDFPParams`, general convergence rate, and explicit step-size corollary |
| [`ErrataAndModels.lean`](Papers/arxiv_2511_00385/ErrataAndModels.lean) | Counterexamples to the literal Lemma 6.2 inequality, `Fin 2` intended-domain witness, and Section 4 objective models (`gglrObj`, `tvL2Obj`) |
