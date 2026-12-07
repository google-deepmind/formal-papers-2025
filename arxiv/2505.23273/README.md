# Robust Sparse Phase Retrieval: Statistical Guarantee, Optimality Theory and Convergent Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jun Fan, Ailing Yan, Xianchao Xiu, and Wanquan Liu, *"Robust sparse phase
retrieval: statistical guarantee, optimality theory and convergent algorithm"*, `arXiv:2505.23273v1`
(2025 preprint; compiled TeX `IP2025.tex`), published in *Inverse Problems* (2026), DOI
`10.1088/1361-6420/ae5e02`.

## Overview & Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems,
corollaries, and remarks in Sections 1–5 and Appendices A–B of `arXiv:2505.23273` over real and
complex Euclidean spaces (`EuclideanSpace 𝕜 (Fin p)` with `[RCLike 𝕜]`, specializing to `ℝ` and `ℂ`),
including:

1. **Problem formulation & preliminaries (Sections 1–2)**: phase-retrieval measurement model,
   Huber-regularized $\ell_{1/2}$ objective $F(\mathbf{x})$, Wirtinger integral Taylor expansion
   (`Lemma 2.1`), Fréchet and limiting subdifferentials (`Lemma 2.2`), and semialgebraic KL
   prerequisites.
2. **Statistical consistency (Section 3 & Appendix A)**: finite-sample concentration bounds for the
   mean-absolute-deviation event $E_1$ (`Lemma 3.1`) and spherical score-bilinear process $E_2$ via
   $1/n$-net discretization (`Appendix A`), the four-step finite-sample and asymptotic
   $O_{\mathbb{P}}(r_n)$ recovery guarantees (`Theorem 3.2`, repaired with uniform signal-norm lower
   bound $c_0 \le \|\mathbf{x}^\diamond_n\|$ as documented in [Formalization Notes](#formalization-notes)), Remarks 1–3,
   and a joint-hypothesis domain witness.
3. **Optimality theory & fixed-point inclusion (Section 4)**: closed-form real and complex
   $\ell_{1/2}$ thresholding operator $\mathcal{H}_\mu$ (`Lemma 4.1`), complex splitting
   suboptimality (`Remark 4`), sublevel-set compactness and local Lipschitz continuity of the Huber
   phase-retrieval gradient $g(\mathbf{x})$ (`Lemma 4.2`), majorizer minimization and ball
   invariance (`Lemma 4.3`), and global minimizer existence with proximal fixed-point inclusion
   (`Theorem 4.4`).
4. **MM algorithm & global convergence (Sections 5.1–5.2 & Appendix B)**: Majorization–Minimization
   with Armijo backtracking (`Algorithm 1`), uniform backtracking step-size bounds (`Lemma 5.1` &
   `Lemma 5.2`), subsequence convergence to stationary points (`Theorem 5.3`), semialgebraicity of
   the real and real-lifted complex objectives (`Lemma 5.4`), and whole-sequence convergence via the
   Kurdyka–Łojasiewicz inequality (`Theorem 5.5`).
5. **Convergence rates & spectral-gap analysis (Section 5.3)**: sublinear
   $O(k^{-(1-\varrho)/(2\varrho - 1)})$ rates for $\varrho \in (1/2, 1)$ and R-linear convergence
   for $\varrho \in [0, 1/2]$ (`Theorem 5.6`, first part), Clarke Jacobian spectral-gap coercivity
   and KL exponent $\varrho = 1/2$ on the active support (`Theorem 5.6`, second part, over both `ℝ`
   and `ℂ`), R-linear convergence of `mmSeq` in the real and complex settings, Remark 5's
   inlier-moment spectral-gap sufficiency, and a joint intended-domain witness.

Sections 6–7 (`IP2025.tex`, lines 1654–1950) consist solely of MATLAB numerical simulation tables,
empirical figures, and prose conclusions with no mathematical definitions or theorems. All proofs
are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Mathematical
inaccuracies identified in the source TeX—together with verified counterexamples and sharp
repairs—are documented in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv-2505.23273.lean`](Papers/arxiv_2505_23273/): root umbrella re-exporting all modules.
- [`Papers/arxiv-2505.23273/Defs.lean`](Papers/arxiv_2505_23273/Defs.lean): Huber loss, $\ell_{1/2}$ quasi-norm, phase-retrieval
  objective $F(\mathbf{x})$, signal support/sparsity, Wirtinger integral Taylor expansion
  (`Lemma 2.1`), limiting subdifferential calculus (`Lemma 2.2`), and semialgebraic KL
  prerequisites (`Lemma 2.3`).
- [`Papers/arxiv-2505.23273/Concentration.lean`](Papers/arxiv_2505_23273/Concentration.lean): stability and inlier-moment
  conditions (`IsStableDesign`, `IsInlierMomentLowerBound`), statistical deviation threshold
  `statThreshold` ($t_n$), Bernstein tail bound for $E_1$ (`Lemma 3.1`), and $1/n$-net
  concentration bound for $E_2$ (`Appendix A`).
- [`Papers/arxiv-2505.23273/ConsistencySteps.lean`](Papers/arxiv_2505_23273/ConsistencySteps.lean): Steps 1–3 of the
  statistical recovery proof (`Theorem 3.2`).
- [`Papers/arxiv-2505.23273/Consistency.lean`](Papers/arxiv_2505_23273/Consistency.lean): Step 4, finite-sample and
  asymptotic $O_{\mathbb{P}}(r_n)$ consistency (`Theorem 3.2`), and Remarks 1–3.
- [`Papers/arxiv-2505.23273/ConsistencyWitnesses.lean`](Papers/arxiv_2505_23273/ConsistencyWitnesses.lean):
  joint-hypothesis domain witness, Erratum #8 $O_{\mathbb{P}}(r_n)$ counterexample for
  `Theorem 3.2`, and Section 3 unit-vector sensing-design scaling bounds.
- [`Papers/arxiv-2505.23273/HalfThresholding.lean`](Papers/arxiv_2505_23273/HalfThresholding.lean): real and complex
  $\ell_{1/2}$ thresholding (`Lemma 4.1`), boundary counterexample, and complex splitting (`Remark 4`).
- [`Papers/arxiv-2505.23273/Optimality.lean`](Papers/arxiv_2505_23273/Optimality.lean): unified gradient $g(\mathbf{x})$
  (`huberPRGrad`), Wirtinger/Fréchet gradient calculus, sublevel compactness and Lipschitz bounds
  (`Lemma 4.2`), majorizer minimization (`Lemma 4.3`), and fixed-point inclusion (`Theorem 4.4`).
- [`Papers/arxiv-2505.23273/AlgorithmConvergence.lean`](Papers/arxiv_2505_23273/AlgorithmConvergence.lean): `Algorithm 1`,
  Armijo termination (`Lemma 5.1`, `Lemma 5.2`), subsequence convergence (`Theorem 5.3`), and
  semialgebraic KL exponent existence (`Lemma 5.4`).
- [`Papers/arxiv-2505.23273/WholeSequenceConvergence.lean`](Papers/arxiv_2505_23273/WholeSequenceConvergence.lean):
  whole-sequence convergence (`Theorem 5.5`) and finite-length bound.
- [`Papers/arxiv-2505.23273/ConvergenceRate.lean`](Papers/arxiv_2505_23273/ConvergenceRate.lean): sublinear and R-linear
  convergence rates (`Theorem 5.6`, first part).
- [`Papers/arxiv-2505.23273/SpectralGapRates.lean`](Papers/arxiv_2505_23273/SpectralGapRates.lean): support-restricted
  Huber-$\ell_{1/2}$ objective and Clarke Jacobian inclusion.
- [`Papers/arxiv-2505.23273/SpectralGapKL.lean`](Papers/arxiv_2505_23273/SpectralGapKL.lean): spectral-gap coercivity and
  KL exponent $\varrho = 1/2$ (`SatisfiesSubdiffKLOn`).
- [`Papers/arxiv-2505.23273/SupportRestriction.lean`](Papers/arxiv_2505_23273/SupportRestriction.lean): real and complex-lift
  support restriction/extension operators and active-support stationarity bridges.
- [`Papers/arxiv-2505.23273/LinearConvergenceRate.lean`](Papers/arxiv_2505_23273/LinearConvergenceRate.lean): real and
  complex R-linear convergence rates of `mmSeq` (`Theorem 5.6`, second part).
- [`Papers/arxiv-2505.23273/SpectralGapWitnesses.lean`](Papers/arxiv_2505_23273/SpectralGapWitnesses.lean): Section 5.3
  errata counterexamples, `Remark 5` spectral-gap sufficiency, and a joint intended-domain witness.
- [Formalization Notes](#formalization-notes): formal counterexamples and repairs for source
  inaccuracies in `arXiv:2505.23273`.

## Source & Attribution

- **Title**: *Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent algorithm*
- **Author(s)**: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan Liu
- **Copyright**: Copyright © 2026 Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan Liu (retained under CC BY 4.0; preprint 2025).
- **Source**: https://arxiv.org/abs/2505.23273 (`arXiv:2505.23273v1`, 2025); DOI: https://doi.org/10.1088/1361-6420/ae5e02; *Inverse Problems* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records mathematical inaccuracies identified in the compiled LaTeX source
`IP2025.tex` of Jun Fan, Ailing Yan, Xianchao Xiu, and Wanquan Liu,
*"Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
algorithm"* (`arXiv:2505.23273`), together with formal counterexamples and sharp repairs verified
under standard Lean axioms.

---

### 1. Conjugated Sensing Vector $\overline{\mathbf{a}_i}$ in the Complex Wirtinger Gradient

- **Compiled location**: Section 4, `IP2025.tex`, lines 865 and 869.
- **Printed statement**: Taking the Hermitian transpose of
  $\frac{\partial f}{\partial \mathbf{x}} = \frac{1}{n}\sum_{i=1}^n h'_\alpha(|\langle \mathbf{a}_i, \mathbf{x}\rangle|^2 - b_i)\langle \overline{\mathbf{a}_i}, \overline{\mathbf{x}}\rangle \mathbf{a}_i^{\mathrm{H}}$
  (line 853), lines 865 and 869 print
  $$g(\mathbf{x}) = \frac{1}{n}\sum_{i=1}^n h'_\alpha(|\langle \mathbf{a}_i, \mathbf{x}\rangle|^2 - b_i)\langle \mathbf{a}_i, \mathbf{x}\rangle \overline{\mathbf{a}_i}$$
  with $\overline{\mathbf{a}_i}$ in place of $(\mathbf{a}_i^{\mathrm{H}})^{\mathrm{H}} = \mathbf{a}_i$.
- **Why this is false**: Since $(\mathbf{a}_i^{\mathrm{H}})^{\mathrm{H}} = \mathbf{a}_i$, conjugating $\mathbf{a}_i$ flips the sign of imaginary components when $\mathbf{a}_i \notin \mathbb{R}^p$.
- **Formal counterexample**: `Papers.arxiv_2505_23273.not_huberPRGrad_conj_fderiv` in `Papers/arxiv-2505.23273/Optimality.lean` constructs $n = p = 1$, $\alpha = 10$, $b_1 = 0$, $\mathbf{a}_1 = (\mathrm{i})$, $\mathbf{x} = (1)$, and direction $\mathbf{v} = (1)$, where the true directional derivative is $\mathrm{D}f(\mathbf{x})[\mathbf{v}] = 2$ while $2\operatorname{Re}\langle g_{\mathrm{conj}}(\mathbf{x}), \mathbf{v}\rangle = -2$.
- **Sharp repair**: `huberPRGrad` in `Papers/arxiv-2505.23273/Optimality.lean` uses $\mathbf{a}_i$ without complex conjugation, and `fderiv_huberPRLoss_apply` / `wirtingerGradHol_huberPRLoss_eq` in `Papers/arxiv-2505.23273/Optimality.lean` prove $\mathrm{D}f(\mathbf{x})[\mathbf{v}] = 2\operatorname{Re}\langle g(\mathbf{x}), \mathbf{v}\rangle$ and $\nabla_{\mathrm{hol}} f(\mathbf{x}) = g(\mathbf{x})$.

---

### 2. Boundary Orientation of the $\ell_{1/2}$ Thresholding Operator at $|t| = \frac{3}{2}(\mu/2)^{2/3}$

- **Compiled location**: Section 4, Lemma 4.1, `IP2025.tex`, line 806.
- **Printed statement**: At the threshold boundary $|t| = \frac{3}{2}(\mu/2)^{2/3}$ ($\mu > 0$), line 806 lists $\{0, (\mu/2)^{2/3}\}$ without the sign/phase factor $t / |t|$.
- **Why this is false**: When $t = -\frac{3}{2}(\mu/2)^{2/3} < 0$, the positive branch $(\mu/2)^{2/3}$ has the opposite sign to $t$ and strictly larger objective value than $0$ and $(t/|t|)(\mu/2)^{2/3} = -(\mu/2)^{2/3}$.
- **Formal counterexample**: `Papers.arxiv_2505_23273.not_halfThresh_unoriented_tie_minimizer` in `Papers/arxiv-2505.23273/HalfThresholding.lean` takes $\mu = 2$ and $t = -3/2$, proving that $v_{\mathrm{oriented}} = -1$ and $0$ both achieve the global minimum $9/4$, whereas $v_{\mathrm{unoriented}} = 1$ gives $33/4 > 9/4$.
- **Sharp repair**: `halfThreshSet` and `isGlobalMin_scalar_halfReg_iff` in `Papers/arxiv-2505.23273/HalfThresholding.lean` use $\{0, (t / \|t\|)(\mu/2)^{2/3}\}$ on the boundary $\|t\| = \frac{3}{2}(\mu/2)^{2/3}$.

---

### 3. Omitted Factor of $2$ in the Thresholding Parameter of Theorem 4.4 and Algorithm 1

- **Compiled location**: Section 4, Theorem 4.4 (Eq. (4.3), `IP2025.tex`, line 947), and Section 5.1, Algorithm 1 (Step 1, `IP2025.tex`, line 1062).
- **Printed statement**: Lines 947 and 1062 print $\chi_{\lambda\tau}(\hat{\mathbf{x}} - 2\tau g(\hat{\mathbf{x}}))$ and $\mathcal{H}_{\lambda\tau_k}(\mathbf{x}^k - 2\tau_k g(\mathbf{x}^k))$ with thresholding parameter $\lambda\tau$ rather than $2\lambda\tau$.
- **Why this is false**: Completing the square in the majorizer $F_\tau(\mathbf{x}, \mathbf{y})$ (line 1019 and Appendix B, line 2094) factors out $\frac{1}{2\tau}$:
  $$F_\tau(\mathbf{x}, \mathbf{y}) = \frac{1}{2\tau}\bigl(\|\mathbf{x} - (\mathbf{y} - 2\tau g(\mathbf{y}))\|^2 + 2\lambda\tau\|\mathbf{x}\|_{1/2}^{1/2}\bigr) + \text{const}(\mathbf{y}),$$
  so the proximal thresholding parameter is $2\lambda\tau$ (or $2\lambda\tau_k$), not $\lambda\tau$.
- **Formal counterexample**: `Papers.arxiv_2505_23273.not_printed_fixedPointInclusion_without_two` in `Papers/arxiv-2505.23273/Optimality.lean` constructs $n = p = 1$, $\alpha = 10$, $\lambda = 1/4$, $\mathbf{a}_0 = (1)$, $b_0 = 17/16$, and $\mathbf{x}^0 = (1)$, proving that $\mathbf{x}^0$ is a global minimizer, every global minimizer $\hat{\mathbf{x}}$ satisfies $|\hat{x}_0| = 1$, and for every $\tau \in (0, 1]$, both $\hat{x}_0 \notin \chi_{\lambda\tau}((\hat{\mathbf{x}} - 2\tau g(\hat{\mathbf{x}}))_0)$ and $\mathcal{H}_{\lambda\tau}(\hat{\mathbf{x}} - 2\tau g(\hat{\mathbf{x}})) \ne \hat{\mathbf{x}}$.
- **Sharp repair**: `huberPRMajorizer_eq_quad_halfReg` and `exists_globalMin_and_fixedPointInclusion` in `Papers/arxiv-2505.23273/Optimality.lean` as well as `mmStep` in `Papers/arxiv-2505.23273/AlgorithmConvergence.lean` use the exact thresholding parameter $2\lambda\tau$ ($2\lambda\tau_k$).

---

### 4. Missing Factor of $2$ and Spurious $\frac{1}{n}$ in the Smooth Hessian Blocks of Section 5.3

- **Compiled location**: Section 5.3, proof of Theorem 5.6 (`IP2025.tex`, lines 1387–1390 and 1410).
- **Printed statement**: On the smooth region $|\langle \mathbf{a}_i, \mathbf{x}\rangle^2 - b_i| < \alpha$, lines 1387–1390 print
  $$\mathbf{H}_i = \frac{1}{n}(3\langle \mathbf{a}_i, \mathbf{x}^*\rangle^2 - b_i)\mathbf{a}_{i\Gamma^*}\mathbf{a}_{i\Gamma^*}^\top, \qquad \widetilde{\mathbf{H}}_i = \frac{1}{n}\Bigl(2\mathbf{A}_i\tilde{\mathbf{x}}\tilde{\mathbf{x}}^\top\mathbf{A}_i + \frac{1}{n}(\langle \tilde{\mathbf{x}}, \mathbf{A}_i\tilde{\mathbf{x}}\rangle - b_i)\mathbf{A}_i\Bigr).$$
- **Why this is false**: Differentiating the smooth component $\nabla\psi_{1\Gamma}(\mathbf{w}) = \frac{2}{n}\sum_{i=1}^n (\mathbf{w}^\top \mathbf{B}_i \mathbf{w} - b_i)\mathbf{B}_i\mathbf{w}$ yields
  $$\mathrm{D}(\nabla\psi_{1\Gamma})(\mathbf{w}) = \frac{2}{n}\sum_{i=1}^n \bigl(2(\mathbf{B}_i\mathbf{w})(\mathbf{B}_i\mathbf{w})^\top + (\mathbf{w}^\top\mathbf{B}_i\mathbf{w} - b_i)\mathbf{B}_i\bigr),$$
  which reduces in the real rank-one case $\mathbf{B}_i = \mathbf{a}_{i\Gamma}\mathbf{a}_{i\Gamma}^\top$ to $\frac{2}{n}(3\langle \mathbf{a}_i, \mathbf{x}\rangle^2 - b_i)\mathbf{a}_{i\Gamma}\mathbf{a}_{i\Gamma}^\top$. The printed formulas omit the outer factor $2$ in both cases and insert a spurious second factor $\frac{1}{n}$ on the residual term of $\widetilde{\mathbf{H}}_i$, which can reverse the sign of the Hessian sum.
- **Formal counterexamples**:
  - `Papers.arxiv_2505_23273.not_printed_real_hessian_eq_fderiv` in `Papers/arxiv-2505.23273/SpectralGapWitnesses.lean` constructs $n = p = 1$, $\alpha = 2$, $a_1 = (1)$, $b_1 = 0$, $x = (1)$, showing that the true Fréchet derivative equals $6 \ne 3 = \mathbf{H}_1^{\mathrm{printed}}$.
  - `Papers.arxiv_2505_23273.not_printed_complex_spectral_gap_implies_posDef` in `Papers/arxiv-2505.23273/SpectralGapWitnesses.lean` constructs $n = 2$, $p = 1$, $a_i = (1)$, $b_i = 4$, $x = (1)$, where the printed sum $\sum_{i=1}^2 \widetilde{\mathbf{H}}_i^{\mathrm{printed}}$ has positive $(0, 0)$ entry $+1/2$ while the true Hessian sum has negative $(0, 0)$ entry $-2$.
- **Sharp repair**: `restrictedSmoothHessBlock` in `Papers/arxiv-2505.23273/SpectralGapRates.lean` defines the exact symmetric block $\frac{2}{n}\bigl(2(\mathbf{B}_i\mathbf{w})(\mathbf{B}_i\mathbf{w})^\top + (\mathbf{w}^\top\mathbf{B}_i\mathbf{w} - b_i)\mathbf{B}_i\bigr)$ for both the real and complex-lifted formulations.

---

### 5. Omitted Outlier Clarke Jacobian Contribution in the Spectral-Gap Condition of Theorem 5.6

- **Compiled location**: Section 5.3, Theorem 5.6 (`IP2025.tex`, lines 1375–1385, 1491, and 1521), and Remark 5 (line 1644).
- **Printed statement**: Lines 1375–1376 (and analogously lines 1381–1384 and 1644) assume only
  $$\lambda_{\mathrm{min}}\Bigl(\sum_{i \in \Gamma_1^{\alpha,\epsilon_1}} \mathbf{H}_i\Bigr) \ge 3\sum_{i \in \Gamma_2^{\alpha,\epsilon_1}} \|\mathbf{H}_i\|_2 + \frac{3\lambda}{4}\max_{j \in \Gamma^*} |x_j^*|^{-3/2}$$
  with no outlier Jacobian bound, while line 1491 writes $J(\psi_{1\Upsilon^*}^i; \mathbf{w}) = \{\mathbf{0}\}$ under the misprinted inequality $\langle \mathbf{w}, \mathbf{B}_i^{\Upsilon^*\Upsilon^*}\mathbf{w}\rangle > \alpha$ (instead of $|\langle \mathbf{w}, \mathbf{B}_i^{\Upsilon^*\Upsilon^*}\mathbf{w}\rangle - b_i| > \alpha$) and line 1521 writes $J(\psi_{1\Upsilon^*}^{(3)}; \mathbf{w}) = \nabla^2\psi_{1\Upsilon^*}^{(3)}(\mathbf{w}) = \mathbf{0}$ (treating the saturated regime as having zero Jacobian).
- **Why this is false**: For $|\mathbf{w}^\top\mathbf{B}_i\mathbf{w} - b_i| > \alpha$, the Huber derivative is constant $\pm\alpha$, so the loss gradient term is $\pm\frac{2\alpha}{n}\mathbf{B}_i\mathbf{w}$, whose Jacobian is $\pm\frac{2\alpha}{n}\mathbf{B}_i \ne 0$. Without bounding this outlier Jacobian sum, the printed spectral-gap condition can hold with large positive $\lambda_{\min}$ while a single gross outlier makes the true Clarke Jacobian negative definite.
- **Formal counterexample**: `Papers.arxiv_2505_23273.not_printed_real_spectral_gap_without_outlier_term_implies_posDef` in `Papers/arxiv-2505.23273/SpectralGapWitnesses.lean` constructs $n = 2$, $p = 1$, $\alpha = 1$, $\epsilon_1 = 1/2$, $\lambda = 1/4$, $B_0 = (1)$, $b_0 = 1$ (inlier in $\Gamma_1^{\alpha,\epsilon_1}$), $B_1 = (100)$, $b_1 = 1000$ (outlier with $|100 - 1000| = 900 > \alpha$), and $w^* = (1)$. The printed spectral-gap condition holds with unit slack $1$ ($2 \ge 3/16 + 1$), yet the true Clarke Jacobian of $\nabla\psi_{\Upsilon^*}$ at $w^*$ contains an operator $M$ with $\langle M w^*, w^*\rangle < 0$ (specifically $(-98 - 1/16)\,\mathrm{id} < 0$).
- **Sharp repair**: `exists_ball_spectral_gap_coercivity`, `satisfiesSubdiffKLOn_restrictedObjective_half` (`Papers/arxiv-2505.23273/SpectralGapKL.lean`), `mmSeq_linear_rate_real`, `mmSeq_linear_rate_complex` (`Papers/arxiv-2505.23273/LinearConvergenceRate.lean`), and `remark5_spectral_gap_of_inlier_moment_bound` (`Papers/arxiv-2505.23273/SpectralGapWitnesses.lean`) incorporate the exact outlier operator-norm sum $\sum_{i \notin \Gamma_1^{\alpha,\epsilon_1}} \frac{2\alpha}{n}\|\mathbf{B}_i\|_2$ into the spectral-gap hypothesis without adding an extra $\epsilon_2$ slack binder.

---

### 6. Swapped Conjugate-Block Ordering in the Wirtinger Gradient Definition

- **Compiled location**: Section 2.2, `IP2025.tex`, line 495 (before Lemma 2.1, lines 497–501).
- **Printed statement**: Line 495 defines the Wirtinger gradient with the conjugate-derivative block first:
  $$\nabla\varphi(\mathbf{z}) = \Bigl[\frac{\partial\varphi}{\partial\overline{\mathbf{z}}}, \frac{\partial\varphi}{\partial\mathbf{z}}\Bigr]^{\mathrm{H}},$$
  and immediately states in Lemma 2.1 (lines 498–500) that
  $$\varphi(\mathbf{z}) = \varphi(\mathbf{z}_0) + \int_0^1 \begin{bmatrix}\mathbf{z} - \mathbf{z}_0 \\ \overline{\mathbf{z} - \mathbf{z}_0}\end{bmatrix}^{\mathrm{H}} \nabla\varphi(\mathbf{z}_0 + t(\mathbf{z} - \mathbf{z}_0))\,\mathrm{d}t.$$
- **Why this is false**: By the chain rule, $\frac{\mathrm{d}}{\mathrm{d}t}\varphi(\mathbf{z}_0 + t\mathbf{h}) = \frac{\partial\varphi}{\partial\mathbf{z}}\mathbf{h} + \frac{\partial\varphi}{\partial\overline{\mathbf{z}}}\overline{\mathbf{h}}$, which pairs $\mathbf{h}$ with $\bigl(\frac{\partial\varphi}{\partial\mathbf{z}}\bigr)^{\mathrm{H}}$ (used later in lines 858–862) and $\overline{\mathbf{h}}$ with $\bigl(\frac{\partial\varphi}{\partial\overline{\mathbf{z}}}\bigr)^{\mathrm{H}}$. Placing $\frac{\partial\varphi}{\partial\overline{\mathbf{z}}}$ in the first block reverses the holomorphic and antiholomorphic blocks in the integral formula.
- **Formal counterexample**: `Papers.arxiv_2505_23273.not_wirtinger_integral_taylor_swapped_order` in `Papers/arxiv-2505.23273/Defs.lean` constructs $d = 1$, $\varphi(w) = \|w\|^2$, $z_0 = 0$, and $z = (\mathrm{i})$, where $\varphi(z) = 1$ whereas the swapped-block integral evaluates to $-1 \ne 1$.
- **Sharp repair**: `wirtingerGradHol`, `wirtingerGradAnti`, `wirtinger_integral_taylor_complex_eq`, and `wirtinger_integral_taylor_eq` in `Papers/arxiv-2505.23273/Defs.lean` pair `z - z₀` with `wirtingerGradHol` and `conjVec (z - z₀)` with `wirtingerGradAnti`.

---

### 7. Step-Size Threshold $(L + \delta)^{-1}$ vs. $(L + 2\delta)^{-1}$ and Index Typos in Lemma 5.1 and Appendix B

- **Compiled location**: Section 5.1, Lemma 5.1 (`IP2025.tex`, lines 1091–1099), and Appendix B (`IP2025.tex`, lines 2075–2111).
- **Printed statement**: Lemma 5.1 claims an integer $j_k \in [\underline{j}, 0]$ satisfying the Armijo condition Eq. (5.1) ($F(\mathbf{x}^k) - F(\mathbf{x}^{k+1}) \ge \delta\|\mathbf{x}^{k+1} - \mathbf{x}^k\|^2$) with $\underline{j} = 0$ when $\gamma(L + \delta) \le 1$ (and $-\lfloor\log_\alpha\gamma(L + \delta)\rfloor + 1$ otherwise), while Appendix B assumes $\tau_0^{-1} \ge L + \delta$ and concludes only $F(\mathbf{x}^0) - F(\mathbf{x}^0(\tau)) \ge \frac{\delta}{2}\|\mathbf{x}^0(\tau) - \mathbf{x}^0\|^2$ (line 2108), alongside typographical swaps ($\gamma\alpha^{\underline{j}}$, $\log_\alpha$, $\tau_0 = \beta\gamma^{\underline{j}}$, and $[\underline{j}, 0]$ in place of $0 \le j_k \le \overline{j}$).
- **Why this is false**: Majorizing $F(\mathbf{x}^0(\tau))$ via $F_\tau(\mathbf{x}^0(\tau), \mathbf{x}^0) - \frac{1}{2}(\tau^{-1} - L)\|\mathbf{x}^0(\tau) - \mathbf{x}^0\|^2$ requires $\frac{1}{2}(\tau^{-1} - L) \ge \delta$, i.e., $\tau^{-1} \ge L + 2\delta$; the weaker threshold $\tau^{-1} \ge L + \delta$ yields only $\frac{\delta}{2}\|\mathbf{x}^0(\tau) - \mathbf{x}^0\|^2$ (half of Eq. (5.1)), and when $\gamma(L + \delta) = 1$ the candidate $j = 0$ ($\tau = \gamma$) can fail Eq. (5.1).
- **Formal counterexample**: `Papers.arxiv_2505_23273.not_armijo_with_L_plus_delta_bound` in `Papers/arxiv-2505.23273/AlgorithmConvergence.lean` constructs $n = p = 1$, $a_0 = (1)$, $b_0 = 0$, $\alpha = 1$, $\lambda = 1000$, $x_0 = (1)$, $L = \mathrm{unifiedLipConst}\;1\;r\;a \le 516$, $\delta = \frac{5000}{3} - L > \frac{3452}{3}$, $\gamma = \frac{3}{5000}$, and $\beta = \frac{1}{2}$. Then $\gamma(L + \delta) = 1 \le 1$, yet $\mathrm{mmStep}\;1\;1000\;(\gamma\beta^0)\;a\;b\;x_0 = 0$, so $F(x_0) - F(0) = 1000.5 < \delta\|0 - x_0\|^2$ and `armijoCond 1 1000 δ γ β a b x₀ 0` fails.
- **Sharp repair**: `armijoMaxIndex`, `huberPRObjective_sub_mmStep_ge`, and `exists_armijoExponent_le` in `Papers/arxiv-2505.23273/AlgorithmConvergence.lean` use the exact threshold $\tau^{-1} \ge L + 2\delta$ and prove existence of $0 \le j_k \le \overline{j}$ satisfying `armijoCond`.

---

### 8. Omitted Uniform Signal-Norm Lower Bound in Theorem 3.2 (Consistency)

- **Compiled location**: Section 3, Theorem 3.2 (`IP2025.tex`, lines 571–591), Step 4 (lines 735–743), and Remark 2 (line 774).
- **Printed statement**: Theorem 3.2 requires only $|\mathbf{x}^\diamond|_{\mathrm{min}} \ge 2 t_n^{1/6}$ (Eq. (3.5), line 583)—and Remark 2 (line 774) explicitly states that $|\mathbf{x}^\diamond|_{\mathrm{min}}$ is permitted to tend to $0$ as $n \to \infty$—and asserts $\min\{\|\hat{\mathbf{x}} - \mathbf{x}^\diamond\|, \|\hat{\mathbf{x}} + \mathbf{x}^\diamond\|\} = O_{\mathbb{P}}(r_n)$ (line 590).
- **Why this is false**: Step 4 (lines 736–741) proves only the finite-sample bound $\min\{\|\hat{\mathbf{x}} - \mathbf{x}^\diamond\|, \|\hat{\mathbf{x}} + \mathbf{x}^\diamond\|\} \le (1 + \frac{3\alpha}{\underline{C}_2 \|\mathbf{x}^\diamond\|}) r_n$. When $\|\mathbf{x}^\diamond_n\| \to 0$, the coefficient $3\alpha / (\underline{C}_2 \|\mathbf{x}^\diamond_n\|)$ diverges; in the quadratic regime, noise average fluctuations $\bar{\varepsilon}_n = \frac{1}{n}\sum_{i=1}^n \varepsilon_i = \Theta_{\mathbb{P}}(n^{-1/2})$ shift the empirical loss minimizer by $\Theta(n^{-1/2} / \|\mathbf{x}^\diamond_n\|) \gg r_n$.
- **Formal counterexample**: `Papers.arxiv_2505_23273.not_consistency_without_norm_lower_bound` in `Papers/arxiv-2505.23273/ConsistencyWitnesses.lean` refutes the standard $O_{\mathbb{P}}(r_n)$ guarantee ($\forall \delta > 0,\, \exists M > 0,\, \forall^\infty n,\, \mathbb{P}(\min\{\|\hat{\mathbf{x}}_n - \mathbf{x}_n^\diamond\|, \|\hat{\mathbf{x}}_n + \mathbf{x}_n^\diamond\|\} > M r_n) < \delta$) by constructing $p_n = 1$, $a_{n,i} = (1)$, $\alpha = 24$, $\underline{C}_1 = 1$, $\underline{C}_2 = 1$, $\rho_0 = 1/4$, i.i.d. symmetric Rademacher noise $\varepsilon_i \in \{\pm 1\}$ ($K = 1$), vanishing signal $x_n^\diamond = (2 t_n^{1/6}) \to 0$ (satisfying $|\mathbf{x}_n^\diamond|_{\mathrm{min}} \ge 2 t_n^{1/6}$ and $x_n^\diamond \ne 0$), and $\lambda_n = \frac{\sqrt{2}}{2} |x_n^\diamond|^{5/2} t_n$ (satisfying Eq. (3.6) with $r_n = t_n$). On the event $n/4 \le (\sum_{i=1}^n \varepsilon_i)^2 \le 16n$ (which holds with probability at least $1/8$), every global minimizer $\hat{x}_n$ violates $\min\{\|\hat{x}_n - x_n^\diamond\|, \|\hat{x}_n + x_n^\diamond\|\} \le M r_n$ for any fixed $M > 0$ and all sufficiently large $n$.
- **Sharp repair**: `tendsto_measureReal_min_norm_gt_mul_rate_zero` in `Papers/arxiv-2505.23273/Consistency.lean` adds the uniform signal-norm lower bound $0 < c_0$ with $c_0 \le \|\mathbf{x}^\diamond_n\|$ eventually, establishing $\min\{\|\hat{\mathbf{x}}_n - \mathbf{x}^\diamond_n\|, \|\hat{\mathbf{x}}_n + \mathbf{x}^\diamond_n\|\} \le (2 + 4\alpha / (\underline{C}_2 c_0)) r_n$ with probability tending to $1$.
- **Section 3 unit-vector scaling constraint (`IP2025.tex`, lines 549–553, 571–581)**: Section 3 assumes unit-norm sensing vectors $\|\mathbf{a}_i\| = 1$ (line 553) alongside `IsStableDesign` (Eq. (3.1)) with $\underline{C}_1 > 1/2$ and `IsInlierMomentLowerBound` (Eq. (3.3)) with $\underline{C}_2 > 0$. Evaluating on the standard basis vectors gives $p \underline{C}_1 \le \frac{1}{n}\sum_{i=1}^n \|\mathbf{a}_i\|^2 = 1$, forcing $p \le 1$ when $\underline{C}_1 > 1/2$, and similarly $p \underline{C}_2 \le 1$, proved in `mul_le_one_of_isStableDesign_of_norm_eq_one`, `dim_le_one_of_isStableDesign_of_norm_eq_one`, and `mul_le_one_of_isInlierMomentLowerBound_of_norm_eq_one` (`Papers/arxiv-2505.23273/ConsistencyWitnesses.lean`). Thus Theorem 3.2 is non-vacuously inhabited at $p = 1$ (`exists_joint_witness_consistency`), whereas $p \to \infty$ regimes require omitting the unit-vector normalization or scaling $\underline{C}_1, \underline{C}_2$ by $1/p$.
