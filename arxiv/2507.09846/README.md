# Through the River: Understanding the Benefit of Schedule-Free Methods for Language Model Training

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of `arXiv:2507.09846v4`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor boundary hypotheses needed for universal validity in the compiled LaTeX source of **Minhak Song, Beomhan Baek, Kwangjun Ahn, and Chulhee Yun**, *"Through the River: Understanding the Benefit of Schedule-Free Methods for Language Model Training"* (`arXiv:2507.09846v4`), together with mechanized counterexamples showing that the added conditions cannot be omitted.

### 1. Non-Orthogonal Top-Eigenvector Initialization in Proposition 4.1

- **Source location (`arXiv:2507.09846v4`)**: `main.tex` lines 363–365 (Proposition 4.1) and `appendix.tex` lines 260–291 (Section D.1.1).
- **Source statement**: On a quadratic objective $f(\mathbf{w}) = \frac{1}{2}\mathbf{w}^\top \mathbf{H}\mathbf{w} + \mathbf{g}^\top \mathbf{w} + c$, if $\lambda_1(\mathbf{H}) > \frac{2}{(1 - \beta)\gamma}$, then the `SF-GD` iterates $\{(\mathbf{x}_t, \mathbf{y}_t, \mathbf{z}_t)\}$ diverge.
- **Statement note**: As is standard in quadratic linear-stability propositions (where Lebesgue-almost-every initialization has a nonzero component along the unstable eigenspace), divergence requires that the initial gradient $\nabla f(\mathbf{x}_1) = \mathbf{H}\mathbf{x}_1 + \mathbf{g}$ not be orthogonal to the unstable eigenspace of $\mathbf{H}$. Even when $\mathbf{H}$ is symmetric positive definite, $0 < \beta < 1$, $\gamma > 0$, and $\nabla f(\mathbf{x}_1) \neq 0$, if $\mathbf{x}_1$ lies in a stable eigenspace (so the shifted projection $\tilde{x}_t = \mathbf{q}^\top \mathbf{x}_t + \frac{1}{a}\mathbf{q}^\top \mathbf{g}$ in `appendix.tex` line 260 is identically zero), all iterates remain bounded rather than diverging.
- **Mechanized counterexample and formalization**:
  - `Papers.arxiv_2507_09846.counterexample_stability_sfgd_without_eigenmode_init` (`StabilityGD.lean`) takes $\mathbf{H} = \mathrm{diag}(5, 1)$ on $\mathbb{R}^2$, $\mathbf{g} = 0$, $c_0 = 0$, $\beta = 1/2$, $\gamma = 1$, and non-stationary initialization $\mathbf{x}_1 = (0, 1)^\top$, verifying $\lambda_1(\mathbf{H}) = 5 > 4 = \frac{2}{(1 - \beta)\gamma}$ while $\|\mathbf{x}_t\|, \|\mathbf{y}_t\|, \|\mathbf{z}_t\| \le 1$ for every $t \ge 1$.
  - `Papers.arxiv_2507_09846.stability_sfgd` and `stability_sfgd_of_eigenpair` (`StabilityGD.lean`) add the hypothesis $\langle \mathbf{q}, \nabla f(\mathbf{x}_1) \rangle \neq 0$ along a top eigenvector $\mathbf{q}$ of $\mathbf{H}$ and prove directly on the time-varying $c_t = 1/t$ recurrence that $\|\mathbf{x}_t\| \to \infty$, $\|\mathbf{y}_t\| \to \infty$, and $\|\mathbf{z}_t\| \to \infty$. (In `appendix.tex` lines 274–285, the limiting characteristic equation $\lambda^2 - (2 - r)\lambda - (r - 1) = 0$ with $r = a(1 - \beta)\gamma$ also factors over $\mathbb{R}$ as $(\lambda - 1)(\lambda - (1 - r)) = 0$ rather than having discriminant $(2 - r)^2 - 4(r - 1)$; see `sfGD_limiting_charpoly_factor`.)

### 2. Non-Orthogonal Top-Eigenvector Initialization in Proposition 4.2

- **Source location (`arXiv:2507.09846v4`)**: `main.tex` lines 371–373 (Proposition 4.2) and `appendix.tex` lines 325–337 (Section D.1.2).
- **Source statement**: On $f(\mathbf{w}) = \frac{1}{2}\mathbf{w}^\top \mathbf{H}\mathbf{w} + \mathbf{g}^\top \mathbf{w} + c$ with symmetric positive definite preconditioner $\mathbf{P}$ and weight decay $\lambda$, if $\lambda_1(\mathbf{P}^{-1}\mathbf{H}) > \frac{2}{(1 - \beta)\gamma} - \lambda$, then the `SF-PrecondGDW` iterates $\{(\mathbf{x}_t, \mathbf{y}_t, \mathbf{z}_t)\}$ diverge.
- **Statement note**: Because Proposition 4.2 reduces via Lemma D.1 (Appendix D.1.2) to Proposition 4.1 on $\tilde{g}(\mathbf{w}) = g(\mathbf{P}^{-1/2}\mathbf{w})$, divergence likewise requires a nonzero projection $\langle \mathbf{q}, \mathbf{H}\mathbf{x}_1 + \mathbf{g} + \lambda \mathbf{P}\mathbf{x}_1 \rangle \neq 0$ along an eigenvector $\mathbf{q}$ of $\mathbf{P}^{-1}\mathbf{H}$ achieving $\lambda_1(\mathbf{P}^{-1}\mathbf{H})$. (In the proof of Lemma D.1 in `appendix.tex` lines 315–316, the averaging step writes $c_t \tilde{\mathbf{z}}_{t+1}$ in place of $c_{t+1} \tilde{\mathbf{z}}_{t+1}$; `sfPrecondGD_reparam` establishes the exact $c_{t+1}$ correspondence.)
- **Mechanized counterexample and formalization**:
  - `Papers.arxiv_2507_09846.counterexample_stability_sfPrecondGDW_without_eigenmode_init` (`StabilityPrecond.lean`) exhibits a $2 \times 2$ symmetric positive definite pair $(\mathbf{P}, \mathbf{H})$ and non-stationary initialization $\mathbf{x}_1 = (0, 1)^\top$ satisfying $\lambda_1(\mathbf{P}^{-1}\mathbf{H}) > \frac{2}{(1 - \beta)\gamma} - \lambda$ whose `SF-PrecondGDW` iterates remain uniformly bounded.
  - `Papers.arxiv_2507_09846.stability_sfPrecondGDW` (`StabilityPrecond.lean`) proves divergence of $\|\mathbf{x}_t\|$, $\|\mathbf{y}_t\|$, and $\|\mathbf{z}_t\|$ under the top-eigenvector non-orthogonality condition.

### 3. Initial $c_1 = 1$ Condition in the Unrolled Weight Expansion (Appendix D.4)

- **Source location (`arXiv:2507.09846v4`)**: `appendix.tex` lines 497–502 (Section D.4).
- **Source statement**: For general $\{c_t\}$, $\mathbf{x}_T = \sum_{t=1}^T \alpha_t \mathbf{y}_t$ where $\alpha_t := \frac{c_t}{(1 - c_t)(1 - \beta) + c_t} \prod_{s = t + 1}^T \frac{(1 - c_s)(1 - \beta)}{(1 - c_s)(1 - \beta) + c_s}$ (applied with $c_t = \frac{(1 - \beta)C}{t}$).
- **Statement note**: Under the Schedule-Free initialization $\mathbf{z}_1 = \mathbf{x}_1$ ($\mathbf{y}_1 = \mathbf{x}_1$), unrolling $\mathbf{x}_t = \frac{(1 - c_t)(1 - \beta)\mathbf{x}_{t-1} + c_t \mathbf{y}_t}{(1 - c_t)(1 - \beta) + c_t}$ down to $t = 1$ leaves an initial term $\left(\prod_{s=1}^T \frac{(1 - c_s)(1 - \beta)}{(1 - c_s)(1 - \beta) + c_s}\right)\mathbf{x}_1$, which vanishes when $c_1 = 1$ (as in vanilla `SF` where $c_t = 1/t$ in `main.tex` lines 462–467, and in Algorithm 2 whenever $(1 - \beta_1)C \ge 1$), but can be nonzero when $c_1 \neq 1$.
- **Mechanized counterexample and formalization**:
  - `Papers.arxiv_2507_09846.counterexample_sfX_ne_sum_sfAlpha_refinedWeight_one` (`Reformulation.lean`) verifies at $\beta = 1/2$, $C = 1$, $T = 1$ ($c_1 = 1/2$, $\alpha_1 = 2/3$) and $\mathbf{x}_1 = (1, 0)^\top$ that $\mathbf{x}_1 \neq \sum_{t=1}^1 \alpha_t \mathbf{y}_t$.
  - `Reformulation.lean` proves both the exact general identity with initial remainder (`sfX_eq_prod_add_sum_sfAlpha_sfY`, `sum_sfAlpha_eq_one_sub_prod`) and the exact $c_1 = 1$ identity (`sfX_eq_sum_sfAlpha_sfY_of_c_one`, `sum_sfAlpha_eq_one_of_c_one`), while `RefinedSF.lean` proves exact zero-remainder averaging for the clamped schedule $\min((1 - \beta) C / t, 1)$ whenever $(1 - \beta) C \ge 1$ (`sfX_min_refinedWeight_eq_sum_sfAlpha_sfY`) and the asymptotic limit $\lim_{T \to \infty} T \alpha_{t(T), T} = C u^{C - 1}$ for both unclamped and clamped schedules (`tendsto_mul_sfAlpha_refinedWeight`, `tendsto_mul_sfAlpha_min_refinedWeight`).

## Source & Attribution

- **Title**: *Through the River: Understanding the Benefit of Schedule-Free Methods for Language Model Training*
- **Author(s)**: Minhak Song, Beomhan Baek, Kwangjun Ahn, Chulhee Yun
- **Copyright**: Copyright © 2025 Minhak Song, Beomhan Baek, Kwangjun Ahn, Chulhee Yun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.09846 (`arXiv:2507.09846v4`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Covers all mathematical definitions, propositions, lemmas, algorithms, algebraic reformulations, central-flow differential-equation derivations, and averaging-weight asymptotics across Sections 2.4, 4.1, 4.3–4.5, 5, Appendix A, and Appendix D of `arXiv:2507.09846v4`.
- **Empirical material outside formal theorem scope**: Empirical pretraining runs on 124M LLaMA and GPT-2 transformers over SlimPajama and OpenWebText2 (Sections 3, 4.2, 5, B, and C, Observations 1–5) and numerical trajectory plots on CIFAR-10 and the two-dimensional toy landscape are empirical findings rather than mathematical theorems; the analytical properties of the toy river-valley objective itself (smoothness, strict positivity, and monotonic decay to zero along $w^{(1)} w^{(2)} = 1$) are formalized in `Defs.lean`.

## Module & Theorem Map

All declarations reside in `namespace Papers.arxiv_2507_09846` and are re-exported by `Papers/arxiv_2507_09846.lean`:

1. **`Papers/arxiv_2507_09846/Defs.lean`** — *Schedule-Free Framework, Quadratic Objectives, and Toy Landscape* (Sections 2.4, 4.1, 4.3, 5):
   - `sfX`, `sfY`, `sfZ`, `sfSeqX`, `sfSeqY`, `sfSeqZ`, `vanillaWeight`, `refinedWeight`: 1-indexed Schedule-Free update (`SF`, Section 2.4) on arbitrary real vector spaces, with Polyak–Ruppert (`sfY_beta_zero`, `sfX_vanillaWeight_eq_avg`) and primal-averaging (`sfY_beta_one`) specializations and linear equivariance (`LinearMap.map_sfState`).
   - `sfGDX`, `sfPrecondGDX`, `sfPrecondGDWX`, `quadraticObjective`, `sharpness`, `preconditionedSharpness`: gradient-based Schedule-Free optimizers, exact gradient and Hessian identities (`gradient_quadraticObjective`, `hessianOperator_quadraticObjective`), and spectral sharpness definitions.
   - `toyRiverValleyObjective`, `toyRiverPoint`: $C^\infty$ smoothness (`contDiff_toyRiverValleyObjective`), strict positivity (`toyRiverValleyObjective_pos`), strict decrease along the river floor (`strictAntiOn_toyRiverValleyObjective_riverPoint`), and zero asymptotic limit (`tendsto_toyRiverValleyObjective_riverPoint_atTop`).

2. **`Papers/arxiv_2507_09846/Reformulation.lean`** — *Momentum Reformulation and Implicit Weight Averaging* (Sections 4.4, 5; Appendix D.2):
   - `sfMomentum`, `sfMomentum_recurrence`, `sfY_succ_eq_momentum`, `eq_sfY_and_sfMomentum_of_reformulation`: forward and converse equivalence between the `SF` update (Section 2.4) and the $\mathrm{SF}_\mathbf{y}$ momentum update (Section 4.4) on $\mathbf{y}_t$.
   - `sfX_eq_weighted_avg_sfY`, `sfAlpha`, `sfX_eq_prod_add_sum_sfAlpha_sfY`, `sfX_eq_sum_sfAlpha_sfY_of_c_one`, `sfX_vanillaWeight_eq_sum_sfAlpha_sfY`: implicit weight-averaging recursion and closed-form unrolled weights $\alpha_t$ summing to $1$ when $c_1 = 1$.

3. **`Papers/arxiv_2507_09846/StabilityGD.lean`** — *Edge-of-Stability Threshold for `SF-GD`* (Section 4.3, Proposition 4.1; Appendix D.1.1):
   - `sharpness_eq_eigenvalues₀_zero`, `isGreatest_spectrum_sharpness`, `exists_unit_top_eigenvector`, `sharpness_add_smul_one`: spectral characterization of $\lambda_1(\mathbf{H})$.
   - `sfGD_quadratic_secondOrder_recurrence`, `sfGD_shiftedMode_secondOrder_recurrence`, `sfGD_limiting_charpoly_factor`: the second-order quadratic recurrence (Equation (1), Appendix D.1.1) and shifted-eigenmode difference equation (Appendix D.1.1).
   - `stability_sfgd`, `stability_sfgd_of_eigenpair`: Proposition 4.1 (Section 4.3), establishing divergence of $\|\mathbf{x}_t\|$, $\|\mathbf{y}_t\|$, and $\|\mathbf{z}_t\|$ as $t \to \infty$ whenever $\lambda_1(\mathbf{H}) > \frac{2}{(1 - \beta)\gamma}$ and $\nabla f(\mathbf{x}_1)$ has nonzero projection onto a top eigenvector of $\mathbf{H}$.

4. **`Papers/arxiv_2507_09846/StabilityPrecond.lean`** — *Reparameterization and Threshold for `SF-PrecondGDW`* (Section 4.3, Proposition 4.2; Appendix D.1.2):
   - `spectrum_inv_mul_eq_spectrum_invSqrt_conj`, `preconditionedSharpness_eq_sharpness_invSqrt_conj`, `sharpness_invSqrt_conj_add_smul`: similarity of $\mathbf{P}^{-1}\mathbf{H}$ with $\mathbf{P}^{-1/2}\mathbf{H}\mathbf{P}^{-1/2}$ for positive definite $\mathbf{P}$.
   - `sfPrecondGD_reparam`: Lemma D.1 (Appendix D.1.2), proving $(\tilde{\mathbf{x}}_t, \tilde{\mathbf{y}}_t, \tilde{\mathbf{z}}_t) = (\mathbf{P}^{1/2}\mathbf{x}_t, \mathbf{P}^{1/2}\mathbf{y}_t, \mathbf{P}^{1/2}\mathbf{z}_t)$ on $\tilde{f}(\mathbf{w}) = f(\mathbf{P}^{-1/2}\mathbf{w})$.
   - `sfPrecondGDW_eq_sfPrecondGD`, `stability_sfPrecondGDW`: reduction of weight decay to regularized `SF-PrecondGD` and Proposition 4.2 (Section 4.3), establishing divergence when $\lambda_1(\mathbf{P}^{-1}\mathbf{H}) > \frac{2}{(1 - \beta)\gamma} - \lambda$ under nonzero top-eigenvector initialization projection.

5. **`Papers/arxiv_2507_09846/CentralFlow.lean`** — *Central Flow Dynamics and Oscillation Variance* (Section 4.5; Appendix D.3):
   - `sfScalarAdamX`, `sfScalarAdamNu`, `sfScalarAdamMomentum_recurrence`, `sfScalarAdamY_succ_eq_momentum`: discrete `SF-ScalarAdam` dynamics and momentum reformulation.
   - `fderiv_hessianOperator_self_eq_gradient_sharpness`, `gradient_taylor_along_eigenvector`, `gradient_taylor_along_eigenvector_isBigO`, `integral_gradient_secondOrder_approx`, `integral_norm_sq_gradient_firstOrder_approx`: second-order Taylor expansion of $\nabla f(\bar{\mathbf{y}} + \rho \mathbf{u})$ with $o(\rho^2)$ ($C^3$) and $\mathcal{O}(\rho^3)$ ($C^4$) remainders along a smooth unit Hessian eigenvector, plus moment identities.
   - `sfGD_hasDerivAt_sharpness_eq_zero_iff`, `sfScalarAdam_hasDerivAt_precondSharpness_eq_zero_iff_general`, `sfScalarAdam_hasDerivAt_precondSharpness_eq_zero_iff`, `sfScalarAdamSigmaSq_antitone_beta1`, `sfScalarAdamSigmaSq_strictAnti_beta1`, `exists_smooth_centralFlow_eos_witness`, `exists_smooth_centralFlow_curve_witness`: pre-substitution and EoS steady-state oscillation variance $\sigma^2(\mathbf{y})$, strict decrease of $\sigma^2$ as $\beta_1 \in [0, 1)$ increases, and smooth $\mathbb{R}^2$ curve witnesses.

6. **`Papers/arxiv_2507_09846/RefinedSF.lean`** — *Algorithms 1–2 and Power-Law Averaging Asymptotics* (Section 5; Appendix A, Appendix D.4):
   - `sfAdamWX`, `sfRefinedAdamWX`, `sfRefinedAdamW_inv_one_sub_eq_sfAdamW`: full coordinatewise formalization of `SF-AdamW` (Algorithm 1, Appendix A) and Refined `SF-AdamW` (Algorithm 2, Appendix A), proving exact recovery of all iterate sequences when $C = 1/(1 - \beta_1)$.
   - `sfAlpha_refinedWeight_eq`, `sfAlpha_refinedWeight_log_approx_bound`, `tendsto_mul_sfAlpha_refinedWeight`, `tendsto_sfAlpha_refinedWeight_div_sfAlpha_refinedWeight`, `sfAlpha_min_refinedWeight_eq_sfAlpha_refinedWeight`, `sfX_min_refinedWeight_eq_sum_sfAlpha_sfY`, `tendsto_mul_sfAlpha_min_refinedWeight`: non-asymptotic $O(1/t)$ logarithmic error bound, exact zero-remainder averaging and asymptotic convergence $\lim_{T \to \infty} T \alpha_{t(T), T} = C u^{C - 1}$ for both unclamped $c_t = (1 - \beta) C / t$ and clamped $\min((1 - \beta) C / t, 1)$ schedules as $t(T)/T \to u \in (0, 1]$, establishing $\beta$-decoupling of the averaging window.

Companion notes on statement boundary conditions and counterexamples are documented in [Formalization Notes](#formalization-notes).
