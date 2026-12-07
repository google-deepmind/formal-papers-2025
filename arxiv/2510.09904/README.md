# Formalization of *Stability of Transformers under Layer Normalization* (`arXiv:2510.09904v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record six mathematical statement discrepancies encountered while formalizing `main.tex` (`arXiv:2510.09904v2`), together with their compiling genuine-carrier counterexamples and amended Lean statements in `namespace Papers.arxiv_2510_09904`.

---

### 1. Appendix C, Lemma (`prop:grad_LN`, `main.tex:555–586`): Mean-Centering Term in the LayerNorm Jacobian

#### Source Statement

Appendix C (`main.tex:558`) states the transpose-Jacobian of unregularized LayerNorm $\mathrm{LN}(\mathbf{x}; \boldsymbol{\gamma}, \boldsymbol{\beta}) = \boldsymbol{\gamma} \odot \frac{\mathbf{x} - \mu}{\sigma} + \boldsymbol{\beta}$ with respect to $\mathbf{x} \in \mathbb{R}^d$ as

$$\nabla \mathrm{LN}(\mathbf{x}; \boldsymbol{\gamma}, \boldsymbol{\beta}) = \frac{\mathrm{diag}(\boldsymbol{\gamma})}{\sigma} - \frac{1}{d} \frac{(\mathbf{x} - \mu)(\boldsymbol{\gamma} \odot (\mathbf{x} - \mu))^\top}{\sigma^3}.$$

#### Note

In `main.tex:573`, differentiating $x_i - \mu(\mathbf{x})$ with respect to $\mathbf{x}$ treats $\mu(\mathbf{x}) = \frac{1}{d}\sum_{l=1}^d x_l$ as constant, omitting $\nabla_{\mathbf{x}} \mu(\mathbf{x}) = \frac{1}{d}\mathbf{1}_d$. Including the mean derivative contributes the additional rank-1 centering term $-\frac{1}{d\sigma}\mathbf{1}_d \boldsymbol{\gamma}^\top$:

$$\nabla \mathrm{LN}(\mathbf{x}; \boldsymbol{\gamma}, \boldsymbol{\beta}) = \frac{\mathrm{diag}(\boldsymbol{\gamma})}{\sigma} - \frac{1}{d\sigma}\mathbf{1}_d \boldsymbol{\gamma}^\top - \frac{1}{d} \frac{(\mathbf{x} - \mu)(\boldsymbol{\gamma} \odot (\mathbf{x} - \mu))^\top}{\sigma^3}.$$

Because $\mathrm{LN}(\mathbf{x} + c\mathbf{1}_d; \boldsymbol{\gamma}, \boldsymbol{\beta}) = \mathrm{LN}(\mathbf{x}; \boldsymbol{\gamma}, \boldsymbol{\beta})$, the true transpose-Jacobian satisfies $(\nabla \mathrm{LN}(\mathbf{x}))^\top \mathbf{1}_d = \mathbf{0}$, whereas omitting $-\frac{1}{d\sigma}\mathbf{1}_d \boldsymbol{\gamma}^\top$ leaves $(\nabla^{\mathrm{paper}} \mathrm{LN}(\mathbf{x}))^\top \mathbf{1}_d = \frac{1}{\sigma}\boldsymbol{\gamma} \neq \mathbf{0}$. Note that the homogeneity conclusion $\nabla \mathrm{LN}(c\mathbf{x}) = \frac{1}{c}\nabla \mathrm{LN}(\mathbf{x})$ (`main.tex:563`) remains valid because $-\frac{1}{d(c\sigma)}\mathbf{1}_d \boldsymbol{\gamma}^\top$ is also homogeneous of degree $-1$.

#### Counterexamples & Formal Repair

- **Counterexamples (`ErrataCounterexamples.lean`)**: `exists_counterexample_prop_grad_LN` (`d = 3`, $\boldsymbol{\gamma} = (1, 2, 3)$, $\mathbf{x} = (-1, 0, 1)$, $\sigma^2 = 2/3 > 0$) and `exists_counterexample_prop_grad_LN_dim2` (`d = 2`, $\boldsymbol{\gamma} = (1, 1)$, $\mathbf{x} = (0, 2)$, where the true Jacobian is $0$ while `paperLayerNormJac` is nonzero).
- **Formal repair (`JacobianCalculus.lean`)**: `layerNormJac`, `hasFDerivAt_layerNorm`, `transposeJacobian_layerNorm_zero`, `transposeJacobian_layerNorm_reg`, and `transposeJacobian_layerNorm_zero_smul`.

---

### 2. Section 3.2 & Appendix G, Theorem 3 (`thm:PreLN_expo_growth`, `main.tex:249–255, 1011–1069`): `√d` Normalization Factor and Small-Input Scaling

#### Source Statement

Theorem 3 (`main.tex:252, 1014`) states that for a Pre-LN Transformer, for any input $\mathbf{X}_0$,

$$\mathrm{MA}(\mathbf{X}_D) \le \frac{(1 + C(\lambda))^D}{\sqrt{nd}} \|\mathbf{X}_0\|_F,$$

where $C(\lambda)$ depends only on the weight-decay hyperparameter $\lambda$ (i.e., on the trained weights), and Appendix G (`main.tex:1030–1034, 1059`) writes $\mathrm{RMSNorm}(\mathbf{X}_i; \boldsymbol{\gamma}_i) = \mathbf{X}_i \boldsymbol{\Gamma} \mathbf{D}_i^{-1}$ with $\mathbf{D}_i = \mathrm{diag}(\|\mathbf{x}_{i,1}\|_2, \dots, \|\mathbf{x}_{i,n}\|_2)$.

#### Note

1. **Missing $\sqrt{d}$ factor**: By `main.tex:596` (`eq:standardized_RMS`), $\mathrm{RMS}(\mathbf{x}) = \|\mathbf{x}\|_2 / \sqrt{d}$, so $\mathrm{RMSNorm}(\mathbf{X}_i; \boldsymbol{\gamma}_i) = \sqrt{d}\,\mathbf{X}_i \boldsymbol{\Gamma} \mathbf{D}_i^{-1}$, multiplying the single-step factor in `main.tex:1059` by $\sqrt{d}$.
2. **Small-input behavior**: Because unregularized RMSNorm and LayerNorm are positively $0$-homogeneous ($\mathrm{RMSNorm}(\alpha \mathbf{X}_0) = \mathrm{RMSNorm}(\mathbf{X}_0)$ for $\alpha > 0$), for fixed nonzero weights and any nonconstant reference input $\mathbf{V}_0$ with nonzero residual update $\mathbf{R} = f^{\mathrm{Pre}}(\mathbf{V}_0) \neq \mathbf{0}$, setting $\mathbf{X}_0 = \alpha \mathbf{V}_0$ yields $\mathbf{X}_1 = \alpha \mathbf{V}_0 + \mathbf{R}$, so $\|\mathbf{X}_1\|_F / \|\mathbf{X}_0\|_F \to \infty$ as $\alpha \to 0^+$. Thus a purely multiplicative bound in $\|\mathbf{X}_0\|_F$ with an input-independent constant $C(\lambda)$ requires a positive lower bound $c_{\min} > 0$ on token or input norms, whereas an additive linear-in-$D$ bound holds unconditionally for all $\mathbf{X}_0$.

#### Counterexamples & Formal Repair

- **Counterexamples (`ErrataCounterexamples.lean`)**: `exists_counterexample_preLN_expo_growth_rms` (simplified single-head RMSNorm rollout at $D = 1, d = 2, n = 2$) and `exists_counterexample_preLN_expo_growth_full` (full Pre-LN Transformer block at $D = 1, d = 2, n = 2$).
- **Formal repair (`ForwardGrowth.lean`, `GradientStability.lean`)**: `preLNRMS1HRollout_frobenius_le` and `preLNRMS1HRollout_meanAbs_le` (repaired multiplicative bound with $\sqrt{nd}$ and $0 < c_{\min} \le \|\mathbf{x}_{i,j}\|_2$), `preLNRMS1HRollout_frobenius_le_add` and `preLNRMS1HRollout_meanAbs_le_add` (unconditional additive bound), and full-architecture extensions `preLNRolloutScaled_frobenius_le_add`, `preLNRolloutScaled_frobenius_le_exp`, and `preLNRollout_meanAbs_le_exp`.

---

### 3. Appendix E.2 & E.4 (`main.tex:774–785, 890–909`): Ellipsoid Shell Indicator vs. Convex Solid-Ellipsoid Relaxation

#### Source Statement

Appendix E.2 (`main.tex:783`) defines the Peri-LN running cost $L_i$ to be the $\{0, +\infty\}$ indicator of the equality ellipsoid shell $\mathcal{E}_i = \{\mathbf{z} \in \mathbb{R}^d : (\mathbf{z} - \boldsymbol{\beta}_i)^\top \boldsymbol{\Gamma}_i^{-2} (\mathbf{z} - \boldsymbol{\beta}_i) = d\}$, states that $\mathcal{E}_i$ is a strictly convex set so Assumption `(A1)` (convexity of $L_i$) holds, and applies the subdifferential optimality condition $-\nabla \Phi_{i+1/2, \mathbf{y}}(T_i(\mathbf{X})) \in \partial_f L_i(f_i^*(\mathbf{X}))$ and Fenchel–Young equality in Appendix E.4 (`main.tex:895, 899, 904`).

#### Note

For $d \ge 1, n \ge 1$ and invertible $\boldsymbol{\Gamma}_i$, the equality shell $\mathcal{E}_i$ is the boundary of a solid ellipsoid rather than a convex set (for example, $\mathbf{z}$ and $2\boldsymbol{\beta}_i - \mathbf{z}$ lie on $\mathcal{E}_i$ while their midpoint $\boldsymbol{\beta}_i$ satisfies $0 \neq d$). Consequently, its $\{0, +\infty\}$ indicator $L_i$ is non-convex, and when the unconstrained minimizer of $V \mapsto \Phi_{i+1/2,\mathbf{y}}(\mathbf{X} + \Delta t \cdot V)$ lies strictly inside the solid ellipsoid, the shell Bellman minimizer $f_i^*(\mathbf{X}) \in \mathcal{E}_i$ can have $-\nabla \Phi_{i+1/2,\mathbf{y}}(T_i(\mathbf{X}))$ pointing inward, so $\partial L_i(f_i^*(\mathbf{X}))$ does not contain $-\nabla \Phi_{i+1/2,\mathbf{y}}(T_i(\mathbf{X}))$ and Fenchel–Young equality fails. Replacing the equality shell by its convex hull — the closed solid ellipsoid $\{(\mathbf{z} - \boldsymbol{\beta}_i)^\top \boldsymbol{\Gamma}_i^{-2}(\mathbf{z} - \boldsymbol{\beta}_i) \le d\}$ (which is also the exact image under regularized LayerNorm with $\epsilon \ge 0$) — satisfies `(A1)`–`(A4)` and all Appendix E.4 HJB identities while sharing the identical Hamiltonian $H_i(\mathbf{P})$ everywhere and the identical unique maximizer `periOptMatrix` whenever every column of $\mathbf{P}$ is nonzero.

#### Counterexamples & Formal Repair

- **Counterexamples (`PeriLNHamiltonian.lean`, `ErrataCounterexamples.lean`)**: `not_convex_epigraph_periIndicator` and `exists_counterexample_periIndicator_hjb` ($d = 2, n = 2$, $\boldsymbol{\gamma} = (1, 1), \boldsymbol{\beta} = (0, 0), \Delta t = 1$, $G(\mathbf{Z}) = \|\mathbf{Z}\|_F^2$ at $\mathbf{X} = \mathbf{0}$).
- **Formal repair (`PeriLNHamiltonian.lean`, `ErrataCounterexamples.lean`)**: `closedPeriIndicator_isMFCAdmissible`, `closedPeriIndicator_hjb_at_zero`, `periIndicator_bellman`, `mfcHamiltonian_periIndicator_eq`, `periOptMatrix_unique`, and `peri_bellman_optimal_velocity`.

---

### 4. Section 3.4, Section 5, & Appendix I (`thm:uq`, `eq:forward_stable_improved`, `eq:DRO_deter_bound`, `main.tex:298–304, 361–363, 1299–1333`): Entrywise `ℓ_p` Norm Conversion for `1 ≤ p < 2`

#### Source Statement

Theorem 6 (`main.tex:301, 1261`) and Section 5 (`main.tex:362`) define $W_p$ using the entrywise vector $p$-norm $\|\mathbf{X}\|_p = (\sum_{i,j} |X_{ij}|^p)^{1/p}$ (`main.tex:1301`) and state for all $p \ge 1$ that there exists $\hat{C}(p)$ such that

$$W_p(\mu_D, \nu_D) \le 2^{\frac{p-1}{p}}\Big(\hat{C}(p) W_p(\mu_0, \nu_0) + 4 \Delta t\, D \sqrt{nd}\,\gamma_{\max}\Big),$$

leading at $p = 1$ to the deterministic DRO bound (`main.tex:1332`, `eq:DRO_deter_bound`) with additive term $4 D \sqrt{nd}\,\gamma_{\max}$.

#### Note

In `main.tex:1302`, the proof converts the Frobenius sensitivity $\|\mathbf{X}_D^{(1)} - \mathbf{X}_D^{(2)}\|_F \le \|\mathbf{X}_0^{(1)} - \mathbf{X}_0^{(2)}\|_F + 4 \Delta t\, D \sqrt{nd}\,\gamma_{\max}$ (`eq:datawise_sensitivity`) into $\|\mathbf{X}_D^{(1)} - \mathbf{X}_D^{(2)}\|_p$. For $p \ge 2$, $\|\mathbf{Z}\|_p \le \|\mathbf{Z}\|_F \le (nd)^{1/2 - 1/p}\|\mathbf{Z}\|_p$, so the additive constant $4 \Delta t\, D \sqrt{nd}\,\gamma_{\max}$ holds with $\hat{C}(p) = (nd)^{1/2 - 1/p}$ (and holds for all $p \ge 1$ with $\hat{C}(p) = 1$ when $W_p$ uses the Frobenius ground norm). However, for $1 \le p < 2$, reverse Hölder gives $\|\mathbf{Z}\|_p \le (nd)^{1/p - 1/2}\|\mathbf{Z}\|_F$, which scales the additive term by $(nd)^{1/p - 1/2}$ as well, yielding $4 \Delta t\, D (nd)^{1/p}\gamma_{\max}$ (in particular, $4 \Delta t\, D n d\,\gamma_{\max}$ at $p = 1$). When every output coordinate saturates $\pm\gamma_{\max}$, $\|\mathbf{X}_D^{(1)} - \mathbf{X}_D^{(2)}\|_1$ achieves $4 D n d\,\gamma_{\max} > 4 D \sqrt{nd}\,\gamma_{\max}$ as $\|\mathbf{X}_0^{(1)} - \mathbf{X}_0^{(2)}\|_1 \to 0$.

#### Counterexamples & Formal Repair

- **Counterexamples (`WassersteinDRO.lean`)**: `exists_counterexample_uq_entryLp_one` and `exists_counterexample_dro_entryLp_one` ($d = 4, n = 2, D = 1$, giving a counterexample to the unadjusted additive term $4 D \sqrt{nd}\,\gamma_{\max}$ on `EntryLpMat 1 4 2` for every constant $\hat{C} \in \mathbb{R}$).
- **Formal repair (`WassersteinStability.lean`, `WassersteinDRO.lean`)**: `periLNRolloutScaled_wassersteinEDist_frobenius_le_paper` and `periLNRolloutScaled_dro_frobenius_le` (exact $4 \Delta t\, D \sqrt{nd}\,\gamma_{\max}$ on the Frobenius carrier for all $p \ge 1$), `periLNRolloutEntryLp_wassersteinEDist_le_paper_of_two_le` (exact paper bound on `EntryLpMat p` for $p \ge 2$), and `periLNRolloutEntryLp_wassersteinEDist_le_paper_of_le_two`, `periLNRolloutEntryLp_wassersteinEDist_one_le`, and `periLNRolloutEntryLp_dro_one_le` (repaired $(nd)^{1/p}$ bound on `EntryLpMat p` for $1 \le p \le 2$).

---

### 5. Appendix I (`eq:sample_complexity`, `main.tex:1336–1343`): Domain-Diameter Scaling in Empirical `W_1` Concentration

#### Source Statement

Appendix I (`main.tex:1336–1339`) states that on a compact domain $\Omega \subseteq \mathbb{R}^{d \times n}$, there exists $\bar{C} > 0$ such that for all $N \ge 1$ and $\delta \in (0, 1)$, with probability at least $1 - \delta$,

$$W_1(\mu, \hat{\mu}_N) \le \bar{C} N^{-\frac{1}{nd}} + \sqrt{\frac{\log(1/\delta)}{N}}.$$

#### Note

Single-sample replacement in $\hat{\mu}_N$ changes $W_1(\mu, \hat{\mu}_N)$ by at most $\mathrm{diam}(\Omega)/N$, so McDiarmid's bounded-differences inequality scales the sub-Gaussian deviation term by $\mathrm{diam}(\Omega)/\sqrt{2}$:

$$W_1(\mu, \hat{\mu}_N) \le \mathbb{E}[W_1(\mu, \hat{\mu}_N)] + \frac{\mathrm{diam}(\Omega)}{\sqrt{2}}\sqrt{\frac{\log(1/\delta)}{N}},$$

while the Fournier–Guillin expectation rate $\mathbb{E}[W_1(\mu, \hat{\mu}_N)] \le \bar{C} N^{-1/(nd)}$ applies in dimension $nd \ge 3$ (with rates $N^{-1/2}$ for $nd = 1$ and $(1 + \log N)N^{-1/2}$ for $nd = 2$). When $\mathrm{diam}(\Omega) > \sqrt{2}$, taking $\delta_N = 2^{-(N+1)}$ makes $\sqrt{\log(1/\delta_N)/N} \to \sqrt{\log 2}$ while all $N$ draws land at one endpoint of a symmetric two-point distribution with probability $2^{-N} > \delta_N$, yielding $W_1(\mu, \hat{\mu}_N) = \frac{1}{2}\mathrm{diam}(\Omega) > \bar{C} N^{-1/(nd)} + \sqrt{\log(1/\delta_N)/N}$ for large $N$ regardless of $\bar{C}$.

#### Counterexample & Formal Repair

- **Counterexample (`StatisticalDRO.lean`)**: `exists_counterexample_sample_complexity_unscaled_tail` ($d = 2, n = 2$, $nd = 4 \ge 3$, compact two-point support $\Omega = \{\mathbf{0}, \mathbf{M}\}$ with $\|\mathbf{M}\|_F = 6$, giving a counterexample to the unscaled bound for every $\bar{C} \in \mathbb{R}$).
- **Formal repair (`EmpiricalWassersteinDRO.lean`, `StatisticalDRO.lean`)**: `exists_sample_complexity_wassersteinEDist_one` (with $\mathrm{diam}(\Omega)/\sqrt{2}$ tail for $nd \ge 3$), `exists_sample_complexity_wassersteinEDist_one_of_diam_le` (recovering the exact unscaled tail when $\mathrm{diam}(\Omega) \le \sqrt{2}$), low-dimensional companions for $nd = 1, 2$, and `exists_high_prob_dro_generalization_periLNRolloutScaled`.

---

### 6. Appendix J (`thm:gradient_stability`, `main.tex:1566–1622`): Peri-LN Feed-Forward Sensitivity under `W^(1)` Rescaling

#### Source Statement

In proving Proposition 8 (`thm:gradient_stability`), Appendix J (`main.tex:1564–1620`) notes that common activations such as sigmoid, $\tanh$, and ReLU have bounded derivatives, and then asserts (`main.tex:1566–1593`) that multiplying $\mathbf{W}_i^{(1)}$ and $\mathbf{W}_i^{(2)}$ simultaneously by positive constants $c_1, c_2 > 0$ rescales the FFN pre-output $\mathbf{X}_i^{\mathrm{Peri},6} = \mathbf{W}_i^{(2)}\phi(\mathbf{W}_i^{(1)}\mathbf{X}_i^{\mathrm{Peri},5})$ to $c_1 c_2 \mathbf{X}_i^{\mathrm{Peri},6}$ while leaving $\mathbf{h}'_j = \mathrm{diag}(\phi'(\mathbf{W}_i^{(1)}\mathbf{x}_{i,j}^{\mathrm{Peri},5}))$ unchanged, canceling $(c_1 c_2)$ against $\nabla \mathrm{LN}(c_1 c_2 \mathbf{x}_{i,j}^{\mathrm{Peri},6}) = \frac{1}{c_1 c_2}\nabla \mathrm{LN}(\mathbf{x}_{i,j}^{\mathrm{Peri},6})$.

#### Note

For positive rescaling of $\mathbf{W}_i^{(2)}$ alone ($c_1 = 1, c_2 > 0$), $\mathbf{X}_i^{\mathrm{Peri},6}$ scales by $c_2$ and $\mathbf{h}'_j$ is unchanged for **every** differentiable activation $\phi$ (note that for bounded activations such as $\tanh$ or sigmoid, large FFN activations $\|\mathbf{X}_i^{\mathrm{Peri},6}\|_F \to \infty$ must come from $\|\mathbf{W}_i^{(2)}\|_F \to \infty$). However, when $c_1 \neq 1$, both $\phi(c_1 \mathbf{z}) = c_1 \phi(\mathbf{z})$ and $\phi'(c_1 \mathbf{z}) = \phi'(\mathbf{z})$ require positive $1$-homogeneity of $\phi$ (satisfied by ReLU and leaky-ReLU off $0$, but not by smooth saturating activations such as $\tanh$).

#### Counterexample & Formal Repair

- **Counterexample (`ErrataCounterexamples.lean`)**: `exists_counterexample_periLNFFN_scaleW1_tanh` ($d = 3, k = 1, H = 1, d_{\mathrm{ff}} = 3, n = 2$, $\phi = \tanh$, $(c_1, c_2) = (2, 1)$).
- **Formal repair (`GradientStability.lean`)**: `matrixTransposeJacobian_periLNFFN_scaleW2` (unconditional invariance under $\mathbf{W}^{(2)} \mapsto c\,\mathbf{W}^{(2)}$ for any differentiable $\phi$) and `matrixTransposeJacobian_periLNFFN_scaleW12` / `matrixTransposeJacobian_periLNBlockStepScaled_scale` (joint $(c_1, c_2)$ invariance under `PosHomog₁ φ`).

## Source & Attribution

- **Title**: *Stability of Transformers under Layer Normalization*
- **Author(s)**: Kelvin Kan, Xingjian Li, Benjamin J. Zhang, Tuhin Sahai, Stanley Osher, Krishna Kumar, Markos A. Katsoulakis
- **Copyright**: Copyright © 2025 Kelvin Kan, Xingjian Li, Benjamin J. Zhang, Tuhin Sahai, Stanley Osher, Krishna Kumar, Markos A. Katsoulakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.09904 (`arXiv:2510.09904v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, intermediate lemmas, propositions, theorems, discrete-time optimal-control formulations, forward and backward stability bounds, Wasserstein uncertainty quantification, and distributionally robust optimization (DRO) generalization guarantees of Kelvin Kan, Xingjian Li, Benjamin J. Zhang, Tuhin Sahai, Stanley Osher, Krishna Kumar, and Markos A. Katsoulakis, *"Stability of Transformers under Layer Normalization"* (`arXiv:2510.09904v2`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**:
  - **Transformer architecture and normalization geometry** (Section 2 & Appendix C): column-wise LayerNorm and RMSNorm, scale invariance, multi-head scaled dot-product self-attention, positionwise feed-forward networks, Pre-LN and Peri-LN residual blocks and `Δt`-scaled rollouts, exact LayerNorm and RMSNorm ellipsoid characterizations (`lemma:ellipsoid`, `eq:Sigma_diag`, `eq:Sigma_diag_RMS`), and non-degenerate multi-layer witnesses.
  - **Discrete-time mean-field control and HJB optimality** (Sections 3.1–3.3 & Appendices E, F, H): discrete-time MFC dynamics, reduction to pointwise optimal control (`prop:pointwise`), Bellman dynamic programming and Weierstrass attainment (`prop:Bellman`), Fenchel–Legendre Hamiltonian, subdifferential optimality, Fenchel–Young equality, smooth and viscosity-sense discrete-time HJB equations (`eq:velocity_optimal`–`eq:HJB_generic_appendix`, `rem:visc_nonsmooth`), Pre-LN Hamiltonian blowup and control unboundedness (`thm:Pre-LN_illposed`), and Peri-LN closed-form Hamiltonian and unique optimal velocity (`eq:fjstar_Peri`–`eq:optimal_velocity_Peri`).
  - **Forward hidden-state moment growth** (Sections 3.2–3.3, Section 5, & Appendices G, I): repaired multiplicative exponential growth and unconditional additive bounds for both the simplified single-head RMSNorm Pre-LN rollout and the full multi-head Pre-LN Transformer rollout (`thm:PreLN_expo_growth`), linear entrywise mean-absolute-value and quadratic entrywise sample-variance bounds for Peri-LN (`thm:linear_growth_discrete`), quadratic data-distribution variance bounds (`thm:datawise_variance`), and `Δt`-scaled sharpenings.
  - **Wasserstein uncertainty quantification and DRO generalization** (Section 3.4, Section 5, & Appendix I): pairwise Peri-LN rollout sensitivity (`eq:datawise_sensitivity`), `p`-Wasserstein pushforward bounds on both the Frobenius matrix carrier (`p ≥ 1`) and the entrywise `ℓ_p` carrier `EntryLpMat p d n` (`p ≥ 2` and repaired `1 ≤ p ≤ 2`, `thm:uq`, `eq:forward_stable_improved`), Pre-LN `W_p` unboundedness, deterministic Kantorovich `W_1` DRO bounds (`eq:DRO_deter_bound`), dyadic multiscale compact-domain empirical `W_1` expectation rates (`3 ≤ n d`, `n d = 1`, `n d = 2`), McDiarmid sub-Gaussian concentration repairing `eq:sample_complexity`, and high-probability statistical DRO bounds (`main.tex:1341-1343`).
  - **Backward gradient propagation and sensitivity** (Section 4, Section 5, & Appendices C, D, J): transpose-Jacobian calculus, softmax Jacobian, repaired LayerNorm Jacobian (`prop:grad_LN`), multi-head self-attention token Jacobians (`prop:grad_attn`), chain-rule backpropagation products (`eq:backprop_grad`–`eq:gradient_product_appendix`), Pre-LN gradient explosion (`thm:gradient_explosion`), Peri-LN rescaling invariance (`thm:gradient_stability`), and compiling counterexamples for all statement discrepancies documented in `## Formalization Notes`.
- **Outside deductive theorem scope**: Empirical GPT-2 pretraining tables and validation plots in Section 6 (Tables 1–2 and Figure 1, `Figures/Moments.pdf`) and prose discussions in Section 7 and Appendices A–B contain no mathematical theorems or proofs.

## Module Map

- [`Papers/arxiv-2510.09904.lean`](Papers/arxiv_2510_09904/): root module re-exporting the entire formalization.
- [`Papers/arxiv-2510.09904/Architecture.lean`](Papers/arxiv_2510_09904/Architecture.lean): Transformer components, LayerNorm and RMSNorm, Pre-LN and Peri-LN (`Δt = 1` and `Δt`-scaled) rollouts, ellipsoid membership lemmas, and non-degenerate 2-layer Peri-LN witness.
- [`Papers/arxiv-2510.09904/ForwardGrowth.lean`](Papers/arxiv_2510_09904/ForwardGrowth.lean): Frobenius matrix bounds, repaired single-head RMSNorm Pre-LN growth bounds, Peri-LN entrywise moment bounds (`meanAbs`, `entryVar`), measurability/continuity, and data-wise variance bounds.
- [`Papers/arxiv-2510.09904/JacobianCalculus.lean`](Papers/arxiv_2510_09904/JacobianCalculus.lean): column-major matrix vectorization, transpose-Jacobian calculus, block-matrix algebra, softmax Jacobian, repaired LayerNorm Jacobian and `-1`-homogeneity, and multi-head self-attention token Jacobians.
- [`Papers/arxiv-2510.09904/Gradients.lean`](Papers/arxiv_2510_09904/Gradients.lean): FFN and Pre-LN/Peri-LN sublayer block-Jacobian decompositions and parameterized residual rollout backpropagation products.
- [`Papers/arxiv-2510.09904/GradientStability.lean`](Papers/arxiv_2510_09904/GradientStability.lean): Pre-LN activation-forced weight growth and sensitivity explosion, Peri-LN attention `(W^h, V^h)` and FFN `W^(2)` / `PosHomog₁` `(W^(1), W^(2))` sensitivity invariance (with non-degenerate `eps = 0` witnesses), and full-architecture Pre-LN additive and multiplicative growth bounds.
- [`Papers/arxiv-2510.09904/MeanFieldControl.lean`](Papers/arxiv_2510_09904/MeanFieldControl.lean): discrete-time MFC formulation, pointwise reduction (`prop:pointwise` and unconditional `pointwise_reduction_of_isMFCAdmissible`), Bellman dynamic programming and attainment (`prop:Bellman`), Hamiltonian HJB theorem, and viscosity sub/super-inequalities (`rem:visc_nonsmooth`).
- [`Papers/arxiv-2510.09904/PeriLNHamiltonian.lean`](Papers/arxiv_2510_09904/PeriLNHamiltonian.lean): Pre-LN zero-running-cost Hamiltonian blowup and unbounded optimal controls (`thm:Pre-LN_illposed`), Peri-LN shell vs. solid ellipsoid indicators (including layer-dependent parameter families), closed-form Hamiltonian, matrix factorization (`eq:fstar_Peri`), unique optimal velocity (`eq:fjstar_Peri`–`eq:optimal_velocity_Peri`), and non-degenerate Bellman-HJB optimal-velocity witness.
- [`Papers/arxiv-2510.09904/WassersteinStability.lean`](Papers/arxiv_2510_09904/WassersteinStability.lean): Peri-LN pairwise Frobenius sensitivity, `EntryLpMat p d n` and sharp Hölder norm equivalences, and Frobenius and entrywise `ℓ_p` `p`-Wasserstein pushforward bounds (`thm:uq`, `eq:forward_stable_improved`).
- [`Papers/arxiv-2510.09904/WassersteinDRO.lean`](Papers/arxiv_2510_09904/WassersteinDRO.lean): Pre-LN `W_p` pushforward unboundedness, deterministic `W_1` DRO bounds (`eq:DRO_deter_bound`) on Frobenius and `EntryLpMat 1`, non-degenerate `W_2` witness, and `p = 1` entrywise `ℓ_1` counterexamples.
- [`Papers/arxiv-2510.09904/EmpiricalWassersteinDRO.lean`](Papers/arxiv_2510_09904/EmpiricalWassersteinDRO.lean): partition Cauchy–Schwarz empirical `L¹` bound, dyadic hypercube multiscale partitions, and Fournier–Guillin compact-domain `W_1` expectation rates (`3 ≤ n d`, `n d = 1`, `n d = 2`).
- [`Papers/arxiv-2510.09904/StatisticalDRO.lean`](Papers/arxiv_2510_09904/StatisticalDRO.lean): McDiarmid concentration of `W_1(μ, μ̂_N)`, repaired high-probability sample complexity (`eq:sample_complexity`), statistical DRO generalization bounds (`main.tex:1341-1343`), and compact-domain unscaled-tail counterexample.
- [`Papers/arxiv-2510.09904/ErrataCounterexamples.lean`](Papers/arxiv_2510_09904/ErrataCounterexamples.lean): compiling genuine-carrier counterexamples for the LayerNorm Jacobian centering term, Pre-LN small-input multiplicative bound, equality-shell indicator non-convexity and HJB failure, and Peri-LN FFN `W^(1)` rescaling under `Real.tanh`.
- `## Formalization Notes`: formalization notes and statement discrepancies in `arXiv:2510.09904v2`.

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2510_09904`.

| Paper item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Transformer blocks, Pre-LN, Peri-LN, `Δt` scaling (`eq:self-attention`–`eq:Peri-LN`, Sec. 5) | `layerNormAffineMat`, `AttnHead`, `MultiHeadAttn`, `MatrixFFN`, `PreLNBlock`, `PeriLNBlock`, `selfAttnMat`, `ffnMat`, `preLNRollout`, `preLNRolloutScaled`, `periLNRollout`, `periLNRolloutScaled` |
| Lemma 1 (`lemma:ellipsoid`, App. C `eq:Sigma_diag`): LayerNorm ellipsoid | `ellipsoid_mem_of_layerNorm`, `closedEllipsoid_mem_of_layerNorm_reg` |
| Appendix C Lemma (`eq:Sigma_diag_RMS`): RMSNorm ellipsoid | `rmsNormVec`, `rmsNormMat`, `ellipsoid_mem_of_rmsNorm` |
| Appendix C Lemma (`prop:grad_LN`): LayerNorm Jacobian & `-1`-homogeneity | `layerNormJac`, `hasFDerivAt_layerNorm`, `transposeJacobian_layerNorm_zero`, `transposeJacobian_layerNorm_zero_smul`, `exists_counterexample_prop_grad_LN` |
| Appendix D Proposition (`prop:grad_attn`, `eq:grad_attn`): self-attention Jacobian | `attnHeadColJac`, `attnColJac`, `hasFDerivAt_selfAttnMat_col`, `transposeJacobian_selfAttnMat_col`, `attnColJac_smul_V`, `attnColJac_smul_W` |
| Appendix E.1 Proposition (`prop:pointwise`, `eq:pointwise_reduce`): pointwise MFC reduction | `pointwise_reduction_lintegral`, `pointwise_reduction_lintegral_all`, `pointwise_reduction_bochner`, `pointwise_reduction_of_isMFCAdmissible` |
| Appendix E.3 Proposition (`prop:Bellman`, `eq:value_function_recursive`): Bellman recursion & attainment | `IsMFCAdmissible`, `prop_bellman`, `valueFun_bellman_eq`, `valueFun_bellman_exists_min`, `exists_optimal_policy` |
| Appendix E.4 Theorem & Remark (`eq:velocity_optimal`–`eq:HJB_generic_appendix`, `rem:visc_nonsmooth`) | `mfcHamiltonian`, `hamiltonian_hjb_of_isMinOn`, `valueFun_hamiltonian_hjb`, `valueFun_hamiltonian_hjb_visc_le`, `valueFun_hamiltonian_hjb_visc_ge`, `valueFun_hamiltonian_hjb_visc_touch_above` |
| Theorem 2 (`thm:Pre-LN_illposed`, Sec. 3.2 & App. F): Pre-LN optimal control unboundedness | `mfcHamiltonian_zero_eq_top`, `preLNAttn_unbounded`, `preLNFFN_unbounded`, `preLN_optimal_control_unbounded`, `preLN_optimal_control_unbounded_min` |
| Theorem 3 (`thm:PreLN_expo_growth`, Sec. 3.2 & App. G): Pre-LN exponential & additive growth | `preLNRMS1HRollout_frobenius_le`, `preLNRMS1HRollout_meanAbs_le`, `preLNRMS1HRollout_meanAbs_le_add`, `preLNRolloutScaled_frobenius_le_exp`, `preLNRollout_meanAbs_le_exp`, `exists_counterexample_preLN_expo_growth_rms`, `exists_counterexample_preLN_expo_growth_full` |
| Section 3.3 & Appendix H (`eq:Peri_LN_Hamiltonian`, `eq:fjstar_Peri`–`eq:optimal_velocity_Peri`): Peri-LN Hamiltonian & unique optimal velocity | `closedPeriIndicator_isMFCAdmissible`, `closedPeriIndicatorFamily_isMFCAdmissible`, `periIndicatorFamily_bellman`, `periOptMatrix`, `periOptMatrix_eq_matrix_mul`, `mfcHamiltonian_periIndicator_eq`, `periOptMatrix_unique`, `peri_bellman_optimal_velocity`, `exists_nondegenerate_peri_bellman_optimal_velocity`, `exists_counterexample_periIndicator_hjb` |
| Theorem 4 (`thm:linear_growth_discrete`, Sec. 3.3, Sec. 5, App. I): Peri-LN entrywise `meanAbs` and `entryVar` growth | `periLNRolloutScaled_meanAbs_le`, `periLNRolloutScaled_entryVar_le`, `periLNRollout_meanAbs_le`, `periLNRollout_entryVar_le` |
| Theorem 5 (`thm:datawise_variance`, Sec. 3.3, Sec. 5, App. I): Peri-LN data-wise variance growth | `periLNRolloutScaled_datawise_variance_le`, `periLNRollout_datawise_variance_le` |
| Theorem 6 (`thm:uq`, `eq:forward_stable_improved`, Sec. 3.4, Sec. 5, App. I): `p`-Wasserstein stability & Pre-LN unboundedness | `periLNRolloutScaled_wassersteinEDist_frobenius_le_paper`, `periLNRolloutEntryLp_wassersteinEDist_le_paper_of_two_le`, `periLNRolloutEntryLp_wassersteinEDist_le_paper_of_le_two`, `exists_preLN_wasserstein_unbounded`, `exists_counterexample_uq_entryLp_one` |
| Appendix I (`eq:DRO_deter_bound`, `eq:sample_complexity`, `main.tex:1341-1343`): deterministic & statistical `W_1` DRO bounds | `periLNRolloutScaled_dro_frobenius_le`, `periLNRolloutEntryLp_dro_one_le`, `exists_integral_wassersteinEDist_empirical_le_of_three_le`, `exists_sample_complexity_wassersteinEDist_one`, `exists_high_prob_dro_generalization_periLNRolloutScaled`, `exists_counterexample_dro_entryLp_one`, `exists_counterexample_sample_complexity_unscaled_tail` |
| Section 4, Section 5, & Appendix J (`eq:backprop_grad`–`eq:gradient_product_appendix`): backpropagation product | `backpropProduct`, `gradVec_genRollout`, `gradVec_preLNRolloutScaled`, `gradVec_periLNRolloutScaled` |
| Proposition 7 (`thm:gradient_explosion`, Sec. 4 & App. J): Pre-LN sensitivity explosion | `matrixTransposeJacobian_preLNAttn_scaleAttnW`, `matrixTransposeJacobian_preLNFFN_scaleFFNW2`, `exists_head_norm_mul_ge_of_preLNAttn_ge`, `exists_ffn_weight_norm_ge_of_preLNFFN_ge`, `exists_preLN_sensitivity_ge` |
| Proposition 8 (`thm:gradient_stability`, Sec. 4 & App. J): Peri-LN sensitivity invariance | `matrixTransposeJacobian_periLNAttn_scaleWV`, `matrixTransposeJacobian_periLNFFN_scaleW2`, `matrixTransposeJacobian_periLNFFN_scaleW12`, `matrixTransposeJacobian_periLNBlockStepScaled_scaleWV_W2`, `matrixTransposeJacobian_periLNBlockStepScaled_scale`, `exists_nondegenerate_periLN_sensitivity_invariance`, `exists_counterexample_periLNFFN_scaleW1_tanh` |
