# Formalization of *An Augmented Backward-Corrected Projector Splitting Integrator for Dynamical Low-Rank Training* (`arXiv:2502.03006`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, integrators, robustness bounds, descent properties, and convergence theorems in `Augmented_backward_corr_PSI.tex` (paired with `ex_shared.tex`).

## Source & Attribution

- **Title**: *An Augmented Backward-Corrected Projector Splitting Integrator for Dynamical Low-Rank Training*
- **Author(s)**: Jonas Kusch, Steffen Schotthöfer, Alexandra Walter
- **Copyright**: Copyright © 2025 Jonas Kusch, Steffen Schotthöfer, Alexandra Walter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.03006 (`arXiv:2502.03006v1`); DOI: https://doi.org/10.1137/25m1730673; SIAM Journal on Mathematics of Data Science
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical Scope & Errata Repairs**: All formal mathematical definitions, continuous and discrete integrators, lemmas, remarks, theorems, and appendices from Sections 2–5 and Appendix A are formalized in `namespace Papers.arxiv_2502_03006`. Three statement discrepancies in the compiled LaTeX source (the inner-product sign in Lemma 5.5, the local `ϑ / h` and unamplified global bound in Theorem 5.4, and the constant-batch variance obstruction and truncation Lipschitz constant in Theorem 5.7) are explicitly refuted by concrete rank-1 counterexamples in `Errata.lean` and `ErrataConvergence.lean` and proved in their repaired forms in `ABCPSIRobustnessAndDescent.lean` and `Convergence.lean`; see [Formalization Notes](#formalization-notes).
- **Single-Layer Formulation & Empirical Experiments**: Following Section 2.1 (`Augmented_backward_corr_PSI.tex:109–116`) and Section 5 (`Augmented_backward_corr_PSI.tex:312`), the analytical integrator and convergence results are formalized for matrix-valued weights `Matrix (Fin m) (Fin n) ℝ` equipped with the Frobenius inner product and norm, while `FeedForwardNet` in `Defs.lean` also captures multi-layer feed-forward networks and exact mini-batch expectation identities. Section 6 (`Numerical Experiments`, MNIST and Vision Transformer fine-tuning tables and Figure `Visualization_Graph_8.png`) is strictly empirical and is not formalized.

## Module Architecture

### Paper Modules (`Papers/arxiv-2502.03006`)

- [`Papers/arxiv_2502_03006.lean`](Papers/arxiv_2502_03006/) (`Papers.arxiv_2502_03006`): Umbrella module re-exporting all six submodules below.
- [`Defs.lean`](Papers/arxiv_2502_03006/Defs.lean): Neural networks (`FeedForwardNet`), empirical/mini-batch losses and gradients (`fullDatasetLoss`, `miniBatchLoss`, `fullDatasetGrad`, `miniBatchGrad`), SGD (`sgdStep`) and gradient flow (`gradFlow`), low-rank manifold and Frobenius tangent-space projection (`lowRankManifold`, `basisProj`, `factoredTangentProj`, variational optimality), continuous BUG/PSI/bc-PSI/abc-PSI step relations (`IsBUGStep`, `IsPSIStep`, `IsBCPSIStep`, `IsContABCPSIStep`), orthonormal range augmentation (`IsOrthoAugmentation`, `canonicalOrthoAug`), matrix chain-rule lemmas, discrete Algorithm 1 (`ABCPSIState`, `abcPSIStep`, `abcPSIIter`), and Section 5.1 tangent-residual characterizations.
- [`PSIDescentAndBCPSI.lean`](Papers/arxiv_2502_03006/PSIDescentAndBCPSI.lean): Section 5.2 original PSI substep loss identities and bound (Lemma 5.1) plus strict loss-increase criterion and explicit rank-1 counterexample witness (Remark 1); Section 5.3 PSI–bc-PSI error bridge, existence, substep deviation bounds, and singular-value-independent local/global error bounds (Theorem 5.2); and Section 5.4 bc-PSI loss evaluation (Lemma 5.3).
- [`ABCPSIRobustnessAndDescent.lean`](Papers/arxiv_2502_03006/ABCPSIRobustnessAndDescent.lean): Section 5.5 augmented projector absorption and right-basis asymmetry witness (Remark 2), existence of continuous abc-PSI steps and repaired local/horizon-uniform global robustness bounds (Theorem 5.4); Section 5.6 / Appendix A repaired quadratic smoothness bound (Lemma 5.5); and discrete pre-truncation loss descent for Algorithm 1 (Theorem 5.6).
- [`Convergence.lean`](Papers/arxiv_2502_03006/Convergence.lean): Bounded-gradient Lipschitz loss estimate (`abs_loss_sub_le_norm_mul_of_norm_grad_le`), deterministic convergence (`liminf_norm_lowRankTangentProj_grad_sq_eq_zero_det`), fixed-loss stochastic truncation convergence (`liminf_integral_norm_lowRankTangentProj_grad_sq_eq_zero`), vanishing-error stochastic and empirical full-dataset mini-batch convergence (repaired Theorem 5.7), and a concrete `2 × 2` rank-1 cosine-loss non-vacuity witness (`exists_intended_domain_convergence_witness`).
- [`Errata.lean`](Papers/arxiv_2502_03006/Errata.lean): Concrete, rank-1 standard-Lean-axioms counterexamples under all standing assumptions refuting the unfixed formulations of Lemma 5.5 and Theorem 5.4, together with `nonvacuous_repaired_bounds_on_errata_witnesses`.
- [`ErrataConvergence.lean`](Papers/arxiv_2502_03006/ErrataConvergence.lean): Concrete, rank-1 standard-Lean-axioms counterexamples under all standing assumptions (including `τ > 0`) refuting the literal constant-batch stochastic convergence and truncation Lipschitz coefficient claims in Theorem 5.7.
- [Formalization Notes](#formalization-notes): Detailed log of source statement discrepancies, counterexample declarations, repairs, and minor typographical notes.

### Supporting Upstream & `PaperLib` Modules

- `PaperLib.NumericalAnalysis.TimeIntegration.LadyWindermere`: Exact-flow Lady Windermere's fan error propagation (`NumericalAnalysis.norm_sub_flowOfLipschitz_le_horizon`, `gronwallEnvelope` bounds, and constant-drift sharpness counterexamples).
- `PaperLib.NumericalAnalysis.TimeIntegration.ProjectorSplitting`: Lubich–Oseledets PSI step relation (`NumericalAnalysis.IsProjectorSplittingStep`), Kieri–Lubich–Walach curvature-independent local and global error bounds, unconditional existence, and `2 × 2` sharpness witnesses.
- `PaperLib.Optimization.FirstOrder.TelescopicStationarity`: Perturbed Robbins–Monro telescopic descent and deterministic / Bochner-integral `liminf = 0` stationarity convergence (`Optimization.liminf_eq_zero_of_perturbed_descent`, `Optimization.liminf_integral_eq_zero_of_ae_perturbed_descent`).
- Reused shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`: Frobenius matrix inner product and norm (`Matrix (Fin m) (Fin n) ℝ`), `Matrix.lowRankTangentProj` and `Matrix.IsOrthonormalCols` (`PaperLib.Analysis.Matrix.LowRankTangent`), `Matrix.canonicalThinSVD` (`PaperLib.Analysis.Matrix.CompactSVD`), `TauCeti.HasLipschitzGrad` (`PaperLib.Optimization.FirstOrder.Smoothness`), `ProbabilityTheory.IsRobbinsMonroStepSize` (`PaperLib.Probability.StochasticApproximation.StepSize`), and `TauCeti.flowOfLipschitz` (`TauCeti.Dynamics.Flow.OfLipschitz`).

## Source-to-Lean Correspondence

| Paper Item | Compiled TeX Reference | Lean Declaration(s) |
| :--- | :--- | :--- |
| Feed-forward neural networks | Sec. 2.1 (`Augmented_backward_corr_PSI.tex:75–85`) | `FeedForwardNet`, `FeedForwardNet.ofWeights`, `FeedForwardNet.evalLayer`, `FeedForwardNet.eval` |
| Empirical & mini-batch loss/gradient | Sec. 2.1 (`91–107`) | `fullDatasetLoss`, `miniBatchLoss`, `fullDatasetGrad`, `miniBatchGrad`, `mean_miniBatchLoss_eq_fullDatasetLoss`, `mean_miniBatchGrad_eq_fullDatasetGrad` |
| SGD & continuous gradient flow | Sec. 2.1 (`100–116`, Eq. (2.1)) | `sgdStep`, `lipschitzWith_neg_grad`, `gradFlow`, `hasDerivAt_gradFlow` |
| Rank-$r$ manifold, tangent projector, submanifolds | Sec. 2.2 (`121–141`, Eq. (2.2)) | `lowRankManifold`, `basisProj`, `factoredTangentProj`, `lowRankTangentProj_factored_of_isUnit`, `norm_sub_lowRankTangentProj_le`, `submanifoldK`, `submanifoldS`, `submanifoldL` |
| Continuous BUG, PSI, bc-PSI integrators | Sec. 3 (`156–203`, Eqs. (3.1)–(3.3)) | `IsBUGStep`, `IsPSIStep`, `IsBCPSIStep`, `exists_bcPSIStep`, `exists_psiStep_of_bcPSIStep` |
| Augmentation, continuous abc-PSI & SVD truncation | Sec. 4 (`218–258`, Eq. (4.1)) | `IsOrthoAugmentation`, `hcatCols`, `canonicalOrthoAug`, `isOrthoAugmentation_canonicalOrthoAug`, `IsContABCPSIStep`, `exists_contABCPSIStep`, `svdTruncRank` |
| Chain rules & discrete Algorithm 1 | Sec. 4.1 (`263–306`, Algorithm 1) | `hasFDerivAt_comp_right_transpose`, `hasFDerivAt_comp_left_transpose`, `abcEulerKStep`, `abcInitL`, `abcEulerLStep`, `ABCPSIState`, `abcPSIStep`, `abcPSIIter`, `abcPSIStep_preTrunc_eq`, `norm_abcPSIStep_trunc_le` |
| Standing Assumptions (A1)–(A4) & tangent residual | Sec. 5.1 (`321–330`) & `Defs` | Explicit hypotheses + `norm_sub_lowRankTangentProj_le_iff_exists_decomp`, `norm_compl_basisProj_mul_le_of_rank_residual` |
| **Lemma 5.1** (Loss evaluation of PSI) | Sec. 5.2 (`337–402`) | `psiStep_kStep_loss_sub_eq`, `psiStep_sStep_loss_sub_eq`, `psiStep_lStep_loss_sub_eq`, `psiStep_loss_sub_eq_integrals`, `psiStep_loss_le` |
| **Remark 1** (PSI loss increase & witness) | Sec. 5.2 (`404–412`) | `psiStep_loss_le_of_integrals_le`, `psiStep_loss_lt_of_integrals_lt`, `exists_psiStep_loss_increase_witness` |
| **Theorem 5.2** (Robust error bound of bc-PSI) | Sec. 5.3 (`419–498`) | `isPSIStep_iff_isProjectorSplittingStep_neg`, `norm_psiStep_S_sub_bcPSI_le_sharp`, `norm_psiStep_S_sub_bcPSI_le`, `norm_psiStep_L_sub_bcPSI_le_sharp`, `norm_psiStep_L_sub_bcPSI_le`, `norm_bcPSIStep_sub_gradFlow_le`, `norm_bcPSIStep_sub_gradFlow_le_horizon`, `norm_bcPSIStep_traj_sub_gradFlow_le_horizon`, `exists_intended_domain_bcPSIStep_witness` |
| **Lemma 5.3** (Loss evaluation of bc-PSI) | Sec. 5.4 (`502–526`) | `bcPSIStep_lStep_loss_le`, `bcPSIStep_loss_le` |
| **Remark 2** (Augmented projector absorption) | Sec. 5.5 (`538–559`) | `basisProj_aug_mul_self`, `basisProj_aug_mul_prev`, `one_sub_basisProj_aug_mul_self`, `one_sub_basisProj_aug_mul_next`, `one_sub_basisProj_aug_mul_prev_core`, `basisProj_sub_one_aug_mul_prev_core`, `one_sub_basisProj_aug_mul_eval`, `basisProj_sub_one_aug_mul_eval`, `exists_not_one_sub_basisProj_right_mul_initL` |
| **Theorem 5.4** (Robust error bound of abc-PSI; repaired) | Sec. 5.5 (`563–660`) | `norm_preTrunc_abcPSIStep_sub_gradFlow_le`, `norm_abcPSIStep_sub_gradFlow_le`, `norm_abcPSIStep_traj_sub_gradFlow_le_horizon` (counterexamples in `Errata.lean`) |
| **Lemma 5.5** & **Appendix A** (Smoothness bound; repaired) | Sec. 5.6 (`672–678`) & App. A (`937–968`) | `loss_le_add_inner_add_half_mul_norm_sq` (counterexamples in `Errata.lean`) |
| **Theorem 5.6** (Loss descent of abc-PSI) | Sec. 5.6 (`683–717`) | `loss_abcPSIStep_preTrunc_le`, `loss_abcPSIStep_preTrunc_le_eval` |
| **Theorem 5.7** (Convergence of abc-PSI; repaired) | Sec. 5.7 (`723–778`) | `abs_loss_sub_le_norm_mul_of_norm_grad_le`, `liminf_norm_lowRankTangentProj_grad_sq_eq_zero_det`, `liminf_integral_norm_lowRankTangentProj_grad_sq_eq_zero`, `liminf_integral_norm_lowRankTangentProj_stochasticGrad_sq_eq_zero`, `liminf_integral_norm_lowRankTangentProj_fullDatasetGrad_sq_eq_zero`, `exists_intended_domain_convergence_witness` (counterexamples in `ErrataConvergence.lean`) |
| Section 6 (MNIST / ViT numerical benchmarks) | Sec. 6 (`780–920`, Tables `tab:vit_lr01`, `tab:vit_lr001`, `tab_vit`, Fig. `Visualization_Graph_8.png`) | Empirical benchmark experiments; not formalized |

## Formalization Notes

### Formalization Errata and Statement Notes (`arXiv:2502.03006`)

This document records mathematical statement discrepancies and minor typographical notes identified while formalizing Jonas Kusch, Steffen Schotthöfer, and Alexandra Walter, *"An Augmented Backward-Corrected Projector Splitting Integrator for Dynamical Low-Rank Training"* (`arXiv:2502.03006`, DOI `10.1137/25m1730673`, `Augmented_backward_corr_PSI.tex`).

Every substantive discrepancy below is demonstrated under **all** standing paper assumptions (Assumptions A1–A4 and positive Algorithm 1 tolerance `τ > 0`) by a formal counterexample theorem in [`Errata.lean`](Papers/arxiv_2502_03006/Errata.lean) or [`ErrataConvergence.lean`](Papers/arxiv_2502_03006/ErrataConvergence.lean) proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), paired with the corresponding repaired theorem in [`ABCPSIRobustnessAndDescent.lean`](Papers/arxiv_2502_03006/ABCPSIRobustnessAndDescent.lean) or [`Convergence.lean`](Papers/arxiv_2502_03006/Convergence.lean).

---

### 1. Substantive Statement Discrepancies (Counterexamples & Repairs)

### 1.1 Lemma 5.5 and Appendix A: Inner-Product Sign
- **Source location**: `Augmented_backward_corr_PSI.tex:672–677` (Lemma 5.5) and `Augmented_backward_corr_PSI.tex:947–966` (Appendix A).
- **Discrepancy**: Both Lemma 5.5 and the conclusion of Appendix A write
  $$\ell(Z_1) \le \ell(Z_2) - \langle \nabla \ell(Z_2), Z_1 - Z_2 \rangle + \frac{c_l}{2} \|Z_1 - Z_2\|^2,$$
  carrying a negated inner-product term `- ⟪∇ℓ(Z₂), Z₁ - Z₂⟫` (propagated from an extraneous minus sign in Eq. (A.1) at line 948, whereas lines 942 and 947 write $+\frac{d}{dt}\ell(Z_2 + t(Z_1 - Z_2))$ and lines 523 and 712 subsequently use the positive sign `+` in Lemma 5.3 and Theorem 5.6).
- **Formal counterexample**: `Papers.arxiv_2502_03006.exists_not_lemma57_signed_ineq` and `Papers.arxiv_2502_03006.not_lemma57_signed_ineq` (`Errata.lean`), using a nonnegative $1$-Lipschitz-gradient sinusoidal loss on `Matrix (Fin 2) (Fin 2) ℝ` with `‖g W‖ ≤ 1`.
- **Repaired formalization**: `Papers.arxiv_2502_03006.loss_le_add_inner_add_half_mul_norm_sq` (`ABCPSIRobustnessAndDescent.lean`), proving `ℓ Z₁ ≤ ℓ Z₂ + ⟪g Z₂, Z₁ - Z₂⟫ + (c_l / 2) * ‖Z₁ - Z₂‖ ^ 2` (matching `TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq`).

### 1.2 Theorem 5.4: Local Truncation Term `ϑ / h` and Unamplified Global Bound
- **Source location**: `Augmented_backward_corr_PSI.tex:657` (one-step post-truncation bound) and `Augmented_backward_corr_PSI.tex:566–570` (global bound).
- **Discrepancies**:
  1. **Local bound (`Augmented_backward_corr_PSI.tex:657`)**: Writes $\|Y_1 - W(t_1)\| \le \|\widehat Y_1 - W(t_1)\| + \|\widehat Y_1 - Y_1\| \le h\epsilon + 3 c_l B h^2 + \vartheta / h$, dividing the one-step truncation defect `ϑ` by `h` instead of keeping `ϑ`. For $h > 1$ (e.g., $h = 2, \vartheta = 1$ with $g \equiv 0$), $\vartheta / h = 1/2 < 1 = \|Y_1 - W(t_1)\|$.
  2. **Global bound (`Augmented_backward_corr_PSI.tex:568`)**: Writes $\|Y(t_n) - W(t_n)\| \le \epsilon + c_1 h + c_2 \delta + \vartheta / h$ with constants $c_1, c_2$ independent of singular values, omitting the time-horizon Grönwall amplification factor $\psi_{c_l}(T)$ multiplying both $\epsilon$ and $\vartheta / h$ (where $\psi_\Lambda(T) = (\exp(\Lambda T) - 1) / \Lambda$ for $\Lambda > 0$ and $\psi_0(T) = T$). Over any horizon $T > 1$ (even when $c_l = 1$ with constant normal vector field or when $g \equiv 0$), local defects accumulate across steps so unamplified $1 \cdot \epsilon$ and $1 \cdot (\vartheta / h)$ cannot hold uniformly in $\epsilon, \delta, \vartheta, h$ for any fixed $c_l, B > 0, T > 1$.
- **Formal counterexamples**:
  - Local `ϑ / h` discrepancy: `Papers.arxiv_2502_03006.exists_not_theorem56_local_div_h` and `Papers.arxiv_2502_03006.not_theorem56_local_div_h` (`Errata.lean`, with `r_hat = 2 * r = 2` and rank-1 `Y₁`).
  - Global `ε` and `ϑ / h` amplification obstructions: `Papers.arxiv_2502_03006.not_theorem56_global_unamplified_eps`, `Papers.arxiv_2502_03006.not_theorem56_global_unamplified_theta_div_h`, and `Papers.arxiv_2502_03006.not_theorem56_global_unamplified` (`Errata.lean`, with `c_l, B, T` outside `¬ ∃ c₁ c₂`, `r_hat = 2`, `0 ≤ ℓ`, and rank-1 iterates), together with `nonvacuous_repaired_bounds_on_errata_witnesses`.
- **Repaired formalization**: `Papers.arxiv_2502_03006.norm_abcPSIStep_sub_gradFlow_le` proves the local bound `h * ε + 3 * c_l * B * h ^ 2 + ϑ`, and `Papers.arxiv_2502_03006.norm_abcPSIStep_traj_sub_gradFlow_le_horizon` (`ABCPSIRobustnessAndDescent.lean`) combines it with `NumericalAnalysis.norm_sub_flowOfLipschitz_le_horizon` to prove
  $$\|Y(t_n) - W(t_n)\| \le \bigl(3 c_l B\,\psi_{c_l}(T)\bigr) h + \psi_{c_l}(T)\,\epsilon + e^{c_l T} \delta + \psi_{c_l}(T)\,\frac{\vartheta}{h}.$$

### 1.3 Theorem 5.7 (Section 5.7): Constant-Batch Stochastic Gradient Variance, Augmentation Correlation Bias, and Truncation Lipschitz Constant
- **Source location**: `Augmented_backward_corr_PSI.tex:723–778` (and Section 2.1 mini-batching `91–107`).
- **Discrepancies**:
  1. **Constant-batch stochastic variance obstruction (`Augmented_backward_corr_PSI.tex:723–734`)**: Theorem 5.7 assumes Robbins–Monro step sizes $\sum h_t = \infty, \sum h_t^2 < \infty$ and $\sum_{t=1}^T \mathbb{E}[\|Y_t - \widehat Y_t\|] \le D < \infty$, and asserts $\liminf_{T\to\infty} \mathbb{E}[\|P(Y_T)\nabla\ell(Y_T)\|^2] = 0$ for the stochastic gradient $\nabla\ell$ without requiring the stochastic gradient variance or mini-batch gradient error to vanish (e.g., deterministic gradient or growing batch size $b_t \to \infty$). Under constant i.i.d. batch size $b = 1 \ll s$ (even with $\tau_t = 1/2 > 0$, full-dataset gradient identically zero, and zero truncation error on the rank-1 trajectory), $\|P(Y_t)\nabla\ell_{\xi_t}(Y_t)\|^2$ does not vanish in expectation.
  2. **Augmentation projector correlation bias (`Augmented_backward_corr_PSI.tex:737–747`)**: Even when analyzing the full-dataset loss $\mathcal{L}$, using the same mini-batch sample $\xi$ both to form the augmented basis $\widehat U_1(\xi)$ and to step along $P_{\widehat U_1(\xi)} \nabla\ell_\xi(Y_0)$ correlates the projector with $\nabla\ell_\xi(Y_0)$, so $\mathbb{E}_\xi[\langle \nabla\mathcal{L}(Y_0), P_{\widehat U_1(\xi)}\nabla\ell_\xi(Y_0)\rangle]$ need not equal $\mathbb{E}_\xi[\|P_{\widehat U_1(\xi)}\nabla\ell_\xi(Y_0)\|^2]$ and can even be strictly negative, increasing expected full-dataset loss in one pre-truncation step for every $\tau > 0$.
  3. **Truncation Lipschitz constant (`Augmented_backward_corr_PSI.tex:745, 750, 756–757, 772`)**: Bounds $|\ell(Y_t) - \ell(\widehat Y_t)|$ by $c_l \|Y_t - \widehat Y_t\|$ using the gradient Lipschitz constant $c_l$ from Assumption A2 rather than the gradient norm bound $B$ from Assumption A3.
- **Formal counterexamples**:
  - Constant i.i.d. batch $b = 1$ counterexample (`τ k = 1 / 2 > 0`) with $\frac{7}{8} \le \mathbb{E}[\|P(Y_t)\nabla\ell_{\xi_t}(Y_t)\|^2]$ for every $t$: `Papers.arxiv_2502_03006.not_theorem59_iid_constant_batch` (`ErrataConvergence.lean`).
  - Correlation bias witness with $\mathbb{E}_\xi[\langle \nabla\mathcal{L}(Y_0), P_{\widehat U_1(\xi)}\nabla\ell_\xi(Y_0)\rangle] = -599/4 < 0$ and $\mathcal{L}(Y_0) < \mathbb{E}_\xi[\mathcal{L}(\widehat Y_1(\xi))]$ for every $\tau > 0$: `Papers.arxiv_2502_03006.exists_neg_expected_inner_fullGrad_augProj_miniBatchGrad` (`ErrataConvergence.lean`).
  - Truncation Lipschitz counterexample with $c_l = 1/100, B = 1$: `Papers.arxiv_2502_03006.exists_not_theorem59_truncation_lip_coeff` and `Papers.arxiv_2502_03006.not_theorem59_truncation_lip_coeff` (`ErrataConvergence.lean`).
- **Repaired formalization (`Convergence.lean`)**:
  - `abs_loss_sub_le_norm_mul_of_norm_grad_le` and `loss_sub_le_norm_mul_of_norm_grad_le` prove $|\ell(Z_1) - \ell(Z_2)| \le B \|Z_1 - Z_2\|$ under `TauCeti.HasLipschitzGrad c_l ℓ g` and `∀ W, ‖g W‖ ≤ B`.
  - `liminf_norm_lowRankTangentProj_grad_sq_eq_zero_det` proves deterministic convergence ($\liminf_{t\to\infty} \|P(Y_t)g(Y_t)\|^2 = 0$).
  - `liminf_integral_norm_lowRankTangentProj_grad_sq_eq_zero` proves fixed-loss stochastic truncation convergence.
  - `liminf_integral_norm_lowRankTangentProj_stochasticGrad_sq_eq_zero` and `liminf_integral_norm_lowRankTangentProj_fullDatasetGrad_sq_eq_zero` prove expected Riemannian stationarity of the full-dataset gradient when cumulative expected truncation errors and $h_t$-weighted expected mini-batch gradient deviations are uniformly bounded.

---

### 2. Minor Typographical & Proof-Presentation Notes

These minor slips do not invalidate the corresponding theorem statements and are handled directly in the Lean formalization:

- **Section 3.3, Eq. (3.4) (`Augmented_backward_corr_PSI.tex:208–210`)**: Previews Lemma 5.3 without the quadratic term $+\frac{c_l}{2}\|(I - U_1 U_1^\top) Y_0\|^2$ and writes $c_1, c_2 > 0$; formalized faithfully with the full quadratic bound of Lemma 5.3 (`bcPSIStep_loss_le`).
- **Section 4 & Algorithm 1 (`Augmented_backward_corr_PSI.tex:222, 241–257, 268, 271, 293–303`)**: Minor matrix dimension labels write $n \times 2r$ / $n \times r_1$ instead of $m \times 2r$ / $m \times r_1$, lines 252–254 write $\widehat U_1 Q_{[1,\dots,r_1]}^\top$ and $\widehat P_{[1,\dots,r_1]}$, and line 297 omits the transpose on $L_k$ in $\nabla_L \ell(\widehat U_{k+1} L_k^\top)$. Also note that line 271 writes $\mathrm{ortho}([K_0, K(t_1)])$ whereas line 219 writes $\mathrm{ortho}([U_0, K(t_1)])$ and Algorithm 1 line 293 writes $\texttt{QR\_decomposition}([K_k \mid K_{k+1}])$; for continuous `IsContABCPSIStep` we use `IsOrthoAugmentation U₀ (K (t₀ + h)) U_hat` and for discrete `abcPSIStep` we use `canonicalOrthoAug st.K K₁`, so the absorption `(1 - basisProj U_hat) * st.K = 0` holds regardless of whether $S_0$ is invertible.
- **Section 5.3, Theorem 5.2 (`Augmented_backward_corr_PSI.tex:462, 469, 474, 479, 489–491`)**:
  - Lines 462 and 474 write $+ U_1 U_1^\top \Delta V_0 V_0^\top$ and $+ U_1^\top \Delta V_0$ instead of `-`, and line 469 writes $+ U_1 \dot{\widetilde S}(s) V_0^\top$ inside the norm with $\int_{t_0}^t$ instead of $\int_t^{t_1}$.
  - Lines 479 and 489 state upper bounds with coefficients $2 c_l B h^2$ (sharp value $c_l B h^2$) and $3 c_l B h^2 + 2 c_l^2 B h^3$ (sharp value $2 c_l B h^2 + c_l^2 B h^3$), and line 491 omits $c_l^2 B h^3$ when summarizing $c_1 h^2 + c_2 h \epsilon$ (valid for $h \le T$). Both sharp and paper-stated constant forms (plus the $h \le T$ horizon form) are proved in `PSIDescentAndBCPSI.lean`.
- **Section 5.5, Proof of Theorem 5.4 (`Augmented_backward_corr_PSI.tex:583, 597, 642, 659`)**: Line 583 writes $\widehat U_1 L_0^\top = W(t_0)$ (for $Y_0 = W(t_0)$), line 597 writes $\int_{s_0}^s$ instead of $\int_{t_0}^t$ and omits the transpose on $L(s)$, line 642 writes $Y_0^\top$ for $Y_0$, and line 659 writes $\|\widehat Y_1 - W(t_1)\|$ instead of $\|Y(t_n) - W(t_n)\|$.
- **Section 5.6, Theorem 5.6 (`Augmented_backward_corr_PSI.tex:684, 715`)**: Line 684 references continuous Eq. (3.3) alongside discrete Algorithm 1 (proved in `loss_abcPSIStep_preTrunc_le` for discrete Algorithm 1), and line 715 has a hat typo on $\|\widehat P_{\widehat U_1} \nabla\ell(Y_0)\|^2$.
- **Appendix A (`Augmented_backward_corr_PSI.tex:959`)**: Minor symbol typo $Y$ for $Z_1$.
- **Section 6, Tables 1–2 (`Augmented_backward_corr_PSI.tex:793, 816, 832–834`)**: Captions read `backward-corrected PSI (abc-PSI)` instead of `(bc-PSI)` (empirical section).
