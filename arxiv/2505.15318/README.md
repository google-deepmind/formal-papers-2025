# Linear Convergence of Plug-and-Play Algorithms with Kernel Denoisers (`arXiv:2505.15318v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in *Linear Convergence of Plug-and-Play Algorithms with Kernel Denoisers* by Arghya Sinha, Bhartendu Kumar, Chirayu D. Athalye, and Kunal N. Chaudhury (`arXiv:2505.15318v1`).

## Formalization Notes

1. **Theorem 7 threshold parameter $\theta$ in Sc-PnP-ADMM inpainting** (`manuscript.tex`, Section V-B, `thm:inp-bound-Js` / `eq:inp-bound-Js`, lines 807–815, and Appendix C, `pf:inp-bound-Js`, lines 1043–1067, `arXiv:2505.15318v1`):

   **Statement discrepancy**: For any kernel matrix $\mathbf{K}$, inpainting operator $\mathbf{A}$ with observed pixel fraction $\mu = |\Omega|/n$, and $\rho > 0$, Theorem 7 asserts
   $$\|\mathbf{J}_s\|_{\mathbf{D}}^2 \le \zeta_*^2 + (1 - \zeta_*^2)\left(1 - (1 - \theta^2)\frac{\mu}{\|\mathbf{D}\|_2}\right),$$
   defining $\theta := \max_i \frac{1 - \rho \mathbf{D}_{ii}^{-1}}{1 + \rho \mathbf{D}_{ii}^{-1}} < 1$ without absolute values, and Appendix C (`L1058`) applies $(\mathbf{F}_s \mathbf{e})_i^2 \le \theta^2$ for $i \in \Omega$. Because $(\mathbf{F}_s \mathbf{e})_i = \frac{1 - \rho \mathbf{D}_{ii}^{-1}}{1 + \rho \mathbf{D}_{ii}^{-1}} \in (-1, 1)$ is negative whenever $\rho > \mathbf{D}_{ii}$, $(\mathbf{F}_s \mathbf{e})_i^2$ can strictly exceed $\theta^2$ (for example, when $\rho$ is large so $\theta < 0$, or when one diagonal entry yields a large negative value while another yields a smaller positive $\theta$), causing the stated upper bound in `eq:inp-bound-Js` to fail.

   **Counterexample**: In `Papers/arxiv_2505_15318/ContractionBoundsADMM.lean`, `Papers.arxiv_2505_15318.errata_counterexample_thm_inp_bound_Js` gives an explicit positive definite $6 \times 6$ kernel matrix `counterexampleKernel6` (satisfying `IsKernelMatrix` and `IsUnit (kernelDenoiser counterexampleKernel6).det`) and observed-pixel mask `counterexampleInpainting6` ($\Omega = \{5\}$, $\mu = 1/6$) at $\rho = 100$. On this instance, $\|\mathbf{D}\|_2 = 76/25$, $\theta = -303/322$, $\zeta_* \le 51/76$, and $\|\mathbf{J}_s\|_{\mathbf{D}}^2 \ge \|\mathbf{J}_s \mathbf{e}\|_{\mathbf{D}}^2 / \|\mathbf{e}\|_{\mathbf{D}}^2 = \frac{76/5 + (6/5)(247/253)^2}{82/5}$, which strictly exceeds the literal right-hand side of `eq:inp-bound-Js`.

   **Adjusted formulations**:
   - **All $\rho > 0$**: Replacing $\theta$ with $\theta_{\mathrm{abs}} := \max_i \left|\frac{1 - \rho \mathbf{D}_{ii}^{-1}}{1 + \rho \mathbf{D}_{ii}^{-1}}\right|$ (`Papers.arxiv_2505_15318.inpaintingAdmmThetaAbs`) yields the valid contraction bound `Papers.arxiv_2505_15318.dOpNorm_scAdmmCompOp_sq_le_of_inpainting_abs` and strict contraction $\|\mathbf{J}_s\|_{\mathbf{D}} < 1$ (`Papers.arxiv_2505_15318.dOpNorm_scAdmmCompOp_lt_one_of_inpainting`).
   - **Small $\rho$ regime ($0 < \rho \le \min_i \mathbf{D}_{ii}$, in particular $0 < \rho \le 1$)**: In this regime every $(\mathbf{F}_s \mathbf{e})_i$ is nonnegative, so $\theta_{\mathrm{abs}} = \theta$ (`Papers.arxiv_2505_15318.inpaintingAdmmThetaAbs_eq_of_le_degreeVec`) and the literal inequality of Theorem 7 holds (`Papers.arxiv_2505_15318.dOpNorm_scAdmmCompOp_sq_le_of_inpainting_of_le_degreeVec`, `Papers.arxiv_2505_15318.dOpNorm_scAdmmCompOp_sq_le_of_inpainting_of_le_one`).

## Source & Attribution

- **Title**: *Linear Convergence of Plug-and-Play Algorithms with Kernel Denoisers*
- **Author(s)**: Arghya Sinha, Bhartendu Kumar, Chirayu D. Athalye, Kunal N. Chaudhury
- **Copyright**: Copyright © 2025 Arghya Sinha, Bhartendu Kumar, Chirayu D. Athalye, Kunal N. Chaudhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.15318 (`arXiv:2505.15318v1`); arXiv eess.IV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All mathematical assumptions, definitions, propositions, lemmas, theorems, analytical remarks, and appendices in `manuscript.tex` (Sections I–V and Appendices A–C) are formalized on canonical Mathlib/TauCeti carriers (`Matrix`, `EuclideanSpace`, `doublyStochastic`, Perron–Frobenius eigenvalues, and the $\mathbf{D}$-weighted inner-product space `QuadraticSpace`).
- **Formalization note (`## Formalization Notes`)**: Theorem 7 (`thm:inp-bound-Js` / `eq:inp-bound-Js`, Sec. V-B / App. C) defines $\theta = \max_i \frac{1 - \rho \mathbf{D}_{ii}^{-1}}{1 + \rho \mathbf{D}_{ii}^{-1}}$ without absolute values; for $\rho > \min_i \mathbf{D}_{ii}$, $(\mathbf{F}_s \mathbf{e})_i^2$ can strictly exceed $\theta^2$, refuting the literal bound. We formalize a genuine `Fin 6` counterexample (`errata_counterexample_thm_inp_bound_Js`) together with both adjusted formulations (`dOpNorm_scAdmmCompOp_sq_le_of_inpainting_abs` using $\theta_{\mathrm{abs}} = \max_i |(\mathbf{F}_s \mathbf{e})_i|$ for all $\rho > 0$, and the literal bound under $0 < \rho \le \min_i \mathbf{D}_{ii}$ or $0 < \rho \le 1$). See `## Formalization Notes`.
- **Lowpass/convolution blur model (`IsBlurMatrix`)**: `manuscript.tex` models deblurring and superresolution blurs $\mathbf{B}$ as normalized nonnegative lowpass convolution operators (`assumpA`, L484–489) satisfying $\|\mathbf{B}\|_2 = 1$ (`rmk:normA`, L496), $\mathbf{A}\mathbf{e} = \mathbf{A}^\top \mathbf{e} = \mathbf{e}$ (L712), and $\mathbf{A}^\top \mathbf{A}\mathbf{e} = \mathbf{e}$ (`eq:Fe`, L721–727). In Lean (`Defs.lean`), `IsBlurMatrix B` encodes `B ∈ doublyStochastic ℝ ι` ($B \ge 0$, $B\mathbf{e} = \mathbf{e}$, $B^\top \mathbf{e} = \mathbf{e}$), which directly yields $\|\mathbf{B}\|_2 = 1$ (`norm_blur_eq_one`) and encompasses both uniform blurs (`uniformBlurMatrix`) and periodic abelian-group convolution blurs (`convBlurMatrix`).
- **Invertibility remark (`rmk:invertibleW`) & non-theorem content**: Theorem 4 (`thm:pnpadmmctr`) establishes $\|\mathbf{J}_s\|_{\mathbf{D}} < 1$ under explicit denoiser invertibility `IsUnit (kernelDenoiser K).det` (proven concretely for positive-definite kernels such as `exampleKernelMatrix` and `counterexampleKernel6`) and establishes unconditional $\|\mathbf{R}_s\|_{\mathbf{D}} < 1$ and global linear convergence for all kernel denoisers (invertible or singular), following Remark 3 (`rmk:invertibleW`). Section VI (`sec:exp`, numerical experiments, PSNR benchmarks, and empirical DnCNN Jacobian plots in Figs. 1–9) consists of empirical experiments and is outside the formal theorem scope.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2505_15318.lean` | Umbrella re-exporting all submodules |
| `Papers/arxiv_2505_15318/QuadraticSpace.lean` | Weighted inner product $\langle x, y \rangle_D$, `QuadraticSpace D`, operator norm `dOpNorm`, and diagonal similarity isometry |
| `Papers/arxiv_2505_15318/Defs.lean` | `IsKernelMatrix`, `kernelDenoiser`, `IsSymmetricDenoiser`, spectral factors, forward models, `HasRNP`, PnP operators/iterates, `ConvergesLinearly` |
| `Papers/arxiv_2505_15318/KernelDenoiser.lean` | Degree matrix inverse/norm bounds, Perron–Frobenius spectrum (`propertiesW`), $\mathbf{D}$-self-adjointness, spectral gaps $\lambda_2 < 1$, $\zeta_* < 1$, `Fin 3` witness |
| `Papers/arxiv_2505_15318/ForwardOperators.lean` | `uniformBlurMatrix`, `convBlurMatrix`, spectral norms (`rmk:normA`), $\|\mathbf{A}\mathbf{e}\|_2^2$ (`rmk:normAe`), closed-form $\mathbf{F}\mathbf{e}$ (`eq:Fe`), `HasRNP` (`prop:RNP`) |
| `Papers/arxiv_2505_15318/SelfAdjointContraction.lean` | Self-adjoint contraction lemmas (`prop:ctr-fix`, `MN-lemma-1`, `MN-lemma-2`, `rmk:MNswitch`, `prop:normHx`) and affine linear convergence |
| `Papers/arxiv_2505_15318/PriorAndCounterexample.lean` | Hadamard windowed kernel (`phi`), unscaled **PnP-ISTA** theory (`thm:symWcontr`, `thm:kernelWcontr`), sharpness remarks, Sec. II-C deblurring counterexample |
| `Papers/arxiv_2505_15318/LinearConvergence.lean` | Scaled $\mathbf{D}$-proximal minimization (`eq:Dproxdefn`/`D-prox`), ADMM Douglas–Rachford reduction, **Theorem 3**, **Theorem 4**, singular extension (`rmk:invertibleW`) |
| `Papers/arxiv_2505_15318/ContractionBoundsISTA.lean` | **Sc-PnP-ISTA** and **PnP-ISTA** contraction factor bounds (`prop:normGe`, `thm:boundISTA`, `bnd1`, `bnd2`, comparison) |
| `Papers/arxiv_2505_15318/ContractionBoundsADMM.lean` | **PnP-ADMM** and **Sc-PnP-ADMM** contraction factor bounds (`thm:inp-deblur-sym`, `thm:inp-bound-Js` repairs & `Fin 6` counterexample, `thm:inp-sr-Js`) |
| `## Formalization Notes` | Detailed formalization note documentation for Theorem 7 (`thm:inp-bound-Js`, `arXiv:2505.15318v1`) |

## Paper-to-Lean Result Index

All declarations below reside in `namespace Papers.arxiv_2505_15318`.

| Paper reference (`manuscript.tex`) | Description | Lean declaration(s) |
|:--- |:--- |:--- |
| Sec. II-A, `assumpK`, `defkernel`, `neighbor` (L258–280) | Kernel matrix assumptions, degree matrix, denoiser $W = D^{-1}K$, invertibility | `IsKernelMatrix`, `degreeMatrix`, `kernelDenoiser`, `degreeMatrix_inv`, `kernelDenoiser_mulVec_apply` |
| Sec. II-A, `phi` (L283–291) | Hadamard product $K_G \odot K_{\mathrm{Hat}}$ preserves `IsKernelMatrix` | `isKernelMatrix_hadamard` |
| Sec. II-A, Prop. 1 (`propertiesW`, L295–313) | Nonnegativity, irreducibility, row-stochasticity, spectrum $1 = \lambda_1 > \lambda_2 \ge \dots \ge 0$, symmetric denoisers | `kernelDenoiser_nonneg`, `kernelDenoiser_isIrreducible`, `kernelDenoiser_mulVec_one`, `kernelDenoiserEigenvalues_one_lt_one`, `IsSymmetricDenoiser`, `symmetricDenoiserEigenvalues_one_lt_one` |
| Sec. II-B, Thm. 1 (`thm:symWcontr`, L330–345) | Unscaled **PnP-ISTA** contractivity $\|P\|_2 < 1$ and global linear convergence for symmetric denoisers | `pnpIstaStep_eq_affine`, `norm_pnpIstaOp_lt_one_of_inpainting`, `norm_pnpIstaOp_lt_one_of_blur`, `norm_pnpIstaOp_lt_one_of_superresolution`, `convergesLinearly_pnpIstaIter_of_*` |
| Sec. II-B remarks (L348–351) | Necessity of irreducibility ($W = I$) and $\|P\|_2 > 1$ for non-doubly-stochastic kernel denoisers | `not_isIrreducible_one`, `one_le_norm_pnpIstaOp_one_left_of_mulVec_eq_zero`, `one_lt_norm_of_mulVec_one_of_transpose_mulVec_one_ne`, `exists_one_lt_norm_pnpIstaOp_exampleKernelMatrix` |
| Sec. II-B, `Dnorm`, `D-ip-norm`, Thm. 2 (`thm:kernelWcontr`, L354–368) | Weighted norm $\|\cdot\|_D$ and $\|P\|_D < 1$ for unscaled **PnP-ISTA** inpainting with kernel denoisers | `dInner`, `dNorm`, `dOpNorm`, `dOpNorm_pnpIstaOp_kernelDenoiser_lt_one_of_inpainting`, `convergesLinearly_pnpIstaIter_kernelDenoiser_of_inpainting` |
| Sec. II-C, `D0`, `K0`, `eq:limit` (L370–404) | Uniform-blur edge-signal counterexample: $\lim_{\varepsilon \downarrow 0}\|P_\varepsilon\|_{D_\varepsilon} = \frac{1}{n}\sqrt{2n^2 - 4n + 4} > 1$ for $n \ge 3$ | `edgeSignal`, `edgeKernelMatrix`, `isKernelMatrix_edgeKernelMatrix`, `limitDenoiser`, `tendsto_dOpNorm_edgeKernelMatrix`, `dOpNorm_limitDenoiser_uniformBlurMatrix`, `exists_one_lt_dOpNorm_edgeKernelMatrix_uniformBlurMatrix`, `exists_blur_counterexample_dOpNorm_pnpIstaOp` |
| Sec. III, L412–466 | $D$-self-adjointness of $W$, scaled gradient $D^{-1}\nabla f$, $D$-proximal minimization (`eq:Dproxdefn`/`D-prox`), **Sc-PnP-ISTA** / **Sc-PnP-ADMM** operators | `dInner_kernelDenoiser_symm`, `quadLoss_add_eq_dInner`, `dProxObjective_eq_iff_eq_dProxQuadLoss`, `scPnpIstaOp`, `scPnpAdmmOp`, `scAdmmForwardRefl`, `reflectionDenoiser` |
| Sec. IV, `linconv`, `fpiter2`, L473–483 | Linear convergence predicate and Douglas–Rachford reduction for **Sc-PnP-ADMM** / **PnP-ADMM** | `ConvergesLinearly`, `AdmmSeqLinearly`, `convergesLinearly_scPnpAdmmIter_of_dOpNorm_lt_one`, `convergesLinearly_pnpAdmmIter_of_opNorm_lt_one` |
| Sec. IV, `assumpA`, `rmk:normA` (L486–497) | Forward models (inpainting, blur, superresolution) and $\|A\|_2 \le 1$ | `IsInpaintingMatrix`, `IsBlurMatrix`, `IsSuperresolutionMatrix`, `norm_inpainting_eq_one`, `norm_blur_le_one`, `norm_superresolution_le_one` |
| Sec. IV, Def. 1 (`RNP`), Prop. 2 (`prop:RNP`, L507–521) | Restricted Nullity Property $\mathcal{N}(A) \cap \mathrm{fix}(W) = \{0\}$ and verification for all three tasks | `HasRNP`, `hasRNP_inpainting_of_*`, `hasRNP_blur_of_*`, `hasRNP_superresolution_of_*` |
| Sec. IV & App. A, Lem. 1 (`MN-lemma-1`), Prop. 3 (`prop:ctr-fix`, L526–537, L1007–1014) | Norm-preservation characterization and strict product contraction $\|MN\| < 1$ | `norm_apply_eq_iff_mem_fixedPoints`, `norm_comp_lt_one_of_disjoint_fixedPoints`, `dOpNorm_mul_lt_one_of_disjoint_fixedPoints` |
| Sec. IV, Thm. 3 (`thm:pnpsistactr`, L541–566) | $\|P_s\|_D < 1$ and global linear convergence of **Sc-PnP-ISTA** | `dOpNorm_scPnpIstaOp_lt_one_of_hasRNP`, `scPnpIsta_linearConvergence_of_hasRNP`, `scPnpIsta_linearConvergence_of_inpainting`, `scPnpIsta_linearConvergence_of_blur`, `scPnpIsta_linearConvergence_of_superresolution` |
| Sec. IV, Thm. 4 (`thm:pnpadmmctr`) & Remark 3 (`rmk:invertibleW`, L571–598) | $\|J_s\|_D < 1$ (invertible $W$), unconditional $\|R_s\|_D < 1$ (including singular $W$), and global linear convergence of **Sc-PnP-ADMM** and **PnP-ADMM** | `dOpNorm_scAdmmCompOp_lt_one_of_hasRNP`, `dOpNorm_scPnpAdmmOp_lt_one_of_hasRNP`, `scPnpAdmm_linearConvergence_of_*`, `norm_pnpAdmmOp_lt_one_of_hasRNP`, `pnpAdmm_linearConvergence_of_*`, `intendedDomain_linearConvergence_witness` |
| Sec. V & App. B, Lem. 2 (`MN-lemma-2`, `eq:MNbound`), `rmk:MNswitch` (L611–632, L1016–1042) | Quantitative contraction bound $\|MN\|^2 \le (\lambda_1^2 - \lambda_2^2)\|Nq_1\|^2 + \lambda_2^2$ and adjoint symmetry | `norm_comp_sq_le_of_unit_eigenvector_and_bound`, `dOpNorm_mul_sq_le_of_simple_eigenvalue`, `norm_comp_comm_of_isSelfAdjoint`, `dOpNorm_mul_comm_of_isSymm` |
| Sec. V-A, Prop. 4 (`prop:normGe`), `rmk:normAe` (L638–666) | Bound on $\|G_s q_1\|_D^2$ and exact values of $\|A \mathbf{e}\|_2^2$ | `dNorm_scGradOp_unit_one_sq_le`, `norm_mulVec_one_sq_of_inpainting`, `norm_mulVec_one_sq_of_blur`, `norm_mulVec_one_sq_of_superresolution` |
| Sec. V-A, Thm. 5 (`thm:boundISTA`, L670–695) | Quantitative bounds on $\|P_s\|_D^2$ and strict $< 1$ guarantee | `dOpNorm_scPnpIstaOp_inpainting_sq_le`, `dOpNorm_scPnpIstaOp_superresolution_sq_le`, `dOpNorm_scPnpIstaOp_blur_sq_le`, `dOpNorm_scPnpIstaOp_*_rhs_lt_one` |
| Sec. V-A, Remark 8 (`bnd1`, `bnd2`, L697–712) | Quantitative **PnP-ISTA** bounds (`bnd1`, `bnd2`) and comparison with scaled bounds | `norm_pnpIstaOp_blur_sq_le`, `norm_pnpIstaOp_inpainting_sq_le`, `norm_pnpIstaOp_superresolution_sq_le`, `unscaled_pnpIsta_rhs_le_scaled_rhs_of_symmetricDenoiser` |
| Sec. V-B, L718, `eq:Fe`, `def:zeta` (L718–736) | Triangle-inequality bounds $\|R\| \le \frac{1}{2}(1 + \|J\|)$, closed-form $F\mathbf{e}$, spectral factor $\zeta_*$ | `dOpNorm_scPnpAdmmOp_le`, `norm_pnpAdmmOp_le`, `admmForwardRefl_mulVec_one_of_*`, `admmSpectralFactor`, `admmSpectralFactor_*_lt_one` |
| Sec. V-B, Thm. 6 (`thm:inp-deblur-sym`, L771–800) | Quantitative **PnP-ADMM** bounds on $\|J\|_2^2$ for deblurring and inpainting | `norm_admmCompOp_sq_le_of_blur`, `norm_admmCompOp_sq_le_of_inpainting`, `norm_admmCompOp_lt_one_of_*` |
| Sec. V-B & App. C, Thm. 7 (`thm:inp-bound-Js`, L807–815, L1043–1067) | **Formalization note + adjusted formulations**: `Fin 6` counterexample at $\rho = 100$; sharp $\theta_{\mathrm{abs}}$ bound for all $\rho > 0$; literal bound for $\rho \le \min_i D_{ii}$ ($\rho \le 1$) | `errata_counterexample_thm_inp_bound_Js`, `inpaintingAdmmThetaAbs`, `dOpNorm_scAdmmCompOp_sq_le_of_inpainting_abs`, `dOpNorm_scAdmmCompOp_sq_le_of_inpainting_of_le_degreeVec`, `dOpNorm_scAdmmCompOp_sq_le_of_inpainting_of_le_one` |
| Sec. V-B, Prop. 5 (`prop:normHx`, L834–840) | Contraction inequality $\|H x\|^2 \le \|x\|^2 - (1 - \xi^2)\langle w, x \rangle^2$ | `norm_apply_sq_le_sub_inner_sq`, `dNorm_mulVec_sq_le_sub_dInner_sq` |
| Sec. V-B, Thm. 8 (`thm:inp-sr-Js`, L844–900) | Quantitative **Sc-PnP-ADMM** bounds on $\|J_s\|_D^2$ for deblurring and superresolution | `dOpNorm_scAdmmCompOp_sq_le_of_blur`, `dOpNorm_scAdmmCompOp_sq_le_of_superresolution`, `dOpNorm_scAdmmCompOp_lt_one_of_*`, `intendedDomain_scAdmm_contraction_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2505_15318'
lake exe axioms --module 'Papers.arxiv_2505_15318'
```
