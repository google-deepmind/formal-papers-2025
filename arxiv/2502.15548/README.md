# Formalization of `arXiv:2502.15548v3`: Modal Analysis of a Domain Decomposition Method for Maxwell's Equations in a Waveguide

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Victorita Dolean, Antoine Tonnoir, and Pierre-Henri Tournier, *Modal analysis of a domain decomposition method for Maxwell's equations in a waveguide* (`arXiv:2502.15548v3`, `paper_SciComp.tex`, Section 2 and Section 3).

## Formalization Notes

### Statement Notes and Discrepancies (`arXiv:2502.15548v3`)

Source inspected: `paper_SciComp.tex` (`arXiv:2502.15548v3`, updated 2026-04-15, *Modal analysis of a domain decomposition method for Maxwell's equations in a waveguide* by Victorita Dolean, Antoine Tonnoir, and Pierre-Henri Tournier).

In `v3`, the authors resolved the earlier substitution-sign discrepancy in Corollary `\ref{cor:MH-dictionary}` (`paper_SciComp.tex:1011-1044`, now stated directly via $\eta_i^{\rm TE} \leftrightarrow \eta_i^{\rm TM} = i k^2 / \beta_i^{\rm TM}$) and corrected the infinite-PML limit symbol to $\lambda_i^{\rm T} = -\eta_i^{\rm T}$ (`paper_SciComp.tex:721-731, 1104-1131`). Two minor sign/exponent discrepancies remain between literal displayed expressions in `paper_SciComp.tex` and the surrounding derivations; each is accompanied by a counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and proved downstream under the repaired relation.

---

### 1. Transverse Eigenvalue Exponent in Axial Wavenumber (`paper_SciComp.tex:238, 267, 297, 385-386`)

- **Source location**: Section 2, TE mode display (`paper_SciComp.tex:238`), TM mode display (`paper_SciComp.tex:267`), cut-off remark (`paper_SciComp.tex:297`), and `Table~\ref{tab:notation-modal}` (`paper_SciComp.tex:385-386`), referencing the Neumann/Dirichlet eigenproblem `\eqref{eq:ev}` (`-\Delta_{(y,z)}\varphi = \lambda \varphi`).
- **Literal statement vs. repair**: The displayed wavenumber formulas write $\beta_i^{\rm TE} = \sqrt{k^2 - (\lambda_i^{\mathcal N})^2}$ and $\beta_i^{\rm TM} = \sqrt{k^2 - (\lambda_i^{\mathcal D})^2}$, squaring the eigenvalue $\lambda_i$. However, separating variables in `\eqref{pb:ex-modes}` and `\eqref{pb:hx-modes}` (`paper_SciComp.tex:188, 195`, `-\Delta_{(y,z)} \widehat{u} - (k^2 - \beta^2) \widehat{u} = 0`) yields the linear dispersion relation
  $$\beta_i^2 = k^2 - \lambda_i.$$
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2502_15548.erratum_eigenvalue_sq_disproof` in `Papers/arxiv_2502_15548/WaveguideWitness.lean`, constructed on the rectangular cross section $S = (0, \pi)^2$ with Neumann eigenpair $(\varphi(y, z) = \cos y \cos z,\ \lambda = 2)$ and $\omega = k = 2$, $\varepsilon_0 = \mu_0 = 1$. The literal relation $\beta_{\mathrm{lit}}^2 = k^2 - \lambda^2 = 0$ produces a nonzero TE field failing both the second-order and first-order Maxwell equations on $\mathbb{R} \times S$, whereas $\beta_{\mathrm{rep}}^2 = k^2 - \lambda = 2$ ($\beta_{\mathrm{rep}} = \sqrt{2}$) satisfies Maxwell's equations.
  - Amended theorems: `Papers.arxiv_2502_15548.teMode_satisfiesMaxwell`, `Papers.arxiv_2502_15548.tmMode_satisfiesMaxwell`, and downstream mode results assume $\beta^2 = k^2 - \lambda$.

---

### 2. Overlap Factor Exponent Sign in the Infinite-PML Limit (`paper_SciComp.tex:1104-1131`)

- **Source location**: Section 3.2.4, Proposition `\ref{prop:nilpotent}` and its proof (`paper_SciComp.tex:1104-1131`); related attenuation remark at `paper_SciComp.tex:721-731`.
- **Literal statement vs. repair**: In `v3`, Proposition `\ref{prop:nilpotent}` states the transparent-limit symbol $\lambda_i^{\rm T} = -\eta_i^{\rm T}$ correctly (matching Remark `paper_SciComp.tex:728`, $\lambda_i^{\rm T} = -\mu_i^{\rm T,+}$), along with $a_i^{\rm T} = 0$ and $(I^{\rm T}(i))^N = 0$. However, the displayed formula (`paper_SciComp.tex:1111, 1130`) still writes $b_i^{\rm T} = e^{-i \beta_i^{\rm T}(L + \delta)}$. Substituting $\lambda_i^{\rm T} = -\eta_i^{\rm T}$ into `\eqref{eq:bT}` (`paper_SciComp.tex:923-931`) cancels $(-\eta_i^{\rm T} - \eta_i^{\rm T})^2 = (2\eta_i^{\rm T})^2$ between numerator and denominator (`schwarzDet`), yielding
  $$b_i^{\rm T} = \frac{-4(\eta_i^{\rm T})^2 e^{-i \beta_i^{\rm T} \delta}}{-4(\eta_i^{\rm T})^2 e^{-i \beta_i^{\rm T}(L + 2\delta)}} = e^{+i \beta_i^{\rm T}(L + \delta)}$$
  rather than $e^{-i \beta_i^{\rm T}(L + \delta)}$ (which is also physically consistent with $|e^{+i\beta(L+\delta)}| = e^{-\mathrm{Im}(\beta)(L+\delta)} \le 1$ on evanescent/damped modes with $\mathrm{Im}(\beta) > 0$). The nilpotency identity $[I^{\rm T}(i)]^N = 0$ and $N$-step termination hold unconditionally whenever $a_i^{\rm T} = 0$. In addition, convergence $e^{2i\beta_i^{\rm T}(1+i\sigma)\ell} \to 0$ in Remark `paper_SciComp.tex:721-731` uses the attenuation condition $\mathrm{Re}(i\beta_i^{\rm T}(1+i\sigma)) < 0$ (verified for all nonzero physical-branch modes $\mathrm{Re}\,\beta \ge 0, \mathrm{Im}\,\beta \ge 0$ with $\sigma > 0$ in `re_I_mul_mul_one_add_I_mul_neg`).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2502_15548.erratum_nilpotent_limit_disproof` in `Papers/arxiv_2502_15548/SchwarzIteration.lean` at $\beta = 1 + i$, $\sigma = 1$, $L = 1$, $\delta = 1$, $\eta = i\beta$. It verifies $\mathrm{Re}(i\beta(1+i\sigma)) = -2 < 0$, $\lambda_i^{\rm TE}(\ell) \to -\eta$, $a_i(\eta, -\eta) = 0$, and $b_i(\eta, -\eta) = e^{i\beta(L+\delta)} \neq e^{-i\beta(L+\delta)}$.
  - Amended theorems: `Papers.arxiv_2502_15548.tendsto_pmlModalSymbolTE_atTop`, `Papers.arxiv_2502_15548.tendsto_pmlModalSymbolTM_atTop`, `Papers.arxiv_2502_15548.tendsto_pmlModalSymbolTEM_atTop` (with physical-branch corollaries `*_of_physical`), `Papers.arxiv_2502_15548.prop_nilpotent_infinite_pml`, and `Papers.arxiv_2502_15548.tem_annulus_witness`.

---

### 3. Precision Notes on `Corollary \ref{cor:MH-dictionary}` (`paper_SciComp.tex:1011-1044, 1186`)

- **PML vs. impedance sign**: Under impedance transmission (`paper_SciComp.tex:1014-1039`), $\eta_i^{\rm TE} \leftrightarrow \eta_i^{\rm TM} = i k^2 / \beta_i^{\rm TM}$ yields $a_i^{\rm TE} = -a_i^{\rm TM}$ and $b_i^{\rm TE} = b_i^{\rm TM}$, so $I^{\rm TE}(i)$ and $I^{\rm TM}(i)$ are similar via $\mathrm{diag}(1, -1, 1, -1, \dots)$ (`spectrum_schwarzIterMatrix_neg_fst`) rather than entrywise identical when $a_i^{\rm TE} \ne 0$ (cf. the shorthand $I^{\rm TE}(r) = I^{\rm TM}(r)$ in `paper_SciComp.tex:1186`, while line `1193` precisely notes equality of spectral radii). Under PML transmission `\eqref{eq:lambdaPML-compact}` (`paper_SciComp.tex:1041-1042`), homogeneity of $a_i^{\rm T}, b_i^{\rm T}$ in $(\eta_i^{\rm T}, \lambda_i^{\rm T})$ yields exact equality $a_i^{\rm TE} = +a_i^{\rm TM}$, $b_i^{\rm TE} = b_i^{\rm TM}$, and $I^{\rm TE}(i) = I^{\rm TM}(i)$ (`cor_MH_dictionary_pml`, `cor_MH_dictionary_pml_symbols`), again giving identical limiting convergence factors.

## Source & Attribution

- **Title**: *Modal analysis of a domain decomposition method for Maxwell's equations in a waveguide*
- **Author(s)**: Victorita Dolean, Antoine Tonnoir, Pierre-Henri Tournier
- **Copyright**: Copyright © 2026 Victorita Dolean, Antoine Tonnoir, Pierre-Henri Tournier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15548 (`arXiv:2502.15548v3`); arXiv math.NA (updated 2026-04-15).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Theoretical Scope**: Covers all mathematical definitions, equations, remarks, propositions, corollaries, and theorems in Section 2 and Section 3 of `paper_SciComp.tex` (`arXiv:2502.15548v3`, up to `\end{document}`, including the geometric conventions of Figures 1 and 2).
- **Source Statement Repairs**: Two minor sign/exponent discrepancies in literal source formulas are refuted with counterexamples and proved with sharp repairs; see [Formalization Notes](#formalization-notes).
- **Numerical Experiments (Sections 3.3 and 4)**: Section 3.3 and Section 4 consist of numerical plots and FreeFEM/`ffddm` ORAS-GMRES iteration-count tables rather than theorems. The underlying theoretical predictions—rapid convergence of finite-$N$ spectral radii, complex-frequency weak scalability ($\max |a \pm b| < 1$), TE/TM spectral equivalence, and nilpotency—are verified analytically, including the joint non-vacuity witness `Papers.arxiv_2502_15548.waveguide_dd_joint_witness`.

## Canonical Shared Carriers Reused

- **Electromagnetic vector calculus & Maxwell equations**: `PaperLib.Analysis.Electromagnetism.Basic` (`Vec3R`, `Vec3C`, `Mat3C`, `stdBasisR`, `realToComplexVec`, `partialDerivC`, `grad3DC`, `curl3DC`, `div3DC`, `curlCurl3DC`, `tangentialTrace`, `SatisfiesComplexMaxwellEquations`).
- **Planar Green's theorem & contour winding**: `TauCeti.Analysis.Green.FiniteSum` (`TauCeti.Green.green_ac_winding_sum`, `TauCeti.Green.circulationFun`, `TauCeti.Green.curl`, `TauCeti.Green.windingWeight`, `TauCeti.Contour.windingNumber`) and `TauCeti.Analysis.Green.Examples.CurveArea.Basic` (`TauCeti.Green.Examples.windingWeight_circleMap`).
- **Block Toeplitz structure**: `PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic` (`Matrix.IsBlockToeplitz`, `Matrix.isBlockToeplitz_iff`).
- **Matrix spectrum & spectral radius**: `TauCeti.LinearAlgebra.Eigenspace.Matrix` (`Matrix.mem_spectrum_iff_exists_mulVec_eq_smul`) and `Mathlib.Analysis.Normed.Algebra.Spectrum` (`spectralRadius`).
- **Complex Chebyshev polynomials & Maximum Modulus Principle**: `Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic` (`Polynomial.Chebyshev.U`, `U_complex_cos`) and `Mathlib.Analysis.Complex.AbsMax` (`Complex.norm_le_of_forall_mem_frontier_norm_le`).

## Module Inventory

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2502_15548.lean`](Papers/arxiv_2502_15548/) | Public root module re-exporting all eight leaves |
| [`Defs.lean`](Papers/arxiv_2502_15548/Defs.lean) | Waveguide domain, transverse derivatives/Laplacian, `ModalFamily`, modal profiles, `SubdomainDecomp`, Maxwell/Schwarz/impedance/PML operators, interface matrices, `schwarzIterMatrix` |
| [`WaveguideCalculus.lean`](Papers/arxiv_2502_15548/WaveguideCalculus.lean) | First-/second-order Maxwell equivalence, PEC boundary decomposition, axial problems `pb:ex-modes` / `pb:hx-modes`, separable mode calculus, $4 \times 4$ recovery matrix |
| [`WaveguideModes.lean`](Papers/arxiv_2502_15548/WaveguideModes.lean) | TE/TM/TEM Maxwell and PEC proofs, modal superposition, $A_0^{\rm TE} = 0$ (general Green & rectangular), TEM $\beta^2 = k^2$, `prop:non-depend-pm`, `prop:BC-TE-TM` |
| [`WaveguideWitness.lean`](Papers/arxiv_2502_15548/WaveguideWitness.lean) | Rectangular & unit-disk witnesses, `pb:hx-modes` & $A_0^{\rm TE}=0$ concrete instantiations, joint Maxwell/PEC/BC witness, Note 1 disproof |
| [`LimitingSpectrum.lean`](Papers/arxiv_2502_15548/LimitingSpectrum.lean) | Limiting spectral radius $\lim_{N\to\infty}\rho(I^{\rm T}) = \max(\|a+b\|,\|a-b\|)$, weak scalability, and nilpotency at $a=0$ |
| [`TransmissionConditions.lean`](Papers/arxiv_2502_15548/TransmissionConditions.lean) | Overlap geometry, `IsSchwarzIterate`, impedance operator linearity/diagonalization, PML stretching, and infinite-PML limits (with physical-branch corollaries) |
| [`ModalEvolution.lean`](Papers/arxiv_2502_15548/ModalEvolution.lean) | Left-normal algebra, non-vanishing Neumann/Dirichlet traces, and unified/per-family $2\times 2$ Schwarz amplitude evolution (`prop:mode-ite`) |
| [`SchwarzIteration.lean`](Papers/arxiv_2502_15548/SchwarzIteration.lean) | Block Toeplitz reformulation (`prop:R-ite`), Maxwell–Helmholtz dictionary (`cor:MH-dictionary`), infinite-PML nilpotency (`prop:nilpotent`), Note 2 disproof, TE/TM/TEM joint witnesses |

## Statement Correspondence

| Source label (`paper_SciComp.tex`) | Lean declaration(s) in `Papers.arxiv_2502_15548` |
|:--- |:--- |
| `\eqref{Maxwell-eq}` (L127–142), `\nabla\cdot\mathbf{E}=0` (L165–167), PEC (L179–184) | `secondOrderMaxwell_of_firstOrderMaxwell`, `firstOrderMaxwell_of_secondOrderMaxwell`, `maxwellSecondOrder_iff_exists_firstOrderMaxwell`, `div3DC_eq_zero_of_firstOrderMaxwell`, `vecLaplacian3DC_add_sq_mul_eq_zero`, `pec_boundary_iff` |
| Mode ansatz (L149–158), `\eqref{pb:ex-modes}` (L186–191), `\eqref{pb:hx-modes}` (L193–198) | `waveguideModeField`, `pb_ex_modes_of_maxwell`, `pb_hx_modes_of_maxwell` |
| `\eqref{eq:syst-recov}` (L201–211), `\eqref{eq:syst-recov-2}` (L213–223) | `firstOrderMaxwell_waveguideMode_iff_systRecov`, `systRecov_iff_recoveryMatrix4`, `det_recoveryMatrix4`, `det_recoveryMatrix4_ne_zero_iff`, `recoveryMatrix4_mulVec_unique` |
| TE modes & `\eqref{eq:ev}` (L233–249), constant mode remark (L251–260) | `teMode_satisfiesMaxwell`, `teMode_secondOrderMaxwell` (`## Formalization Notes` #1), `teMode_div3DC_eq_zero`, `teMode_pec_boundary`, `te_constant_mode_amplitude_eq_zero`, `curl_integral_eq_zero_rect`, `te_constant_mode_amplitude_eq_zero_rect` |
| TM modes (L262–277), TEM modes & propagative remark (L279–285, L296–302) | `tmMode_satisfiesMaxwell`, `tmMode_secondOrderMaxwell` (`## Formalization Notes` #1), `tmMode_div3DC_eq_zero`, `tmMode_pec_axial_eq_zero`, `tmMode_pec_boundary`, `temMode_satisfiesMaxwell`, `temMode_secondOrderMaxwell`, `temMode_div3DC_eq_zero`, `temMode_propagative`, `temMode_transverse_eq_zero_of_ne` |
| `\eqref{modal-dec}` (L287–293), `\ref{prop:non-depend-pm}` (L306–367) | `satisfiesComplexMaxwellEquations_sum`, `maxwellSecondOrderOp_sum`, `pec_boundary_sum`, `teModeProfileE_cross_eXNormal_pm_indep`, `temModeProfileE_cross_eXNormal_pm_indep`, `tmModeProfileE_cross_eXNormal_pm_indep` |
| Subdomains (L426–434), `\eqref{eq:IC}` & `\eqref{pb:Schwarz-ite}` (L440–469) | `SubdomainDecomp` (`rightEnd_sub_leftEnd`, `overlap_eq`, `mem_globalDomain_iff_exists_subdomain`), `maxwellSecondOrderOp`, `schwarzBoundaryOp`, `IsSchwarzIterate` |
| `\ref{prop:BC-TE-TM}` (L492–607) | `prop_BC_TE_TM_te`, `prop_BC_TE_TM_tem`, `prop_BC_TE_TM_tm` |
| `\eqref{def:op-T-ik}` (L625–632), PML transmission conditions & `\eqref{eq:lambdaPML-compact}` (L634–717), Remark (L721–731) | `impedanceTransOp_add`, `impedanceTransOp_smul`, `impedanceTransOp_diag`, `pmlStretchedCoord`, `pmlRightModeField_end_pec`, `pmlStretchedCurl_pmlRightModeField_te`, `pmlStretchedCurl_pmlRightModeField_tem`, `pmlStretchedCurl_pmlRightModeField_tm`, `re_I_mul_mul_one_add_I_mul_neg`, `tendsto_pmlModalSymbolTE_atTop`, `tendsto_pmlModalSymbolTM_atTop`, `tendsto_pmlModalSymbolTEM_atTop`, `tendsto_pmlModalSymbolTE_atTop_of_physical`, `tendsto_pmlModalSymbolTM_atTop_of_physical`, `tendsto_pmlModalSymbolTEM_atTop_of_physical` |
| `\ref{prop:mode-ite}` / `\eqref{eq:iterT-generic}` (L742–864) & extremal remark (L866–873) | `ModalFamily` (`eta`, `axialWavenumber`), `prop_mode_ite`, `prop_mode_ite_next_exists`, `isSchwarzIterate_mode_of_recursion`, `prop_TE_ite`, `prop_TE_ite_next_exists`, `isSchwarzIterate_te_of_recursion`, `prop_TEM_ite`, `prop_TEM_ite_next_exists`, `isSchwarzIterate_tem_of_recursion`, `prop_TM_ite`, `prop_TM_ite_next_exists`, `isSchwarzIterate_tm_of_recursion` |
| `\ref{prop:R-ite}` (L879–1005) & block Toeplitz remark (L1046–1076) | `schwarzLeftMat_mul_inv`, `schwarzRightMat_mul_inv`, `prop_R_ite`, `isBlockToeplitz_schwarzIterMatrix`, `isSchwarzIterate_te_of_iterMatrix`, `isSchwarzIterate_tem_of_iterMatrix`, `isSchwarzIterate_tm_of_iterMatrix` |
| `\ref{cor:MH-dictionary}` (L1011–1044) | `cor_MH_dictionary_impedance`, `cor_MH_dictionary_pml`, `cor_MH_dictionary_pml_symbols`, `cor_MH_dictionary_tem` |
| `\ref{thm:spectre-limit}` (L1083–1097) | `tendsto_spectralRadius_schwarzIterMatrix`, `tendsto_spectralRadius_schwarzIterMatrix_toReal`, `spectralRadius_schwarzIterMatrix_lt_one_of_max_lt_one`, `thm_spectre_limit_modal` |
| `\ref{prop:nilpotent}` (L1104–1168) | `schwarzIterMatrix_zero_pow`, `spectralRadius_schwarzIterMatrix_zero`, `schwarzIterMatrix_zero_mulVec_eq`, `prop_nilpotent_infinite_pml`, `erratum_nilpotent_limit_disproof` (`## Formalization Notes` #2) |
| Joint physical witnesses | `rectCrossSection_te_constant_mode_zero`, `disk_te_constant_mode_zero`, `rectCrossSection_pb_hx_modes`, `waveguideModes_joint_witness`, `nonvacuity_limitingSpectrum_witness`, `waveguide_dd_joint_witness`, `tem_annulus_witness` |
