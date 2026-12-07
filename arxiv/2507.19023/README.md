# Modulus of continuity for solutions of non-local heat equations (`arXiv:2507.19023v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ben Andrews and Sophie Chen, *Modulus of continuity for solutions of non-local heat equations* (`arXiv:2507.19023v5`).

## Source & Attribution

- **Title**: *Modulus of continuity for solutions of non-local heat equations*
- **Author(s)**: Ben Andrews, Sophie Chen
- **Copyright**: Copyright © 2026 Ben Andrews, Sophie Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19023 (`arXiv:2507.19023v5`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All Lean declarations reside in `namespace Papers.arxiv_2507_19023`, exported from [`Papers/arxiv_2507_19023.lean`](Papers/arxiv_2507_19023/):

| Module | Paper Section | Key Declarations |
|---|---|---|
| [`Defs.lean`](Papers/arxiv_2507_19023/Defs.lean) | Sec. 1–3 | `nonlocalOp`, `truncatedNonlocalOp`, `HasPVNonlocalOp`, `pvNonlocalOp`, `IsModulusOfContinuity`, `IsRadialNonnegAntitoneKernel`, `IsRadialNonnegAntitoneSingularKernel`, `oddExtension`, `reducedKernel`, `regionalFracEnergy` |
| [`RnModulus.lean`](Papers/arxiv_2507_19023/RnModulus.lean) | Sec. 2.1 (Theorem 2.3, Remark 2.13) | `coupling_by_reflection_nonlocalOp_sub_le_barrier`, `nonlocal_modulus_of_continuity_Rn`, `planarExtension_solves_nonlocal_heat`, `planarExtension_isModulusOfContinuity`, `planarExtension_modulus_attained` |
| [`TruncatedReflection.lean`](Papers/arxiv_2507_19023/TruncatedReflection.lean) | Sec. 2.2 (Lemma 2.14) | `truncated_reflection_identity`, `truncated_reflection_remainder_tendsto_zero`, `integrable_levy_reducedKernel`, `hasPVNonlocalOp_of_isLocC11`, `pvNonlocalOp_eq_reducedKernel_of_isLocC11` |
| [`SingularModulus.lean`](Papers/arxiv_2507_19023/SingularModulus.lean) | Sec. 2.2 (Theorem 2.17, fractional Laplacian Remark) | `nonlocal_pv_modulus_of_continuity_Rn`, `fracKernel`, `hasPVNonlocalOp_fracKernel_eq_symmetric`, `pvNonlocalOp_fracKernel_eq_symmetric` |
| [`FractionalBarrier.lean`](Papers/arxiv_2507_19023/FractionalBarrier.lean) | App. A (Proposition A.8) | `fracBarrier`, `fracBarrierOp`, `hasPVNonlocalOp_fracBarrier`, `prop_frac_lap_reg_fn`, `fracBarrierOp_zero_pos` |
| [`Regional1DDisproof.lean`](Papers/arxiv_2507_19023/Regional1DDisproof.lean) | Sec. 3.1 (Conjecture 3.3) | `Regional1DModulusHyp`, `regional_1d_hypotheses_nonempty`, `thm_1d_mod_cont_reg_disproof`, `thm_1d_mod_cont_reg_neg`, `regional_1d_translation_gap` |
| [`Regional1DSmoothDisproof.lean`](Papers/arxiv_2507_19023/Regional1DSmoothDisproof.lean) | Sec. 3.1 (Conjecture 3.3) | `Regional1DConjectureHyp`, `Regional1DModulusConjecture`, `mollifiedBoxKernel1D`, `smooth_regional_1d_counterexample`, `not_regional1DModulusConjecture` |
| [`RegionalCounterexample.lean`](Papers/arxiv_2507_19023/RegionalCounterexample.lean) | Sec. 3.2–3.3 (Conjecture 3.31, variational Rayleigh quotient) | `thinRect_lambdaTwo_pos`, `fixedDiamRect_lambdaTwo_pos`, `thinRect_energy_eq_shear`, `thinRect_shear_integral_three_regime_le`, `thinRect_rayleigh_three_regime_le`, `fixedDiamRect_lambdaTwo_tendsto_zero`, `no_positive_diameter_lower_bound`, `NonlocalRegionalModulusConjecture` |
| [`RegionalNdDisproof.lean`](Papers/arxiv_2507_19023/RegionalNdDisproof.lean) | Sec. 3.2 & App. B | `thinCylinder`, `boxKernelNd`, `smoothKernelNd`, `tendsto_normSliceBoxKernel_L1`, `tendsto_smoothKernelNd_L1`, `nonlocalCompactCLM` |
| [`RegionalNdCounterexample.lean`](Papers/arxiv_2507_19023/RegionalNdCounterexample.lean) | Sec. 3.2 & App. B (Proposition 3.36) | `ndSmoothSol`, `ndComparisonSol`, `ndSmoothPhi`, `nd_smooth_conjectureHyp`, `prop_nd_counterexample_smooth_witness`, `prop_nd_counterexample` |
| [`NonlinearModulus.lean`](Papers/arxiv_2507_19023/NonlinearModulus.lean) | Sec. 4 (Theorem 4.2) | `lipschitz_on_Ici_of_hasDerivWithinAt_bound`, `nonlocal_nonlinear_modulus_of_continuity_Rn` |
| [`NonlinearPVModulus.lean`](Papers/arxiv_2507_19023/NonlinearPVModulus.lean) | Sec. 4 Remark & Sec. 2.2 Remark | `nonlocal_nonlinear_pv_modulus_of_continuity_Rn`, `nonlocal_fracLaplacian_modulus_of_continuity_Rn`, `nonlocal_nonlinear_fracLaplacian_modulus_of_continuity_Rn` |
| [`NonvacuityWitnesses.lean`](Papers/arxiv_2507_19023/NonvacuityWitnesses.lean) | Sec. 2.1, 2.2, 4 | `thm_modulus_Rn_hypotheses_nonempty`, `thm_pv_modulus_Rn_hypotheses_nonempty`, `thm_mod_cont_nonlin_hypotheses_nonempty`, `thm_nonlinear_pv_hypotheses_nonempty` |

## Formalized Results (`main.tex`)

- **Section 2.1 — Non-local heat equation on $\mathbb{R}^n$, integrable kernels** (`RnModulus.lean`):
  - Theorem 2.3 (`main.tex:320-343`): `nonlocal_modulus_of_continuity_Rn`, proved via coupling-by-reflection (`coupling_by_reflection_nonlocalOp_sub_le_barrier`, incorporating Figure 1 / `reflection.png` at `main.tex:397-401`) and a continuous spatial barrier $\Psi \ge 1$ with $L_{\mathbb{R}^n}\Psi \le K$.
  - Remark 2.13 (`main.tex:519-613`): `planarExtension_solves_nonlocal_heat`, `planarExtension_isModulusOfContinuity`, `planarExtension_modulus_attained`.
- **Section 2.2 — Singular and principal-value kernels** (`TruncatedReflection.lean`, `SingularModulus.lean`):
  - Lemma 2.14 (`main.tex:633-663`): `truncated_reflection_identity`, `truncated_reflection_remainder_tendsto_zero`, plus the Lévy-condition reduction (`integrable_levy_reducedKernel`, `hasPVNonlocalOp_of_isLocC11`, `pvNonlocalOp_eq_reducedKernel_of_isLocC11`).
  - Theorem 2.17 (`main.tex:946-1024`): `nonlocal_pv_modulus_of_continuity_Rn`.
  - Remark (`main.tex:1530-1558`): fractional Laplacian specialization `fracKernel`, `hasPVNonlocalOp_fracKernel_eq_symmetric`, `pvNonlocalOp_fracKernel_eq_symmetric`, and `nonlocal_fracLaplacian_modulus_of_continuity_Rn` (`NonlinearPVModulus.lean`).
- **Section 3.1 — Regional heat equation, 1D case** (`Regional1DDisproof.lean`, `Regional1DSmoothDisproof.lean`):
  - Conjecture 3.3 (`main.tex:1758-1781`): formalized in `Regional1DModulusConjecture` (`Regional1DSmoothDisproof.lean`) and `Regional1DModulusHyp` (`Regional1DDisproof.lean`).
  - Smooth compactly supported refutation (`main.tex:1788-2436`): `smooth_regional_1d_counterexample`, `not_regional1DModulusConjecture` (`Regional1DSmoothDisproof.lean`).
  - Complementary box-kernel refutation: `regional_1d_hypotheses_nonempty`, `thm_1d_mod_cont_reg_disproof`, `thm_1d_mod_cont_reg_neg`, `regional_1d_translation_gap` (`Regional1DDisproof.lean`).
- **Section 3.2 & Appendix B — Regional heat equation, higher dimensions** (`RegionalCounterexample.lean`, `RegionalNdDisproof.lean`, `RegionalNdCounterexample.lean`):
  - Conjecture 3.31 (`main.tex:2443-2509`): `NonlocalRegionalModulusConjecture`.
  - Proposition 3.36 (`main.tex:2511-2513`) and Appendix B (`main.tex:3395-3975`): `prop_nd_counterexample_smooth_witness` and `prop_nd_counterexample`, constructing the thin-cylinder smooth counterexample in every dimension $n + 1 \ge 2$.
- **Section 3.3 — Counterexample to a nonlocal Payne–Weinberger inequality** (`RegionalCounterexample.lean`):
  - Variational Rayleigh quotient positivity and $\lambda_2 \to 0$ on thin fixed-diameter rectangles (`main.tex:2552-2831`): `thinRect_lambdaTwo_pos`, `fixedDiamRect_lambdaTwo_pos`, `thinRect_energy_eq_shear`, `thinRect_shear_integral_three_regime_le`, `thinRect_rayleigh_three_regime_le`, `thinRect_lambdaTwo_tendsto_zero`, `fixedDiamRect_lambdaTwo_tendsto_zero`, `no_positive_diameter_lower_bound`.
- **Section 4 — Non-linear non-local heat equation on $\mathbb{R}^n$** (`NonlinearModulus.lean`, `NonlinearPVModulus.lean`):
  - Theorem 4.2 (`main.tex:2847-2874`): `nonlocal_nonlinear_modulus_of_continuity_Rn` for $u_t = L_{\mathbb{R}^n} u + q(|Du|)$.
  - Remark (`main.tex:2946-2974`): `nonlocal_nonlinear_pv_modulus_of_continuity_Rn` and `nonlocal_nonlinear_fracLaplacian_modulus_of_continuity_Rn`.
- **Appendix A — Fractional Laplacian barrier** (`FractionalBarrier.lean`):
  - Proposition A.8 (`main.tex:3041-3042`) and Remark (`main.tex:3389-3391`): `prop_frac_lap_reg_fn` and `fracBarrierOp_zero_pos` for $\Psi(x) = (1 + |x|^2)^{\alpha/2}$ with $0 < \alpha < 2s$.
- **Joint-Hypothesis Non-Vacuity** (`NonvacuityWitnesses.lean`):
  - Explicit unconditional non-degenerate witnesses (`thm_modulus_Rn_hypotheses_nonempty`, `thm_pv_modulus_Rn_hypotheses_nonempty`, `thm_mod_cont_nonlin_hypotheses_nonempty`, `thm_nonlinear_pv_hypotheses_nonempty`).

## Formalization Notes

- **Tacit regularity, integrability, and boundedness hypotheses**: Following standard PDE conventions in `main.tex`, the formalized theorems make explicit the standing global boundedness and continuity/differentiability hypotheses on $u$ and $\varphi$, $C^{1,1}_{\mathrm{loc}}$ spatial regularity and boundedness for principal-value convergence of $L_K$ (`TruncatedReflection.lean`, `SingularModulus.lean`, `NonlinearPVModulus.lean`), and reduced-kernel integrability of the odd extension of $\varphi$ (`NonlinearModulus.lean`). In `RnModulus.lean`, `nonlocal_modulus_of_continuity_Rn` generalizes the regularisation barrier $\Psi \ge 1$ to any continuous function satisfying the growth and $L_{\mathbb{R}^n}\Psi \le K$ hypotheses (without requiring radiality or smoothness on $\Psi$).
- **Complementary 1D box-kernel counterexample**: Alongside the paper's smooth compactly supported mollified-kernel refutation of the 1D regional conjecture (Conjecture 3.3) in `Regional1DSmoothDisproof.lean`, `Regional1DDisproof.lean` provides an explicit piecewise-constant box-kernel counterexample (`thm_1d_mod_cont_reg_disproof`, `thm_1d_mod_cont_reg_neg`, `regional_1d_translation_gap`) under the hypothesis bundle `Regional1DModulusHyp`.
- **Diagrams**: The geometric reflection pairing in Figure 1 (`reflection.png`, `main.tex:397-401`) was inspected directly and formalized in `RnModulus.lean`.

## Verification

Build and check all modules under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
```
