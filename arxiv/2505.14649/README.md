# Skyrmion Stacking in Stray Field-Coupled Ultrathin Ferromagnetic Multilayers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in *Skyrmion stacking in stray field-coupled ultrathin ferromagnetic multilayers*.

## Formalization Notes

Source checked: `multilayers.tex` (`arXiv:2505.14649`).

None.

## Source & Attribution

- **Title**: *Skyrmion stacking in stray field-coupled ultrathin ferromagnetic multilayers*
- **Author(s)**: N. J. Dubicki, V. V. Slastikov, A. Bernand-Mantel, C. B. Muratov
- **Copyright**: Copyright © 2025 N. J. Dubicki, V. V. Slastikov, A. Bernand-Mantel, C. B. Muratov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14649 (`arXiv:2505.14649v1`); DOI: https://doi.org/10.1007/s00332-025-10223-x; J. Nonlin. Sci. 36, 7 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s.

**Formalized scope**:
- **Sections 2–3**: Multilayer model parameters, rescaling relations, exact stray-field interaction kernels $K_{vv}^u$, $K_{vs}^u$, $K_{sv}^u$, $K_{ss}^u$, closed-form evaluations in terms of $\mathrm{arsinh}$ and square roots, exact 2D planar integrals (`eq:intKss`, `eq:intKvs`), algebraic surface-surface identity, and small-$\delta$ asymptotic expansions (`eq:Kvvs`, `eq:Kvs`, $K_{ss}^u$).
- **Section 4**: Bessel-product interaction kernels $F_{vv}$, $F_{ss}$, $F_{vs}$ (`eq:Fvvdef`, `eq:Fssdef`, `eq:Fvsdef`), integrability, symmetries, strict $|J_0(x)| < 1$ and $\lambda = 0$ dominance bounds, joint continuity, exact normalizations $F_{vv}(1, 0) = F_{ss}(1, 0) = F_{vs}(1, 0) = 1$, exact complete elliptic integral formulas for $F_{vv}(\alpha, 0)$ and $F_{ss}(\alpha, 0)$ (`eq:Fvv0`, `eq:Fss0`), rational-logarithmic formula for $F_{vs}(\alpha, 0)$ (`eq:Fvs0`), and the exact closed form for $F_{vs}(1, \lambda)$ ($\lambda > 0$).
- **Appendix**: Full proofs of **Lemma 1** (`l:Fvvss`) via the elliptic derivative cascades and **Lemma 2** (`l:Fvs`, `eq:Fvs2`) via the hyperbolic symmetrization identity.
- **Section 5**: Exact $L_n$-minimization ($L_n = \rho_n^{-1}$) reducing $F_N(\{\rho_n, \theta_n, L_n, \mathbf{r}_n\})$ to $F_N(\{\rho_n, \theta_n, \mathbf{r}_n\})$, strict convexity of the self-anisotropy term on $(0, \bar{L}_0^{-1})$, and a full proof of **Theorem 1** (`t:FN`) establishing existence of global minimizers for fixed skyrmion positions under the standing positivity condition $0 < \bar\delta < \bar\delta_0$ and $|\bar\kappa| < \bar\delta_0$.
- **Section 6**: Full proof of **Theorem 2** (`t:bilayer`, `eq:rho2`) giving existence and complete characterization of global minimizers of the zero-DMI bilayer energy $F_2$ (concentric anti-parallel Néel skyrmions with $\mathbf{r}_1 = \mathbf{r}_2$, $\theta_1 = 0$, $\theta_2 = -\pi$, and equal radius $\rho_1 = \rho_2 = \rho$ expressed via the lower real Lambert branch $W_{-1}$), together with the symmetric equal-radius angle minimization formula.

**Outside formal scope**: The heuristic 3D-to-2D micromagnetic asymptotics, continuum-functional antiparallel bilayer reduction ($\bar{E}_2 = 2\bar{E}^\pm$), and truncated Belavin–Polyakov ansatz expansions invoking external estimates, the `Mathematica`-derived elliptic formulas for $F_{vv}(1, \lambda)$ and $F_{ss}(1, \lambda)$ at $\lambda > 0$, and the `MuMax3` micromagnetic simulations in Section 6 are not formalized.

## Module Structure

| Module | Source sections / labels | Main declarations (`Papers.arxiv_2505_14649`) |
|:--- |:--- |:--- |
| `InteractionKernels.lean` | Sections 2–3 (`eq:K`, `eq:dQ`, `eq:Qkappa`, `eq:intKss`, `eq:intKvs`, `eq:Kvvs`, `eq:Kvs`) | `kernelVV`, `kernelVS`, `kernelSV`, `kernelSS`, `kernelVV_eq_closed_form`, `kernelVS_eq_closed_form`, `integral_planar_kernelSS`, `integral_planar_kernelVS`, `kernelVV_asymptotic`, `kernelVS_asymptotic`, `kernelSS_asymptotic` |
| `BesselInteractions.lean` | Section 4 (`eq:Fvvdef`, `eq:Fssdef`, `eq:Fvsdef`), Section 5 ($K_0$ bound) | `Fvv`, `Fss`, `Fvs`, `abs_besselJ_zero_lt_one`, `abs_Fvv_lt_zero`, `abs_Fss_lt_zero`, `abs_Fvs_lt_zero`, `continuousOn_Fvv`, `continuousOn_Fss`, `continuousOn_Fvs`, `besselK_zero_lt_max_neg_log_add_one`, `exists_Fss_zero_le_mul_cube_log`, `exists_Fvs_zero_le_mul_cube_log` |
| `BesselClosedForms.lean` | Section 4 (`eq:Fvv0`, `eq:Fss0`, `eq:Fvs0`), Section 6 ($F_{vs}(1, \lambda)$) | `Fvv_one_zero`, `Fss_one_zero`, `Fvs_one_zero`, `Fvv_zero_eq_elliptic`, `Fss_zero_eq_elliptic`, `Fvs_zero_eq_closed`, `Fvs_one_eq_closed` |
| `EnergyDefs.lean` | Sections 4–6 (`energy01`, `energy02`, `eq:ANrn`, `eq:L0bar`, `energy022`, `eq:rho2`) | `L0Bar`, `admissibleSet`, `energyFNFull`, `energyFN`, `energyFNFull_ge_energyFN`, `energyFNFull_eq_energyFN_iff`, `strictConvexOn_selfAnisotropyTerm`, `energyF2`, `energyF2_eq_energyFN`, `bilayerRadialEnergy`, `bilayerOptimalRadius` |
| `AppendixBounds.lean` | Appendix (`l:Fvvss`, `l:Fvs`, `eq:Fvs2`) | `lemma_Fvv_Fss`, `lemma_Fvs`, `Fvv_le_one_and_eq_iff`, `Fss_le_one_and_eq_iff`, `abs_Fvs_add_inv_le_two_and_eq_iff`, `Fvs_zero_add_inv_eq_hyperbolic` |
| `EnergyLandscape.lean` | Section 5 (`t:FN`, `energy0222`, `energy02221`) | `exists_angle_minimizer`, `energyFNReduced`, `energyFN_lower_bound`, `compact_minimizer_pos`, `compact_minimizer_lt_inv`, `theorem_FN_minimizer`, `theorem_FN_minimizer_nonvacuous` |
| `BilayerMinimizer.lean` | Section 6 (`t:bilayer`, `eq:rho2`, `11`) | `bilayerAngleQuad`, `bilayerAngleQuad_eq_zero_iff`, `energyF2_ge_radial_sum`, `energyF2_eq_radial_sum_iff`, `bilayerDeltaThreshold`, `is_bilayer_minimizer_iff`, `theorem_bilayer_minimizer`, `symmetric_bilayer_angle_min`, `theorem_bilayer_minimizer_nonvacuous` |

The formalization uses `Real.lambertWLower` from `PaperLib.Analysis.SpecialFunctions.LambertLower` for the lower real branch $W_{-1}$ of the Lambert $W$ function appearing in Theorem 2 (`eq:rho2`), alongside `Real.besselJ`, `Real.besselK`, `TauCeti.Real.legendreK`, `TauCeti.Real.legendreEc`, and `Real.eulerMascheroniConstant`.
