# Complexity of Radon Transforms (`arXiv:2506.18911v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of I. V. Anikin, *Complexity of Radon transforms*,
*Natural Sci.Rev.* 2 (2025) 5, 100501 (`arXiv:2506.18911v3`).

## Overview & Scope

This formalization covers all mathematical definitions, equations, and theorems in Sections 1–5
of `arXiv:2506.18911v3` (`Radon-Complex-v6-ar2.tex`), verified
completely without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Fourier Slice Theorem & Regularity (`Defs.lean`, `FourierSlice.lean`)**:
   - Planar Radon transform $\mathcal{R}[f](\tau, \varphi)$ and 2D angular-frequency Fourier
     transform $\mathcal{F}[f](\vec{\mathbf{q}})$ in Cartesian and polar coordinates
     (Section 2, Eqs. (2.1)–(2.3)).
   - Slope-parameterized shear proof (Section 2, Eqs. (2.5)–(2.6)), Cartesian and polar 2D Fourier
     inversion (Section 2, Eqs. (2.7)–(2.8)), and uniform Schwartz decay bounds for
     $\mathcal{R}[f](\tau, \varphi)$ and its radial derivatives.
2. **Linearity, Quadrant Holonomy & Defect Extraction (`QuadrantHolonomy.lean`)**:
   - Slice linearity (Section 3, Eq. (3.1)) and quadrant characteristic decomposition (Section 3,
     Eqs. (3.2)–(3.3) and (3.11)).
   - Half-turn and full-turn branch identities (Section 3, Eqs. (3.5)–(3.8)), non-trivial quadrant
     holonomy (Section 3, Eq. (3.9)) with an explicit isotropic Gaussian witness, defect extraction
     from an even background (Section 3, Eq. (3.12)), and one-sided radial boundary jump
     discontinuity (Section 3, Eq. (3.10)).
3. **Hadamard Finite Part & Regularized Inversion (`HadamardFinitePart.lean`, `RegularizedInversion.lean`, `FullCircleRecovery.lean`)**:
   - Regularized pole kernels $\delta_+(\eta) = -i(\eta - i\varepsilon)^{-1}$ (Section 2, Eq. (2.10))
     and $-(\eta - i\varepsilon)^{-2}$, Hadamard finite-part functional $\mathcal{P}/\eta^2$, and
     Sokhotski--Plemelj distributional limit on $\mathcal{S}(\mathbb{R}; \mathbb{C})$.
   - $\varepsilon$-regularized Radon inversion $F_\varepsilon$ (Section 2, Eq. (2.9)), symmetric
     Hadamard principal-value operator $F_S$ (Section 5, Eq. (5.5)), antisymmetric boundary
     operator $F_A$ (Section 5, Eq. (5.6)), and universal decomposition
     $\lim_{\varepsilon \to 0^+} F_\varepsilon(x) = F_S(x) + F_A(x)$ (Section 5, Eq. (5.4)).
   - Full-circle vanishing $F_A(x) = 0$ and exact inversion $F_S(x) = f(x)$ on $[0, 2\pi)$, real and
     imaginary component decompositions, and a concrete Gaussian witness with $F_A \neq 0$ on
     $[0, \pi/2]$.
4. **3D-to-2D Hybrid Transforms & End-to-End Reconstruction (`HybridWigner.lean`, `HybridReconstruction.lean`)**:
   - Continuous and discrete-slice hybrid (Wigner-like) transforms $F(x_1, x_2; k)$ and
     $\widetilde{F}(x_1, x_2; k)$ (Section 4, Eq. (4.1); Section 5, Eqs. (5.1)–(5.2)), Schwartz lifts,
     commutativity with $\mathcal{R}$ (Section 5, Eq. (5.3)), and non-reality witnesses
     ($\operatorname{Im} \neq 0$).
   - End-to-end 3D reconstruction (Section 5, Eq. (5.7)) combining full-circle regularized Radon
     inversion with 1D inverse Fourier integration, finite uniform-grid DFT synthesis, and Bohr
     ergodic means on arbitrary non-uniform transverse slice grids, together with complex and
     restricted-angle component witnesses.

## Module Map

- [`Papers/arxiv-2506.18911.lean`](Papers/arxiv_2506_18911/) — top-level umbrella importing all modules below.
- [`Defs.lean`](Papers/arxiv_2506_18911/Defs.lean) — planar geometry, Radon/Fourier operators, angular measures, quadrant indicators, and hybrid transforms.
- [`FourierSlice.lean`](Papers/arxiv_2506_18911/FourierSlice.lean) — Fourier slice theorem, polar Fourier inversion, and Schwartz slice regularity.
- [`QuadrantHolonomy.lean`](Papers/arxiv_2506_18911/QuadrantHolonomy.lean) — quadrant holonomy, defect extraction, and boundary jump discontinuity.
- [`HadamardFinitePart.lean`](Papers/arxiv_2506_18911/HadamardFinitePart.lean) — Hadamard finite part $\mathcal{P}/\eta^2$ and Sokhotski--Plemelj regularization.
- [`HybridWigner.lean`](Papers/arxiv_2506_18911/HybridWigner.lean) — 3D-to-2D hybrid transforms, non-reality witnesses, and transverse reconstruction.
- [`RegularizedInversion.lean`](Papers/arxiv_2506_18911/RegularizedInversion.lean) — $\varepsilon$-regularized Radon inversion $F_\varepsilon = F_S + F_A$ and convergence.
- [`FullCircleRecovery.lean`](Papers/arxiv_2506_18911/FullCircleRecovery.lean) — full-circle recovery, real/imaginary splitting, and restricted-angle witness.
- [`HybridReconstruction.lean`](Papers/arxiv_2506_18911/HybridReconstruction.lean) — end-to-end 3D hybrid Radon reconstruction and complex/restricted-angle witnesses.

## Formalization Notes

Reference source: `Radon-Complex-v6-ar2.tex` (`arXiv:2506.18911v3`).

- **Half-line pole regularization factor (Section 2, Eq. (2.10))**: In Eq. (2.10), the manuscript
  writes $\int_0^{+\infty} e^{-i\lambda(\eta - i\varepsilon)}\,d\lambda = (\eta - i\varepsilon)^{-1}$,
  suppressing the multiplicative factor $-i$. The formalization evaluates the exact integral as
  `poleRegKernel ε η = -i / (η - iε)` (`poleRegKernel_eq` in `HadamardFinitePart.lean`);
  differentiating with respect to $\eta$ removes $-i$ and produces the exact dipole kernel
  `lambdaPoleRegKernel ε η = -((η - iε)^2)⁻¹` (`lambdaPoleRegKernel_eq`,
  `lambdaPoleRegKernel_eq_deriv`) used throughout the regularized inversion.
- **Explicit $(2\pi)^{-2}$ normalizations and analytic hypotheses (Sections 2 & 5, Eqs. (2.7)–(2.9),
  (5.4)–(5.6))**: The manuscript absorbs Fourier normalization constants into bracketed integration
  measures such as $(d\tau)$ and $(d\eta)$. The formalization writes the $(2\pi)^{-2}$ prefactor
  explicitly in Cartesian and polar 2D Fourier inversion (`fourier2D_inversion`,
  `fourier2D_polar_inversion`, `fourier2D_polar_inversion_schwartz` in `FourierSlice.lean`) and in
  the regularized inversion operators `radonInvReg`, `radonInvSymm`, and `radonInvAntiSymm`
  (`RegularizedInversion.lean`), stated under explicit $L^1$/continuity or Schwartz-space hypotheses
  (`𝓢(ℝ², ℂ)`) and for any finite angular measure $\mu$. In the shear-coordinate derivation,
  `radonSlopeTransform` is separated from `radonTransform2D` with the explicit $|\cos\varphi|^{-1}$
  Jacobian bridge for $\cos\varphi \neq 0$.
- **Quadrant localization and even background in defect extraction (Section 3, Eqs. (3.5)–(3.12))**:
  In `QuadrantHolonomy.lean`, the quadrant indicators $\Theta_I$ and $\Theta_{III}$ are retained
  explicitly inside the Radon projections, and the non-trivial holonomy inequalities
  (`radonTransform2D_holonomy_ne`, `radonTransform2D_defect_holonomy_ne`) include the nonvanishing
  hypothesis $\mathcal{R}[g_1 \Theta_I](\tau, \varphi) \neq 0$ (witnessed by an isotropic Gaussian).
  For background-subtracted defect extraction (`radonTransform2D_defect_extract`,
  `radonTransform2D_mul_thetaIII_add_pi_eq_mul_thetaI`), the formalization states the explicit
  evenness hypothesis `∀ x, g₂ (-x) = g₂ x` needed to match the background between $\Omega_I$ and
  $\Omega_{III}$ (accounting for the measure-zero intersection of non-central lines with the
  coordinate axes).
- **Real and imaginary component splitting of $F_S$ and $F_A$ (Section 5, Eqs. (5.5)–(5.6))**:
  Section 5 informally notes that $F_S$ is determined by $\operatorname{Re}\{\mathcal{R}[F]\}$ and
  $F_A$ is related to $\operatorname{Im}\{\mathcal{R}[F]\}$. For a general complex Radon image,
  `re_radonInvSymm_eq`, `im_radonInvSymm_eq`, `re_radonInvAntiSymm_eq`, and
  `im_radonInvAntiSymm_eq` (`FullCircleRecovery.lean`) establish the exact splitting:
  $\operatorname{Re}\{\mathcal{R}[F]\}$ determines $\operatorname{Re}(F_S)$ and
  $\operatorname{Im}(F_A)$, while $\operatorname{Im}\{\mathcal{R}[F]\}$ determines
  $\operatorname{Im}(F_S)$ and $\operatorname{Re}(F_A)$. In particular, when
  $\operatorname{Im}\{\mathcal{R}[F]\} = 0$, $F_S$ is purely real and $F_A$ is purely imaginary
  (`im_radonInvSymm_and_re_radonInvAntiSymm_of_im_eq_zero`).
- **Discrete slice reconstruction hypotheses (Sections 4–5, Eqs. (4.1), (5.2), (5.7))**: To invert
  the finite exponential sum $\widetilde{F}(x_1, x_2; k)$ back to individual transverse slices
  $f(x_1, x_2, z_n)$, the formalization establishes two explicit regimes: exact finite $N$-mode
  inverse DFT synthesis on uniform slice grids $z_j = z_0 + \Delta j$ with $\Delta \neq 0$ and
  `[NeZero N]` (`eq_sum_discreteHybridWigner_uniform`,
  `eq_sum_radonInvSymm_discreteHybridWigner_uniform`), and Bohr ergodic mean convergence on
  arbitrary injective slice grids `zs : Fin N → ℝ` (`tendsto_bohrMean_discreteHybridWigner`,
  `tendsto_bohrMean_radonInvSymm_discreteHybridWigner`).

## Source & Attribution

- **Title**: *Complexity of Radon transforms*
- **Author**: I. V. Anikin
- **Journal & DOI**: *Natural Sci.Rev.* 2 (2025) 5, 100501 (`DOI: 10.54546/NaturalSciRev.100501`, published 2025-08-24)
- **Preprint**: `arXiv:2506.18911v3` (<https://arxiv.org/abs/2506.18911>)
- **Copyright**: Copyright © 2025 I. V. Anikin
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: Provided without warranties of any kind, as set forth in CC BY 4.0 Section 5
  (Disclaimer of Warranties and Limitation of Liability).
- **Modifications**: Adapted work consisting of an AI-generated Lean 4 formalization and documentation
  translating the mathematical definitions, statements, and proofs of `arXiv:2506.18911v3`.
- **Non-Endorsement**: No endorsement of this formalization by the original author is implied.
