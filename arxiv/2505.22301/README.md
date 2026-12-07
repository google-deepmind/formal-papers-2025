# Critical Ageing Correlators from Schrödinger-Invariance

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Malte Henkel and Stoimen Stoimenov, *Critical ageing correlators from
Schrödinger-invariance* (`arXiv:2505.22301v2`, *J. Phys. A: Math. Theor.* **58**, 49LT01, 2025).

## Source & Attribution

- **Title**: *Critical ageing correlators from Schrödinger-invariance*
- **Author(s)**: Malte Henkel, Stoimen Stoimenov
- **Copyright**: Copyright © 2025 Malte Henkel, Stoimen Stoimenov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.22301 (`arXiv:2505.22301v2`); DOI: https://doi.org/10.1088/1751-8121/ae2075; J. Phys. A Math. Theor. 58, 49LT01 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2505_22301/` and its supporting `PaperLib` modules are proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s,
zero megatheorem axioms, and zero open-conjecture axioms.

The formalization covers Sections 1–4, Figures 2–3, Table 1, and Appendix Eqs. `(A.1)`–`(A.6)` of
`stoimenov15-correlateur-arxiv.tex` (`arXiv:2505.22301v2`). Seven
small algebraic/typographical discrepancies between intermediate expressions and derived identities
in the source preprint are repaired in the main proofs and documented with explicit standard-axiom
counterexample theorems in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Formalization (`Papers.arxiv_2505_22301`)

- [Papers/arxiv_2505_22301.lean](Papers/arxiv_2505_22301/): umbrella module re-exporting all
  submodules below.
- [SchrodingerSymmetry.lean](Papers/arxiv_2505_22301/SchrodingerSymmetry.lean): 1D Schrödinger Lie algebra generators
  `schrodingerX`, `schrodingerY`, `schrodingerM0`, full commutator closure (`sch(1)`), and line
  403 erratum witness (`erratum_Ym_missing_r_counterexample`).
- [FreeHeatInvariance.lean](Papers/arxiv_2505_22301/FreeHeatInvariance.lean): invariance of the free 1D Schrödinger/heat
  operator `(2 M ∂_t - ∂_r^2) f = 0`, exact `δ = 1/4` threshold for `X_1`, heat kernel, and
  far-from-equilibrium time-power conjugation (Eqs. `(2.9)`–`(2.10)`).
- [ResponseKernels.lean](Papers/arxiv_2505_22301/ResponseKernels.lean): equilibrium and non-equilibrium two-point and
  three-point response kernels (Eqs. `(2.7)`, `(2.8)`, `(2.11)`, and `(3.1)`), 1D Ward identities,
  and line 426 counterexample (`erratum_threePoint_invariant_counterexample`).
- [CorrelatorDefs.lean](Papers/arxiv_2505_22301/CorrelatorDefs.lean): single-time/auto-correlator specializations
  (Eq. `(1.1)`), dynamical ageing scaling forms (Eqs. `(1.2a)`–`(1.2b)`), and the general correlator
  integral `corrGen` (Eq. `(3.2)`) with spatial translation, `O(d)`, and `z = 2` scaling covariance.
- [TwoTimeCorrelator.lean](Papers/arxiv_2505_22301/TwoTimeCorrelator.lean): reduced spatial kernel `psiKernel` (`Ψ`),
  two-time scaling form Eq. `(3.4)`, large-`y` asymptotics and exponent equality `λ_C = λ_R`
  (Eqs. `(3.5)` and `(1.2c)`), Appell `F₁` evaluation Eq. `(3.6)`, and Gaussian constant-kernel
  non-vacuity witness.
- [SingleTimeCorrelator.lean](Papers/arxiv_2505_22301/SingleTimeCorrelator.lean): rigorous `ε → 0⁺` derivation of the
  single-time integral Eq. `(3.7a)`, Gaussian reduction Eq. `(3.7c)`, Tricomi evaluation
  Eq. `(3.7d)`, and errata witnesses for lines 588/600 and 592.
- [GlauberIsing.lean](Papers/arxiv_2505_22301/GlauberIsing.lean): Section 1 physical-ageing predicate
  `UndergoesPhysicalAgeing`, Appendix Eq. `(A.3)` reduction, 1D Glauber–Ising model comparisons
  (Eqs. `(3.10)`, `(3.11)`, and `(3.13)`), `y → 1⁺` uniqueness of `ν = 0`, `ν = -1/2` divergence
  and `ν`-independent large-`y` collapse (Figure 3).
- [SphericalModel.lean](Papers/arxiv_2505_22301/SphericalModel.lean): critical spherical model (`d > 2`) response and
  correlator comparisons (Eqs. `(3.14)`–`(3.17)`), Table 1 exponent summary,
  and errata witnesses for lines 670, 678–680, and 687.

### Reusable Special-Function Infrastructure (`PaperLib`)

- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1Boundary`: boundary evaluations
  (Eqs. `(A.4)`–`(A.6)`) and `y → (1, 1)` continuity (`Real.tendsto_appellF1_one_one`) of Appell `F₁`.
- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.TricomiSpecialValues`: unit-interval
  integral representation of Tricomi's `U`, reduction to `erfc` (`U(1/2, 1/2; x)`), incomplete
  Gamma (`U(1, b; x)`), and `U(a, a+1; x) = x^{-a}`.

## Formalization Notes

All discrepancies listed below concern `stoimenov15-correlateur-arxiv.tex`
(`arXiv:2505.22301v2`, *Critical ageing correlators from Schrödinger-invariance* by Malte Henkel and
Stoimen Stoimenov). Each item is a localized algebraic/typographical discrepancy repaired directly
in the main Lean 4 formalization, accompanied by a standard-Lean-axioms counterexample theorem on
the literal formula.

1. **Spatial coordinate omitted in `Y_m`** (`stoimenov15-correlateur-arxiv.tex:403`, Eq. `(2.6)`):
   - *Printed*: `Y_m = -t^{m + 1/2} ∂_r - (m + 1/2) M t^{m - 1/2}`.
   - *Repair*: `-t^{m + 1/2} ∂_r - (m + 1/2) M t^{m - 1/2} r`, restoring the spatial factor `r`
     needed for `[Y_{1/2}, Y_{-1/2}] = M_0 = -M` (without `r`, the literal bracket vanishes
     identically).
   - *Formalization*: `Papers.arxiv_2505_22301.schrodingerY`, `schrodingerYLiteral`, and
     `erratum_Ym_missing_r_counterexample` in [SchrodingerSymmetry.lean](Papers/arxiv_2505_22301/SchrodingerSymmetry.lean).

2. **Squared coordinate differences in the 3-point invariant** (`stoimenov15-correlateur-arxiv.tex:426`, Eq. `(2.8)`):
   - *Printed*: `[r_{ac}^2 t_{bc} - r_{bc}^2 t_{ac}]^2 / (t_{ab} t_{ac} t_{bc})`.
   - *Repair*: `‖t_{bc} r_{ac} - t_{ac} r_{bc}‖^2 / (t_{ab} t_{ac} t_{bc})`, matching the form
     used later in Eq. `(3.2)` (line 526); under `(t, r) ↦ (λ^2 t, λ r)`, the literal formula
     scales by `λ^2` instead of being invariant.
   - *Formalization*: `Papers.arxiv_2505_22301.threePointSchrodingerInv`,
     `threePointSchrodingerInvLiteral`, and `erratum_threePoint_invariant_counterexample` in
     [ResponseKernels.lean](Papers/arxiv_2505_22301/ResponseKernels.lean).

3. **Gaussian exponent and normalization in single-time Eqs. `(3.7b)` and `(3.8)`**
   (`stoimenov15-correlateur-arxiv.tex:585, 588, 600`):
   - *Printed*: line 588 writes `exp(-(M / 2) R^2 / (t - u))` and line 600 writes
     `C_∞ = T Φ_∞ (2 π / M)^{d/2}`.
   - *Repair*: completing the square in Eq. `(3.7a)` (line 585) produces `exp(-M R^2 / (t - u))`
     (in agreement with the `ε → 0⁺` limit of Eq. `(3.2)`), whose Gaussian integral gives
     `(π / M)^{d/2}`, differing from the literal Eqs. `(3.7b)`/`(3.8)` by `2^{d/2}`.
   - *Formalization*: `Papers.arxiv_2505_22301.singleTimeCorrStep37`, `singleTimeCInf`,
     `singleTimeCorrLiteral38`, `singleTimeCInfLiteral`, and
     `erratum_singleTime_gaussianFactor_counterexample` in
     [SingleTimeCorrelator.lean](Papers/arxiv_2505_22301/SingleTimeCorrelator.lean).

4. **Gamma prefactor in single-time Tricomi evaluation Eq. `(3.7d)`**
   (`stoimenov15-correlateur-arxiv.tex:590, 592`):
   - *Printed*: `Γ(4 δ̃₂ - d / 2)` in front of `U(2 ξ̃₂ + 1, 4 δ̃₂ - d / 2; M r^2 / (4 t))`.
   - *Repair*: `Γ(2 ξ̃₂ + 1)`. In 1D Glauber–Ising (`d = 1, δ̃₂ = 1/4, ξ̃₂ = -1/4`), both arguments
     equal `1/2`, whereas for general `(d, δ̃₂, ξ̃₂)` (such as `d = 5, δ̃₂ = 5/4, ξ̃₂ = 0`) the two
     Gamma factors differ.
   - *Formalization*: `Papers.arxiv_2505_22301.singleTimeCorr_eq_tricomiU`,
     `singleTimeCorrLiteral310`, and `erratum_singleTime_gammaPrefactor_counterexample` in
     [SingleTimeCorrelator.lean](Papers/arxiv_2505_22301/SingleTimeCorrelator.lean).

5. **Omitted `s^{-d/2}` prefactor in spherical two-time response Eq. `(3.14)`**
   (`stoimenov15-correlateur-arxiv.tex:670`):
   - *Printed*: `(4 π)^{-d/2} y^{-Ϝ/2} (y - 1)^{-d/2} exp(-r^2 / (2 (t - s)))`.
   - *Repair*: `(4 π)^{-d/2} s^{-d/2} y^{-Ϝ/2} (y - 1)^{-d/2} exp(-r^2 / (2 (t - s)))`, restoring
     the waiting-time factor `s^{-d/2}` from `(4 π (t - s))^{-d/2}` required by Eq. `(3.1a)` with
     `a = d/2 - 1`.
   - *Formalization*: `Papers.arxiv_2505_22301.sphericalTwoTimeResponse`,
     `sphericalTwoTimeResponseLiteral`, and `erratum_sphericalResponse_missing_s_counterexample` in
     [SphericalModel.lean](Papers/arxiv_2505_22301/SphericalModel.lean).

6. **Normalization factor in spherical auto-correlator Eq. `(3.15)`**
   (`stoimenov15-correlateur-arxiv.tex:678, 680`):
   - *Printed*: line 678 has prefactor `(4 π)^{-d/2 + 1} 2 T_c`, while line 680 changes this
     to `2 T_c / (4 π)^{d/2}` alongside `(2 / (y + 1))^{d/2}`.
   - *Repair*: evaluating the Euler integral on line 678 factors out `(y + 1)^{-d/2}` rather than
     `(2 / (y + 1))^{d/2}`, so line 678 differs from literal line 680 by `(4 π) / 2^{d/2}`.
   - *Formalization*: `Papers.arxiv_2505_22301.sphericalAutoCorrIntegral`,
     `sphericalAutoCorrHypergeom`, `sphericalAutoCorrLiteral680`, and
     `erratum_sphericalAutoCorr_prefactor_counterexample` in [SphericalModel.lean](Papers/arxiv_2505_22301/SphericalModel.lean).

7. **Sign of `ν` in `(y - 1)` power in spherical auto-correlator Eq. `(3.16)`**
   (`stoimenov15-correlateur-arxiv.tex:683, 687`):
   - *Printed*: `(y - 1)^{-ν}` on line 687.
   - *Repair*: `(y - 1)^{+ν}` from Eq. `(3.6)` (line 567) upon substituting `δ = δ̃₂ = d / 4`.
     Both agree when `ν = 0` (`Ψ(Y) = Ψ_∞`, line 683), and differ by `(y - 1)^{2 ν}` for `ν ≠ 0`.
   - *Formalization*: `Papers.arxiv_2505_22301.sphericalAutoCorrRepaired687`,
     `sphericalAutoCorrLiteral687`, and `erratum_sphericalAnsatz_sign_counterexample` in
     [SphericalModel.lean](Papers/arxiv_2505_22301/SphericalModel.lean).
