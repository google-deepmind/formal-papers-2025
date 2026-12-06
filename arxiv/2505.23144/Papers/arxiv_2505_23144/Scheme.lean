module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangyang Cao, Qian Huang, Julian
   Koellermeier, Alexander Kurganov, Yongle Liu, "Flux Globalization Based Well-Balanced
   Path-Conservative Central-Upwind Schemes for Shallow Water Linearized Moment Equations",
   arXiv:2505.23144, https://arxiv.org/abs/2505.23144. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import Papers.arxiv_2505_23144.Reconstruction
public import Papers.arxiv_2505_23144.SteadyStates

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Module

/-!
# Flux-Globalization Well-Balanced Path-Conservative Central-Upwind Scheme

This module formalizes Sections 3.2–3.3 (together with the semi-discrete ODE and local wave-speed
setup of Section 3, Remark 3.2, and the non-well-balanced contrast from Section 4) of Cao, Huang,
Koellermeier, Kurganov, and Liu (`arXiv:2505.23144`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_23144.trapPathQuad`, `globalSourceMinus`, `globalSourcePlus`,
  `globalFluxMinus`, `globalFluxPlus`, `globalFlux_eq_of_eqVars_const`: path-conservative
  trapezoidal quadratures $\bm B_k$ and $\bm B_{\bm\Psi, k+1/2}$, recursive interface global
  sources and fluxes, jump identities, and Remark 3.2 constancy for constant equilibrium variables.
- `Papers.arxiv_2505_23144.hswlmeWaveSpeed`, `localSpeedPlus`, `localSpeedMinus`,
  `localSpeedPlusOfConserved`, `localSpeedMinusOfConserved`, `mem_Icc_localSpeed_of_det_eq_zero`:
  HSWLME characteristic wave speeds, local propagation bounds, and eigenvalue enclosure.
- `Papers.arxiv_2505_23144.wbPccuFlux`, `nwbPccuFlux`, `eqCellGrid`, `ifaceEqMinus`,
  `ifaceEqPlus`, `ifaceTopoMinus`, `ifaceTopoPlus`, `ifaceTopoMid`, `lakeAtRestDepthRoot`,
  `criticalDepth`, `branchDepthRoot`, `wbPccuIfaceFlux`, `wbPccuRhs`, `nwbPccuIfaceFlux`,
  `nwbPccuRhs`: WB and NWB PCCU numerical fluxes, callback-free depth-root selectors, semi-discrete
  scheme, and discrete global conservation under SSP-RK3.
- `Papers.arxiv_2505_23144.wbPccuRhs_lakeAtRest_eq_zero`,
  `shuOsherStages_wbPccu_lakeAtRest_eq`, `wbPccu_movingWater_of_isDepthRoot`,
  `wbPccuRhs_movingWater_eq_zero`, `shuOsherStages_wbPccu_movingWater_eq`,
  `wbPccu_movingWater_nonflat_witness`, `nwbPccuRhs_step_lakeAtRest_ne_zero`: exact
  well-balancing for lake-at-rest (arbitrary discontinuous topography) and moving-water equilibria,
  non-constant moving-water non-vacuity witness, and NWB failure witness on step topography.

## Source correspondence

- Section 3 (`arXiv:2505.23144`, lines 317–345):
  - Eq. `(3.1)`–`(3.2)`: `wbPccuFlux`, `wbPccuRhs`, `sum_Icc_wbPccuRhs_eq_zero_of_flux_eq`,
    `shuOsherRK3_wbPccu_sum_eq`.
  - Eq. `(3.3)`: `hswlmeWaveSpeed`, `localSpeedPlus`, `localSpeedMinus`,
    `mem_Icc_localSpeed_of_det_eq_zero`.
- Section 3.2 (`arXiv:2505.23144`, lines 446–536):
  - Continuous global source integrands (lines 461–462): `globalSourceIntegrand_one`,
    `globalSourceIntegrand_succ_succ`.
  - Quadratures $\bm B_k, \bm B_{\bm\Psi, k+1/2}$ (lines 496–532): `trapPathQuad`,
    `trapPathQuad_zero`, `trapPathQuad_one`, `trapPathQuad_succ_succ`.
  - Recursive global sources and fluxes (lines 465–484): `globalSourceMinus`, `globalSourcePlus`,
    `globalFluxMinus`, `globalFluxPlus`.
  - Remark 3.2 (lines 533–536): `globalFlux_eq_of_eqVars_const`.
- Section 3.3 (`arXiv:2505.23144`, lines 538–568): `wbPccuFlux_zero`, `wbPccuFlux_one`,
  `wbPccuFlux_succ_succ`, `wbPccuFlux_eq_cuFlux_add`, `wbPccuFlux_eq_of_steady`,
  `lakeAtRestDepthRoot`, `branchDepthRoot`, and the lake-at-rest and moving-water WB theorems.
- Section 4 Example 1 (`arXiv:2505.23144`, lines 580–585): `nwbPccuFlux`, `nwbPccuRhs`, and
  `nwbPccuRhs_step_lakeAtRest_ne_zero`.

## Formalization Notes

- In Eq. `(3.3)` (lines 338 and 340), the left-sided moment variable prints `(\alpha_i)_{j+1/2}^-`
  with subscript `j+1/2` instead of `k+1/2`.
- In Section 3.2 (line 456), the first displayed moment component of $\bm K_{k+1/2}^\pm$ prints
  `(\alpha_i)_{k+1/2}^\pm` instead of `(\alpha_1)_{k+1/2}^\pm`.
- In Section 3.2 (lines 479–480), the recursive formulas for $(R^{(i)})_{k+1/2}^\pm$ print
  `- \int_{C_k}[u(h\alpha_i)_x + P_i]\,\mathrm{d}x` and `- \int_0^1 u(s)[h(s)\alpha_i(s)]'\,
  \mathrm{d}s` with a leading minus sign, whereas Eq. `(1.7)`, the continuous definition on line
  462, line 478, and the trapezoidal quadratures on lines 502–505 require `+`.
- In Section 3.2 (lines 525 and 528), the component expansions of $B_k^{(i)}$ and
  $B_{\bm\Psi, k+1/2}^{(i)}$ print `-\frac{1}{2}((\alpha_i)_R + (\alpha_i)_L)(q_R - q_L)`,
  omitting the factor of $2$ from the $(i+2, 1)$ entry $2\alpha_i$ of $M(\bm U)$ in Eq. `(2.5)`;
  `trapPathQuad_succ_succ` establishes the exact coefficient `-(α_R i + α_L i)`. On line 530,
  `[(h_{k+1/2}^+)^2 u_{k+1/2}^+ + (h_{k-1/2}^-)^2 u_{k-1/2}^-]((E_i)_{k+1/2}^+ - (E_i)_{k-1/2}^-)`
  prints index `k-1/2` instead of `k+1/2` on the left-sided interface values.
- In Section 4 Example 1 (line 584), the NWB specification prints
  `(\widehat{\alpha_i})_{k+1/2}^\pm = (\widehat{\alpha_i})_{k+1/2}^\pm` in place of
  `(\widehat{\alpha_i})_{k+1/2}^\pm = (\alpha_i)_{k+1/2}^\pm`.
-/

@[expose] public section

open Filter Set Topology Matrix NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2505_23144

/-! ### 1. Path-Conservative Quadratures and Recursive Global Flux -/

section PathConservativeGlobalFlux

/-- Path-conservative trapezoidal quadrature between left and right states `(U_L, E_L)` and
`(U_R, E_R)`: `F(U_R) - F(U_L) - (1 / 2) • ((M(U_R) + M(U_L)) *ᵥ (E_R - E_L))`. -/
noncomputable def trapPathQuad {N : ℕ} (g : ℝ)
    (U_L U_R E_L E_R : Fin (N + 2) → ℝ) : Fin (N + 2) → ℝ :=
  flux g U_R - flux g U_L - (1 / 2 : ℝ) • ((eqMatrix U_R + eqMatrix U_L) *ᵥ (E_R - E_L))

theorem trapPathQuad_def {N : ℕ} (g : ℝ) (U_L U_R E_L E_R : Fin (N + 2) → ℝ) :
    trapPathQuad g U_L U_R E_L E_R = flux g U_R - flux g U_L -
      (1 / 2 : ℝ) • ((eqMatrix U_R + eqMatrix U_L) *ᵥ (E_R - E_L)) := rfl

/-- Exact evaluation of component `0` of `trapPathQuad`. -/
theorem trapPathQuad_zero_eq {N : ℕ} (g : ℝ) (U_L U_R E_L E_R : Fin (N + 2) → ℝ) :
    trapPathQuad g U_L U_R E_L E_R 0 = (U_R 1 - U_L 1) - (E_R 0 - E_L 0) := by
  simp only [trapPathQuad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, flux_zero,
    Matrix.add_mulVec, Pi.add_apply, eqMatrix_mulVec_zero]
  ring

/-- Component `0` of `trapPathQuad` vanishes whenever `E_L 0 = U_L 1` and `E_R 0 = U_R 1`. -/
theorem trapPathQuad_zero {N : ℕ} (g : ℝ) {U_L U_R E_L E_R : Fin (N + 2) → ℝ}
    (hL : E_L 0 = U_L 1) (hR : E_R 0 = U_R 1) : trapPathQuad g U_L U_R E_L E_R 0 = 0 := by
  rw [trapPathQuad_zero_eq, hL, hR, sub_self]

/-- Component `1` of `trapPathQuad` on primitive states `conservedOfPrim h_L u_L α_L` and
`conservedOfPrim h_R u_R α_R` with nonzero depths `h_L ≠ 0`, `h_R ≠ 0`. -/
theorem trapPathQuad_one {N : ℕ} (g : ℝ) {h_L h_R : ℝ} (hhL : h_L ≠ 0) (hhR : h_R ≠ 0)
    (u_L u_R : ℝ) (α_L α_R : Fin N → ℝ) (E_L E_R : Fin (N + 2) → ℝ) :
    trapPathQuad g (conservedOfPrim h_L u_L α_L) (conservedOfPrim h_R u_R α_R) E_L E_R 1 =
      (h_R * u_R) * u_R - (h_L * u_L) * u_L + (g / 2) * (h_R ^ 2 - h_L ^ 2) +
        ∑ i : Fin N, (h_R * (α_R i) ^ 2 - h_L * (α_L i) ^ 2) / (2 * (i : ℝ) + 3) -
        (1 / 2 : ℝ) * (h_R + h_L) * (E_R 1 - E_L 1) -
        (1 / 2 : ℝ) * (u_R + u_L) * (E_R 0 - E_L 0) +
        (1 / 2 : ℝ) * ∑ i : Fin N, (h_R ^ 2 * α_R i + h_L ^ 2 * α_L i) / (2 * (i : ℝ) + 3) *
          (E_R i.succ.succ - E_L i.succ.succ) := by
  simp only [trapPathQuad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    flux_conservedOfPrim g hhR, flux_conservedOfPrim g hhL, fluxPrim_one,
    Matrix.add_mulVec, Pi.add_apply, eqMatrix_conservedOfPrim hhR, eqMatrix_conservedOfPrim hhL,
    eqMatrixPrim_mulVec_one]
  have hsum1 :
      (∑ i : Fin N, h_R * (α_R i) ^ 2 / (2 * (i : ℝ) + 3)) -
        (∑ i : Fin N, h_L * (α_L i) ^ 2 / (2 * (i : ℝ) + 3)) =
        ∑ i : Fin N, (h_R * (α_R i) ^ 2 - h_L * (α_L i) ^ 2) / (2 * (i : ℝ) + 3) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum2 :
      (∑ i : Fin N, (-h_R ^ 2 * α_R i / (2 * (i : ℝ) + 3)) *
          (E_R i.succ.succ - E_L i.succ.succ)) +
        (∑ i : Fin N, (-h_L ^ 2 * α_L i / (2 * (i : ℝ) + 3)) *
          (E_R i.succ.succ - E_L i.succ.succ)) =
        -(∑ i : Fin N, (h_R ^ 2 * α_R i + h_L ^ 2 * α_L i) / (2 * (i : ℝ) + 3) *
          (E_R i.succ.succ - E_L i.succ.succ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hsum1, hsum2]

/-- Component `i.succ.succ` of `trapPathQuad` on primitive states with nonzero depths
`h_L ≠ 0`, `h_R ≠ 0`. -/
theorem trapPathQuad_succ_succ {N : ℕ} (g : ℝ) {h_L h_R : ℝ} (hhL : h_L ≠ 0) (hhR : h_R ≠ 0)
    (u_L u_R : ℝ) (α_L α_R : Fin N → ℝ) (E_L E_R : Fin (N + 2) → ℝ) (i : Fin N) :
    trapPathQuad g (conservedOfPrim h_L u_L α_L) (conservedOfPrim h_R u_R α_R) E_L E_R
        i.succ.succ =
      2 * (h_R * u_R) * α_R i - 2 * (h_L * u_L) * α_L i -
        (α_R i + α_L i) * (E_R 0 - E_L 0) -
        (1 / 2 : ℝ) * (h_R ^ 2 * u_R + h_L ^ 2 * u_L) * (E_R i.succ.succ - E_L i.succ.succ) := by
  simp only [trapPathQuad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    flux_conservedOfPrim g hhR, flux_conservedOfPrim g hhL, fluxPrim_succ_succ,
    Matrix.add_mulVec, Pi.add_apply, eqMatrix_conservedOfPrim hhR, eqMatrix_conservedOfPrim hhL,
    eqMatrixPrim_mulVec_succ_succ]
  ring

/-- When `E_L = E_R`, `trapPathQuad` collapses to the physical flux jump `flux g U_R - flux g U_L`.
-/
theorem trapPathQuad_eq_of_eq_eqVars {N : ℕ} (g : ℝ) (U_L U_R : Fin (N + 2) → ℝ)
    {E_L E_R : Fin (N + 2) → ℝ} (hE : E_L = E_R) :
    trapPathQuad g U_L U_R E_L E_R = flux g U_R - flux g U_L := by
  simp [trapPathQuad, hE]

/-- Left-sided recursive path-conservative global source `R_{k+1/2}^-` on interface index
`k : ℕ`, where `k = 0` is the left boundary interface $x_{1/2}$ (`R_{1/2}^- = 0`). -/
noncomputable def globalSourceMinus {N : ℕ} (g : ℝ)
    (UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ) : ℕ → Fin (N + 2) → ℝ
  | 0 => 0
  | k + 1 => globalSourceMinus g UMinus UPlus EMinus EPlus k +
      trapPathQuad g (UMinus k) (UPlus k) (EMinus k) (EPlus k) +
      trapPathQuad g (UPlus k) (UMinus (k + 1)) (EPlus k) (EMinus (k + 1))

/-- Right-sided recursive path-conservative global source `R_{k+1/2}^+` at interface `k : ℕ`. -/
noncomputable def globalSourcePlus {N : ℕ} (g : ℝ)
    (UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ) (k : ℕ) : Fin (N + 2) → ℝ :=
  globalSourceMinus g UMinus UPlus EMinus EPlus k +
    trapPathQuad g (UMinus k) (UPlus k) (EMinus k) (EPlus k)

@[simp, grind =] theorem globalSourceMinus_zero {N : ℕ} (g : ℝ)
    (UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ) :
    globalSourceMinus g UMinus UPlus EMinus EPlus 0 = 0 := rfl

theorem globalSourcePlus_def {N : ℕ} (g : ℝ)
    (UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ) (k : ℕ) :
    globalSourcePlus g UMinus UPlus EMinus EPlus k =
      globalSourceMinus g UMinus UPlus EMinus EPlus k +
        trapPathQuad g (UMinus k) (UPlus k) (EMinus k) (EPlus k) := rfl

theorem globalSourceMinus_succ {N : ℕ} (g : ℝ)
    (UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ) (k : ℕ) :
    globalSourceMinus g UMinus UPlus EMinus EPlus (k + 1) =
      globalSourcePlus g UMinus UPlus EMinus EPlus k +
        trapPathQuad g (UPlus k) (UMinus (k + 1)) (EPlus k) (EMinus (k + 1)) := rfl

/-- Left-sided recursive global flux `K_{k+1/2}^- = F(U_{k+1/2}^-) - R_{k+1/2}^-`. -/
noncomputable def globalFluxMinus {N : ℕ} (g : ℝ)
    (UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ) (k : ℕ) : Fin (N + 2) → ℝ :=
  flux g (UMinus k) - globalSourceMinus g UMinus UPlus EMinus EPlus k

/-- Right-sided recursive global flux `K_{k+1/2}^+ = F(U_{k+1/2}^+) - R_{k+1/2}^+`. -/
noncomputable def globalFluxPlus {N : ℕ} (g : ℝ)
    (UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ) (k : ℕ) : Fin (N + 2) → ℝ :=
  flux g (UPlus k) - globalSourcePlus g UMinus UPlus EMinus EPlus k

theorem globalFluxMinus_def {N : ℕ} (g : ℝ) (UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ)
    (k : ℕ) : globalFluxMinus g UMinus UPlus EMinus EPlus k =
      flux g (UMinus k) - globalSourceMinus g UMinus UPlus EMinus EPlus k := rfl

theorem globalFluxPlus_def {N : ℕ} (g : ℝ) (UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ)
    (k : ℕ) : globalFluxPlus g UMinus UPlus EMinus EPlus k =
      flux g (UPlus k) - globalSourcePlus g UMinus UPlus EMinus EPlus k := rfl

/-- When `EMinus k 0 = UMinus k 1` and `EPlus k 0 = UPlus k 1` for all `k`, component `0` of
`globalSourceMinus` and `globalSourcePlus` vanishes identically. -/
theorem globalSource_zero_eq {N : ℕ} (g : ℝ) {UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ}
    (h0 : ∀ k : ℕ, EMinus k 0 = UMinus k 1 ∧ EPlus k 0 = UPlus k 1) (k : ℕ) :
    globalSourceMinus g UMinus UPlus EMinus EPlus k 0 = 0 ∧
      globalSourcePlus g UMinus UPlus EMinus EPlus k 0 = 0 := by
  have hrec : ∀ m : ℕ, globalSourceMinus g UMinus UPlus EMinus EPlus m 0 = 0 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [globalSourceMinus_succ, globalSourcePlus_def]; simp only [Pi.add_apply]
      rw [ih, trapPathQuad_zero g (h0 m).1 (h0 m).2,
        trapPathQuad_zero g (h0 m).2 (h0 (m + 1)).1]
      ring
  refine ⟨hrec k, ?_⟩
  rw [globalSourcePlus_def, Pi.add_apply, hrec k, trapPathQuad_zero g (h0 k).1 (h0 k).2, add_zero]

/-- Component `0` of `globalFluxMinus` and `globalFluxPlus` reduces to the discharge when
`EMinus k 0 = UMinus k 1` and `EPlus k 0 = UPlus k 1` for all `k`. -/
theorem globalFlux_zero_eq {N : ℕ} (g : ℝ) {UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ}
    (h0 : ∀ k : ℕ, EMinus k 0 = UMinus k 1 ∧ EPlus k 0 = UPlus k 1) (k : ℕ) :
    globalFluxMinus g UMinus UPlus EMinus EPlus k 0 = UMinus k 1 ∧
      globalFluxPlus g UMinus UPlus EMinus EPlus k 0 = UPlus k 1 := by
  obtain ⟨hm, hp⟩ := globalSource_zero_eq g h0 k
  exact ⟨by simp [globalFluxMinus_def, hm], by simp [globalFluxPlus_def, hp]⟩

/-- Exact interface jump identity for the recursive global flux across interface $x_{k+1/2}$:
`K_{k+1/2}^+ - K_{k+1/2}^- = (1 / 2) • ((M(U^+) + M(U^-)) *ᵥ (E^+ - E^-))`. -/
theorem globalFluxPlus_sub_globalFluxMinus {N : ℕ} (g : ℝ)
    (UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ) (k : ℕ) :
    globalFluxPlus g UMinus UPlus EMinus EPlus k - globalFluxMinus g UMinus UPlus EMinus EPlus k =
      (1 / 2 : ℝ) • ((eqMatrix (UPlus k) + eqMatrix (UMinus k)) *ᵥ (EPlus k - EMinus k)) := by
  rw [globalFluxPlus_def, globalFluxMinus_def, globalSourcePlus_def, trapPathQuad_def]; abel

/-- Exact cell-interior jump identity for the recursive global flux across cell $C_{k+1}$:
`K_{k+3/2}^- - K_{k+1/2}^+ = (1 / 2) • ((M(U_{k+3/2}^-) + M(U_{k+1/2}^+)) *ᵥ
(E_{k+3/2}^- - E_{k+1/2}^+))`. -/
theorem globalFluxMinus_succ_sub_globalFluxPlus {N : ℕ} (g : ℝ)
    (UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ) (k : ℕ) :
    globalFluxMinus g UMinus UPlus EMinus EPlus (k + 1) -
        globalFluxPlus g UMinus UPlus EMinus EPlus k =
      (1 / 2 : ℝ) •
        ((eqMatrix (UMinus (k + 1)) + eqMatrix (UPlus k)) *ᵥ (EMinus (k + 1) - EPlus k)) := by
  rw [globalFluxMinus_def, globalFluxPlus_def, globalSourceMinus_succ, trapPathQuad_def]; abel

/-- Whenever the reconstructed equilibrium variables are constant across all interfaces
(`∀ k, EMinus k = c ∧ EPlus k = c`), both `globalFluxMinus` and `globalFluxPlus` are globally
constant and equal to `flux g (UMinus 0)` across all interfaces. -/
theorem globalFlux_eq_of_eqVars_const {N : ℕ} (g : ℝ)
    {UMinus UPlus EMinus EPlus : ℕ → Fin (N + 2) → ℝ} {c : Fin (N + 2) → ℝ}
    (hc : ∀ k : ℕ, EMinus k = c ∧ EPlus k = c) :
    (∀ k : ℕ, globalFluxMinus g UMinus UPlus EMinus EPlus k = flux g (UMinus 0) ∧
        globalFluxPlus g UMinus UPlus EMinus EPlus k = flux g (UMinus 0)) ∧
      (∀ k : ℕ, globalFluxPlus g UMinus UPlus EMinus EPlus k =
        globalFluxMinus g UMinus UPlus EMinus EPlus (k + 1)) := by
  have hpm : ∀ k : ℕ, globalFluxPlus g UMinus UPlus EMinus EPlus k =
      globalFluxMinus g UMinus UPlus EMinus EPlus k := fun k ↦ sub_eq_zero.mp (by
    rw [globalFluxPlus_sub_globalFluxMinus, (hc k).1, (hc k).2, sub_self,
      Matrix.mulVec_zero, smul_zero])
  have hmp : ∀ k : ℕ, globalFluxMinus g UMinus UPlus EMinus EPlus (k + 1) =
      globalFluxPlus g UMinus UPlus EMinus EPlus k := fun k ↦ sub_eq_zero.mp (by
    rw [globalFluxMinus_succ_sub_globalFluxPlus, (hc (k + 1)).1, (hc k).2, sub_self,
      Matrix.mulVec_zero, smul_zero])
  have hmain : ∀ k : ℕ, globalFluxMinus g UMinus UPlus EMinus EPlus k = flux g (UMinus 0) ∧
      globalFluxPlus g UMinus UPlus EMinus EPlus k = flux g (UMinus 0) := by
    intro k; induction k with
    | zero =>
      have h0 : globalFluxMinus g UMinus UPlus EMinus EPlus 0 = flux g (UMinus 0) := by
        simp [globalFluxMinus_def]
      exact ⟨h0, (hpm 0).trans h0⟩
    | succ k ih =>
      have h1 := (hmp k).trans ih.2
      exact ⟨h1, (hpm (k + 1)).trans h1⟩
  exact ⟨hmain, fun k ↦ (hmp k).symm⟩

/-- Component `1` of `globalSourceIntegrand` matches the continuous global-source integrand
`-(g h Z_ξ - P_0)`. -/
theorem globalSourceIntegrand_one {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) (t ξ : ℝ) :
    globalSourceIntegrand g ν lam Z' U t ξ 1 =
      -(g * U t ξ 0 * Z' ξ - frictionSource ν lam (U t ξ) 1) := by
  simp only [globalSourceIntegrand_def, Pi.add_apply, ncMatrixOfConserved_def, ncMatrix_mulVec_one,
    zero_add, topoSource_one]; ring

/-- Component `i.succ.succ` of `globalSourceIntegrand` matches `u ∂_ξ (h α_i) + P_i`. -/
theorem globalSourceIntegrand_succ_succ {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    (U : ℝ → ℝ → Fin (N + 2) → ℝ) (t ξ : ℝ) (i : Fin N) :
    globalSourceIntegrand g ν lam Z' U t ξ i.succ.succ =
      velocityOfConserved (U t ξ) * deriv (U t) ξ i.succ.succ +
        frictionSource ν lam (U t ξ) i.succ.succ := by
  simp [globalSourceIntegrand_def, ncMatrixOfConserved_def]

/-- Differentiable version of `globalSourceIntegrand_succ_succ` expanding
`deriv (U t) ξ i.succ.succ` as `deriv (fun y ↦ U t y i.succ.succ) ξ`. -/
theorem globalSourceIntegrand_succ_succ_of_differentiableAt {N : ℕ} (g ν lam : ℝ) (Z' : ℝ → ℝ)
    {U : ℝ → ℝ → Fin (N + 2) → ℝ} {t ξ : ℝ} (hU : DifferentiableAt ℝ (U t) ξ) (i : Fin N) :
    globalSourceIntegrand g ν lam Z' U t ξ i.succ.succ =
      velocityOfConserved (U t ξ) * deriv (fun y ↦ U t y i.succ.succ) ξ +
        frictionSource ν lam (U t ξ) i.succ.succ := by
  rw [globalSourceIntegrand_succ_succ,
    congrFun (deriv_pi (fun j ↦ differentiableAt_pi.mp hU j)) i.succ.succ]

end PathConservativeGlobalFlux

/-! ### 2. Local Propagation Speeds and Eigenvalue Enclosure -/

section LocalPropagationSpeeds

/-- HSWLME characteristic acoustic wave speed
`sqrt (g * h + ∑ i, 3 * (α i)^2 / (2 * i + 3))`. -/
noncomputable def hswlmeWaveSpeed {N : ℕ} (g h : ℝ) (α : Fin N → ℝ) : ℝ :=
  Real.sqrt (g * h + ∑ i : Fin N, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3))

theorem hswlmeWaveSpeed_def {N : ℕ} (g h : ℝ) (α : Fin N → ℝ) : hswlmeWaveSpeed g h α =
    Real.sqrt (g * h + ∑ i : Fin N, 3 * (α i) ^ 2 / (2 * (i : ℝ) + 3)) := rfl

theorem hswlmeWaveSpeed_nonneg {N : ℕ} (g h : ℝ) (α : Fin N → ℝ) :
    0 ≤ hswlmeWaveSpeed g h α := Real.sqrt_nonneg _

theorem hswlmeWaveSpeed_pos_of_pos {N : ℕ} {g h : ℝ} (hgh : 0 < g * h) (α : Fin N → ℝ) :
    0 < hswlmeWaveSpeed g h α := by
  rw [hswlmeWaveSpeed_def, Real.sqrt_pos]
  exact add_pos_of_pos_of_nonneg hgh (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- Right-going local propagation speed `a^+ = max (u^+ + c^+) (max (u^- + c^-) 0)`. -/
noncomputable def localSpeedPlus {N : ℕ} (g hMinus uMinus : ℝ) (αMinus : Fin N → ℝ)
    (hPlus uPlus : ℝ) (αPlus : Fin N → ℝ) : ℝ :=
  max (uPlus + hswlmeWaveSpeed g hPlus αPlus) (max (uMinus + hswlmeWaveSpeed g hMinus αMinus) 0)

/-- Left-going local propagation speed `a^- = min (u^+ - c^+) (min (u^- - c^-) 0)`. -/
noncomputable def localSpeedMinus {N : ℕ} (g hMinus uMinus : ℝ) (αMinus : Fin N → ℝ)
    (hPlus uPlus : ℝ) (αPlus : Fin N → ℝ) : ℝ :=
  min (uPlus - hswlmeWaveSpeed g hPlus αPlus) (min (uMinus - hswlmeWaveSpeed g hMinus αMinus) 0)

theorem localSpeedPlus_def {N : ℕ} (g hMinus uMinus : ℝ) (αMinus : Fin N → ℝ)
    (hPlus uPlus : ℝ) (αPlus : Fin N → ℝ) :
    localSpeedPlus g hMinus uMinus αMinus hPlus uPlus αPlus =
      max (uPlus + hswlmeWaveSpeed g hPlus αPlus)
        (max (uMinus + hswlmeWaveSpeed g hMinus αMinus) 0) := rfl

theorem localSpeedMinus_def {N : ℕ} (g hMinus uMinus : ℝ) (αMinus : Fin N → ℝ)
    (hPlus uPlus : ℝ) (αPlus : Fin N → ℝ) :
    localSpeedMinus g hMinus uMinus αMinus hPlus uPlus αPlus =
      min (uPlus - hswlmeWaveSpeed g hPlus αPlus)
        (min (uMinus - hswlmeWaveSpeed g hMinus αMinus) 0) := rfl

/-- Conserved-state wrapper for `localSpeedPlus`. -/
noncomputable def localSpeedPlusOfConserved {N : ℕ} (g : ℝ)
    (UMinus UPlus : Fin (N + 2) → ℝ) : ℝ :=
  localSpeedPlus g (UMinus 0) (velocityOfConserved UMinus) (momentCoeffOfConserved UMinus)
    (UPlus 0) (velocityOfConserved UPlus) (momentCoeffOfConserved UPlus)

/-- Conserved-state wrapper for `localSpeedMinus`. -/
noncomputable def localSpeedMinusOfConserved {N : ℕ} (g : ℝ)
    (UMinus UPlus : Fin (N + 2) → ℝ) : ℝ :=
  localSpeedMinus g (UMinus 0) (velocityOfConserved UMinus) (momentCoeffOfConserved UMinus)
    (UPlus 0) (velocityOfConserved UPlus) (momentCoeffOfConserved UPlus)

theorem localSpeedPlusOfConserved_conservedOfPrim {N : ℕ} (g : ℝ) {hMinus hPlus : ℝ}
    (hhMinus : hMinus ≠ 0) (hhPlus : hPlus ≠ 0) (uMinus uPlus : ℝ)
    (αMinus αPlus : Fin N → ℝ) :
    localSpeedPlusOfConserved g (conservedOfPrim hMinus uMinus αMinus)
      (conservedOfPrim hPlus uPlus αPlus) =
      localSpeedPlus g hMinus uMinus αMinus hPlus uPlus αPlus := by
  have hmM : momentCoeffOfConserved (conservedOfPrim hMinus uMinus αMinus) = αMinus :=
    funext (momentCoeffOfConserved_conservedOfPrim hhMinus uMinus αMinus)
  have hmP : momentCoeffOfConserved (conservedOfPrim hPlus uPlus αPlus) = αPlus :=
    funext (momentCoeffOfConserved_conservedOfPrim hhPlus uPlus αPlus)
  simp [localSpeedPlusOfConserved, hhMinus, hhPlus, hmM, hmP]

theorem localSpeedMinusOfConserved_conservedOfPrim {N : ℕ} (g : ℝ) {hMinus hPlus : ℝ}
    (hhMinus : hMinus ≠ 0) (hhPlus : hPlus ≠ 0) (uMinus uPlus : ℝ)
    (αMinus αPlus : Fin N → ℝ) :
    localSpeedMinusOfConserved g (conservedOfPrim hMinus uMinus αMinus)
      (conservedOfPrim hPlus uPlus αPlus) =
      localSpeedMinus g hMinus uMinus αMinus hPlus uPlus αPlus := by
  have hmM : momentCoeffOfConserved (conservedOfPrim hMinus uMinus αMinus) = αMinus :=
    funext (momentCoeffOfConserved_conservedOfPrim hhMinus uMinus αMinus)
  have hmP : momentCoeffOfConserved (conservedOfPrim hPlus uPlus αPlus) = αPlus :=
    funext (momentCoeffOfConserved_conservedOfPrim hhPlus uPlus αPlus)
  simp [localSpeedMinusOfConserved, hhMinus, hhPlus, hmM, hmP]

theorem localSpeedPlus_nonneg {N : ℕ} (g hMinus uMinus : ℝ) (αMinus : Fin N → ℝ)
    (hPlus uPlus : ℝ) (αPlus : Fin N → ℝ) :
    0 ≤ localSpeedPlus g hMinus uMinus αMinus hPlus uPlus αPlus :=
  (le_max_right _ 0).trans (le_max_right _ _)

theorem localSpeedMinus_nonpos {N : ℕ} (g hMinus uMinus : ℝ) (αMinus : Fin N → ℝ)
    (hPlus uPlus : ℝ) (αPlus : Fin N → ℝ) :
    localSpeedMinus g hMinus uMinus αMinus hPlus uPlus αPlus ≤ 0 :=
  (min_le_right _ _).trans (min_le_right _ 0)

theorem localSpeedMinus_le_localSpeedPlus {N : ℕ} (g hMinus uMinus : ℝ) (αMinus : Fin N → ℝ)
    (hPlus uPlus : ℝ) (αPlus : Fin N → ℝ) :
    localSpeedMinus g hMinus uMinus αMinus hPlus uPlus αPlus ≤
      localSpeedPlus g hMinus uMinus αMinus hPlus uPlus αPlus :=
  (localSpeedMinus_nonpos g hMinus uMinus αMinus hPlus uPlus αPlus).trans
    (localSpeedPlus_nonneg g hMinus uMinus αMinus hPlus uPlus αPlus)

/-- Strict separation `a^- < a^+` whenever either reconstructed state satisfies `0 < g * h`. -/
theorem localSpeedMinus_lt_localSpeedPlus {N : ℕ} {g hMinus : ℝ} (uMinus : ℝ)
    (αMinus : Fin N → ℝ) {hPlus : ℝ} (uPlus : ℝ) (αPlus : Fin N → ℝ)
    (hpos : 0 < g * hMinus ∨ 0 < g * hPlus) :
    localSpeedMinus g hMinus uMinus αMinus hPlus uPlus αPlus <
      localSpeedPlus g hMinus uMinus αMinus hPlus uPlus αPlus := by
  by_contra hle; push Not at hle
  have haM0 := localSpeedMinus_nonpos g hMinus uMinus αMinus hPlus uPlus αPlus
  have haP0 := localSpeedPlus_nonneg g hMinus uMinus αMinus hPlus uPlus αPlus
  have haM_eq : localSpeedMinus g hMinus uMinus αMinus hPlus uPlus αPlus = 0 := by linarith
  have haP_eq : localSpeedPlus g hMinus uMinus αMinus hPlus uPlus αPlus = 0 := by linarith
  rcases hpos with hM | hP
  · have hcM := hswlmeWaveSpeed_pos_of_pos hM αMinus
    have h1 : uMinus + hswlmeWaveSpeed g hMinus αMinus ≤ 0 := by
      have := (le_max_left (uMinus + hswlmeWaveSpeed g hMinus αMinus) 0).trans
        (le_max_right (uPlus + hswlmeWaveSpeed g hPlus αPlus) _)
      rwa [← localSpeedPlus_def, haP_eq] at this
    have h2 : 0 ≤ uMinus - hswlmeWaveSpeed g hMinus αMinus := by
      have := (min_le_right (uPlus - hswlmeWaveSpeed g hPlus αPlus) _).trans
        (min_le_left (uMinus - hswlmeWaveSpeed g hMinus αMinus) 0)
      rwa [← localSpeedMinus_def, haM_eq] at this
    linarith
  · have hcP := hswlmeWaveSpeed_pos_of_pos hP αPlus
    have h1 : uPlus + hswlmeWaveSpeed g hPlus αPlus ≤ 0 := by
      have := le_max_left (uPlus + hswlmeWaveSpeed g hPlus αPlus)
        (max (uMinus + hswlmeWaveSpeed g hMinus αMinus) 0)
      rwa [← localSpeedPlus_def, haP_eq] at this
    have h2 : 0 ≤ uPlus - hswlmeWaveSpeed g hPlus αPlus := by
      have := min_le_left (uPlus - hswlmeWaveSpeed g hPlus αPlus)
        (min (uMinus - hswlmeWaveSpeed g hMinus αMinus) 0)
      rwa [← localSpeedMinus_def, haM_eq] at this
    linarith

/-- Eigenvalue enclosure on the left state `(hMinus, uMinus, αMinus)`. -/
theorem mem_Icc_localSpeed_of_det_eq_zero_left {N : ℕ} {g hMinus : ℝ} (hgh : 0 ≤ g * hMinus)
    (uMinus : ℝ) (αMinus : Fin N → ℝ) (hPlus uPlus : ℝ) (αPlus : Fin N → ℝ) {μ : ℝ}
    (hdet : (μ • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) -
      hswlmeSystemMatrix g hMinus uMinus αMinus).det = 0) :
    μ ∈ Set.Icc (localSpeedMinus g hMinus uMinus αMinus hPlus uPlus αPlus)
      (localSpeedPlus g hMinus uMinus αMinus hPlus uPlus αPlus) := by
  obtain ⟨hlo, hhi⟩ := abs_sub_vel_le_waveSpeed_of_det_eq_zero hgh hdet
  rw [← hswlmeWaveSpeed_def] at hlo hhi
  exact ⟨((min_le_right _ _).trans (min_le_left _ 0)).trans hlo,
    hhi.trans ((le_max_left _ 0).trans (le_max_right _ _))⟩

/-- Eigenvalue enclosure on the right state `(hPlus, uPlus, αPlus)`. -/
theorem mem_Icc_localSpeed_of_det_eq_zero_right {N : ℕ} {g : ℝ} (hMinus uMinus : ℝ)
    (αMinus : Fin N → ℝ) {hPlus : ℝ} (hgh : 0 ≤ g * hPlus) (uPlus : ℝ) (αPlus : Fin N → ℝ)
    {μ : ℝ} (hdet : (μ • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) -
      hswlmeSystemMatrix g hPlus uPlus αPlus).det = 0) :
    μ ∈ Set.Icc (localSpeedMinus g hMinus uMinus αMinus hPlus uPlus αPlus)
      (localSpeedPlus g hMinus uMinus αMinus hPlus uPlus αPlus) := by
  obtain ⟨hlo, hhi⟩ := abs_sub_vel_le_waveSpeed_of_det_eq_zero hgh hdet
  rw [← hswlmeWaveSpeed_def] at hlo hhi
  exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_left _ _)⟩

/-- Combined eigenvalue enclosure: every real eigenvalue `μ` of either the left or right HSWLME
system matrix (with nonnegative `g * h`) lies in `[localSpeedMinus, localSpeedPlus]`. -/
theorem mem_Icc_localSpeed_of_det_eq_zero {N : ℕ} (g hMinus uMinus : ℝ) (αMinus : Fin N → ℝ)
    (hPlus uPlus : ℝ) (αPlus : Fin N → ℝ) {μ : ℝ}
    (hdet : (0 ≤ g * hMinus ∧ (μ • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) -
        hswlmeSystemMatrix g hMinus uMinus αMinus).det = 0) ∨
      (0 ≤ g * hPlus ∧ (μ • (1 : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ) -
        hswlmeSystemMatrix g hPlus uPlus αPlus).det = 0)) :
    μ ∈ Set.Icc (localSpeedMinus g hMinus uMinus αMinus hPlus uPlus αPlus)
      (localSpeedPlus g hMinus uMinus αMinus hPlus uPlus αPlus) := by
  rcases hdet with ⟨hgh, hM⟩ | ⟨hgh, hP⟩
  · exact mem_Icc_localSpeed_of_det_eq_zero_left hgh uMinus αMinus hPlus uPlus αPlus hM
  · exact mem_Icc_localSpeed_of_det_eq_zero_right hMinus uMinus αMinus hgh uPlus αPlus hP

end LocalPropagationSpeeds

/-! ### 3. WB and NWB PCCU Numerical Fluxes, Interface Grid, and Conservation -/

section PCCUScheme

/-- Well-balanced path-conservative central-upwind (WB PCCU) numerical flux realized via
`hllStarFlux` on reconstructed states `UhatMinus, UhatPlus` and global fluxes `KMinus, KPlus`. -/
noncomputable def wbPccuFlux {N : ℕ} (aMinus aPlus : ℝ)
    (UhatMinus UhatPlus KMinus KPlus : Fin (N + 2) → ℝ) : Fin (N + 2) → ℝ :=
  hllStarFlux aMinus aPlus UhatMinus UhatPlus KMinus KPlus

/-- Non-well-balanced path-conservative central-upwind (NWB PCCU) numerical flux obtained by using
`UMinus, UPlus` in place of `UhatMinus, UhatPlus`. -/
noncomputable def nwbPccuFlux {N : ℕ} (aMinus aPlus : ℝ)
    (UMinus UPlus KMinus KPlus : Fin (N + 2) → ℝ) : Fin (N + 2) → ℝ :=
  hllStarFlux aMinus aPlus UMinus UPlus KMinus KPlus

theorem wbPccuFlux_def {N : ℕ} (aMinus aPlus : ℝ)
    (UhatMinus UhatPlus KMinus KPlus : Fin (N + 2) → ℝ) :
    wbPccuFlux aMinus aPlus UhatMinus UhatPlus KMinus KPlus =
      hllStarFlux aMinus aPlus UhatMinus UhatPlus KMinus KPlus := rfl

theorem nwbPccuFlux_def {N : ℕ} (aMinus aPlus : ℝ) (UMinus UPlus KMinus KPlus : Fin (N + 2) → ℝ) :
    nwbPccuFlux aMinus aPlus UMinus UPlus KMinus KPlus =
      hllStarFlux aMinus aPlus UMinus UPlus KMinus KPlus := rfl

private theorem hllStarFlux_apply_div {N : ℕ} (aMinus aPlus : ℝ)
    (uMinus uPlus fMinus fPlus : Fin (N + 2) → ℝ) (j : Fin (N + 2)) :
    hllStarFlux aMinus aPlus uMinus uPlus fMinus fPlus j =
      (aPlus * fMinus j - aMinus * fPlus j) / (aPlus - aMinus) +
        (aPlus * aMinus) / (aPlus - aMinus) * (uPlus j - uMinus j) := by
  simp only [hllStarFlux_def, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
    div_eq_mul_inv]; ring

/-- Component `0` (mass flux) of `wbPccuFlux` on primitive reconstructed states. -/
theorem wbPccuFlux_zero {N : ℕ} (aMinus aPlus hHatMinus hHatPlus qMinus qPlus : ℝ)
    (alphaHatMinus alphaHatPlus : Fin N → ℝ) (KMinus KPlus : Fin (N + 2) → ℝ) :
    wbPccuFlux aMinus aPlus (conservedOfPrim hHatMinus (qMinus / hHatMinus) alphaHatMinus)
        (conservedOfPrim hHatPlus (qPlus / hHatPlus) alphaHatPlus) KMinus KPlus 0 =
      (aPlus * KMinus 0 - aMinus * KPlus 0) / (aPlus - aMinus) +
        (aPlus * aMinus) / (aPlus - aMinus) * (hHatPlus - hHatMinus) := by
  rw [wbPccuFlux_def, hllStarFlux_apply_div, conservedOfPrim_zero, conservedOfPrim_zero]

/-- Component `1` (discharge flux) of `wbPccuFlux` on nonzero primitive reconstructed depths
`hHatMinus ≠ 0`, `hHatPlus ≠ 0`. -/
theorem wbPccuFlux_one {N : ℕ} (aMinus aPlus : ℝ) {hHatMinus hHatPlus : ℝ}
    (hhMinus : hHatMinus ≠ 0) (hhPlus : hHatPlus ≠ 0) (qMinus qPlus : ℝ)
    (alphaHatMinus alphaHatPlus : Fin N → ℝ) (KMinus KPlus : Fin (N + 2) → ℝ) :
    wbPccuFlux aMinus aPlus (conservedOfPrim hHatMinus (qMinus / hHatMinus) alphaHatMinus)
        (conservedOfPrim hHatPlus (qPlus / hHatPlus) alphaHatPlus) KMinus KPlus 1 =
      (aPlus * KMinus 1 - aMinus * KPlus 1) / (aPlus - aMinus) +
        (aPlus * aMinus) / (aPlus - aMinus) * (qPlus - qMinus) := by
  rw [wbPccuFlux_def, hllStarFlux_apply_div, conservedOfPrim_one, conservedOfPrim_one,
    mul_div_cancel₀ _ hhMinus, mul_div_cancel₀ _ hhPlus]

/-- Component `i.succ.succ` (`i`-th moment flux) of `wbPccuFlux` on primitive reconstructed states.
-/
theorem wbPccuFlux_succ_succ {N : ℕ} (aMinus aPlus hHatMinus hHatPlus qMinus qPlus : ℝ)
    (alphaHatMinus alphaHatPlus : Fin N → ℝ) (KMinus KPlus : Fin (N + 2) → ℝ) (i : Fin N) :
    wbPccuFlux aMinus aPlus (conservedOfPrim hHatMinus (qMinus / hHatMinus) alphaHatMinus)
        (conservedOfPrim hHatPlus (qPlus / hHatPlus) alphaHatPlus) KMinus KPlus i.succ.succ =
      (aPlus * KMinus i.succ.succ - aMinus * KPlus i.succ.succ) / (aPlus - aMinus) +
        (aPlus * aMinus) / (aPlus - aMinus) *
          (hHatPlus * alphaHatPlus i - hHatMinus * alphaHatMinus i) := by
  rw [wbPccuFlux_def, hllStarFlux_apply_div, conservedOfPrim_succ_succ, conservedOfPrim_succ_succ]

/-- Decomposition of `wbPccuFlux` as the Kurganov–Lin `cuFlux` plus anti-diffusion when
`aMinus ≠ aPlus`. -/
theorem wbPccuFlux_eq_cuFlux_add {N : ℕ} {aMinus aPlus : ℝ} (ha : aMinus ≠ aPlus)
    (UhatMinus UhatPlus KMinus KPlus : Fin (N + 2) → ℝ) :
    wbPccuFlux aMinus aPlus UhatMinus UhatPlus KMinus KPlus =
      cuFlux aMinus aPlus UhatMinus UhatPlus KMinus KPlus +
        ((aPlus * aMinus) / (aPlus - aMinus)) •
          cuAntiDiffusion aMinus aPlus UhatMinus UhatPlus KMinus KPlus := by
  rw [wbPccuFlux_def, cuFlux_eq_hllStarFlux_sub ha, sub_add_cancel]

/-- Exact steady-state collapse of `wbPccuFlux`: whenever `KMinus = KPlus`,
`UhatMinus = UhatPlus`, and `aMinus ≠ aPlus`, `wbPccuFlux` equals `KMinus`. -/
theorem wbPccuFlux_eq_of_steady {N : ℕ} {aMinus aPlus : ℝ} (ha : aMinus ≠ aPlus)
    {UhatMinus UhatPlus KMinus KPlus : Fin (N + 2) → ℝ}
    (hK : KMinus = KPlus) (hU : UhatMinus = UhatPlus) :
    wbPccuFlux aMinus aPlus UhatMinus UhatPlus KMinus KPlus = KMinus := by
  rw [wbPccuFlux_def, hK, hU, hllStarFlux_self ha]

/-- Equilibrium variable cell grid on `ℤ`, matching `cellEqVars ... j.toNat` for `1 ≤ j` and
applying constant boundary extrapolation `cellEqVars ... 1` at ghost cells `j ≤ 0`. -/
noncomputable def eqCellGrid {N : ℕ} (g ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (j : ℤ) : Fin (N + 2) → ℝ :=
  if 1 ≤ j then cellEqVars g ν lam ε dx hB qB αB Ubar Zbar j.toNat
  else cellEqVars g ν lam ε dx hB qB αB Ubar Zbar 1

theorem eqCellGrid_of_pos {N : ℕ} (g ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    eqCellGrid g ν lam ε dx hB qB αB Ubar Zbar (k : ℤ) =
      cellEqVars g ν lam ε dx hB qB αB Ubar Zbar k := by
  have hkZ : (1 : ℤ) ≤ k := by omega
  simp [eqCellGrid, hkZ]

theorem eqCellGrid_of_nonpos {N : ℕ} (g ν lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) {j : ℤ} (hj : j ≤ 0) :
    eqCellGrid g ν lam ε dx hB qB αB Ubar Zbar j =
      cellEqVars g ν lam ε dx hB qB αB Ubar Zbar 1 := by
  have hjnot : ¬ (1 ≤ j) := by omega
  simp [eqCellGrid, hjnot]

/-- Left-sided reconstructed equilibrium vector $E_{k+1/2}^-$ at interface `k : ℕ`. -/
noncomputable def ifaceEqMinus {N : ℕ} (g ν lam ε dx θ hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) : Fin (N + 2) → ℝ :=
  piIfaceMinus θ (eqCellGrid g ν lam ε dx hB qB αB Ubar Zbar) (k : ℤ)

/-- Right-sided reconstructed equilibrium vector $E_{k+1/2}^+$ at interface `k : ℕ`. -/
noncomputable def ifaceEqPlus {N : ℕ} (g ν lam ε dx θ hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) : Fin (N + 2) → ℝ :=
  piIfacePlus θ (eqCellGrid g ν lam ε dx hB qB αB Ubar Zbar) (k : ℤ)

/-- Left-sided reconstructed bottom topography $Z_{k+1/2}^-$ at interface `k : ℕ`. -/
noncomputable def ifaceTopoMinus (θ : ℝ) (Zbar : ℤ → ℝ) (k : ℕ) : ℝ :=
  ifaceMinus θ Zbar (k : ℤ)

/-- Right-sided reconstructed bottom topography $Z_{k+1/2}^+$ at interface `k : ℕ`. -/
noncomputable def ifaceTopoPlus (θ : ℝ) (Zbar : ℤ → ℝ) (k : ℕ) : ℝ :=
  ifacePlus θ Zbar (k : ℤ)

/-- Shared midpoint interface bottom topography $Z_{k+1/2} = (Z_{k+1/2}^+ + Z_{k+1/2}^-) / 2$. -/
noncomputable def ifaceTopoMid (θ : ℝ) (Zbar : ℤ → ℝ) (k : ℕ) : ℝ :=
  (ifaceTopoPlus θ Zbar k + ifaceTopoMinus θ Zbar k) / 2

private lemma eqCellGrid_const {N : ℕ} {g ν lam ε dx hB qB : ℝ} {αB : Fin N → ℝ}
    {Ubar : ℤ → Fin (N + 2) → ℝ} {Zbar : ℤ → ℝ} {c : Fin (N + 2) → ℝ}
    (hc : ∀ k : ℕ, 1 ≤ k → cellEqVars g ν lam ε dx hB qB αB Ubar Zbar k = c) :
    eqCellGrid g ν lam ε dx hB qB αB Ubar Zbar = fun _ ↦ c := by
  ext j m; by_cases hj : 1 ≤ j
  · simp only [eqCellGrid, hj, ↓reduceIte]; rw [hc j.toNat (by omega)]
  · simp only [eqCellGrid, hj, ↓reduceIte]; rw [hc 1 le_rfl]

theorem ifaceEqMinus_const {N : ℕ} {g ν lam ε dx θ hB qB : ℝ} {αB : Fin N → ℝ}
    {Ubar : ℤ → Fin (N + 2) → ℝ} {Zbar : ℤ → ℝ} {c : Fin (N + 2) → ℝ}
    (hc : ∀ k : ℕ, 1 ≤ k → cellEqVars g ν lam ε dx hB qB αB Ubar Zbar k = c) (k : ℕ) :
    ifaceEqMinus g ν lam ε dx θ hB qB αB Ubar Zbar k = c := by
  simp [ifaceEqMinus, eqCellGrid_const hc]

theorem ifaceEqPlus_const {N : ℕ} {g ν lam ε dx θ hB qB : ℝ} {αB : Fin N → ℝ}
    {Ubar : ℤ → Fin (N + 2) → ℝ} {Zbar : ℤ → ℝ} {c : Fin (N + 2) → ℝ}
    (hc : ∀ k : ℕ, 1 ≤ k → cellEqVars g ν lam ε dx hB qB αB Ubar Zbar k = c) (k : ℕ) :
    ifaceEqPlus g ν lam ε dx θ hB qB αB Ubar Zbar k = c := by
  simp [ifaceEqPlus, eqCellGrid_const hc]

/-- Closed-form lake-at-rest depth root `(E + calP) / g - Zval`. -/
noncomputable def lakeAtRestDepthRoot (g E calP Zval : ℝ) : ℝ := (E + calP) / g - Zval

theorem lakeAtRestDepthRoot_def (g E calP Zval : ℝ) :
    lakeAtRestDepthRoot g E calP Zval = (E + calP) / g - Zval := rfl

/-- Unique critical depth `hCrit > 0` where `depthEnergyDeriv g q c hCrit = 0` when `0 < g` and
`q ≠ 0` (`0` otherwise). -/
noncomputable def criticalDepth {N : ℕ} (g q : ℝ) (c : Fin N → ℝ) : ℝ :=
  @dite ℝ (0 < g ∧ q ≠ 0) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_criticalDepth_deriv h.1 h.2 c).exists)
    (fun _ ↦ 0)

theorem criticalDepth_spec {N : ℕ} {g q : ℝ} (hg : 0 < g) (hq : q ≠ 0) (c : Fin N → ℝ) :
    0 < criticalDepth g q c ∧ depthEnergyDeriv g q c (criticalDepth g q c) = 0 := by
  simp only [criticalDepth]; split_ifs with h
  · exact Classical.choose_spec (existsUnique_criticalDepth_deriv h.1 h.2 c).exists
  · exact absurd ⟨hg, hq⟩ h

theorem criticalDepth_eq_of_eq {N : ℕ} {g q : ℝ} (hg : 0 < g) (hq : q ≠ 0) {c : Fin N → ℝ}
    {hC : ℝ} (hhC : 0 < hC) (hd : depthEnergyDeriv g q c hC = 0) : criticalDepth g q c = hC :=
  (existsUnique_criticalDepth_deriv hg hq c).unique (criticalDepth_spec hg hq c) ⟨hhC, hd⟩

/-- Canonical callback-free depth-root selector: returns `lakeAtRestDepthRoot` when `q = 0` and
`c = 0`, and otherwise selects the unique subcritical (`subcrit = true`, `hCrit < h`) or
supercritical (`subcrit = false`, `h < hCrit`) `IsDepthRoot` from `Reconstruction.lean`. -/
noncomputable def branchDepthRoot (subcrit : Bool) {N : ℕ} (g E q calP : ℝ)
    (c : Fin N → ℝ) (Zval : ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if q = 0 ∧ c = 0 then lakeAtRestDepthRoot g E calP Zval
  else if subcrit then
    if h : ∃ h : ℝ, IsDepthRoot g E q calP c Zval h ∧ criticalDepth g q c < h then
      Classical.choose h
    else 0
  else
    if h : ∃ h : ℝ, IsDepthRoot g E q calP c Zval h ∧ h < criticalDepth g q c then
      Classical.choose h
    else 0

theorem branchDepthRoot_zero_vel (subcrit : Bool) {N : ℕ} (g E calP Zval : ℝ) :
    branchDepthRoot subcrit g E 0 calP (0 : Fin N → ℝ) Zval = lakeAtRestDepthRoot g E calP Zval :=
  by simp [branchDepthRoot]

theorem isDepthRoot_lakeAtRestDepthRoot {N : ℕ} {g E calP Zval : ℝ} (hg : 0 < g)
    (hE : g * Zval - calP < E) :
    IsDepthRoot g E 0 calP (0 : Fin N → ℝ) Zval (lakeAtRestDepthRoot g E calP Zval) := by
  rw [isDepthRoot_zero_vel_iff hg]; refine ⟨?_, rfl⟩
  rw [lakeAtRestDepthRoot_def, sub_pos, lt_div_iff₀ hg]; linarith

theorem isDepthRoot_branchDepthRoot_subcrit {N : ℕ} {g E q : ℝ} (hg : 0 < g) (hq : q ≠ 0)
    (calP : ℝ) (c : Fin N → ℝ) (Zval : ℝ)
    (hE : depthEnergyFn g q calP c Zval (criticalDepth g q c) < E) :
    IsDepthRoot g E q calP c Zval (branchDepthRoot true g E q calP c Zval) ∧
      criticalDepth g q c < branchDepthRoot true g E q calP c Zval := by
  obtain ⟨hhC, hdC⟩ := criticalDepth_spec hg hq c
  have hex := (existsUnique_isDepthRoot_subcritical hg hq c Zval hhC hdC hE).exists
  have hnot : ¬ (q = 0 ∧ c = 0) := fun h ↦ hq h.1
  by_cases h : ∃ h : ℝ, IsDepthRoot g E q calP c Zval h ∧ criticalDepth g q c < h
  · simp only [branchDepthRoot, hnot, ↓reduceIte, h, dite_true]; exact Classical.choose_spec h
  · exact absurd hex h

theorem isDepthRoot_branchDepthRoot_supercrit {N : ℕ} {g E q : ℝ} (hg : 0 < g) (hq : q ≠ 0)
    (calP : ℝ) (c : Fin N → ℝ) (Zval : ℝ)
    (hE : depthEnergyFn g q calP c Zval (criticalDepth g q c) < E) :
    IsDepthRoot g E q calP c Zval (branchDepthRoot false g E q calP c Zval) ∧
      branchDepthRoot false g E q calP c Zval < criticalDepth g q c := by
  obtain ⟨hhC, hdC⟩ := criticalDepth_spec hg hq c
  have hex := (existsUnique_isDepthRoot_supercritical hq c Zval hhC hdC hE).exists
  have hnot : ¬ (q = 0 ∧ c = 0) := fun h ↦ hq h.1
  by_cases h : ∃ h : ℝ, IsDepthRoot g E q calP c Zval h ∧ h < criticalDepth g q c
  · simp only [branchDepthRoot, hnot, Bool.false_eq_true, ↓reduceIte, h, dite_true]
    exact Classical.choose_spec h
  · exact absurd hex h

theorem isDepthRoot_branchDepthRoot (subcrit : Bool) {N : ℕ} {g E q : ℝ} (hg : 0 < g)
    (hq : q ≠ 0) (calP : ℝ) (c : Fin N → ℝ) (Zval : ℝ)
    (hE : depthEnergyFn g q calP c Zval (criticalDepth g q c) < E) :
    IsDepthRoot g E q calP c Zval (branchDepthRoot subcrit g E q calP c Zval) ∧
      (if subcrit then criticalDepth g q c < branchDepthRoot subcrit g E q calP c Zval
        else branchDepthRoot subcrit g E q calP c Zval < criticalDepth g q c) := by
  cases subcrit
  · simpa using isDepthRoot_branchDepthRoot_supercrit hg hq calP c Zval hE
  · simpa using isDepthRoot_branchDepthRoot_subcrit hg hq calP c Zval hE

/-- Reconstructed left interface conserved state at interface `k : ℕ` for depth `hSeq`. -/
noncomputable def ifaceStateMinus {N : ℕ} (g ν lam ε dx θ hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (hSeq : ℕ → ℝ) (k : ℕ) : Fin (N + 2) → ℝ :=
  let E := ifaceEqMinus g ν lam ε dx θ hB qB αB Ubar Zbar k
  conservedOfPrim (hSeq k) (E 0 / hSeq k)
    (piAlphaRecon (fun i ↦ E i.succ.succ) (ifaceFrictionPotMoment ν lam ε dx Ubar k) (hSeq k))

/-- Reconstructed right interface conserved state at interface `k : ℕ` for depth `hSeq`. -/
noncomputable def ifaceStatePlus {N : ℕ} (g ν lam ε dx θ hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (hSeq : ℕ → ℝ) (k : ℕ) : Fin (N + 2) → ℝ :=
  let E := ifaceEqPlus g ν lam ε dx θ hB qB αB Ubar Zbar k
  conservedOfPrim (hSeq k) (E 0 / hSeq k)
    (piAlphaRecon (fun i ↦ E i.succ.succ) (ifaceFrictionPotMoment ν lam ε dx Ubar k) (hSeq k))

/-- Interface WB PCCU numerical flux built from explicit depth sequences. -/
noncomputable def wbPccuIfaceFluxOfRoots {N : ℕ} (g ν lam ε dx θ hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ)
    (hMinus hPlus hHatMinus hHatPlus : ℕ → ℝ) (k : ℕ) : Fin (N + 2) → ℝ :=
  let EMinus := ifaceEqMinus g ν lam ε dx θ hB qB αB Ubar Zbar
  let EPlus := ifaceEqPlus g ν lam ε dx θ hB qB αB Ubar Zbar
  let UMinus := ifaceStateMinus g ν lam ε dx θ hB qB αB Ubar Zbar hMinus
  let UPlus := ifaceStatePlus g ν lam ε dx θ hB qB αB Ubar Zbar hPlus
  let UhatMinus := ifaceStateMinus g ν lam ε dx θ hB qB αB Ubar Zbar hHatMinus
  let UhatPlus := ifaceStatePlus g ν lam ε dx θ hB qB αB Ubar Zbar hHatPlus
  wbPccuFlux (localSpeedMinusOfConserved g (UMinus k) (UPlus k))
    (localSpeedPlusOfConserved g (UMinus k) (UPlus k)) (UhatMinus k) (UhatPlus k)
    (globalFluxMinus g UMinus UPlus EMinus EPlus k)
    (globalFluxPlus g UMinus UPlus EMinus EPlus k)

/-- Lifted semi-discrete WB PCCU RHS via `cuSemiDiscreteRhs` for explicit depth sequences. -/
noncomputable def wbPccuRhsOfRoots {N : ℕ} (g ν lam ε dx θ hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ)
    (hMinus hPlus hHatMinus hHatPlus : ℕ → ℝ) : ℤ → Fin (N + 2) → ℝ :=
  cuSemiDiscreteRhs dx (fun j ↦ wbPccuIfaceFluxOfRoots g ν lam ε dx θ hB qB αB Ubar Zbar
    hMinus hPlus hHatMinus hHatPlus j.toNat)

/-- Canonical callback-free left interface depth sequence $h_{k+1/2}^-$ via `branchDepthRoot`. -/
noncomputable def ifaceDepthMinus (subcrit : Bool) {N : ℕ} (g ν lam ε dx θ hB qB : ℝ)
    (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) : ℝ :=
  let E := ifaceEqMinus g ν lam ε dx θ hB qB αB Ubar Zbar k
  branchDepthRoot subcrit g (E 1) (E 0) (ifaceFrictionPot0 ν lam ε dx Ubar k)
    (fun i ↦ E i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i)
    (ifaceTopoMinus θ Zbar k)

/-- Canonical callback-free right interface depth sequence $h_{k+1/2}^+$ via `branchDepthRoot`. -/
noncomputable def ifaceDepthPlus (subcrit : Bool) {N : ℕ} (g ν lam ε dx θ hB qB : ℝ)
    (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) : ℝ :=
  let E := ifaceEqPlus g ν lam ε dx θ hB qB αB Ubar Zbar k
  branchDepthRoot subcrit g (E 1) (E 0) (ifaceFrictionPot0 ν lam ε dx Ubar k)
    (fun i ↦ E i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i)
    (ifaceTopoPlus θ Zbar k)

/-- Canonical callback-free shared-topography left depth $\widehat{h}_{k+1/2}^-$. -/
noncomputable def ifaceDepthHatMinus (subcrit : Bool) {N : ℕ} (g ν lam ε dx θ hB qB : ℝ)
    (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) : ℝ :=
  let E := ifaceEqMinus g ν lam ε dx θ hB qB αB Ubar Zbar k
  branchDepthRoot subcrit g (E 1) (E 0) (ifaceFrictionPot0 ν lam ε dx Ubar k)
    (fun i ↦ E i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i) (ifaceTopoMid θ Zbar k)

/-- Canonical callback-free shared-topography right depth $\widehat{h}_{k+1/2}^+$. -/
noncomputable def ifaceDepthHatPlus (subcrit : Bool) {N : ℕ} (g ν lam ε dx θ hB qB : ℝ)
    (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) : ℝ :=
  let E := ifaceEqPlus g ν lam ε dx θ hB qB αB Ubar Zbar k
  branchDepthRoot subcrit g (E 1) (E 0) (ifaceFrictionPot0 ν lam ε dx Ubar k)
    (fun i ↦ E i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i) (ifaceTopoMid θ Zbar k)

/-- Callback-free WB PCCU numerical flux at interface `k : ℕ` using `branchDepthRoot subcrit`. -/
noncomputable def wbPccuIfaceFlux (subcrit : Bool) {N : ℕ} (g ν lam ε dx θ hB qB : ℝ)
    (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) :
    Fin (N + 2) → ℝ :=
  wbPccuIfaceFluxOfRoots g ν lam ε dx θ hB qB αB Ubar Zbar
    (ifaceDepthMinus subcrit g ν lam ε dx θ hB qB αB Ubar Zbar)
    (ifaceDepthPlus subcrit g ν lam ε dx θ hB qB αB Ubar Zbar)
    (ifaceDepthHatMinus subcrit g ν lam ε dx θ hB qB αB Ubar Zbar)
    (ifaceDepthHatPlus subcrit g ν lam ε dx θ hB qB αB Ubar Zbar) k

/-- Callback-free semi-discrete WB PCCU right-hand side lifted to `ℤ` via `cuSemiDiscreteRhs`. -/
noncomputable def wbPccuRhs (subcrit : Bool) {N : ℕ} (g ν lam ε dx θ hB qB : ℝ)
    (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) : ℤ → Fin (N + 2) → ℝ :=
  cuSemiDiscreteRhs dx
    (fun j ↦ wbPccuIfaceFlux subcrit g ν lam ε dx θ hB qB αB Ubar Zbar j.toNat)

/-- Callback-free NWB PCCU numerical flux at interface `k : ℕ`. -/
noncomputable def nwbPccuIfaceFlux (subcrit : Bool) {N : ℕ} (g ν lam ε dx θ hB qB : ℝ)
    (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) (k : ℕ) :
    Fin (N + 2) → ℝ :=
  let EMinus := ifaceEqMinus g ν lam ε dx θ hB qB αB Ubar Zbar
  let EPlus := ifaceEqPlus g ν lam ε dx θ hB qB αB Ubar Zbar
  let UMinus := ifaceStateMinus g ν lam ε dx θ hB qB αB Ubar Zbar
    (ifaceDepthMinus subcrit g ν lam ε dx θ hB qB αB Ubar Zbar)
  let UPlus := ifaceStatePlus g ν lam ε dx θ hB qB αB Ubar Zbar
    (ifaceDepthPlus subcrit g ν lam ε dx θ hB qB αB Ubar Zbar)
  nwbPccuFlux (localSpeedMinusOfConserved g (UMinus k) (UPlus k))
    (localSpeedPlusOfConserved g (UMinus k) (UPlus k)) (UMinus k) (UPlus k)
    (globalFluxMinus g UMinus UPlus EMinus EPlus k)
    (globalFluxPlus g UMinus UPlus EMinus EPlus k)

/-- Callback-free semi-discrete NWB PCCU right-hand side lifted to `ℤ` via `cuSemiDiscreteRhs`. -/
noncomputable def nwbPccuRhs (subcrit : Bool) {N : ℕ} (g ν lam ε dx θ hB qB : ℝ)
    (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) : ℤ → Fin (N + 2) → ℝ :=
  cuSemiDiscreteRhs dx
    (fun j ↦ nwbPccuIfaceFlux subcrit g ν lam ε dx θ hB qB αB Ubar Zbar j.toNat)

theorem wbPccuRhs_def (subcrit : Bool) {N : ℕ} (g ν lam ε dx θ hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) :
    wbPccuRhs subcrit g ν lam ε dx θ hB qB αB Ubar Zbar =
      cuSemiDiscreteRhs dx
        (fun j ↦ wbPccuIfaceFlux subcrit g ν lam ε dx θ hB qB αB Ubar Zbar j.toNat) := rfl

theorem wbPccuRhs_pos (subcrit : Bool) {N : ℕ} (g ν lam ε dx θ hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    wbPccuRhs subcrit g ν lam ε dx θ hB qB αB Ubar Zbar (k : ℤ) = -(1 / dx) •
      (wbPccuIfaceFlux subcrit g ν lam ε dx θ hB qB αB Ubar Zbar k -
        wbPccuIfaceFlux subcrit g ν lam ε dx θ hB qB αB Ubar Zbar (k - 1)) := by
  have hto : ((k : ℤ) - 1).toNat = k - 1 := by omega
  rw [wbPccuRhs_def, cuSemiDiscreteRhs_def, Int.toNat_natCast, hto]

/-- Discrete global conservation of `wbPccuRhs` on cells `1..Nx` when outgoing flux matches
incoming flux. -/
theorem sum_Icc_wbPccuRhs_eq_zero_of_flux_eq (subcrit : Bool) {N : ℕ} (g ν lam ε dx θ hB qB : ℝ)
    (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ) {Nx : ℕ} (hNx : 1 ≤ Nx)
    (hflux : wbPccuIfaceFlux subcrit g ν lam ε dx θ hB qB αB Ubar Zbar Nx =
      wbPccuIfaceFlux subcrit g ν lam ε dx θ hB qB αB Ubar Zbar 0) :
    ∑ j ∈ Finset.Icc (1 : ℤ) (Nx : ℤ),
        wbPccuRhs subcrit g ν lam ε dx θ hB qB αB Ubar Zbar j = 0 := by
  refine sum_Icc_cuSemiDiscreteRhs_eq_zero_of_flux_eq dx _ (by omega) ?_
  simpa using hflux

/-- Exact discrete conservation across 3-stage SSP-RK3 time integration applied to `wbPccuRhs`
whenever boundary fluxes match at each RK stage `k < 3`. -/
theorem shuOsherRK3_wbPccu_sum_eq (subcrit : Bool) {N : ℕ} (g ν lam ε dx Δt θ hB qB : ℝ)
    (αB : Fin N → ℝ) (Zbar : ℤ → ℝ) (U₀ : ℤ → Fin (N + 2) → ℝ) {Nx : ℕ} (hNx : 1 ≤ Nx)
    (hflux : ∀ k < 3,
      let Uk := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun U ↦ wbPccuRhs subcrit g ν lam ε dx θ hB qB αB U Zbar) Δt U₀ k
      wbPccuIfaceFlux subcrit g ν lam ε dx θ hB qB αB Uk Zbar Nx =
        wbPccuIfaceFlux subcrit g ν lam ε dx θ hB qB αB Uk Zbar 0) :
    ∑ j ∈ Finset.Icc (1 : ℤ) (Nx : ℤ),
        shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
          (fun U ↦ wbPccuRhs subcrit g ν lam ε dx θ hB qB αB U Zbar) Δt U₀ 3 j =
      ∑ j ∈ Finset.Icc (1 : ℤ) (Nx : ℤ), U₀ j := by
  refine shuOsherRK3_cuSemiDiscrete_sum_eq dx Δt
    (fun U j ↦ wbPccuIfaceFlux subcrit g ν lam ε dx θ hB qB αB U Zbar j.toNat) U₀ (by omega) ?_
  intro k hk
  simpa [wbPccuRhs] using hflux k hk

end PCCUScheme

/-! ### 4. Exact Well-Balancedness for Lake-at-Rest Equilibria -/

section LakeAtRestWB

private lemma shuOsherRK3_stages_eq_self_of_rhs_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → V) (Δt : ℝ) {u₀ : V} (hL : L u₀ = 0) :
    ∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i = u₀ := by
  have h1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 = u₀ := by
    rw [shuOsherStages_succ, Fin.sum_univ_one, Fin.val_zero, shuOsherStages_zero, hL, smul_zero,
      add_zero, show shuOsherRK3Alpha 1 0 = 1 from rfl, one_smul]
  have h2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 = u₀ := by
    rw [shuOsherStages_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, shuOsherStages_zero, h1,
      hL]; simp only [smul_zero, add_zero, show shuOsherRK3Alpha 2 0 = 3 / 4 from rfl,
      show shuOsherRK3Alpha 2 1 = 1 / 4 from rfl, ← add_smul]; norm_num
  have h3 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 = u₀ := by
    rw [shuOsherStages_succ, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
      shuOsherStages_zero, h1, h2, hL]; simp only [smul_zero, add_zero,
      show shuOsherRK3Alpha 3 0 = 1 / 3 from rfl, show shuOsherRK3Alpha 3 1 = 0 from rfl,
      show shuOsherRK3Alpha 3 2 = 2 / 3 from rfl, ← add_smul]; norm_num
  intro i hi; interval_cases i <;> first | rw [shuOsherStages_zero] | exact h1 | exact h2 | exact h3

private lemma wbPccuRhsOfRoots_eq_zero_of_flux_const {N : ℕ} (dx : ℝ)
    (F : ℕ → Fin (N + 2) → ℝ) {c : Fin (N + 2) → ℝ} (hF : ∀ k : ℕ, F k = c) :
    cuSemiDiscreteRhs dx (fun j ↦ F j.toNat) = 0 := by
  ext j m
  rw [cuSemiDiscreteRhs_def, Pi.smul_apply, Pi.sub_apply, hF j.toNat, hF (j - 1).toNat,
    sub_self, smul_zero, Pi.zero_apply, Pi.zero_apply]

private lemma lakeAtRest_eqVars_const {N : ℕ} (g ν lam ε dx hB C : ℝ)
    {Zbar : ℤ → ℝ} {Ubar : ℤ → Fin (N + 2) → ℝ}
    (hLake : ∀ j : ℤ, 0 < Ubar j 0 ∧ Ubar j 1 = 0 ∧
      (∀ i : Fin N, Ubar j i.succ.succ = 0) ∧ Ubar j 0 + Zbar j = C) (k : ℕ) :
    cellEqVars g ν lam ε dx hB 0 (0 : Fin N → ℝ) Ubar Zbar k =
      Fin.cons 0 (Fin.cons (g * C) (0 : Fin N → ℝ)) :=
  cellEqVars_lakeAtRest g ν lam ε dx hB C (fun j _ _ ↦ ⟨(hLake j).2.1, (hLake j).2.2.1⟩)
    (hLake k).2.1 (hLake k).2.2.1 (hLake k).2.2.2

/-- **Lake-at-Rest Well-Balancing (Global Flux & Interface States)**: for arbitrary (possibly
discontinuous) topography `Zbar`, `0 < g`, `0 ≤ θ ≤ 2`, and zero boundary discharge/moments, any
discrete lake-at-rest state satisfies `K^+ = K^- = K^-_{succ}` and `\widehat U^+ = \widehat U^-`
at every interface `k : ℕ`, and `wbPccuIfaceFlux` is globally constant. -/
theorem wbPccu_lakeAtRest_globalFlux_and_uhat_eq (subcrit : Bool) {N : ℕ}
    (g ν lam ε dx θ hB C : ℝ) (hg : 0 < g) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    {Zbar : ℤ → ℝ} {Ubar : ℤ → Fin (N + 2) → ℝ}
    (hLake : ∀ j : ℤ, 0 < Ubar j 0 ∧ Ubar j 1 = 0 ∧
      (∀ i : Fin N, Ubar j i.succ.succ = 0) ∧ Ubar j 0 + Zbar j = C) :
    let EMinus := ifaceEqMinus g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar
    let EPlus := ifaceEqPlus g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar
    let hMinus := ifaceDepthMinus subcrit g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar
    let hPlus := ifaceDepthPlus subcrit g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar
    let hHatMinus := ifaceDepthHatMinus subcrit g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar
    let hHatPlus := ifaceDepthHatPlus subcrit g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar
    let UMinus := ifaceStateMinus g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar hMinus
    let UPlus := ifaceStatePlus g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar hPlus
    let UhatMinus := ifaceStateMinus g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar hHatMinus
    let UhatPlus := ifaceStatePlus g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar hHatPlus
    let KMinus := globalFluxMinus g UMinus UPlus EMinus EPlus
    let KPlus := globalFluxPlus g UMinus UPlus EMinus EPlus
    (∀ k : ℕ, KPlus k = KMinus k ∧ KMinus (k + 1) = KPlus k ∧ KMinus k = flux g (UMinus 0)) ∧
      (∀ k : ℕ, UhatPlus k = UhatMinus k) ∧
      (∀ k : ℕ, wbPccuIfaceFlux subcrit g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar k =
        flux g (UMinus 0)) := by
  intro EMinus EPlus hMinus hPlus hHatMinus hHatPlus UMinus UPlus UhatMinus UhatPlus KMinus KPlus
  let c : Fin (N + 2) → ℝ := Fin.cons 0 (Fin.cons (g * C) (0 : Fin N → ℝ))
  have hcCell : ∀ k : ℕ, 1 ≤ k →
      cellEqVars g ν lam ε dx hB 0 (0 : Fin N → ℝ) Ubar Zbar k = c := fun k _ ↦
    lakeAtRest_eqVars_const g ν lam ε dx hB C hLake k
  have hEM : ∀ k : ℕ, EMinus k = c := fun k ↦ ifaceEqMinus_const hcCell k
  have hEP : ∀ k : ℕ, EPlus k = c := fun k ↦ ifaceEqPlus_const hcCell k
  have hK := globalFlux_eq_of_eqVars_const g (UMinus := UMinus) (UPlus := UPlus)
    (fun k ↦ ⟨hEM k, hEP k⟩)
  have hP0 : ∀ k : ℕ, ifaceFrictionPot0 ν lam ε dx Ubar k = 0 := fun k ↦
    ifaceFrictionPot0_zero_vel ν lam ε dx fun j _ _ ↦ ⟨(hLake j).2.1, (hLake j).2.2.1⟩
  have hPi : ∀ k : ℕ, ifaceFrictionPotMoment ν lam ε dx Ubar k = 0 := fun k ↦
    ifaceFrictionPotMoment_zero_vel ν lam ε dx fun j _ _ ↦ ⟨(hLake j).2.1, (hLake j).2.2.1⟩
  have hc0 : c 0 = 0 := rfl
  have hc1 : c 1 = g * C := by
    dsimp only [c]; rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]
  have hci : (fun i : Fin N ↦ c i.succ.succ) = 0 := by ext i; simp [c]
  have hEM' : ∀ k : ℕ, ifaceEqMinus g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar k = c := hEM
  have hEP' : ∀ k : ℕ, ifaceEqPlus g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar k = c := hEP
  have hUhat : ∀ k : ℕ, UhatPlus k = UhatMinus k := fun k ↦ by
    have h1 : hHatMinus k = lakeAtRestDepthRoot g (g * C) 0 (ifaceTopoMid θ Zbar k) := by
      dsimp only [hHatMinus, ifaceDepthHatMinus]; rw [hEM' k, hc0, hc1, hPi k]
      change branchDepthRoot subcrit g (g * C) 0 _ (fun i ↦ c i.succ.succ + 0) _ = _
      simp [hci, hP0 k, branchDepthRoot_zero_vel]
    have h2 : hHatPlus k = lakeAtRestDepthRoot g (g * C) 0 (ifaceTopoMid θ Zbar k) := by
      dsimp only [hHatPlus, ifaceDepthHatPlus]; rw [hEP' k, hc0, hc1, hPi k]
      change branchDepthRoot subcrit g (g * C) 0 _ (fun i ↦ c i.succ.succ + 0) _ = _
      simp [hci, hP0 k, branchDepthRoot_zero_vel]
    dsimp only [UhatPlus, UhatMinus, ifaceStatePlus, ifaceStateMinus]
    rw [hEP' k, hEM' k, h1, h2]
  refine ⟨fun k ↦ ⟨(hK.1 k).2.trans (hK.1 k).1.symm, (hK.2 k).symm, (hK.1 k).1⟩, hUhat,
    fun k ↦ ?_⟩
  have hMpos : 0 < hMinus k := by
    have hdepth : hMinus k = C - ifaceTopoMinus θ Zbar k := by
      dsimp only [hMinus, ifaceDepthMinus]; rw [hEM' k, hc0, hc1, hPi k, hP0 k]
      change branchDepthRoot subcrit g (g * C) 0 0 (fun i ↦ c i.succ.succ + 0) _ = _
      simp only [add_zero, hci, branchDepthRoot_zero_vel, lakeAtRestDepthRoot_def]
      field_simp [hg.ne']
    have hZ : ∀ j : ℤ, Zbar j < C := fun j ↦ by linarith [(hLake j).1, (hLake j).2.2.2]
    have hZM := (ifaceMinus_mem_Icc hθ0 hθ2 Zbar (k : ℤ)).2
    rw [hdepth, ifaceTopoMinus]; linarith [max_lt (hZ k) (hZ (k + 1))]
  have ha_lt : localSpeedMinusOfConserved g (UMinus k) (UPlus k) <
      localSpeedPlusOfConserved g (UMinus k) (UPlus k) := by
    simp only [localSpeedMinusOfConserved, localSpeedPlusOfConserved, UMinus, UPlus,
      ifaceStateMinus, ifaceStatePlus, conservedOfPrim_zero]
    exact localSpeedMinus_lt_localSpeedPlus _ _ _ _ (Or.inl (mul_pos hg hMpos))
  change wbPccuFlux (localSpeedMinusOfConserved g (UMinus k) (UPlus k))
      (localSpeedPlusOfConserved g (UMinus k) (UPlus k))
      (UhatMinus k) (UhatPlus k) (KMinus k) (KPlus k) = flux g (UMinus 0)
  rw [wbPccuFlux_eq_of_steady ha_lt.ne ((hK.1 k).1.trans (hK.1 k).2.symm) (hUhat k).symm,
    (hK.1 k).1]

/-- **Lake-at-Rest Well-Balancing (Semi-Discrete Residual)**: `wbPccuRhs` vanishes identically
across all cells at any discrete lake-at-rest equilibrium over arbitrary topography `Zbar`. -/
theorem wbPccuRhs_lakeAtRest_eq_zero (subcrit : Bool) {N : ℕ}
    (g ν lam ε dx θ hB C : ℝ) (hg : 0 < g) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    {Zbar : ℤ → ℝ} {Ubar : ℤ → Fin (N + 2) → ℝ}
    (hLake : ∀ j : ℤ, 0 < Ubar j 0 ∧ Ubar j 1 = 0 ∧
      (∀ i : Fin N, Ubar j i.succ.succ = 0) ∧ Ubar j 0 + Zbar j = C) :
    wbPccuRhs subcrit g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar = 0 ∧
      ∀ k : ℕ, 1 ≤ k →
        wbPccuRhs subcrit g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar (k : ℤ) = 0 := by
  have hwb := (wbPccu_lakeAtRest_globalFlux_and_uhat_eq subcrit g ν lam ε dx θ hB C
    hg hθ0 hθ2 hLake).2.2
  have hzero : wbPccuRhs subcrit g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) Ubar Zbar = 0 := by
    rw [wbPccuRhs_def]; exact wbPccuRhsOfRoots_eq_zero_of_flux_const dx _ hwb
  exact ⟨hzero, fun k _ ↦ by rw [hzero, Pi.zero_apply]⟩

/-- **Lake-at-Rest Well-Balancing (SSP-RK3 & Multi-Step Invariance)**: every 3-stage Shu–Osher
SSP-RK3 stage `i ≤ 3` and every `n`-step RK3 iterate preserves discrete lake-at-rest states. -/
theorem shuOsherStages_wbPccu_lakeAtRest_eq (subcrit : Bool) {N : ℕ}
    (g ν lam ε dx Δt θ hB C : ℝ) (hg : 0 < g) (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    {Zbar : ℤ → ℝ} {Ubar : ℤ → Fin (N + 2) → ℝ}
    (hLake : ∀ j : ℤ, 0 < Ubar j 0 ∧ Ubar j 1 = 0 ∧
      (∀ i : Fin N, Ubar j i.succ.succ = 0) ∧ Ubar j 0 + Zbar j = C) :
    (∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (fun U ↦ wbPccuRhs subcrit g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) U Zbar) Δt Ubar i = Ubar) ∧
      ∀ n : ℕ, (fun U ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun U' ↦ wbPccuRhs subcrit g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) U' Zbar) Δt U 3)^[n]
          Ubar = Ubar := by
  have hrhs := (wbPccuRhs_lakeAtRest_eq_zero subcrit g ν lam ε dx θ hB C hg hθ0 hθ2 hLake).1
  have hstages := shuOsherRK3_stages_eq_self_of_rhs_zero
    (fun U ↦ wbPccuRhs subcrit g ν lam ε dx θ hB 0 (0 : Fin N → ℝ) U Zbar) Δt hrhs
  refine ⟨hstages, fun n ↦ ?_⟩
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; exact hstages 3 le_rfl

end LakeAtRestWB

/-! ### 5. Exact Well-Balancedness for Moving-Water Equilibria and Non-Constant Witness -/

section MovingWaterWB

private lemma depthEnergyFn_mono_Zval {N : ℕ} {g : ℝ} (hg : 0 < g) (q calP : ℝ)
    (c : Fin N → ℝ) {Z₁ Z₂ : ℝ} (hZ : Z₁ ≤ Z₂) (h : ℝ) :
    depthEnergyFn g q calP c Z₁ h ≤ depthEnergyFn g q calP c Z₂ h := by
  simp only [depthEnergyFn_def]
  linarith [mul_le_mul_of_nonneg_left (by linarith : h + Z₁ ≤ h + Z₂) hg.le]

/-- **General Moving-Water Well-Balancing**: for any depth sequences `(hMinus, hPlus, hHatMinus,
hHatPlus)` satisfying `IsDepthRoot` at the reconstructed equilibrium variables and the same-branch
condition on `\widehat h^\pm` when `cellEqVars` is constant `c` across cells `1..∞`, the WB PCCU
scheme satisfies `K^+ = K^- = K^-_{succ}`, `\widehat U^+ = \widehat U^-`, `0 < U^-_0, U^+_0`, and
`wbPccuRhsOfRoots = 0`. -/
theorem wbPccu_movingWater_of_isDepthRoot {N : ℕ}
    (g ν lam ε dx θ hB qB : ℝ) (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ)
    (hMinus hPlus hHatMinus hHatPlus : ℕ → ℝ) (hg : 0 < g) {c : Fin (N + 2) → ℝ}
    (hc : ∀ k : ℕ, 1 ≤ k → cellEqVars g ν lam ε dx hB qB αB Ubar Zbar k = c)
    (hrMinus : ∀ k : ℕ, IsDepthRoot g (c 1) (c 0) (ifaceFrictionPot0 ν lam ε dx Ubar k)
      (fun i ↦ c i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i)
      (ifaceTopoMinus θ Zbar k) (hMinus k))
    (hrPlus : ∀ k : ℕ, IsDepthRoot g (c 1) (c 0) (ifaceFrictionPot0 ν lam ε dx Ubar k)
      (fun i ↦ c i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i)
      (ifaceTopoPlus θ Zbar k) (hPlus k))
    (hrHatMinus : ∀ k : ℕ, IsDepthRoot g (c 1) (c 0) (ifaceFrictionPot0 ν lam ε dx Ubar k)
      (fun i ↦ c i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i)
      (ifaceTopoMid θ Zbar k) (hHatMinus k))
    (hrHatPlus : ∀ k : ℕ, IsDepthRoot g (c 1) (c 0) (ifaceFrictionPot0 ν lam ε dx Ubar k)
      (fun i ↦ c i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i)
      (ifaceTopoMid θ Zbar k) (hHatPlus k))
    (hbranch : ∀ k : ℕ,
      let slope := fun i : Fin N ↦ c i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i
      (c 0 = 0 ∧ slope = 0 ∧ 0 < g) ∨
        (∃ hCrit : ℝ, c 0 ≠ 0 ∧ 0 < hCrit ∧ depthEnergyDeriv g (c 0) slope hCrit = 0 ∧
          ((hHatMinus k ≤ hCrit ∧ hHatPlus k ≤ hCrit) ∨
            (hCrit ≤ hHatMinus k ∧ hCrit ≤ hHatPlus k)))) :
    let EMinus := ifaceEqMinus g ν lam ε dx θ hB qB αB Ubar Zbar
    let EPlus := ifaceEqPlus g ν lam ε dx θ hB qB αB Ubar Zbar
    let UMinus := ifaceStateMinus g ν lam ε dx θ hB qB αB Ubar Zbar hMinus
    let UPlus := ifaceStatePlus g ν lam ε dx θ hB qB αB Ubar Zbar hPlus
    let UhatMinus := ifaceStateMinus g ν lam ε dx θ hB qB αB Ubar Zbar hHatMinus
    let UhatPlus := ifaceStatePlus g ν lam ε dx θ hB qB αB Ubar Zbar hHatPlus
    let KMinus := globalFluxMinus g UMinus UPlus EMinus EPlus
    let KPlus := globalFluxPlus g UMinus UPlus EMinus EPlus
    (∀ k : ℕ, 0 < UMinus k 0 ∧ 0 < UPlus k 0) ∧
      (∀ k : ℕ, KPlus k = KMinus k ∧ KMinus (k + 1) = KPlus k ∧ KMinus k = flux g (UMinus 0)) ∧
      (∀ k : ℕ, UhatPlus k = UhatMinus k) ∧
      (∀ k : ℕ, wbPccuIfaceFluxOfRoots g ν lam ε dx θ hB qB αB Ubar Zbar
        hMinus hPlus hHatMinus hHatPlus k = flux g (UMinus 0)) ∧
      wbPccuRhsOfRoots g ν lam ε dx θ hB qB αB Ubar Zbar hMinus hPlus hHatMinus hHatPlus = 0 := by
  intro EMinus EPlus UMinus UPlus UhatMinus UhatPlus KMinus KPlus
  have hEM : ∀ k : ℕ, EMinus k = c := fun k ↦ ifaceEqMinus_const hc k
  have hEP : ∀ k : ℕ, EPlus k = c := fun k ↦ ifaceEqPlus_const hc k
  have hEM' : ∀ k : ℕ, ifaceEqMinus g ν lam ε dx θ hB qB αB Ubar Zbar k = c := hEM
  have hEP' : ∀ k : ℕ, ifaceEqPlus g ν lam ε dx θ hB qB αB Ubar Zbar k = c := hEP
  have hK := globalFlux_eq_of_eqVars_const g (UMinus := UMinus) (UPlus := UPlus)
    (fun k ↦ ⟨hEM k, hEP k⟩)
  have hHatEq : ∀ k : ℕ, hHatMinus k = hHatPlus k := fun k ↦
    isDepthRoot_eq_of_same_branch (hrHatMinus k) (hrHatPlus k) (hbranch k)
  have hUhat : ∀ k : ℕ, UhatPlus k = UhatMinus k := fun k ↦ by
    dsimp only [UhatPlus, UhatMinus, ifaceStatePlus, ifaceStateMinus]
    rw [hEP' k, hEM' k, hHatEq k]
  have hflux : ∀ k : ℕ, wbPccuIfaceFluxOfRoots g ν lam ε dx θ hB qB αB Ubar Zbar
      hMinus hPlus hHatMinus hHatPlus k = flux g (UMinus 0) := fun k ↦ by
    have ha_lt : localSpeedMinusOfConserved g (UMinus k) (UPlus k) <
        localSpeedPlusOfConserved g (UMinus k) (UPlus k) := by
      simp only [localSpeedMinusOfConserved, localSpeedPlusOfConserved, UMinus, UPlus,
        ifaceStateMinus, ifaceStatePlus, conservedOfPrim_zero]
      exact localSpeedMinus_lt_localSpeedPlus _ _ _ _ (Or.inl (mul_pos hg (hrMinus k).1))
    change wbPccuFlux (localSpeedMinusOfConserved g (UMinus k) (UPlus k))
        (localSpeedPlusOfConserved g (UMinus k) (UPlus k))
        (UhatMinus k) (UhatPlus k) (KMinus k) (KPlus k) = flux g (UMinus 0)
    rw [wbPccuFlux_eq_of_steady ha_lt.ne ((hK.1 k).1.trans (hK.1 k).2.symm) (hUhat k).symm,
      (hK.1 k).1]
  refine ⟨fun k ↦ ⟨(hrMinus k).1, (hrPlus k).1⟩,
    fun k ↦ ⟨(hK.1 k).2.trans (hK.1 k).1.symm, (hK.2 k).symm, (hK.1 k).1⟩, hUhat, hflux,
    wbPccuRhsOfRoots_eq_zero_of_flux_const dx _ hflux⟩

/-- **Callback-Free Moving-Water Well-Balancing**: using `branchDepthRoot subcrit`, whenever
`0 < g`, `c 0 ≠ 0`, `cellEqVars ... k = c` for `k ≥ 1`, and the reconstructed interface topography
stays below the energy ceiling `c 1` at the critical depth, `K^+ = K^- = K^-_{succ}`,
`\widehat U^+ = \widehat U^-`, and `wbPccuRhs` vanishes identically. -/
theorem wbPccuRhs_movingWater_eq_zero (subcrit : Bool) {N : ℕ}
    (g ν lam ε dx θ hB qB : ℝ) (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ)
    (hg : 0 < g) {c : Fin (N + 2) → ℝ} (hc0 : c 0 ≠ 0)
    (hc : ∀ k : ℕ, 1 ≤ k → cellEqVars g ν lam ε dx hB qB αB Ubar Zbar k = c)
    (hE : ∀ k : ℕ,
      let P0 := ifaceFrictionPot0 ν lam ε dx Ubar k
      let slope := fun i : Fin N ↦ c i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i
      depthEnergyFn g (c 0) P0 slope
        (max (ifaceTopoMinus θ Zbar k) (ifaceTopoPlus θ Zbar k))
        (criticalDepth g (c 0) slope) < c 1) :
    let EMinus := ifaceEqMinus g ν lam ε dx θ hB qB αB Ubar Zbar
    let EPlus := ifaceEqPlus g ν lam ε dx θ hB qB αB Ubar Zbar
    let hMinus := ifaceDepthMinus subcrit g ν lam ε dx θ hB qB αB Ubar Zbar
    let hPlus := ifaceDepthPlus subcrit g ν lam ε dx θ hB qB αB Ubar Zbar
    let hHatMinus := ifaceDepthHatMinus subcrit g ν lam ε dx θ hB qB αB Ubar Zbar
    let hHatPlus := ifaceDepthHatPlus subcrit g ν lam ε dx θ hB qB αB Ubar Zbar
    let UMinus := ifaceStateMinus g ν lam ε dx θ hB qB αB Ubar Zbar hMinus
    let UPlus := ifaceStatePlus g ν lam ε dx θ hB qB αB Ubar Zbar hPlus
    let UhatMinus := ifaceStateMinus g ν lam ε dx θ hB qB αB Ubar Zbar hHatMinus
    let UhatPlus := ifaceStatePlus g ν lam ε dx θ hB qB αB Ubar Zbar hHatPlus
    let KMinus := globalFluxMinus g UMinus UPlus EMinus EPlus
    let KPlus := globalFluxPlus g UMinus UPlus EMinus EPlus
    (∀ k : ℕ, KPlus k = KMinus k ∧ KMinus (k + 1) = KPlus k ∧ KMinus k = flux g (UMinus 0)) ∧
      (∀ k : ℕ, UhatPlus k = UhatMinus k) ∧
      wbPccuRhs subcrit g ν lam ε dx θ hB qB αB Ubar Zbar = 0 ∧
      ∀ k : ℕ, 1 ≤ k → wbPccuRhs subcrit g ν lam ε dx θ hB qB αB Ubar Zbar (k : ℤ) = 0 := by
  intro EMinus EPlus hMinus hPlus hHatMinus hHatPlus UMinus UPlus UhatMinus UhatPlus KMinus KPlus
  have hEM : ∀ k : ℕ, ifaceEqMinus g ν lam ε dx θ hB qB αB Ubar Zbar k = c :=
    fun k ↦ ifaceEqMinus_const hc k
  have hEP : ∀ k : ℕ, ifaceEqPlus g ν lam ε dx θ hB qB αB Ubar Zbar k = c :=
    fun k ↦ ifaceEqPlus_const hc k
  have hEMid : ∀ k : ℕ, ifaceTopoMid θ Zbar k ≤
      max (ifaceTopoMinus θ Zbar k) (ifaceTopoPlus θ Zbar k) := fun k ↦ by
    rw [ifaceTopoMid]; linarith [le_max_left (ifaceTopoMinus θ Zbar k) (ifaceTopoPlus θ Zbar k),
      le_max_right (ifaceTopoMinus θ Zbar k) (ifaceTopoPlus θ Zbar k)]
  have hroot : ∀ (Zval : ℕ → ℝ),
      (∀ k : ℕ, Zval k ≤ max (ifaceTopoMinus θ Zbar k) (ifaceTopoPlus θ Zbar k)) →
      ∀ (E : ℕ → Fin (N + 2) → ℝ), (∀ k, E k = c) → ∀ k : ℕ,
      let P0 := ifaceFrictionPot0 ν lam ε dx Ubar k
      let s := fun i : Fin N ↦ c i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i
      let r := branchDepthRoot subcrit g (E k 1) (E k 0) P0 (fun i ↦ E k i.succ.succ +
        ifaceFrictionPotMoment ν lam ε dx Ubar k i) (Zval k)
      IsDepthRoot g (c 1) (c 0) P0 s (Zval k) r ∧
        (if subcrit then criticalDepth g (c 0) s < r else r < criticalDepth g (c 0) s) :=
    fun Zval hZ E hE_eq k ↦ by
      simp only [hE_eq k]
      exact isDepthRoot_branchDepthRoot subcrit hg hc0 _ _ _
        (lt_of_le_of_lt (depthEnergyFn_mono_Zval hg _ _ _ (hZ k) _) (hE k))
  have hrHatM := hroot _ hEMid _ hEM
  have hrHatP := hroot _ hEMid _ hEP
  have hbranch : ∀ k : ℕ,
      let slope := fun i : Fin N ↦ c i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i
      (c 0 = 0 ∧ slope = 0 ∧ 0 < g) ∨
        (∃ hCrit : ℝ, c 0 ≠ 0 ∧ 0 < hCrit ∧ depthEnergyDeriv g (c 0) slope hCrit = 0 ∧
          ((hHatMinus k ≤ hCrit ∧ hHatPlus k ≤ hCrit) ∨
            (hCrit ≤ hHatMinus k ∧ hCrit ≤ hHatPlus k))) := fun k ↦ by
    intro slope; obtain ⟨hhC, hdC⟩ := criticalDepth_spec hg hc0 slope
    refine Or.inr ⟨criticalDepth g (c 0) slope, hc0, hhC, hdC, ?_⟩
    cases subcrit
    · have h1 := (hrHatM k).2; have h2 := (hrHatP k).2
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2; exact Or.inl ⟨h1.le, h2.le⟩
    · have h1 := (hrHatM k).2; have h2 := (hrHatP k).2
      simp only [↓reduceIte] at h1 h2; exact Or.inr ⟨h1.le, h2.le⟩
  have hgen := wbPccu_movingWater_of_isDepthRoot g ν lam ε dx θ hB qB αB Ubar Zbar
    hMinus hPlus hHatMinus hHatPlus hg hc (fun k ↦ (hroot _ (fun k ↦ le_max_left _ _) _ hEM k).1)
    (fun k ↦ (hroot _ (fun k ↦ le_max_right _ _) _ hEP k).1)
    (fun k ↦ (hrHatM k).1) (fun k ↦ (hrHatP k).1) hbranch
  have hrhs : wbPccuRhs subcrit g ν lam ε dx θ hB qB αB Ubar Zbar = 0 := hgen.2.2.2.2
  exact ⟨hgen.2.1, hgen.2.2.1, hrhs, fun k _ ↦ by rw [hrhs, Pi.zero_apply]⟩

/-- **Callback-Free Moving-Water SSP-RK3 Invariance**: under the hypotheses of
`wbPccuRhs_movingWater_eq_zero`, all Shu–Osher SSP-RK3 stages `i ≤ 3` leave `Ubar` invariant. -/
theorem shuOsherStages_wbPccu_movingWater_eq (subcrit : Bool) {N : ℕ}
    (g ν lam ε dx Δt θ hB qB : ℝ) (αB : Fin N → ℝ) (Ubar : ℤ → Fin (N + 2) → ℝ) (Zbar : ℤ → ℝ)
    (hg : 0 < g) {c : Fin (N + 2) → ℝ} (hc0 : c 0 ≠ 0)
    (hc : ∀ k : ℕ, 1 ≤ k → cellEqVars g ν lam ε dx hB qB αB Ubar Zbar k = c)
    (hE : ∀ k : ℕ,
      let P0 := ifaceFrictionPot0 ν lam ε dx Ubar k
      let slope := fun i : Fin N ↦ c i.succ.succ + ifaceFrictionPotMoment ν lam ε dx Ubar k i
      depthEnergyFn g (c 0) P0 slope
        (max (ifaceTopoMinus θ Zbar k) (ifaceTopoPlus θ Zbar k))
        (criticalDepth g (c 0) slope) < c 1) :
    ∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (fun U ↦ wbPccuRhs subcrit g ν lam ε dx θ hB qB αB U Zbar) Δt Ubar i = Ubar :=
  shuOsherRK3_stages_eq_self_of_rhs_zero _ Δt
    (wbPccuRhs_movingWater_eq_zero subcrit g ν lam ε dx θ hB qB αB Ubar Zbar
      hg hc0 hc hE).2.2.1

private lemma cellFrictionPot0Integrand_zero_nu {N : ℕ} (lam ε : ℝ) (U : Fin (N + 2) → ℝ) :
    cellFrictionPot0Integrand 0 lam ε U = 0 := by
  change desingDiv ε (U 0) (cellFriction 0 lam ε U 1) + ∑ i : Fin N,
    desingDiv ε (U 1) (cellFriction 0 lam ε U i.succ.succ * cellAlphaDesing ε U i) /
      (2 * (i : ℝ) + 3) = 0
  rw [cellFriction_def, frictionSourcePrim_zero_viscosity]; simp

private lemma cellFrictionPotMomentIntegrand_zero_nu {N : ℕ} (lam ε : ℝ) (U : Fin (N + 2) → ℝ)
    (i : Fin N) : cellFrictionPotMomentIntegrand 0 lam ε U i = 0 := by
  change desingDiv ε (U 0) (desingDiv ε (U 1) (cellFriction 0 lam ε U i.succ.succ)) = 0
  rw [cellFriction_def, frictionSourcePrim_zero_viscosity]; simp

private lemma cellFrictionPot0_zero_nu {N : ℕ} (lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (k : ℕ) :
    cellFrictionPot0 0 lam ε dx hB qB αB Ubar k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rfl
    · have hb : bdryFrictionPot0Integrand 0 lam ε hB qB αB = 0 := by
        change let PB := frictionSourcePrim 0 lam hB (desingDiv ε hB qB) αB
          desingDiv ε hB (PB 1) + ∑ i : Fin N, desingDiv ε qB (PB i.succ.succ * αB i) /
            (2 * (i : ℝ) + 3) = 0
        simp
      rw [cellFrictionPot0_one, cellFrictionPot0Integrand_zero_nu, hb, add_zero, mul_zero]
    · rw [cellFrictionPot0_succ_succ, ih (k + 1) (by omega),
        cellFrictionPot0Integrand_zero_nu, cellFrictionPot0Integrand_zero_nu]; ring

private lemma cellFrictionPotMoment_zero_nu {N : ℕ} (lam ε dx hB qB : ℝ) (αB : Fin N → ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (k : ℕ) (i : Fin N) :
    cellFrictionPotMoment 0 lam ε dx hB qB αB Ubar k i = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k
    · rfl
    · have hb : bdryFrictionPotMomentIntegrand 0 lam ε hB qB αB i = 0 := by
        change desingDiv ε hB (desingDiv ε qB
          (frictionSourcePrim 0 lam hB (desingDiv ε hB qB) αB i.succ.succ)) = 0
        simp
      rw [cellFrictionPotMoment_one, cellFrictionPotMomentIntegrand_zero_nu, hb, add_zero, mul_zero]
    · rw [cellFrictionPotMoment_succ_succ, ih (k + 1) (by omega),
        cellFrictionPotMomentIntegrand_zero_nu, cellFrictionPotMomentIntegrand_zero_nu]; ring

private lemma ifaceFrictionPot0_zero_nu {N : ℕ} (lam ε dx : ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (k : ℕ) : ifaceFrictionPot0 0 lam ε dx Ubar k = 0 := by
  induction k with | zero => rfl | succ k ih =>
    rw [ifaceFrictionPot0_succ, ih, cellFrictionPot0Integrand_zero_nu, mul_zero, add_zero]

private lemma ifaceFrictionPotMoment_zero_nu {N : ℕ} (lam ε dx : ℝ)
    (Ubar : ℤ → Fin (N + 2) → ℝ) (k : ℕ) : ifaceFrictionPotMoment 0 lam ε dx Ubar k = 0 := by
  ext i; induction k with | zero => rfl | succ k ih =>
    rw [ifaceFrictionPotMoment_succ, ih, cellFrictionPotMomentIntegrand_zero_nu,
      mul_zero, add_zero, Pi.zero_apply]

/-- **Non-Constant, Non-Flat Moving-Water Witness (Joint Non-Vacuity)**: for every moment order
`N`, `h_j = 2 + 1 / (1 + j^2)`, `q = 2`, `α_i = h_j`, varying non-flat topography `Zbar_j`, and
`ν = 0`, the moving-water steady-state hypotheses hold jointly (`Zbar 0 ≠ Zbar 1`, `Ubar 0 0 ≠
Ubar 1 0`), `wbPccuRhs true = 0`, and all SSP-RK3 stages `i ≤ 3` preserve `Ubar`. -/
theorem wbPccu_movingWater_nonflat_witness {N : ℕ} (lam : ℝ) {ε : ℝ} (hε0 : 0 < ε)
    (hε2 : ε ≤ 2) (dx Δt : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2) (hB qB : ℝ)
    (αB : Fin N → ℝ) :
    let hW : ℤ → ℝ := fun j ↦ 2 + 1 / (1 + (j : ℝ) ^ 2)
    let ZbarW : ℤ → ℝ := fun j ↦
      10 - hW j - 2 / hW j ^ 2 - (3 / 2 : ℝ) * (∑ i : Fin N, 1 / (2 * (i : ℝ) + 3)) * hW j ^ 2
    let UbarW : ℤ → Fin (N + 2) → ℝ := fun j ↦ conservedOfPrim (hW j) (2 / hW j) (fun _ ↦ hW j)
    ZbarW 0 ≠ ZbarW 1 ∧ UbarW 0 0 ≠ UbarW 1 0 ∧
      (∀ k : ℕ, 1 ≤ k → cellEqVars 1 0 lam ε dx hB qB αB UbarW ZbarW k =
        Fin.cons 2 (Fin.cons 10 (fun _ : Fin N ↦ 1))) ∧
      wbPccuRhs true 1 0 lam ε dx θ hB qB αB UbarW ZbarW = 0 ∧
      ∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (fun U ↦ wbPccuRhs true 1 0 lam ε dx θ hB qB αB U ZbarW) Δt UbarW i = UbarW := by
  intro hW ZbarW UbarW
  let S : ℝ := ∑ i : Fin N, 1 / (2 * (i : ℝ) + 3)
  let sW : Fin N → ℝ := fun _ ↦ 1
  let cW : Fin (N + 2) → ℝ := Fin.cons 2 (Fin.cons 10 sW)
  have hh_gt2 : ∀ j : ℤ, 2 < hW j := fun j ↦ by
    change 2 < 2 + 1 / (1 + (j : ℝ) ^ 2)
    linarith [show (0 : ℝ) < 1 / (1 + (j : ℝ) ^ 2) by positivity]
  have hh_ne : ∀ j : ℤ, hW j ≠ 0 := fun j ↦ by linarith [hh_gt2 j]
  have hh_ge_eps : ∀ j : ℤ, ε ≤ |UbarW j 0| := fun j ↦ by
    simp only [UbarW, conservedOfPrim_zero, abs_of_pos (by linarith [hh_gt2 j] : 0 < hW j)]
    linarith [hh_gt2 j, hε2]
  have hZ_ne : ZbarW 0 ≠ ZbarW 1 := by
    have h0 : hW 0 = 3 := by norm_num [hW]
    have h1 : hW 1 = 5 / 2 := by norm_num [hW]
    have hdiff : ZbarW 1 - ZbarW 0 = 181 / 450 + (33 / 8 : ℝ) * S := by
      dsimp only [ZbarW, S]; rw [h0, h1]; ring
    linarith [show (0 : ℝ) < 181 / 450 + (33 / 8 : ℝ) * S by positivity]
  have hU_ne : UbarW 0 0 ≠ UbarW 1 0 := by norm_num [UbarW, hW]
  have hc0 : cW 0 = 2 := rfl
  have hc0_ne : cW 0 ≠ 0 := by rw [hc0]; norm_num
  have hc1 : cW 1 = 10 := by
    dsimp only [cW]; rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]
  have hci : (fun i : Fin N ↦ cW i.succ.succ) = sW := by ext i; simp [cW, sW]
  have hExact : ∀ j : ℤ, depthEnergyFn 1 2 0 sW (ZbarW j) (hW j) = 10 := fun j ↦ by
    have hsum : (∑ i : Fin N, (sW i * hW j) ^ 2 / (2 * (i : ℝ) + 3)) = S * hW j ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [sW]; ring
    simp only [depthEnergyFn_def, hsum, sub_zero, one_mul]; dsimp only [ZbarW, S]
    field_simp [hh_ne j]; ring
  have hcCell : ∀ k : ℕ, 1 ≤ k →
      cellEqVars 1 0 lam ε dx hB qB αB UbarW ZbarW k = cW := fun k _ ↦ by
    rw [cellEqVars_eq_exact 1 0 lam hε0 dx hB qB αB UbarW ZbarW (hh_ge_eps (k : ℤ))]
    ext j; refine Fin.cases ?_ (fun j1 ↦ Fin.cases ?_ (fun i ↦ ?_) j1) j
    · simp [UbarW, cW, mul_div_cancel₀ _ (hh_ne k)]
    · have hU0 : UbarW (k : ℤ) 0 = hW k := rfl
      have hu := velocityOfConserved_conservedOfPrim (N := N) (hh_ne k) (2 / hW k) (fun _ ↦ hW k)
      have hα := funext
        (momentCoeffOfConserved_conservedOfPrim (N := N) (hh_ne k) (2 / hW k) (fun _ ↦ hW k))
      have hsum : (∑ i : Fin N, hW k ^ 2 / (2 * (i : ℝ) + 3)) = S * hW k ^ 2 := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [Fin.succ_zero_eq_one, hc1, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero, hU0,
        hu, hα, cellFrictionPot0_zero_nu]
      simp only [sub_zero, one_mul, hsum]; dsimp only [ZbarW, S]; field_simp [hh_ne k]; ring
    · have hα := momentCoeffOfConserved_conservedOfPrim (N := N) (hh_ne k) (2 / hW k)
        (fun _ ↦ hW k) i
      have hc_i : cW i.succ.succ = 1 := rfl
      rw [hc_i, Fin.cons_succ, Fin.cons_succ, hα, cellFrictionPotMoment_zero_nu]
      simp [UbarW, hh_ne k]
  have hCrit_lt : criticalDepth 1 2 sW < 2 := by
    obtain ⟨hhC, _⟩ := criticalDepth_spec zero_lt_one (by norm_num : (2 : ℝ) ≠ 0) sW
    have hd2 : 0 < depthEnergyDeriv 1 2 sW 2 := by
      have hsum : (∑ i : Fin N, (sW i) ^ 2 / (2 * (i : ℝ) + 3)) = S :=
        Finset.sum_congr rfl fun i _ ↦ by simp [sW]
      rw [depthEnergyDeriv_def, hsum]; linarith [show (0 : ℝ) ≤ 3 * 2 * S by positivity]
    by_contra hle; push Not at hle
    linarith [(depthEnergyDeriv_strictMono 1 (by norm_num : (2 : ℝ) ≠ 0) sW).monotoneOn
      (by norm_num : (0 : ℝ) < 2) hhC hle]
  have hE : ∀ k : ℕ,
      let P0 := ifaceFrictionPot0 0 lam ε dx UbarW k
      let slope := fun i : Fin N ↦ cW i.succ.succ + ifaceFrictionPotMoment 0 lam ε dx UbarW k i
      depthEnergyFn 1 (cW 0) P0 slope
        (max (ifaceTopoMinus θ ZbarW k) (ifaceTopoPlus θ ZbarW k))
        (criticalDepth 1 (cW 0) slope) < cW 1 := fun k ↦ by
    intro P0 slope
    have hP0 : P0 = 0 := ifaceFrictionPot0_zero_nu _ _ _ _ _
    have hPi := ifaceFrictionPotMoment_zero_nu lam ε dx UbarW k
    have hslope : slope = sW := by simp [slope, hPi, hci]
    rw [hP0, hslope, hc0, hc1]
    have hmax_le : max (ifaceTopoMinus θ ZbarW k) (ifaceTopoPlus θ ZbarW k) ≤
        max (ZbarW k) (ZbarW (k + 1)) := max_le
      (ifaceMinus_mem_Icc hθ0 hθ2 ZbarW (k : ℤ)).2 (ifacePlus_mem_Icc hθ0 hθ2 ZbarW (k : ℤ)).2
    obtain ⟨m, hm⟩ : ∃ m : ℤ, max (ZbarW k) (ZbarW (k + 1)) = ZbarW m := by
      rcases le_total (ZbarW k) (ZbarW (k + 1)) with h | h
      · exact ⟨k + 1, max_eq_right h⟩
      · exact ⟨k, max_eq_left h⟩
    obtain ⟨hhC, hdC⟩ := criticalDepth_spec zero_lt_one (by norm_num : (2 : ℝ) ≠ 0) sW
    have hlt_m : depthEnergyFn 1 2 0 sW (ZbarW m) (criticalDepth 1 2 sW) < 10 := by
      rw [← hExact m]
      exact depthEnergyFn_lt_of_ne (by norm_num : (2 : ℝ) ≠ 0) 0 sW (ZbarW m) hhC hdC
        (by linarith [hh_gt2 m]) (by linarith [hh_gt2 m, hCrit_lt])
    exact lt_of_le_of_lt (depthEnergyFn_mono_Zval zero_lt_one 2 0 sW (hmax_le.trans_eq hm) _) hlt_m
  exact ⟨hZ_ne, hU_ne, hcCell,
    (wbPccuRhs_movingWater_eq_zero true 1 0 lam ε dx θ hB qB αB UbarW ZbarW
      zero_lt_one hc0_ne hcCell hE).2.2.1,
    shuOsherStages_wbPccu_movingWater_eq true 1 0 lam ε dx Δt θ hB qB αB UbarW ZbarW
      zero_lt_one hc0_ne hcCell hE⟩

end MovingWaterWB

/-! ### 6. Failure of Non-Well-Balanced (NWB) PCCU on Step Topography -/

section NWBFailureWitness

/-- **NWB Failure Witness on Discontinuous Step Topography**: on the step bottom
`Zbar j = if j ≤ 0 then 0 else 1` with `C = 2`, `θ = 1.3`, `g = 1`, `0 < dx`, and lake-at-rest
data `Ubar j = conservedOfPrim (2 - Zbar j) 0 0`, the WB scheme satisfies `wbPccuRhs ... 1 = 0`
whereas `nwbPccuRhs ... 1 0 ≠ 0` (exact residual `1 / (dx * √2) ≠ 0`). -/
theorem nwbPccuRhs_step_lakeAtRest_ne_zero (subcrit : Bool) {N : ℕ} (ν lam ε : ℝ) {dx : ℝ}
    (hdx : 0 < dx) (hB : ℝ) :
    let Zbar : ℤ → ℝ := fun j ↦ if j ≤ 0 then 0 else 1
    let Ubar : ℤ → Fin (N + 2) → ℝ := fun j ↦ conservedOfPrim (2 - Zbar j) 0 (0 : Fin N → ℝ)
    wbPccuRhs subcrit 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar 1 = 0 ∧
      nwbPccuRhs subcrit 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar 1 0 ≠ 0 := by
  intro Zbar Ubar
  have hLake : ∀ j : ℤ, 0 < Ubar j 0 ∧ Ubar j 1 = 0 ∧ (∀ i : Fin N, Ubar j i.succ.succ = 0) ∧
      Ubar j 0 + Zbar j = 2 := fun j ↦ by
    have hZ : Zbar j ≤ 1 := by dsimp [Zbar]; split_ifs <;> norm_num
    refine ⟨?_, by simp [Ubar], fun i ↦ by simp [Ubar], by simp [Ubar]⟩
    simp only [Ubar, conservedOfPrim_zero]; linarith
  have hwb := (wbPccuRhs_lakeAtRest_eq_zero subcrit 1 ν lam ε dx 1.3 hB 2
    zero_lt_one (by norm_num) (by norm_num) hLake).2 1 le_rfl
  let c : Fin (N + 2) → ℝ := Fin.cons 0 (Fin.cons 2 (0 : Fin N → ℝ))
  have hcCell : ∀ k : ℕ, 1 ≤ k →
      cellEqVars 1 ν lam ε dx hB 0 (0 : Fin N → ℝ) Ubar Zbar k = c := fun k _ ↦ by
    simpa [c] using lakeAtRest_eqVars_const 1 ν lam ε dx hB 2 hLake k
  have hEM : ∀ k : ℕ, ifaceEqMinus 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar k = c :=
    fun k ↦ ifaceEqMinus_const hcCell k
  have hEP : ∀ k : ℕ, ifaceEqPlus 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar k = c :=
    fun k ↦ ifaceEqPlus_const hcCell k
  have hc0 : c 0 = 0 := rfl
  have hc1 : c 1 = 2 := by
    dsimp only [c]; rw [← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]
  have hci : (fun i : Fin N ↦ c i.succ.succ) = 0 := by ext i; simp [c]
  have hP0 : ∀ k : ℕ, ifaceFrictionPot0 ν lam ε dx Ubar k = 0 := fun k ↦
    ifaceFrictionPot0_zero_vel ν lam ε dx fun j _ _ ↦ ⟨(hLake j).2.1, (hLake j).2.2.1⟩
  have hPi : ∀ k : ℕ, ifaceFrictionPotMoment ν lam ε dx Ubar k = 0 := fun k ↦
    ifaceFrictionPotMoment_zero_vel ν lam ε dx fun j _ _ ↦ ⟨(hLake j).2.1, (hLake j).2.2.1⟩
  have hZM0 : ifaceTopoMinus 1.3 Zbar 0 = 0 := by
    rw [ifaceTopoMinus, ifaceMinus_def, genMusclRightMinus_def, minmod3_eq_ite]; simp [Zbar]
  have hZP0 : ifaceTopoPlus 1.3 Zbar 0 = 1 := by
    rw [ifaceTopoPlus, ifacePlus_def, genMusclLeftPlus_def, minmod3_eq_ite]; simp [Zbar]
  have hZM1 : ifaceTopoMinus 1.3 Zbar 1 = 1 := by
    rw [ifaceTopoMinus, ifaceMinus_def, genMusclRightMinus_def, minmod3_eq_ite]; simp [Zbar]
  have hZP1 : ifaceTopoPlus 1.3 Zbar 1 = 1 := by
    rw [ifaceTopoPlus, ifacePlus_def, genMusclLeftPlus_def, minmod3_eq_ite]; simp [Zbar]
  have hpiZero : ∀ h : ℝ, piAlphaRecon (0 : Fin N → ℝ) (0 : Fin N → ℝ) h = 0 := fun h ↦ by
    ext i; rw [piAlphaRecon_apply, Pi.zero_apply, add_zero, alphaRecon_def, zero_mul]
  let hMinus := ifaceDepthMinus subcrit 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar
  let hPlus := ifaceDepthPlus subcrit 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar
  let UMinus := ifaceStateMinus 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar hMinus
  let UPlus := ifaceStatePlus 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar hPlus
  have hdepM0 : hMinus 0 = 2 := by
    dsimp only [hMinus, ifaceDepthMinus]; rw [hEM 0, hc0, hc1, hPi 0, hP0 0]
    change branchDepthRoot subcrit 1 2 0 0 (fun i ↦ c i.succ.succ + 0) _ = 2
    simp [hci, branchDepthRoot_zero_vel, lakeAtRestDepthRoot_def, hZM0]
  have hdepP0 : hPlus 0 = 1 := by
    dsimp only [hPlus, ifaceDepthPlus]; rw [hEP 0, hc0, hc1, hPi 0, hP0 0]
    change branchDepthRoot subcrit 1 2 0 0 (fun i ↦ c i.succ.succ + 0) _ = 1
    simp [hci, branchDepthRoot_zero_vel, lakeAtRestDepthRoot_def, hZP0]; norm_num
  have hdepM1 : hMinus 1 = 1 := by
    dsimp only [hMinus, ifaceDepthMinus]; rw [hEM 1, hc0, hc1, hPi 1, hP0 1]
    change branchDepthRoot subcrit 1 2 0 0 (fun i ↦ c i.succ.succ + 0) _ = 1
    simp [hci, branchDepthRoot_zero_vel, lakeAtRestDepthRoot_def, hZM1]; norm_num
  have hdepP1 : hPlus 1 = 1 := by
    dsimp only [hPlus, ifaceDepthPlus]; rw [hEP 1, hc0, hc1, hPi 1, hP0 1]
    change branchDepthRoot subcrit 1 2 0 0 (fun i ↦ c i.succ.succ + 0) _ = 1
    simp [hci, branchDepthRoot_zero_vel, lakeAtRestDepthRoot_def, hZP1]; norm_num
  have hU0_eq : ∀ j : ℕ,
      ifaceEqMinus 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar j 0 = UMinus j 1 ∧
        ifaceEqPlus 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar j 0 = UPlus j 1 := fun j ↦ by
    dsimp only [UMinus, UPlus, ifaceStateMinus, ifaceStatePlus]; rw [hEM j, hEP j, hc0]; simp
  have hK0 : ∀ k : ℕ,
      globalFluxMinus 1 UMinus UPlus
        (ifaceEqMinus 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar)
        (ifaceEqPlus 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar) k 0 = 0 ∧
      globalFluxPlus 1 UMinus UPlus
        (ifaceEqMinus 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar)
        (ifaceEqPlus 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar) k 0 = 0 := fun k ↦ by
    obtain ⟨hm, hp⟩ := globalFlux_zero_eq 1 hU0_eq k
    exact ⟨hm.trans (by simp [UMinus, ifaceStateMinus, hEM k, hc0]),
      hp.trans (by simp [UPlus, ifaceStatePlus, hEP k, hc0])⟩
  have hUM0 : UMinus 0 = conservedOfPrim 2 0 (0 : Fin N → ℝ) := by
    dsimp only [UMinus, ifaceStateMinus]; rw [hEM 0, hc0, hPi 0, hdepM0, hci, hpiZero, zero_div]
  have hUP0 : UPlus 0 = conservedOfPrim 1 0 (0 : Fin N → ℝ) := by
    dsimp only [UPlus, ifaceStatePlus]; rw [hEP 0, hc0, hPi 0, hdepP0, hci, hpiZero, zero_div]
  have hUM1 : UMinus 1 = conservedOfPrim 1 0 (0 : Fin N → ℝ) := by
    dsimp only [UMinus, ifaceStateMinus]; rw [hEM 1, hc0, hPi 1, hdepM1, hci, hpiZero, zero_div]
  have hUP1 : UPlus 1 = conservedOfPrim 1 0 (0 : Fin N → ℝ) := by
    dsimp only [UPlus, ifaceStatePlus]; rw [hEP 1, hc0, hPi 1, hdepP1, hci, hpiZero, zero_div]
  have haM0 : localSpeedMinusOfConserved 1 (UMinus 0) (UPlus 0) = -Real.sqrt 2 := by
    rw [hUM0, hUP0, localSpeedMinusOfConserved_conservedOfPrim 1 (by norm_num) (by norm_num)]
    simp only [localSpeedMinus, hswlmeWaveSpeed, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div, Finset.sum_const_zero, add_zero, one_mul,
      Real.sqrt_one, zero_sub]
    rw [min_eq_left (show -Real.sqrt 2 ≤ 0 by linarith [Real.sqrt_nonneg 2]),
      min_eq_right (by linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)])]
  have haP0 : localSpeedPlusOfConserved 1 (UMinus 0) (UPlus 0) = Real.sqrt 2 := by
    rw [hUM0, hUP0, localSpeedPlusOfConserved_conservedOfPrim 1 (by norm_num) (by norm_num)]
    simp only [localSpeedPlus, hswlmeWaveSpeed, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_div, Finset.sum_const_zero, add_zero, one_mul,
      Real.sqrt_one, zero_add]
    rw [max_eq_left (Real.sqrt_nonneg 2),
      max_eq_right (Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2))]
  have hflux0 : nwbPccuIfaceFlux subcrit 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar 0 0 =
      1 / Real.sqrt 2 := by
    change nwbPccuFlux (localSpeedMinusOfConserved 1 (UMinus 0) (UPlus 0))
        (localSpeedPlusOfConserved 1 (UMinus 0) (UPlus 0)) (UMinus 0) (UPlus 0) _ _ 0 =
      1 / Real.sqrt 2
    rw [nwbPccuFlux_def, hllStarFlux_apply_div, haM0, haP0, (hK0 0).1, (hK0 0).2, hUM0, hUP0,
      conservedOfPrim_zero, conservedOfPrim_zero]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [show Real.sqrt 2 - -Real.sqrt 2 = 2 * Real.sqrt 2 by ring]
    field_simp [(Real.sqrt_pos.mpr (by norm_num) : 0 < Real.sqrt 2).ne']; nlinarith [hsq]
  have hflux1 : nwbPccuIfaceFlux subcrit 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar 1 0 = 0
    := by
    change nwbPccuFlux (localSpeedMinusOfConserved 1 (UMinus 1) (UPlus 1))
        (localSpeedPlusOfConserved 1 (UMinus 1) (UPlus 1)) (UMinus 1) (UPlus 1) _ _ 0 = 0
    rw [nwbPccuFlux_def, hllStarFlux_apply_div, (hK0 1).1, (hK0 1).2, hUM1, hUP1, sub_self]; simp
  have hrhs1 : nwbPccuRhs subcrit 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar 1 0 =
      1 / (dx * Real.sqrt 2) := by
    change -(1 / dx) *
        (nwbPccuIfaceFlux subcrit 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar 1 0 -
          nwbPccuIfaceFlux subcrit 1 ν lam ε dx 1.3 hB 0 (0 : Fin N → ℝ) Ubar Zbar 0 0) =
      1 / (dx * Real.sqrt 2)
    rw [hflux1, hflux0]; ring
  refine ⟨hwb, ?_⟩
  rw [hrhs1]; exact (div_pos one_pos (mul_pos hdx (Real.sqrt_pos.mpr (by norm_num)))).ne'

end NWBFailureWitness

end Papers.arxiv_2505_23144
