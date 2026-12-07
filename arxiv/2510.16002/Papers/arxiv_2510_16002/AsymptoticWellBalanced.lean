module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González del Pino, Manuel Jesús
   Castro Díaz, Jorge Macías Sánchez, "Asymptotically well-balanced geostrophic reconstruction
   finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates",
   arXiv:2510.16002 (v1), https://arxiv.org/abs/2510.16002. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16002.FiniteVolumeScheme
public import Papers.arxiv_2510_16002.LocalGeostrophicEquilibrium

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Asymptotic Geostrophic Well-Balancing and Full-Scheme Equilibrium Preservation

This module formalizes full-scheme water-at-rest exact well-balancing (Section 4.2.1, Remark 1
wired into `(3.3)`) and the second-order asymptotic geostrophic well-balancing theorem and proof
chain (Section 4.2.4, Theorem 1 and equations `(4.13)`–`(4.21)`) of A. González del Pino,
M. J. Castro Díaz, and J. Macías Sánchez, *"Asymptotically well-balanced geostrophic
reconstruction finite volumes numerical schemes for the 2D rotating NLSWE in spherical
coordinates"* (`arXiv:2510.16002v1`), under standard Lean axioms.

## Main declarations

- **Full-scheme water-at-rest exact well-balancing**: `waterAtRest_semidiscreteRHS_eq_zero`,
  `waterAtRest_semidiscreteRHSOrder2_eq_zero`, `waterAtRest_semidiscreteRHSOrder3_eq_zero`,
  `waterAtRest_endToEnd_order2_and_order3`.
- **Second-order $\epsilon$-scaled geostrophic state and proof chain**: `awbVelTheta2`,
  `awbSigmaVelPhi2`, `awbHeight2`, `awbEtaSigma2`, `awbTildeEtaSigma2`, `awbState2`,
  `awbState2_asymptotic_decomp`, `awb2_geostrophic_identities`, `sphericalPsi`,
  `sphericalSurfaceGrad`, `awb2_consSource_expansion`, `awb2_surfaceGrad_integral_eq_boundary`,
  `tildeSiMidpoint2`, `awb2_midpoint_source_approx`, `awb2_mass_edge_flux_isBigO`.
- **Second-order asymptotic well-balancing**: `awbOrder2_semidiscreteRHS_isBigO`
  (end-to-end MUSCL wiring and literal Step 1 / Step 5 discrepancy live in `EndToEndMUSCL`).

## Source correspondence

- `review1_ex_article.tex`:
  - Section 4.2.1, Remark 1 wired into `(3.3)`: `waterAtRest_semidiscreteRHS_eq_zero`,
    `waterAtRest_semidiscreteRHSOrder2_eq_zero`, `waterAtRest_semidiscreteRHSOrder3_eq_zero`,
    `waterAtRest_endToEnd_order2_and_order3`.
  - Section 4.2.4, Theorem 1 (`(4.13)`) and proof chain `(4.14)`–`(4.21)`:
    `awbVelTheta2`, `awbSigmaVelPhi2`, `awbHeight2`,
    `awbState2`, `awbState2_asymptotic_decomp`, `awb2_geostrophic_identities`,
    `awb2_consSource_expansion`, `awb2_surfaceGrad_integral_eq_boundary`,
    `awb2_midpoint_source_approx`, `awb2_mass_edge_flux_isBigO`,
    `awbOrder2_semidiscreteRHS_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_16002

open MeasureTheory

/-! ### 1. Full-Scheme Exact Well-Balancing for Water at Rest -/

section WaterAtRestFullScheme

/-- Shifting the modified $\sigma$-weighted free surface $\widetilde{\eta_\sigma}$ by any constant
multiple $c_0 \sigma(\mathbf{x})$ (with matching derivatives $0$ in $\theta$ and
$c_0 \partial_\varphi \sigma$ in $\varphi$) leaves the dimensional volume pressure-and-source
integrand invariant wherever $\sigma(\mathbf{x}) \neq 0$. -/
private theorem semidiscreteVolumeIntegrand_shift_sigma (P : SphericalParams)
    (σ dσdφ : ℝ × ℝ → ℝ) (Pcell : ℝ × ℝ → Fin 3 → ℝ)
    (pησTilde dpησdθ dpησdφ : ℝ × ℝ → ℝ) (c0 : ℝ) (x : ℝ × ℝ) (hσ : σ x ≠ 0) :
    semidiscreteVolumeIntegrand P σ dσdφ Pcell
        (fun y ↦ pησTilde y + c0 * σ y) dpησdθ (fun y ↦ dpησdφ y + c0 * dσdφ y) x =
      semidiscreteVolumeIntegrand P σ dσdφ Pcell pησTilde dpησdθ dpησdφ x := by
  rw [semidiscreteVolumeIntegrand_def, semidiscreteVolumeIntegrand_def, funext_iff]
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
    and_true, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dimPressureTheta_zero,
    dimPressureTheta_one, dimPressureTheta_two, dimPressurePhi_zero, dimPressurePhi_one,
    dimPressurePhi_two, sourcePhi1_zero, sourcePhi1_one, sourcePhi1_two, dimSourcePhi2_zero,
    dimSourcePhi2_one, dimSourcePhi2_two, augState4_zero, augState4_one, augState4_two,
    augState4_three]
  exact ⟨by ring, by ring, by field_simp; ring⟩

/-- In the non-rotating, constant-pressure regime ($\Omega = 0$, constant atmospheric pressure
$p_0^a$), any water-at-rest state with zero discharges ($Q_\theta = Q_\varphi = 0$), continuous
interface depth traces $w^- = w^+ = (h_\sigma, 0, 0)^T$, and reconstructed modified free surface
$p_{\widetilde{\eta_\sigma}, i}(\theta, \varphi) = (\eta_0 + p_0^a / (\rho g))\cos\varphi$ has
identically zero semidiscrete finite-volume residual `semidiscreteRHS` for arbitrary quadrature
rules `qEdge` and `qCell` and arbitrary bathymetry, provided $\cos\varphi \neq 0$ at the cell
quadrature nodes. -/
theorem waterAtRest_semidiscreteRHS_eq_zero {k K : ℕ} (P : SphericalParams) (hΩ : P.Ω = 0)
    (Pvisc : Polynomial ℝ) (c : CartesianCell2D) (qEdge : Quadrature.UnitRule k)
    (qCell : CellQuadRule K) (η0 p0a : ℝ) (phσ : ℝ × ℝ → ℝ)
    (hσEdge : NeighborDir → ℝ × ℝ → ℝ)
    (hσNodes : ∀ l : Fin K, sigmaCoord (cellQuadPoint c qCell l).2 ≠ 0) :
    semidiscreteRHS P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun dir γ ↦ ![hσEdge dir γ, 0, 0]) (fun dir γ ↦ ![hσEdge dir γ, 0, 0])
        (fun _ x ↦ (η0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2)
        (fun _ x ↦ (η0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2) (fun x ↦ ![phσ x, 0, 0])
        (fun x ↦ (η0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2)
        (fun _ ↦ 0) (fun x ↦ -(η0 + p0a / (P.ρ * P.g)) * Real.sin x.2) qEdge qCell = 0 := by
  set tildeEta0 := η0 + p0a / (P.ρ * P.g)
  set wCell : ℝ × ℝ → Fin 3 → ℝ := fun x ↦ ![phσ x, 0, 0]
  set wEdge : NeighborDir → ℝ × ℝ → Fin 3 → ℝ := fun dir γ ↦ ![hσEdge dir γ, 0, 0]
  set tildeEta : ℝ × ℝ → ℝ := fun x ↦ tildeEta0 * sigmaCoord x.2
  set dφTildeEta : ℝ × ℝ → ℝ := fun x ↦ -tildeEta0 * Real.sin x.2
  rw [semidiscreteRHS_def]
  have hedge : ∀ (dir : NeighborDir) (γ : ℝ × ℝ),
      semidiscreteEdgeIntegrand P.g Pvisc (fun x ↦ sigmaCoord x.2)
        wEdge wEdge (fun _ ↦ tildeEta) (fun _ ↦ tildeEta) dir γ = 0 := fun dir γ ↦ by
    rw [semidiscreteEdgeIntegrand_def, numericalFlux2D_consistent, funext_iff]
    simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
      and_true, Fin.isValue, Pi.zero_apply, normalFlux_zero, normalFlux_one, normalFlux_two,
      augState4_zero, augState4_one, augState4_two, augState4_three, wEdge, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by ring, by ring, by ring⟩
  have hvol : ∀ l : Fin K,
      semidiscreteVolumeIntegrand P (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        wCell tildeEta (fun _ ↦ 0) dφTildeEta (cellQuadPoint c qCell l) = 0 := fun l ↦ by
    have hshift := semidiscreteVolumeIntegrand_shift_sigma P
      (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2) wCell
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) tildeEta0 (cellQuadPoint c qCell l) (hσNodes l)
    have htilde : (fun y : ℝ × ℝ ↦ (0 : ℝ) + tildeEta0 * sigmaCoord y.2) = tildeEta := by
      ext y; dsimp only [tildeEta]; ring
    have hdφ : (fun y : ℝ × ℝ ↦ (0 : ℝ) + tildeEta0 * -Real.sin y.2) = dφTildeEta := by
      ext y; dsimp only [dφTildeEta]; ring
    rw [htilde, hdφ] at hshift; rw [hshift, semidiscreteVolumeIntegrand_def, hΩ, funext_iff]
    simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
      and_true, Fin.isValue, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      dimPressureTheta_zero, dimPressureTheta_one, dimPressureTheta_two, dimPressurePhi_zero,
      dimPressurePhi_one, dimPressurePhi_two, sourcePhi1_zero, sourcePhi1_one, sourcePhi1_two,
      dimSourcePhi2_zero, dimSourcePhi2_one, dimSourcePhi2_two, augState4_zero, augState4_one,
      augState4_two, augState4_three, wCell, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨by ring, by ring, by ring⟩
  simp only [unitRuleApplyOn_eq_sum, CellQuadRule.applyOn_def, hedge, smul_zero,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_zero fun l _ ↦ by rw [hvol l, smul_zero], smul_zero, smul_zero]

/-- Second-order midpoint specialization of full-scheme water-at-rest exact well-balancing for
arbitrary bathymetry with continuous depth traces away from the poles ($\cos\varphi_i \neq 0$). -/
theorem waterAtRest_semidiscreteRHSOrder2_eq_zero (P : SphericalParams) (hΩ : P.Ω = 0)
    (Pvisc : Polynomial ℝ) (c : CartesianCell2D) (hσc : sigmaCoord c.φc ≠ 0) (η0 p0a : ℝ)
    (phσ : ℝ × ℝ → ℝ) (hσEdge : NeighborDir → ℝ × ℝ → ℝ) :
    semidiscreteRHSOrder2 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun dir γ ↦ ![hσEdge dir γ, 0, 0]) (fun dir γ ↦ ![hσEdge dir γ, 0, 0])
        (fun _ x ↦ (η0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2)
        (fun _ x ↦ (η0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2) (fun x ↦ ![phσ x, 0, 0])
        (fun x ↦ (η0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2)
        (fun _ ↦ 0) (fun x ↦ -(η0 + p0a / (P.ρ * P.g)) * Real.sin x.2) = 0 := by
  rw [semidiscreteRHSOrder2_def]
  exact waterAtRest_semidiscreteRHS_eq_zero P hΩ Pvisc c midpointRule1D midpointCellRule
    η0 p0a phσ hσEdge fun l ↦ by rw [cellQuadPoint_midpoint]; exact hσc

/-- Third-order 2-point Gauss specialization of full-scheme water-at-rest exact well-balancing for
arbitrary bathymetry with continuous depth traces away from the poles. -/
theorem waterAtRest_semidiscreteRHSOrder3_eq_zero (P : SphericalParams) (hΩ : P.Ω = 0)
    (Pvisc : Polynomial ℝ) (c : CartesianCell2D)
    (hσNodes : ∀ l : Fin 4, sigmaCoord (cellQuadPoint c gauss2x2CellRule l).2 ≠ 0)
    (η0 p0a : ℝ) (phσ : ℝ × ℝ → ℝ) (hσEdge : NeighborDir → ℝ × ℝ → ℝ) :
    semidiscreteRHSOrder3 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun dir γ ↦ ![hσEdge dir γ, 0, 0]) (fun dir γ ↦ ![hσEdge dir γ, 0, 0])
        (fun _ x ↦ (η0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2)
        (fun _ x ↦ (η0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2) (fun x ↦ ![phσ x, 0, 0])
        (fun x ↦ (η0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2)
        (fun _ ↦ 0) (fun x ↦ -(η0 + p0a / (P.ρ * P.g)) * Real.sin x.2) = 0 := by
  rw [semidiscreteRHSOrder3_def]
  exact waterAtRest_semidiscreteRHS_eq_zero P hΩ Pvisc c gauss2Rule1D gauss2x2CellRule
    η0 p0a phσ hσEdge hσNodes

/-- End-to-end exact well-balancing of both the second-order MUSCL scheme and the third-order
CWENO scheme for any water-at-rest state $u_\theta = 0$, $u_\varphi = 0$,
$\eta_\sigma(\theta, \varphi) = \eta_0 \cos\varphi$ in the non-rotating, zero-forcing regime
($\Omega = 0$, $p^a \equiv 0$, i.e., vanishing atmospheric pressure gradient normalized to $0$) over
arbitrary bathymetry $H(\theta, \varphi)$, passing literal Step 5 output `.2.2.2.2.1`,
well-balanced depth `p_{η_σ} + H_σ`, and genuine neighbor-cell reconstructions across all four
edges `neighborCell c dir`. -/
theorem waterAtRest_endToEnd_order2_and_order3 (P : SphericalParams) (hΩ : P.Ω = 0)
    (Pvisc : Polynomial ℝ) (c : CartesianCell2D) (hσc : sigmaCoord c.φc ≠ 0)
    (hσNodes : ∀ l : Fin 4, sigmaCoord (cellQuadPoint c gauss2x2CellRule l).2 ≠ 0)
    (η0 εWeno τWeno : ℝ) (H : ℝ × ℝ → ℝ) :
    let ησStar : ℝ × ℝ → ℝ := fun x ↦ η0 * sigmaCoord x.2; let zeroField : ℝ × ℝ → ℝ := fun _ ↦ 0
    let hσ : ℝ × ℝ → ℝ := fun x ↦ (η0 + H x) * sigmaCoord x.2
    let avg5 : CartesianCell2D → Fin 5 → (ℝ × ℝ → ℝ) → ℝ :=
      fun d k f ↦ midpointCellRule.applyOn (stencil5 d k) f
    let avg9 : CartesianCell2D → Fin 9 → (ℝ × ℝ → ℝ) → ℝ :=
      fun d k f ↦ gauss2x2CellRule.applyOn (stencil9 d k) f
    let rec2On : CartesianCell2D →
        (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) ×
          (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) := fun d ↦
      wbReconstruct (musclRecon2D d.θc d.φc d.dθ d.dφ) ησStar zeroField zeroField
        (fun k ↦ avg5 d k hσ) (fun k ↦ avg5 d k ησStar) (fun k ↦ avg5 d k zeroField)
        (fun k ↦ avg5 d k zeroField) 0 (fun k ↦ avg5 d k ησStar)
        (fun k ↦ avg5 d k zeroField) (fun k ↦ avg5 d k zeroField)
    let rec3On : CartesianCell2D →
        (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) ×
          (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) := fun d ↦
      wbReconstruct (cwenoRecon2D εWeno τWeno d.θc d.φc d.dθ d.dφ) ησStar zeroField
        zeroField (fun k ↦ avg9 d k hσ) (fun k ↦ avg9 d k ησStar) (fun k ↦ avg9 d k zeroField)
        (fun k ↦ avg9 d k zeroField) 0 (fun k ↦ avg9 d k ησStar)
        (fun k ↦ avg9 d k zeroField) (fun k ↦ avg9 d k zeroField)
    let pCell2 : ℝ × ℝ → Fin 3 → ℝ := fun x ↦
      ![(rec2On c).1 x, (rec2On c).2.2.1 x, (rec2On c).2.2.2.1 x]
    let pCell3 : ℝ × ℝ → Fin 3 → ℝ := fun x ↦
      ![(rec3On c).1 x, (rec3On c).2.2.1 x, (rec3On c).2.2.2.1 x]
    let wRec2On : CartesianCell2D → ℝ × ℝ → Fin 3 → ℝ := fun d x ↦
      ![(rec2On d).2.1 x + H x * sigmaCoord x.2, (rec2On d).2.2.1 x, (rec2On d).2.2.2.1 x]
    let wRec3On : CartesianCell2D → ℝ × ℝ → Fin 3 → ℝ := fun d x ↦
      ![(rec3On d).2.1 x + H x * sigmaCoord x.2, (rec3On d).2.2.1 x, (rec3On d).2.2.2.1 x]
    let pTilde2On : CartesianCell2D → ℝ × ℝ → ℝ := fun d ↦ (rec2On d).2.2.2.2.1
    let pTilde3On : CartesianCell2D → ℝ × ℝ → ℝ := fun d ↦ (rec3On d).2.2.2.2.1
    (∀ d x, (rec2On d).2.1 x = ησStar x ∧ (rec2On d).2.2.1 x = 0 ∧
      (rec2On d).2.2.2.1 x = 0 ∧ pTilde2On d x = ησStar x) ∧
    (∀ d x, (rec3On d).2.1 x = ησStar x ∧ (rec3On d).2.2.1 x = 0 ∧
      (rec3On d).2.2.2.1 x = 0 ∧ pTilde3On d x = ησStar x) ∧
    semidiscreteRHSOrder2 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
      (fun _ ↦ wRec2On c) (fun dir ↦ wRec2On (neighborCell c dir))
      (fun _ ↦ pTilde2On c) (fun dir ↦ pTilde2On (neighborCell c dir))
      pCell2 (pTilde2On c) (fun x ↦ deriv (fun θ' ↦ pTilde2On c (θ', x.2)) x.1)
      (fun x ↦ deriv (fun φ' ↦ pTilde2On c (x.1, φ')) x.2) = 0 ∧
    semidiscreteRHSOrder3 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
      (fun _ ↦ wRec3On c) (fun dir ↦ wRec3On (neighborCell c dir))
      (fun _ ↦ pTilde3On c) (fun dir ↦ pTilde3On (neighborCell c dir))
      pCell3 (pTilde3On c) (fun x ↦ deriv (fun θ' ↦ pTilde3On c (θ', x.2)) x.1)
      (fun x ↦ deriv (fun φ' ↦ pTilde3On c (x.1, φ')) x.2) = 0 := by
  intro ησStar zeroField hσ avg5 avg9 rec2On rec3On pCell2 pCell3 wRec2On wRec3On
    pTilde2On pTilde3On
  have hrec2 : ∀ d x, (rec2On d).2.1 x = ησStar x ∧ (rec2On d).2.2.1 x = 0 ∧
      (rec2On d).2.2.2.1 x = 0 ∧ pTilde2On d x = ησStar x := fun d x ↦ by
    have h := wbReconstruct_eq_star_of_zero_fluct (musclRecon2D d.θc d.φc d.dθ d.dφ)
      (musclRecon2D_zero d.θc d.φc d.dθ d.dφ) ησStar zeroField zeroField (fun k ↦ avg5 d k hσ)
      0 (fun k ↦ avg5 d k ησStar) (fun k ↦ avg5 d k zeroField)
      (fun k ↦ avg5 d k zeroField) x
    have hp : pTilde2On d x = (rec2On d).2.1 x + musclRecon2D d.θc d.φc d.dθ d.dφ x 0 := rfl
    rw [hp, musclRecon2D_zero, add_zero]; exact ⟨h.1, h.2.1, h.2.2, h.1⟩
  have hrec3 : ∀ d x, (rec3On d).2.1 x = ησStar x ∧ (rec3On d).2.2.1 x = 0 ∧
      (rec3On d).2.2.2.1 x = 0 ∧ pTilde3On d x = ησStar x := fun d x ↦ by
    have h := wbReconstruct_eq_star_of_zero_fluct (cwenoRecon2D εWeno τWeno d.θc d.φc d.dθ d.dφ)
      (cwenoRecon2D_zero εWeno τWeno d.θc d.φc d.dθ d.dφ) ησStar zeroField zeroField
      (fun k ↦ avg9 d k hσ) 0 (fun k ↦ avg9 d k ησStar) (fun k ↦ avg9 d k zeroField)
      (fun k ↦ avg9 d k zeroField) x
    have hp : pTilde3On d x =
        (rec3On d).2.1 x + cwenoRecon2D εWeno τWeno d.θc d.φc d.dθ d.dφ x 0 := rfl
    rw [hp, cwenoRecon2D_zero, add_zero]; exact ⟨h.1, h.2.1, h.2.2, h.1⟩
  have hp2 : ∀ d, pTilde2On d = ησStar := fun d ↦ funext fun x ↦ (hrec2 d x).2.2.2
  have hp3 : ∀ d, pTilde3On d = ησStar := fun d ↦ funext fun x ↦ (hrec3 d x).2.2.2
  have hw2 : ∀ d, wRec2On d = fun x ↦ ![hσ x, 0, 0] := fun d ↦ by
    ext x i; dsimp only [wRec2On]
    rw [(hrec2 d x).1, (hrec2 d x).2.1, (hrec2 d x).2.2.1]; fin_cases i <;> simp [ησStar, hσ]; ring
  have hw3 : ∀ d, wRec3On d = fun x ↦ ![hσ x, 0, 0] := fun d ↦ by
    ext x i; dsimp only [wRec3On]
    rw [(hrec3 d x).1, (hrec3 d x).2.1, (hrec3 d x).2.2.1]; fin_cases i <;> simp [ησStar, hσ]; ring
  have hpc2 : pCell2 = fun x ↦ ![(rec2On c).1 x, 0, 0] := by
    ext x i; dsimp only [pCell2]
    rw [(hrec2 c x).2.1, (hrec2 c x).2.2.1]
  have hpc3 : pCell3 = fun x ↦ ![(rec3On c).1 x, 0, 0] := by
    ext x i; dsimp only [pCell3]
    rw [(hrec3 c x).2.1, (hrec3 c x).2.2.1]
  have hdθ : (fun x : ℝ × ℝ ↦ deriv (fun _θ' : ℝ ↦ η0 * sigmaCoord x.2) x.1) = fun _ ↦ 0 :=
    funext fun x ↦ deriv_const x.1 (η0 * sigmaCoord x.2)
  have hdφ : (fun x : ℝ × ℝ ↦ deriv (fun φ' : ℝ ↦ η0 * sigmaCoord φ') x.2) =
      fun x ↦ -η0 * Real.sin x.2 := funext fun x ↦ by
    have hcos : HasDerivAt sigmaCoord (-Real.sin x.2) x.2 := by
      rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]; exact Real.hasDerivAt_cos x.2
    rw [(hcos.const_mul η0).deriv]; ring
  refine ⟨hrec2, hrec3, ?_, ?_⟩
  · simp_rw [hw2, hp2, hpc2]; dsimp only [ησStar]; rw [hdθ, hdφ]
    simpa using waterAtRest_semidiscreteRHSOrder2_eq_zero P hΩ Pvisc c hσc η0 0
      (rec2On c).1 (fun _ ↦ hσ)
  · simp_rw [hw3, hp3, hpc3]; dsimp only [ησStar]; rw [hdθ, hdφ]
    simpa using waterAtRest_semidiscreteRHSOrder3_eq_zero P hΩ Pvisc c hσNodes η0 0
      (rec3On c).1 (fun _ ↦ hσ)

end WaterAtRestFullScheme

/-! ### 2. $\epsilon$-Scaled Second-Order Local Geostrophic State and Proof Chain -/

section SecondOrderAWBChain

/-- $\epsilon$-scaled second-order local longitudinal velocity
$u_\theta^*(\theta, \varphi) = \epsilon[u_0 + u_1(\theta - \theta_i) +
u_2(\varphi - \varphi_i)]$. -/
@[expose] noncomputable def awbVelTheta2 (ε u0 u1 u2 θi φi θ φ : ℝ) : ℝ :=
  ε * localVelTheta2 u0 u1 u2 θi φi θ φ

theorem awbVelTheta2_def (ε u0 u1 u2 θi φi θ φ : ℝ) :
    awbVelTheta2 ε u0 u1 u2 θi φi θ φ = ε * localVelTheta2 u0 u1 u2 θi φi θ φ := rfl

theorem awbVelTheta2_eq_localVelTheta2 (ε u0 u1 u2 θi φi θ φ : ℝ) :
    awbVelTheta2 ε u0 u1 u2 θi φi θ φ = localVelTheta2 (ε * u0) (ε * u1) (ε * u2) θi φi θ φ := by
  rw [awbVelTheta2_def, localVelTheta2_def, localVelTheta2_def]; ring

/-- $\epsilon$-scaled second-order local $\sigma$-weighted meridional velocity
$(\sigma u_\varphi^*)(\theta, \varphi) = \epsilon[v_0 + v_1(\theta - \theta_i) -
u_1(\varphi - \varphi_i)]$. -/
@[expose] noncomputable def awbSigmaVelPhi2 (ε v0 v1 u1 θi φi θ φ : ℝ) : ℝ :=
  ε * localSigmaVelPhi2 v0 v1 u1 θi φi θ φ

theorem awbSigmaVelPhi2_def (ε v0 v1 u1 θi φi θ φ : ℝ) :
    awbSigmaVelPhi2 ε v0 v1 u1 θi φi θ φ = ε * localSigmaVelPhi2 v0 v1 u1 θi φi θ φ := rfl

theorem awbSigmaVelPhi2_eq_localSigmaVelPhi2 (ε v0 v1 u1 θi φi θ φ : ℝ) :
    awbSigmaVelPhi2 ε v0 v1 u1 θi φi θ φ =
      localSigmaVelPhi2 (ε * v0) (ε * v1) (ε * u1) θi φi θ φ := by
  rw [awbSigmaVelPhi2_def, localSigmaVelPhi2_def, localSigmaVelPhi2_def]; ring

/-- $\epsilon$-scaled second-order local water depth $h^*(\theta, \varphi)$ in geostrophic balance
with $(u_\theta^*, \sigma u_\varphi^*)$ using frozen cell-center Coriolis parameter
$f_i = 2\Omega\sin\varphi_i$. -/
@[expose]
noncomputable def awbHeight2 (P : SphericalParams) (hi ε u0 u1 u2 v0 v1 θi φi θ φ : ℝ) : ℝ :=
  localEta2 P hi (ε * u0) (ε * u1) (ε * u2) (ε * v0) (ε * v1) θi φi θ φ

theorem awbHeight2_def (P : SphericalParams) (hi ε u0 u1 u2 v0 v1 θi φi θ φ : ℝ) :
    awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ =
      localEta2 P hi (ε * u0) (ε * u1) (ε * u2) (ε * v0) (ε * v1) θi φi θ φ := rfl

theorem awbHeight2_eq_add_eps (P : SphericalParams) (hi ε u0 u1 u2 v0 v1 θi φi θ φ : ℝ) :
    awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ =
      hi + ε * localEta2 P 0 u0 u1 u2 v0 v1 θi φi θ φ := by
  rw [awbHeight2_def, localEta2_def, localEta2_def]; ring

@[simp] theorem awbHeight2_center (P : SphericalParams) (hi ε u0 u1 u2 v0 v1 θi φi : ℝ) :
    awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θi φi = hi := by
  rw [awbHeight2_def, localEta2_def]; ring

/-- $\sigma$-weighted free-surface elevation $\eta_\sigma^*(\mathbf{x}) =
(h^*(\mathbf{x}) - H_0)\sigma(\varphi)$ for the $\epsilon$-scaled second-order local geostrophic
state over flat bottom $H_0$. -/
@[expose] noncomputable def awbEtaSigma2 (P : SphericalParams) (hi H0 ε u0 u1 u2 v0 v1 θi φi : ℝ)
    (x : ℝ × ℝ) : ℝ :=
  (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 - H0) * sigmaCoord x.2

theorem awbEtaSigma2_def (P : SphericalParams) (hi H0 ε u0 u1 u2 v0 v1 θi φi : ℝ) (x : ℝ × ℝ) :
    awbEtaSigma2 P hi H0 ε u0 u1 u2 v0 v1 θi φi x =
      (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 - H0) * sigmaCoord x.2 := rfl

/-- Modified $\sigma$-weighted free-surface elevation $\widetilde{\eta_\sigma}^*(\mathbf{x}) =
(h^*(\mathbf{x}) - H_0 + p_0^a / (\rho g))\sigma(\varphi)$ for flat bottom $H_0$ and constant
atmospheric pressure $p_0^a$. -/
@[expose]
noncomputable def awbTildeEtaSigma2 (P : SphericalParams) (hi H0 p0a ε u0 u1 u2 v0 v1 θi φi : ℝ)
    (x : ℝ × ℝ) : ℝ :=
  (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 - H0 + p0a / (P.ρ * P.g)) * sigmaCoord x.2

theorem awbTildeEtaSigma2_def (P : SphericalParams) (hi H0 p0a ε u0 u1 u2 v0 v1 θi φi : ℝ)
    (x : ℝ × ℝ) :
    awbTildeEtaSigma2 P hi H0 p0a ε u0 u1 u2 v0 v1 θi φi x =
      (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 - H0 + p0a / (P.ρ * P.g)) *
        sigmaCoord x.2 := rfl

/-- Conserved 3-component initial state
$w_0^*(\mathbf{x}) = (h_\sigma^*(\mathbf{x}),\, h_\sigma^*(\mathbf{x}) u_\theta^*(\mathbf{x}),\,
h^*(\mathbf{x})(\sigma u_\varphi^*)(\mathbf{x}))^T$ for the $\epsilon$-scaled second-order local
geostrophic equilibrium. -/
@[expose] noncomputable def awbState2 (P : SphericalParams) (hi ε u0 u1 u2 v0 v1 θi φi : ℝ)
    (x : ℝ × ℝ) : Fin 3 → ℝ :=
  let hStar := awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2
  ![hStar * sigmaCoord x.2, hStar * sigmaCoord x.2 * awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2,
    hStar * awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2]

theorem awbState2_def (P : SphericalParams) (hi ε u0 u1 u2 v0 v1 θi φi : ℝ) (x : ℝ × ℝ) :
    awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x =
      ![awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 * sigmaCoord x.2,
        awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 * sigmaCoord x.2 *
          awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2,
        awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 *
          awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2] := rfl

@[simp] theorem awbState2_zero (P : SphericalParams) (hi ε u0 u1 u2 v0 v1 θi φi : ℝ) (x : ℝ × ℝ) :
    awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 0 =
      awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 * sigmaCoord x.2 := rfl

@[simp] theorem awbState2_one (P : SphericalParams) (hi ε u0 u1 u2 v0 v1 θi φi : ℝ) (x : ℝ × ℝ) :
    awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 1 = awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 *
      sigmaCoord x.2 * awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2 := rfl

@[simp] theorem awbState2_two (P : SphericalParams) (hi ε u0 u1 u2 v0 v1 θi φi : ℝ) (x : ℝ × ℝ) :
    awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 2 =
      awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi x.1 x.2 * awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2 :=
  rfl

/-- Away from the poles ($\sigma(\varphi) \neq 0$), the meridional discharge component
$h^* (\sigma u_\varphi^*)$ coincides with $h_\sigma^* u_\varphi^*$ where
$u_\varphi^* = (\sigma u_\varphi^*) / \sigma$. -/
theorem awbState2_two_eq_mul_velPhi (P : SphericalParams)
    (hi ε u0 u1 u2 v0 v1 θi φi : ℝ) (x : ℝ × ℝ) (hσ : sigmaCoord x.2 ≠ 0) :
    awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 2 =
      awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 0 *
        (awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2 / sigmaCoord x.2) := by
  rw [awbState2_two P, awbState2_zero P]; field_simp

private theorem isBigO_eps_const (A : ℝ) : (fun ε : ℝ ↦ ε * A) =O[nhds (0 : ℝ)] (fun ε ↦ ε) := by
  rw [Asymptotics.isBigO_iff]
  exact ⟨|A|, Filter.Eventually.of_forall fun ε ↦ by
    simp only [Real.norm_eq_abs, abs_mul, mul_comm |ε| |A|]; exact le_rfl⟩

private theorem isBigO_sq_add_cube (A B : ℝ) :
    (fun ε : ℝ ↦ ε ^ 2 * A + ε ^ 3 * B) =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨|A| + |B|, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  have hε3 : |ε ^ 3| ≤ |ε ^ 2| := by
    rw [show ε ^ 3 = ε ^ 2 * ε by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hε.le
  calc ‖ε ^ 2 * A + ε ^ 3 * B‖ ≤ ‖ε ^ 2 * A‖ + ‖ε ^ 3 * B‖ := norm_add_le _ _
    _ = |ε ^ 2| * |A| + |ε ^ 3| * |B| := by simp only [Real.norm_eq_abs, abs_mul]
    _ ≤ |ε ^ 2| * |A| + |ε ^ 2| * |B| := by gcongr
    _ = (|A| + |B|) * ‖ε ^ 2‖ := by rw [Real.norm_eq_abs]; ring

/-- Asymptotic expansion of $(h_\sigma^*, Q_\theta^*, Q_\varphi^*)$ around background depth
$h_{i,\sigma} = h_i \sigma(\varphi)$:
$h_\sigma^* = h_i \sigma + \mathcal{O}(\epsilon)$,
$Q_\theta^* = h_i \sigma u_\theta^* + \mathcal{O}(\epsilon^2)$, and
$Q_\varphi^* = h_i (\sigma u_\varphi^*) + \mathcal{O}(\epsilon^2)$. -/
theorem awbState2_asymptotic_decomp (P : SphericalParams)
    (hi u0 u1 u2 v0 v1 θi φi : ℝ) (x : ℝ × ℝ) :
    let h1 := localEta2 P 0 u0 u1 u2 v0 v1 θi φi x.1 x.2
    let u1θ := localVelTheta2 u0 u1 u2 θi φi x.1 x.2
    let u1φ := localSigmaVelPhi2 v0 v1 u1 θi φi x.1 x.2
    (∀ ε, awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 0 =
      hi * sigmaCoord x.2 + ε * (h1 * sigmaCoord x.2)) ∧
    (∀ ε, awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 1 =
      hi * sigmaCoord x.2 * awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2 +
        ε ^ 2 * (h1 * sigmaCoord x.2 * u1θ)) ∧
    (∀ ε, awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 2 =
      hi * awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2 + ε ^ 2 * (h1 * u1φ)) ∧
    ((fun ε : ℝ ↦ awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 0 - hi * sigmaCoord x.2)
      =O[nhds (0 : ℝ)] (fun ε ↦ ε)) ∧
    ((fun ε : ℝ ↦ awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 1 -
        hi * sigmaCoord x.2 * awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2)
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
    ((fun ε : ℝ ↦ awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 2 -
        hi * awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2)
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro h1 u1θ u1φ
  have eq0 : ∀ ε, awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 0 =
      hi * sigmaCoord x.2 + ε * (h1 * sigmaCoord x.2) := fun ε ↦ by
    rw [awbState2_zero, awbHeight2_eq_add_eps]; dsimp only [h1]; ring
  have eq1 : ∀ ε, awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 1 =
      hi * sigmaCoord x.2 * awbVelTheta2 ε u0 u1 u2 θi φi x.1 x.2 +
        ε ^ 2 * (h1 * sigmaCoord x.2 * u1θ) := fun ε ↦ by
    rw [awbState2_one, awbHeight2_eq_add_eps, awbVelTheta2_def]; dsimp only [h1, u1θ]; ring
  have eq2 : ∀ ε, awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 2 =
      hi * awbSigmaVelPhi2 ε v0 v1 u1 θi φi x.1 x.2 + ε ^ 2 * (h1 * u1φ) := fun ε ↦ by
    rw [awbState2_two, awbHeight2_eq_add_eps, awbSigmaVelPhi2_def]; dsimp only [h1, u1φ]; ring
  refine ⟨eq0, eq1, eq2, ?_, ?_, ?_⟩
  · exact (isBigO_eps_const (h1 * sigmaCoord x.2)).congr'
      (Filter.Eventually.of_forall fun ε ↦ by dsimp only; rw [eq0 ε]; ring) Filter.EventuallyEq.rfl
  · exact (isBigO_sq_add_cube (h1 * sigmaCoord x.2 * u1θ) 0).congr'
      (Filter.Eventually.of_forall fun ε ↦ by dsimp only; rw [eq1 ε]; ring) Filter.EventuallyEq.rfl
  · exact (isBigO_sq_add_cube (h1 * u1φ) 0).congr'
      (Filter.Eventually.of_forall fun ε ↦ by dsimp only; rw [eq2 ε]; ring) Filter.EventuallyEq.rfl

private theorem differentiableAt_awbHeight2_theta (P : SphericalParams)
    (hi ε u0 u1 u2 v0 v1 θi φi θ φ : ℝ) :
    DifferentiableAt ℝ (fun θ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ' φ) θ := by
  have heq : (fun θ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ' φ) =
      fun θ' ↦ hi - (P.R * coriolisParam P.Ω φi / P.g) *
        ((ε * u0) * (φ - φi) + (ε * u2 / 2) * (φ - φi) ^ 2 - (ε * v0) * (θ' - θi) -
          (ε * v1 / 2) * (θ' - θi) ^ 2 + (ε * u1) * (θ' - θi) * (φ - φi)) := by
    ext θ'; rw [awbHeight2_def, localEta2_def]
  rw [heq]; fun_prop

private theorem differentiableAt_awbHeight2_phi (P : SphericalParams)
    (hi ε u0 u1 u2 v0 v1 θi φi θ φ : ℝ) :
    DifferentiableAt ℝ (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') φ := by
  have heq : (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') =
      fun φ' ↦ hi - (P.R * coriolisParam P.Ω φi / P.g) *
        ((ε * u0) * (φ' - φi) + (ε * u2 / 2) * (φ' - φi) ^ 2 - (ε * v0) * (θ - θi) -
          (ε * v1 / 2) * (θ - θi) ^ 2 + (ε * u1) * (θ - θi) * (φ' - φi)) := by
    ext φ'; rw [awbHeight2_def, localEta2_def]
  rw [heq]; fun_prop

/-- Geostrophic gradient and conservative-pressure identities for the $\epsilon$-scaled
second-order local geostrophic state:
(1) $R f_i u_\theta^* = -g \partial_\varphi h^*$,
(2) $R f_i (\sigma u_\varphi^*) = g \partial_\theta h^*$, and
(3) $g h_\sigma^* \partial_\varphi h^* =
\frac{g}{2}(\partial_\varphi((h_\sigma^*)^2 / \sigma) - (h^*)^2 \partial_\varphi\sigma)$
away from the poles ($\sigma(\varphi) \neq 0$). -/
theorem awb2_geostrophic_identities (P : SphericalParams)
    (hi ε u0 u1 u2 v0 v1 θi φi θ φ : ℝ) :
    (P.R * coriolisParam P.Ω φi * awbVelTheta2 ε u0 u1 u2 θi φi θ φ =
      -P.g * deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') φ) ∧
    (P.R * coriolisParam P.Ω φi * awbSigmaVelPhi2 ε v0 v1 u1 θi φi θ φ =
      P.g * deriv (fun θ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ' φ) θ) ∧
    (sigmaCoord φ ≠ 0 →
      P.g * (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ * sigmaCoord φ) *
          deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') φ =
        (P.g / 2) * (deriv (fun φ' ↦
            (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ' * sigmaCoord φ') ^ 2 / sigmaCoord φ') φ -
          awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ ^ 2 * deriv sigmaCoord φ)) := by
  have hgrad := localGeostrophic2_grad_eq P hi (ε * u0) (ε * u1) (ε * u2) (ε * v0) (ε * v1) θi φi
  refine ⟨?_, ?_, fun hσ ↦ ?_⟩
  · have h2 : P.g * deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') φ =
        -P.R * coriolisParam P.Ω φi * awbVelTheta2 ε u0 u1 u2 θi φi θ φ := by
      rw [awbVelTheta2_eq_localVelTheta2]; exact hgrad.2.1 θ φ
    linarith
  · rw [awbSigmaVelPhi2_eq_localSigmaVelPhi2]; exact (hgrad.1 θ φ).symm
  · set f : ℝ → ℝ := fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ'
    have hf : HasDerivAt f (deriv f φ) φ :=
      (differentiableAt_awbHeight2_phi P hi ε u0 u1 u2 v0 v1 θi φi θ φ).hasDerivAt
    have hcos : HasDerivAt sigmaCoord (deriv sigmaCoord φ) φ := by
      rw [deriv_sigmaCoord, show sigmaCoord = Real.cos from funext sigmaCoord_def]
      exact Real.hasDerivAt_cos φ
    have hnum : HasDerivAt (fun φ' ↦ (f φ' * sigmaCoord φ') ^ 2)
        (2 * (f φ * sigmaCoord φ) * (deriv f φ * sigmaCoord φ + f φ * deriv sigmaCoord φ)) φ :=
      (((hf.mul hcos).pow 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (by simp only [Pi.mul_apply]; push_cast; ring)
    have hdiv : HasDerivAt (fun φ' ↦ (f φ' * sigmaCoord φ') ^ 2 / sigmaCoord φ') _ φ :=
      (hnum.div hcos hσ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    change P.g * (f φ * sigmaCoord φ) * deriv f φ =
      (P.g / 2) * (deriv (fun φ' ↦ (f φ' * sigmaCoord φ') ^ 2 / sigmaCoord φ') φ -
        f φ ^ 2 * deriv sigmaCoord φ)
    rw [hdiv.deriv]; field_simp; ring

/-- Auxiliary scalar potential $\Psi(h_\sigma, \sigma) := h_\sigma^2 / \sigma$ appearing in the
spherical surface-gradient reformulation of the conservative geometric source term. -/
@[expose] noncomputable def sphericalPsi (hσ σ : ℝ) : ℝ := hσ ^ 2 / σ

theorem sphericalPsi_def (hσ σ : ℝ) : sphericalPsi hσ σ = hσ ^ 2 / σ := rfl

/-- Spherical surface gradient
$\nabla_s \Psi = (\frac{1}{R\sigma}\partial_\theta \Psi,\, \frac{1}{R}\partial_\varphi \Psi)^T$
in longitude-latitude coordinates. -/
@[expose] noncomputable def sphericalSurfaceGrad (R σ dΨdθ dΨdφ : ℝ) : Fin 2 → ℝ :=
  ![(1 / (R * σ)) * dΨdθ, (1 / R) * dΨdφ]

theorem sphericalSurfaceGrad_def (R σ dΨdθ dΨdφ : ℝ) :
    sphericalSurfaceGrad R σ dΨdθ dΨdφ = ![(1 / (R * σ)) * dΨdθ, (1 / R) * dΨdφ] := rfl

@[simp] theorem sphericalSurfaceGrad_zero (R σ dΨdθ dΨdφ : ℝ) :
    sphericalSurfaceGrad R σ dΨdθ dΨdφ 0 = (1 / (R * σ)) * dΨdθ := rfl

@[simp] theorem sphericalSurfaceGrad_one (R σ dΨdθ dΨdφ : ℝ) :
    sphericalSurfaceGrad R σ dΨdθ dΨdφ 1 = (1 / R) * dΨdφ := rfl

/-- Expansion of the conservative geometric source vector
$\frac{1}{R}(G_\varphi^1(W_0^*) - G_\varphi^{2,\mathrm{cons}}(W_0^*))\partial_\varphi\sigma$
in terms of $(0, -\frac{g}{2}\nabla_s \Psi(h_\sigma^*, \sigma))^T$: globally on the cell up to
the frozen-versus-varying Coriolis difference $f(\varphi_i) - f(\varphi)$, and at the cell center
$(\theta_i, \varphi_i)$ with exact $\epsilon^2$-quadratic remainder (hence $\mathcal{O}(\epsilon^2)$
as $\epsilon \to 0$). -/
theorem awb2_consSource_expansion (P : SphericalParams) (hi u0 u1 u2 v0 v1 θi φi : ℝ) :
    let W : ℝ → ℝ → ℝ → Fin 4 → ℝ := fun ε θ φ ↦
      augState4 (awbState2 P hi ε u0 u1 u2 v0 v1 θi φi (θ, φ)) (sigmaCoord φ)
    let Ψ : ℝ → ℝ → ℝ → ℝ := fun ε θ φ ↦ sphericalPsi (W ε θ φ 0) (sigmaCoord φ)
    let src : ℝ → ℝ → ℝ → Fin 3 → ℝ := fun ε θ φ ↦
      (1 / P.R) • ((-Real.sin φ) • (sourcePhi1 P.R P.Ω (W ε θ φ) - consSourcePhi2 P.g (W ε θ φ)))
    let gradVec : ℝ → ℝ → ℝ → Fin 3 → ℝ := fun ε θ φ ↦
      let gΨ := sphericalSurfaceGrad P.R (sigmaCoord φ)
        (deriv (fun θ' ↦ Ψ ε θ' φ) θ) (deriv (fun φ' ↦ Ψ ε θ φ') φ)
      ![0, -(P.g / 2) * gΨ 0, -(P.g / 2) * gΨ 1]
    (∀ ε θ φ, sigmaCoord φ ≠ 0 → awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ ≠ 0 →
      src ε θ φ = gradVec ε θ φ +
        ![0, (coriolisParam P.Ω φi - coriolisParam P.Ω φ) *
            awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ * awbSigmaVelPhi2 ε v0 v1 u1 θi φi θ φ,
          -(coriolisParam P.Ω φi - coriolisParam P.Ω φ) *
            awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ * sigmaCoord φ *
            awbVelTheta2 ε u0 u1 u2 θi φi θ φ] +
        ε ^ 2 • ![0, (-Real.sin φ / (P.R * sigmaCoord φ)) *
            awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ * localVelTheta2 u0 u1 u2 θi φi θ φ *
            localSigmaVelPhi2 v0 v1 u1 θi φi θ φ,
          (Real.sin φ / P.R) * awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ *
            localVelTheta2 u0 u1 u2 θi φi θ φ ^ 2]) ∧
    (sigmaCoord φi ≠ 0 → hi ≠ 0 →
      (fun ε : ℝ ↦ src ε θi φi - gradVec ε θi φi) =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro W Ψ src gradVec
  have hR : P.R ≠ 0 := P.R_ne_zero
  have hexp : ∀ ε θ φ, sigmaCoord φ ≠ 0 → awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ ≠ 0 →
      src ε θ φ = gradVec ε θ φ +
        ![0, (coriolisParam P.Ω φi - coriolisParam P.Ω φ) *
            awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ * awbSigmaVelPhi2 ε v0 v1 u1 θi φi θ φ,
          -(coriolisParam P.Ω φi - coriolisParam P.Ω φ) *
            awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ * sigmaCoord φ *
            awbVelTheta2 ε u0 u1 u2 θi φi θ φ] +
        ε ^ 2 • ![0, (-Real.sin φ / (P.R * sigmaCoord φ)) *
            awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ * localVelTheta2 u0 u1 u2 θi φi θ φ *
            localSigmaVelPhi2 v0 v1 u1 θi φi θ φ,
          (Real.sin φ / P.R) * awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ *
            localVelTheta2 u0 u1 u2 θi φi θ φ ^ 2] := by
    intro ε θ φ hσ hh
    obtain ⟨hid1, hid2, hid3⟩ := awb2_geostrophic_identities P hi ε u0 u1 u2 v0 v1 θi φi θ φ
    have hid3' := hid3 hσ
    set fθ : ℝ → ℝ := fun θ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ' φ
    have hfθ := (differentiableAt_awbHeight2_theta P hi ε u0 u1 u2 v0 v1 θi φi θ φ).hasDerivAt
    have hdΨθ : deriv (fun θ' ↦ Ψ ε θ' φ) θ = 2 * sigmaCoord φ * fθ θ * deriv fθ θ := by
      have hΨeq : (fun θ' ↦ Ψ ε θ' φ) =
          fun θ' ↦ (sigmaCoord φ ^ 2 / sigmaCoord φ) * fθ θ' ^ 2 := by
        ext θ'; dsimp only [Ψ, W, fθ]; rw [sphericalPsi_def, augState4_zero, awbState2_zero]; ring
      have hsq : HasDerivAt (fun θ' ↦ fθ θ' ^ 2) (2 * fθ θ * deriv fθ θ) θ :=
        ((hasDerivAt_pow 2 (fθ θ)).comp θ hfθ).congr_deriv (by push_cast; ring)
      rw [hΨeq, (hsq.const_mul (sigmaCoord φ ^ 2 / sigmaCoord φ)).deriv]; field_simp
    have hdΨφ : (P.g / 2) * deriv (fun φ' ↦ Ψ ε θ φ') φ =
        -P.R * coriolisParam P.Ω φi * sigmaCoord φ * fθ θ * awbVelTheta2 ε u0 u1 u2 θi φi θ φ -
          (P.g / 2) * fθ θ ^ 2 * Real.sin φ := by
      have hΨφeq : (fun φ' ↦ (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ' * sigmaCoord φ') ^ 2 /
            sigmaCoord φ') = fun φ' ↦ Ψ ε θ φ' := by
        ext φ'; dsimp only [Ψ, W]; rw [sphericalPsi_def, augState4_zero, awbState2_zero]
      rw [hΨφeq, deriv_sigmaCoord] at hid3'
      have h1' : P.g * deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') φ =
          -P.R * coriolisParam P.Ω φi * awbVelTheta2 ε u0 u1 u2 θi φi θ φ := by linarith [hid1]
      have hmul : P.g * (fθ θ * sigmaCoord φ) *
          deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') φ =
          (P.g * deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') φ) *
            (fθ θ * sigmaCoord φ) := by dsimp only [fθ]; ring
      dsimp only [fθ] at hmul ⊢; rw [hmul, h1'] at hid3'; linarith
    dsimp only [src, gradVec, W]; rw [funext_iff]
    simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
      and_true, Fin.isValue, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sourcePhi1_zero, sourcePhi1_one, sourcePhi1_two, consSourcePhi2_zero, consSourcePhi2_one,
      consSourcePhi2_two, augState4_zero, augState4_one, augState4_two, augState4_three,
      awbState2_zero, awbState2_one, awbState2_two, sphericalSurfaceGrad_zero,
      sphericalSurfaceGrad_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hdΨθ]
    refine ⟨by ring, ?_, ?_⟩
    · have hid2' : P.g * deriv fθ θ =
          P.R * coriolisParam P.Ω φi * awbSigmaVelPhi2 ε v0 v1 u1 θi φi θ φ := hid2.symm
      have hrew : -(P.g / 2) * (1 / (P.R * sigmaCoord φ) * (2 * sigmaCoord φ * fθ θ * deriv fθ θ)) =
          -(fθ θ / P.R) * (P.g * deriv fθ θ) := by field_simp
      rw [hrew, hid2', coriolisParam_def, coriolisParam_def, awbVelTheta2_def, awbSigmaVelPhi2_def]
      dsimp only [fθ]; field_simp; ring
    · have hrew : -(P.g / 2) * (1 / P.R * deriv (fun φ' ↦ Ψ ε θ φ') φ) =
          -(1 / P.R) * ((P.g / 2) * deriv (fun φ' ↦ Ψ ε θ φ') φ) := by ring
      rw [hrew, hdΨφ, coriolisParam_def, coriolisParam_def, awbVelTheta2_def]
      dsimp only [fθ]; field_simp; ring
  refine ⟨hexp, fun hσi hhi ↦ ?_⟩
  rw [Asymptotics.isBigO_pi]; intro k
  set remVec : Fin 3 → ℝ :=
    ![0, (-Real.sin φi / (P.R * sigmaCoord φi)) * hi * u0 * v0, (Real.sin φi / P.R) * hi * u0 ^ 2]
  have hcent : ∀ ε, src ε θi φi = gradVec ε θi φi + ε ^ 2 • remVec := fun ε ↦ by
    have h1 := hexp ε θi φi hσi (by rw [awbHeight2_center]; exact hhi)
    rw [awbHeight2_center, sub_self, zero_mul, zero_mul, neg_zero, zero_mul, zero_mul] at h1
    have hu0 : localVelTheta2 u0 u1 u2 θi φi θi φi = u0 := by rw [localVelTheta2_def]; ring
    have hv0 : localSigmaVelPhi2 v0 v1 u1 θi φi θi φi = v0 := by rw [localSigmaVelPhi2_def]; ring
    rw [hu0, hv0] at h1; rw [h1, funext_iff]
    simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
      and_true, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, remVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by ring, by ring, by ring⟩
  refine (isBigO_sq_add_cube (remVec k) 0).congr' ?_ Filter.EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun ε ↦ by
    have hk := congrFun (hcent ε) k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢; linarith

private theorem intervalIntegral_rescaled_edge (a b : ℝ) (hb : b ≠ 0) (f : ℝ → ℝ) :
    b * ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f (a + s * b) =
      ∫ x in (a - b / 2)..(a + b / 2), f x := by
  rw [intervalIntegral.integral_comp_mul_right (fun x ↦ f (a + x)) hb, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hb, one_mul, intervalIntegral.integral_comp_add_left f a]
  congr 1 <;> ring

private theorem poly_fubini_quad_sq (a b c d : ℝ) (p0 p1 p2 : ℝ → ℝ)
    (hp0 : Continuous p0) (hp1 : Continuous p1) (hp2 : Continuous p2) :
    (∫ θ in a..b, ∫ φ in c..d, deriv (fun θ' ↦ (p0 φ + p1 φ * θ' + p2 φ * θ' ^ 2) ^ 2) θ) =
      ∫ φ in c..d,
        ((p0 φ + p1 φ * b + p2 φ * b ^ 2) ^ 2 - (p0 φ + p1 φ * a + p2 φ * a ^ 2) ^ 2) := by
  let q0 : ℝ → ℝ := fun φ ↦ 2 * p0 φ * p1 φ; let q2 : ℝ → ℝ := fun φ ↦ 6 * p1 φ * p2 φ
  let q1 : ℝ → ℝ := fun φ ↦ 2 * p1 φ ^ 2 + 4 * p0 φ * p2 φ; let q3 : ℝ → ℝ := fun φ ↦ 4 * p2 φ ^ 2
  have hd : ∀ θ φ : ℝ, deriv (fun θ' ↦ (p0 φ + p1 φ * θ' + p2 φ * θ' ^ 2) ^ 2) θ =
      q0 φ + q1 φ * θ + q2 φ * θ ^ 2 + q3 φ * θ ^ 3 := fun θ φ ↦ by
    have hq : HasDerivAt (fun θ' ↦ p0 φ + p1 φ * θ' + p2 φ * θ' ^ 2) (p1 φ + 2 * p2 φ * θ) θ :=
      ((((hasDerivAt_id' θ).const_mul (p1 φ)).const_add (p0 φ)).fun_add
        ((hasDerivAt_pow 2 θ).const_mul (p2 φ))).congr_deriv (by push_cast; ring)
    exact (((hq.pow 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp only [q0, q1, q2, q3]; ring)).deriv
  simp_rw [hd]
  have hq0 : Continuous q0 := by dsimp [q0]; fun_prop
  have hq1 : Continuous q1 := by dsimp [q1]; fun_prop
  have hq2 : Continuous q2 := by dsimp [q2]; fun_prop
  have hq3 : Continuous q3 := by dsimp [q3]; fun_prop
  have ci : ∀ {g : ℝ → ℝ}, Continuous g → IntervalIntegrable g volume c d :=
    fun hg ↦ hg.intervalIntegrable c d
  have hinner : ∀ θ : ℝ, (∫ φ in c..d, (q0 φ + q1 φ * θ + q2 φ * θ ^ 2 + q3 φ * θ ^ 3)) =
      (∫ φ in c..d, q0 φ) + (∫ φ in c..d, q1 φ) * θ +
        (∫ φ in c..d, q2 φ) * θ ^ 2 + (∫ φ in c..d, q3 φ) * θ ^ 3 := fun θ ↦ by
    rw [intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const]
  simp_rw [hinner]
  set I0 := ∫ φ in c..d, q0 φ; set I1 := ∫ φ in c..d, q1 φ
  set I2 := ∫ φ in c..d, q2 φ; set I3 := ∫ φ in c..d, q3 φ
  have hftc : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t ↦ I0 * t + (I1 / 2) * t ^ 2 + (I2 / 3) * t ^ 3 + (I3 / 4) * t ^ 4)
        (I0 + I1 * x + I2 * x ^ 2 + I3 * x ^ 3) x := fun x _ ↦
    (((((hasDerivAt_id' x).const_mul I0).fun_add ((hasDerivAt_pow 2 x).const_mul (I1 / 2))).fun_add
      ((hasDerivAt_pow 3 x).const_mul (I2 / 3))).fun_add
      ((hasDerivAt_pow 4 x).const_mul (I3 / 4))).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hrhs : (fun φ ↦
      (p0 φ + p1 φ * b + p2 φ * b ^ 2) ^ 2 - (p0 φ + p1 φ * a + p2 φ * a ^ 2) ^ 2) =
      fun φ ↦ q0 φ * (b - a) + q1 φ * ((b ^ 2 - a ^ 2) / 2) +
        q2 φ * ((b ^ 3 - a ^ 3) / 3) + q3 φ * ((b ^ 4 - a ^ 4) / 4) := by
    ext φ; dsimp only [q0, q1, q2, q3]; ring
  rw [hrhs, intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  dsimp only [I0, I1, I2, I3]; ring

/-- Exact cell-to-boundary integral identity on any Cartesian cell $V_i$ away from the poles
($\cos\varphi \neq 0$ on $[\varphi_{i-1/2}, \varphi_{i+1/2}]$): integrating
$-\frac{g}{2}\nabla_s \Psi(h_\sigma^*, \sigma)$ over $V_i$ equals the sum of outward normal edge
integrals over the four cell edges $E_{\mathrm{dir}}$. -/
theorem awb2_surfaceGrad_integral_eq_boundary (P : SphericalParams) (c : CartesianCell2D)
    (hσCell : ∀ φ ∈ Set.Icc (φBottom c) (φTop c), sigmaCoord φ ≠ 0)
    (hi ε u0 u1 u2 v0 v1 θi φi : ℝ) :
    let Ψ : ℝ → ℝ → ℝ := fun θ φ ↦
      sphericalPsi (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ * sigmaCoord φ) (sigmaCoord φ)
    (∫ θ in θLeft c..θRight c, ∫ φ in φBottom c..φTop c,
        -(P.g / 2) * sphericalSurfaceGrad P.R (sigmaCoord φ)
          (deriv (fun θ' ↦ Ψ θ' φ) θ) (deriv (fun φ' ↦ Ψ θ φ') φ) 0 =
      ∑ dir : NeighborDir, edgeLength c dir *
        ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          -(P.g / 2) * Ψ (edgePoint c dir s).1 (edgePoint c dir s).2 *
            ((edgeNormal dir).1 / (P.R * sigmaCoord (edgePoint c dir s).2))) ∧
    (∫ θ in θLeft c..θRight c, ∫ φ in φBottom c..φTop c,
        -(P.g / 2) * sphericalSurfaceGrad P.R (sigmaCoord φ)
          (deriv (fun θ' ↦ Ψ θ' φ) θ) (deriv (fun φ' ↦ Ψ θ φ') φ) 1 =
      ∑ dir : NeighborDir, edgeLength c dir *
        ∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          -(P.g / 2) * Ψ (edgePoint c dir s).1 (edgePoint c dir s).2 *
            ((edgeNormal dir).2 / P.R)) := by
  intro Ψ
  have hmem_uIcc : ∀ φ ∈ Set.uIcc (φBottom c) (φTop c), sigmaCoord φ ≠ 0 := by
    rw [Set.uIcc_of_le (φBottom_lt_φTop c).le]; exact hσCell
  set K := P.R * coriolisParam P.Ω φi / P.g
  set p0 : ℝ → ℝ := fun φ ↦ hi - K * ((ε * u0) * (φ - φi) + (ε * u2 / 2) * (φ - φi) ^ 2 +
    (ε * v0) * θi - (ε * v1 / 2) * θi ^ 2 - (ε * u1) * θi * (φ - φi))
  set p1 : ℝ → ℝ := fun φ ↦ K * (ε * v0 - (ε * v1) * θi - (ε * u1) * (φ - φi))
  set p2 : ℝ → ℝ := fun _φ ↦ K * (ε * v1 / 2)
  have hp_eq : ∀ θ φ, awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ =
      p0 φ + p1 φ * θ + p2 φ * θ ^ 2 := fun θ φ ↦ by
    dsimp only [p0, p1, p2, K]; rw [awbHeight2_def, localEta2_def]; ring
  constructor
  · have hint0 : ∀ θ : ℝ,
        (∫ φ in φBottom c..φTop c, -(P.g / 2) * sphericalSurfaceGrad P.R (sigmaCoord φ)
          (deriv (fun θ' ↦ Ψ θ' φ) θ) (deriv (fun φ' ↦ Ψ θ φ') φ) 0) =
        -(P.g / (2 * P.R)) *
          ∫ φ in φBottom c..φTop c, deriv (fun θ' ↦ (p0 φ + p1 φ * θ' + p2 φ * θ' ^ 2) ^ 2) θ := by
      intro θ; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      have hσ : sigmaCoord φ ≠ 0 := hmem_uIcc φ hφ
      have hΨθ : (fun θ' ↦ Ψ θ' φ) =
          fun θ' ↦ (sigmaCoord φ ^ 2 / sigmaCoord φ) * (p0 φ + p1 φ * θ' + p2 φ * θ' ^ 2) ^ 2 := by
        ext θ'; dsimp only [Ψ]; rw [sphericalPsi_def, hp_eq θ' φ]; ring
      have hq_diff : DifferentiableAt ℝ (fun θ' ↦ (p0 φ + p1 φ * θ' + p2 φ * θ' ^ 2) ^ 2) θ := by
        fun_prop
      rw [sphericalSurfaceGrad_zero, hΨθ, deriv_const_mul _ hq_diff]
      generalize deriv (fun θ' ↦ (p0 φ + p1 φ * θ' + p2 φ * θ' ^ 2) ^ 2) θ = D; field_simp
    simp_rw [hint0]
    rw [intervalIntegral.integral_const_mul,
      poly_fubini_quad_sq (θLeft c) (θRight c) (φBottom c) (φTop c) p0 p1 p2
        (by dsimp [p0]; fun_prop) (by dsimp [p1]; fun_prop) (by dsimp [p2]; fun_prop),
      sum_neighborDir]
    simp only [edgeNormal_north, edgeNormal_west, edgeNormal_east, edgeNormal_south,
      edgeLength_north, edgeLength_west, edgeLength_east, edgeLength_south,
      edgePoint_north, edgePoint_west, edgePoint_east, edgePoint_south,
      zero_div, mul_zero, intervalIntegral.integral_zero, add_zero, zero_add]
    have hwest : c.dφ * (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), -(P.g / 2) *
        Ψ (θLeft c) (c.φc + s * c.dφ) * (-1 / (P.R * sigmaCoord (c.φc + s * c.dφ)))) =
        ∫ φ in φBottom c..φTop c,
          (P.g / (2 * P.R)) * (p0 φ + p1 φ * θLeft c + p2 φ * θLeft c ^ 2) ^ 2 := by
      rw [intervalIntegral_rescaled_edge c.φc c.dφ c.hdφ.ne'
        (fun φ ↦ -(P.g / 2) * Ψ (θLeft c) φ * (-1 / (P.R * sigmaCoord φ))),
        ← φBottom_def, ← φTop_def]
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      have hσ := hmem_uIcc φ hφ; dsimp only [Ψ]; rw [sphericalPsi_def, hp_eq (θLeft c) φ]
      field_simp
    have heast : c.dφ * (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), -(P.g / 2) *
        Ψ (θRight c) (c.φc + s * c.dφ) * (1 / (P.R * sigmaCoord (c.φc + s * c.dφ)))) =
        ∫ φ in φBottom c..φTop c,
          -(P.g / (2 * P.R)) * (p0 φ + p1 φ * θRight c + p2 φ * θRight c ^ 2) ^ 2 := by
      rw [intervalIntegral_rescaled_edge c.φc c.dφ c.hdφ.ne'
        (fun φ ↦ -(P.g / 2) * Ψ (θRight c) φ * (1 / (P.R * sigmaCoord φ))),
        ← φBottom_def, ← φTop_def]
      refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
      have hσ := hmem_uIcc φ hφ; dsimp only [Ψ]; rw [sphericalPsi_def, hp_eq (θRight c) φ]
      field_simp
    rw [hwest, heast, ← intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun φ _ ↦ by ring
  · have hint1 : ∀ θ : ℝ,
        (∫ φ in φBottom c..φTop c, -(P.g / 2) * sphericalSurfaceGrad P.R (sigmaCoord φ)
          (deriv (fun θ' ↦ Ψ θ' φ) θ) (deriv (fun φ' ↦ Ψ θ φ') φ) 1) =
        -(P.g / (2 * P.R)) * (Ψ θ (φTop c) - Ψ θ (φBottom c)) := fun θ ↦ by
      have heqΨ : ∀ φ ∈ Set.uIcc (φBottom c) (φTop c),
          HasDerivAt (fun φ' ↦ -(P.g / (2 * P.R)) * Ψ θ φ')
            (-(P.g / 2) * sphericalSurfaceGrad P.R (sigmaCoord φ)
              (deriv (fun θ' ↦ Ψ θ' φ) θ) (deriv (fun φ' ↦ Ψ θ φ') φ) 1) φ := fun φ hφ ↦ by
        have hσ := hmem_uIcc φ hφ
        have hf := differentiableAt_awbHeight2_phi P hi ε u0 u1 u2 v0 v1 θi φi θ φ
        have hcos : DifferentiableAt ℝ sigmaCoord φ := by
          rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]
          exact Real.differentiableAt_cos
        have hΨdiff : DifferentiableAt ℝ (fun φ' ↦ Ψ θ φ') φ := by
          have h1 : (fun φ' ↦ Ψ θ φ') =
              fun φ' ↦ (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ' * sigmaCoord φ') ^ 2 /
                sigmaCoord φ' := by ext φ'; dsimp only [Ψ]; rw [sphericalPsi_def]
          rw [h1]; exact ((hf.mul hcos).pow 2).div hcos hσ
        exact (hΨdiff.hasDerivAt.const_mul (-(P.g / (2 * P.R)))).congr_deriv (by
          rw [sphericalSurfaceGrad_one]; ring)
      have hcont : ContinuousOn (fun φ ↦ -(P.g / 2) * sphericalSurfaceGrad P.R (sigmaCoord φ)
          (deriv (fun θ' ↦ Ψ θ' φ) θ) (deriv (fun φ' ↦ Ψ θ φ') φ) 1)
          (Set.uIcc (φBottom c) (φTop c)) := by
        have heq_on : Set.EqOn
            (fun φ ↦ (1 / P.R) * (P.R * coriolisParam P.Ω φi * sigmaCoord φ *
              awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ * awbVelTheta2 ε u0 u1 u2 θi φi θ φ +
              (P.g / 2) * awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ ^ 2 * Real.sin φ))
            (fun φ ↦ -(P.g / 2) * sphericalSurfaceGrad P.R (sigmaCoord φ)
              (deriv (fun θ' ↦ Ψ θ' φ) θ) (deriv (fun φ' ↦ Ψ θ φ') φ) 1)
            (Set.uIcc (φBottom c) (φTop c)) := fun φ hφ ↦ by
          obtain ⟨hid1, _, hid3⟩ := awb2_geostrophic_identities P hi ε u0 u1 u2 v0 v1 θi φi θ φ
          have hid3' := hid3 (hmem_uIcc φ hφ)
          have hΨeq : (fun φ' ↦ (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ' * sigmaCoord φ') ^ 2 /
              sigmaCoord φ') = fun φ' ↦ Ψ θ φ' := by
            ext φ'; dsimp only [Ψ]; rw [sphericalPsi_def]
          rw [hΨeq, deriv_sigmaCoord] at hid3'
          have h1' : P.g * deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') φ =
              -P.R * coriolisParam P.Ω φi * awbVelTheta2 ε u0 u1 u2 θi φi θ φ := by linarith [hid1]
          have hmul : P.g * (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ * sigmaCoord φ) *
              deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') φ =
              (P.g * deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ') φ) *
                (awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ * sigmaCoord φ) := by ring
          rw [hmul, h1'] at hid3'
          dsimp only; rw [sphericalSurfaceGrad_one]
          have hdΨ : (P.g / 2) * deriv (fun φ' ↦ Ψ θ φ') φ =
              -P.R * coriolisParam P.Ω φi * sigmaCoord φ *
                awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ * awbVelTheta2 ε u0 u1 u2 θi φi θ φ -
              (P.g / 2) * awbHeight2 P hi ε u0 u1 u2 v0 v1 θi φi θ φ ^ 2 * Real.sin φ := by
            linarith [hid3']
          have hrw : -(P.g / 2) * (1 / P.R * deriv (fun φ' ↦ Ψ θ φ') φ) =
              -(1 / P.R) * ((P.g / 2) * deriv (fun φ' ↦ Ψ θ φ') φ) := by ring
          rw [hrw, hdΨ]; ring
        refine (Continuous.continuousOn ?_).congr heq_on.symm
        simp_rw [hp_eq, awbVelTheta2_def, localVelTheta2_def,
          show sigmaCoord = Real.cos from funext sigmaCoord_def]
        dsimp only [p0, p1, p2]; fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt heqΨ hcont.intervalIntegrable]; ring
    simp_rw [hint1]; rw [sum_neighborDir]
    simp only [edgeNormal_north, edgeNormal_west, edgeNormal_east, edgeNormal_south,
      edgeLength_north, edgeLength_west, edgeLength_east, edgeLength_south,
      edgePoint_north, edgePoint_west, edgePoint_east, edgePoint_south,
      zero_div, mul_zero, intervalIntegral.integral_zero, add_zero]
    have hnorth : c.dθ * (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        -(P.g / 2) * Ψ (c.θc + s * c.dθ) (φTop c) * (1 / P.R)) =
        ∫ θ in θLeft c..θRight c, -(P.g / (2 * P.R)) * Ψ θ (φTop c) := by
      rw [intervalIntegral_rescaled_edge c.θc c.dθ c.hdθ.ne'
        (fun θ ↦ -(P.g / 2) * Ψ θ (φTop c) * (1 / P.R)), ← θLeft_def, ← θRight_def]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    have hsouth : c.dθ * (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        -(P.g / 2) * Ψ (c.θc + s * c.dθ) (φBottom c) * (-1 / P.R)) =
        ∫ θ in θLeft c..θRight c, (P.g / (2 * P.R)) * Ψ θ (φBottom c) := by
      rw [intervalIntegral_rescaled_edge c.θc c.dθ c.hdθ.ne'
        (fun θ ↦ -(P.g / 2) * Ψ θ (φBottom c) * (-1 / P.R)), ← θLeft_def, ← θRight_def]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    have hΨ_cont : ∀ φ₀, Continuous (fun θ ↦ Ψ θ φ₀) := fun φ₀ ↦ by
      have heq : (fun θ ↦ Ψ θ φ₀) =
          fun θ ↦ ((p0 φ₀ + p1 φ₀ * θ + p2 φ₀ * θ ^ 2) * sigmaCoord φ₀) ^ 2 / sigmaCoord φ₀ := by
        ext θ; dsimp only [Ψ]; rw [sphericalPsi_def, hp_eq θ φ₀]
      rw [heq]; fun_prop
    rw [hnorth, hsouth, ← intervalIntegral.integral_add
      ((hΨ_cont (φTop c)).const_mul _ |>.intervalIntegrable _ _)
      ((hΨ_cont (φBottom c)).const_mul _ |>.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring

/-- Midpoint boundary approximation $\frac{1}{R}\tilde{S}_i$ of the conservative source integral
over the four edges of cell $c$. -/
@[expose] noncomputable def tildeSiMidpoint2 (P : SphericalParams) (c : CartesianCell2D)
    (hi ε u0 u1 u2 v0 v1 θi φi : ℝ) : Fin 3 → ℝ :=
  ∑ dir : NeighborDir,
    let x := edgeMidpoint c dir; let σ := sigmaCoord x.2; let n := edgeNormal dir
    let hσ := awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 0
    edgeLength c dir •
      ![0, -(P.g / 2) * (hσ ^ 2 / σ) * (n.1 / (P.R * σ)), -(P.g / 2) * (hσ ^ 2 / σ) * (n.2 / P.R)]

theorem tildeSiMidpoint2_def (P : SphericalParams) (c : CartesianCell2D)
    (hi ε u0 u1 u2 v0 v1 θi φi : ℝ) :
    tildeSiMidpoint2 P c hi ε u0 u1 u2 v0 v1 θi φi =
      ∑ dir : NeighborDir,
        let x := edgeMidpoint c dir; let σ := sigmaCoord x.2; let n := edgeNormal dir
        let hσ := awbState2 P hi ε u0 u1 u2 v0 v1 θi φi x 0
        edgeLength c dir • ![0, -(P.g / 2) * (hσ ^ 2 / σ) * (n.1 / (P.R * σ)),
          -(P.g / 2) * (hσ ^ 2 / σ) * (n.2 / P.R)] := rfl

/-- Midpoint edge mass-flux cancellation: the sum of outward normal mass fluxes
$\sum_{\mathrm{dir}} |E_{\mathrm{dir}}| F_{\vec{n}}^0(W_0^*(\mathbf{x}_{\mathrm{dir}}))$ over the
four edge midpoints of cell $c$ has vanishing $\epsilon^0$ and $\epsilon^1$ terms and is
$\mathcal{O}(\epsilon^2)$ as $\epsilon \to 0$. -/
theorem awb2_mass_edge_flux_isBigO (P : SphericalParams) (c : CartesianCell2D)
    (hσc : sigmaCoord c.φc ≠ 0) (hi u0 u1 u2 v0 v1 : ℝ) :
    (fun ε : ℝ ↦ ∑ dir : NeighborDir, edgeLength c dir *
      normalFlux (edgeNormal dir).1 (edgeNormal dir).2
        (augState4 (awbState2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (edgeMidpoint c dir))
          (sigmaCoord (edgeMidpoint c dir).2)) 0)
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  set h1 : ℝ × ℝ → ℝ := fun x ↦ localEta2 P 0 u0 u1 u2 v0 v1 c.θc c.φc x.1 x.2
  set u1θ : ℝ × ℝ → ℝ := fun x ↦ localVelTheta2 u0 u1 u2 c.θc c.φc x.1 x.2
  set u1φ : ℝ × ℝ → ℝ := fun x ↦ localSigmaVelPhi2 v0 v1 u1 c.θc c.φc x.1 x.2
  set Cmass : ℝ :=
    c.dθ * h1 (edgeMidpoint c .north) * u1φ (edgeMidpoint c .north) -
    c.dφ * h1 (edgeMidpoint c .west) * u1θ (edgeMidpoint c .west) +
    c.dφ * h1 (edgeMidpoint c .east) * u1θ (edgeMidpoint c .east) -
    c.dθ * h1 (edgeMidpoint c .south) * u1φ (edgeMidpoint c .south)
  refine (isBigO_sq_add_cube Cmass 0).congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
    Filter.EventuallyEq.rfl
  dsimp only; symm; rw [sum_neighborDir]
  simp only [edgeNormal_north, edgeNormal_west, edgeNormal_east, edgeNormal_south,
    edgeLength_north, edgeLength_west, edgeLength_east, edgeLength_south,
    edgeMidpoint_north, edgeMidpoint_west, edgeMidpoint_east, edgeMidpoint_south,
    normalFlux_zero, augState4_one, augState4_two, augState4_three,
    awbState2_one, awbState2_two, zero_mul, one_mul, neg_one_mul, zero_add, add_zero]
  have hw : awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (θLeft c) c.φc * sigmaCoord c.φc *
      awbVelTheta2 ε u0 u1 u2 c.θc c.φc (θLeft c) c.φc / sigmaCoord c.φc =
      awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (θLeft c) c.φc *
        awbVelTheta2 ε u0 u1 u2 c.θc c.φc (θLeft c) c.φc := by field_simp
  have he : awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (θRight c) c.φc * sigmaCoord c.φc *
      awbVelTheta2 ε u0 u1 u2 c.θc c.φc (θRight c) c.φc / sigmaCoord c.φc =
      awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (θRight c) c.φc *
        awbVelTheta2 ε u0 u1 u2 c.θc c.φc (θRight c) c.φc := by field_simp
  rw [hw, he]
  simp only [Cmass, h1, u1θ, u1φ, edgeMidpoint_north, edgeMidpoint_west, edgeMidpoint_east,
    edgeMidpoint_south, awbHeight2_eq_add_eps, awbVelTheta2_def, awbSigmaVelPhi2_def,
    localVelTheta2_def, localSigmaVelPhi2_def, θLeft_def, θRight_def, φBottom_def, φTop_def]
  ring

/-- Cancellation between the midpoint conservative edge fluxes and the midpoint conservative
source approximation $\tilde{S}_i$ over the four edges of cell $c$, leaving
$\mathcal{O}(\epsilon^2)$ in all three components as $\epsilon \to 0$. -/
theorem awb2_midpoint_source_approx (P : SphericalParams) (c : CartesianCell2D)
    (hσc : sigmaCoord c.φc ≠ 0) (hσB : sigmaCoord (φBottom c) ≠ 0)
    (hσT : sigmaCoord (φTop c) ≠ 0) (hi : ℝ) (hhi : 0 < hi) (u0 u1 u2 v0 v1 : ℝ) :
    (fun ε : ℝ ↦ (1 / P.R) • (∑ dir : NeighborDir,
        let x := edgeMidpoint c dir; let n := edgeNormal dir
        let W := augState4 (awbState2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc x) (sigmaCoord x.2)
        edgeLength c dir • (n.1 • consFluxTheta P.g W + n.2 • consFluxPhi P.g W)) +
      tildeSiMidpoint2 P c hi ε u0 u1 u2 v0 v1 c.θc c.φc)
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have hR : P.R ≠ 0 := P.R_ne_zero
  have hσ_dir : ∀ dir : NeighborDir, sigmaCoord (edgeMidpoint c dir).2 ≠ 0 := fun dir ↦ by
    cases dir
    · rw [edgeMidpoint_north]; exact hσT
    · rw [edgeMidpoint_west]; exact hσc
    · rw [edgeMidpoint_east]; exact hσc
    · rw [edgeMidpoint_south]; exact hσB
  have hev_pos : ∀ dir : NeighborDir, ∀ᶠ ε : ℝ in nhds 0,
      awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc
        (edgeMidpoint c dir).1 (edgeMidpoint c dir).2 ≠ 0 := fun dir ↦ by
    have hcont : ContinuousAt (fun ε : ℝ ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc
        (edgeMidpoint c dir).1 (edgeMidpoint c dir).2) 0 := by
      have heq : (fun ε : ℝ ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc
          (edgeMidpoint c dir).1 (edgeMidpoint c dir).2) = fun ε ↦ hi + ε * localEta2 P 0 u0 u1 u2
            v0 v1 c.θc c.φc (edgeMidpoint c dir).1 (edgeMidpoint c dir).2 :=
        funext fun ε ↦ awbHeight2_eq_add_eps P hi ε u0 u1 u2 v0 v1 c.θc c.φc _ _
      rw [heq]; fun_prop
    exact hcont.eventually_ne (by rw [awbHeight2_eq_add_eps, zero_mul, add_zero]; exact hhi.ne')
  have hev_all : ∀ᶠ ε : ℝ in nhds 0, ∀ dir : NeighborDir,
      awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc
        (edgeMidpoint c dir).1 (edgeMidpoint c dir).2 ≠ 0 := by
    filter_upwards [hev_pos .north, hev_pos .west, hev_pos .east, hev_pos .south] with
      ε hn hw he hs dir
    cases dir <;> assumption
  rw [Asymptotics.isBigO_pi]; intro k
  set h1 : NeighborDir → ℝ := fun dir ↦
    localEta2 P 0 u0 u1 u2 v0 v1 c.θc c.φc (edgeMidpoint c dir).1 (edgeMidpoint c dir).2
  set u1θ : NeighborDir → ℝ := fun dir ↦
    localVelTheta2 u0 u1 u2 c.θc c.φc (edgeMidpoint c dir).1 (edgeMidpoint c dir).2
  set u1φ : NeighborDir → ℝ := fun dir ↦
    localSigmaVelPhi2 v0 v1 u1 c.θc c.φc (edgeMidpoint c dir).1 (edgeMidpoint c dir).2
  refine Fin.cases ?_ (fun k1 ↦ Fin.cases ?_ (fun k2 ↦ ?_) k1) k
  · refine ((awb2_mass_edge_flux_isBigO P c hσc hi u0 u1 u2 v0 v1).const_mul_left
      (1 / P.R)).congr' (Filter.Eventually.of_forall fun ε ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only; rw [tildeSiMidpoint2_def]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, consFluxTheta_zero,
      consFluxPhi_zero, normalFlux_zero, Matrix.cons_val_zero, mul_zero, Finset.sum_const_zero,
      add_zero]
  · set A1 : ℝ := (1 / P.R) * ∑ dir : NeighborDir, edgeLength c dir *
      ((edgeNormal dir).1 * hi * u1θ dir ^ 2 + (edgeNormal dir).2 * hi * u1θ dir * u1φ dir)
    set B1 : ℝ := (1 / P.R) * ∑ dir : NeighborDir, edgeLength c dir *
      ((edgeNormal dir).1 * h1 dir * u1θ dir ^ 2 + (edgeNormal dir).2 * h1 dir * u1θ dir * u1φ dir)
    refine (isBigO_sq_add_cube A1 B1).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hev_all] with ε hε
    dsimp only; rw [Fin.succ_zero_eq_one, tildeSiMidpoint2_def]
    simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      consFluxTheta_one, consFluxPhi_one, augState4_zero, augState4_one, augState4_two,
      augState4_three, Matrix.cons_val_one, Matrix.cons_val_zero]
    dsimp only [A1, B1, h1, u1θ, u1φ]
    rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun dir _ ↦ ?_
    have hσ := hσ_dir dir; have hh := hε dir
    rw [awbState2_zero, awbState2_one, awbState2_two, awbVelTheta2_def, awbSigmaVelPhi2_def]
    have hheq := awbHeight2_eq_add_eps P hi ε u0 u1 u2 v0 v1 c.θc c.φc
      (edgeMidpoint c dir).1 (edgeMidpoint c dir).2
    field_simp; rw [hheq]; ring
  · have hk2 : k2 = 0 := Subsingleton.elim k2 0; subst hk2
    set A2 : ℝ := (1 / P.R) * ∑ dir : NeighborDir, edgeLength c dir *
      ((edgeNormal dir).1 * hi * u1θ dir * u1φ dir / sigmaCoord (edgeMidpoint c dir).2 +
       (edgeNormal dir).2 * hi * u1φ dir ^ 2 / sigmaCoord (edgeMidpoint c dir).2)
    set B2 : ℝ := (1 / P.R) * ∑ dir : NeighborDir, edgeLength c dir *
      ((edgeNormal dir).1 * h1 dir * u1θ dir * u1φ dir / sigmaCoord (edgeMidpoint c dir).2 +
       (edgeNormal dir).2 * h1 dir * u1φ dir ^ 2 / sigmaCoord (edgeMidpoint c dir).2)
    refine (isBigO_sq_add_cube A2 B2).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hev_all] with ε hε
    dsimp only; rw [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, tildeSiMidpoint2_def]
    simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      consFluxTheta_two, consFluxPhi_two, augState4_zero, augState4_one, augState4_two,
      augState4_three, Matrix.cons_val]
    dsimp only [A2, B2, h1, u1θ, u1φ]
    rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun dir _ ↦ ?_
    have hσ := hσ_dir dir; have hh := hε dir
    rw [awbState2_zero, awbState2_one, awbState2_two, awbVelTheta2_def, awbSigmaVelPhi2_def]
    have hheq := awbHeight2_eq_add_eps P hi ε u0 u1 u2 v0 v1 c.θc c.φc
      (edgeMidpoint c dir).1 (edgeMidpoint c dir).2
    field_simp; rw [hheq]; ring

end SecondOrderAWBChain

/-! ### 3. Second-Order Asymptotic Well-Balancing and End-to-End MUSCL Wiring -/

section SecondOrderAWBTheorem

/-- Second-order asymptotic geostrophic well-balancing: over a flat bottom $H_0$ and under
spatially constant atmospheric pressure $p_0^a$, the second-order midpoint path-conservative
finite-volume residual `semidiscreteRHSOrder2` evaluated on the $\epsilon$-scaled local geostrophic
equilibrium state $w_0^*$ and modified free surface $\widetilde{\eta_\sigma}^*$ is
$\mathcal{O}(\epsilon^2)$ as $\epsilon \to 0$ on every cell away from the poles with positive
background depth $h_i > 0$. -/
theorem awbOrder2_semidiscreteRHS_isBigO (P : SphericalParams) (Pvisc : Polynomial ℝ)
    (c : CartesianCell2D) (hσc : sigmaCoord c.φc ≠ 0)
    (hσB : sigmaCoord (φBottom c) ≠ 0) (hσT : sigmaCoord (φTop c) ≠ 0)
    (hi : ℝ) (hhi : 0 < hi) (H0 p0a u0 u1 u2 v0 v1 : ℝ) :
    (fun ε : ℝ ↦
      let w0 := awbState2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc
      let tildeEta := awbTildeEtaSigma2 P hi H0 p0a ε u0 u1 u2 v0 v1 c.θc c.φc
      semidiscreteRHSOrder2 P Pvisc c (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        (fun _ ↦ w0) (fun _ ↦ w0) (fun _ ↦ tildeEta) (fun _ ↦ tildeEta) w0 tildeEta
        (fun x ↦ deriv (fun θ' ↦ tildeEta (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ tildeEta (x.1, φ')) x.2))
      =O[nhds (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have hR : P.R ≠ 0 := P.R_ne_zero; have hg : P.g ≠ 0 := P.g_ne_zero
  have hA : cellArea c ≠ 0 := (cellArea_pos c).ne'; have hhi_ne : hi ≠ 0 := hhi.ne'
  have hσ_dir : ∀ dir : NeighborDir, sigmaCoord (edgeMidpoint c dir).2 ≠ 0 := fun dir ↦ by
    cases dir
    · rw [edgeMidpoint_north]; exact hσT
    · rw [edgeMidpoint_west]; exact hσc
    · rw [edgeMidpoint_east]; exact hσc
    · rw [edgeMidpoint_south]; exact hσB
  set edgeR : ℝ → Fin 3 → ℝ := fun ε ↦
    (1 / P.R) • (∑ dir : NeighborDir,
      let x := edgeMidpoint c dir
      let W := augState4 (awbState2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc x) (sigmaCoord x.2)
      let n := edgeNormal dir
      edgeLength c dir • (n.1 • consFluxTheta P.g W + n.2 • consFluxPhi P.g W)) +
    tildeSiMidpoint2 P c hi ε u0 u1 u2 v0 v1 c.θc c.φc
  set volVec : Fin 3 → ℝ :=
    ![0, -Real.sin c.φc * hi * u0 * v0 / sigmaCoord c.φc, Real.sin c.φc * hi * u0 ^ 2]
  have hedge_eq : ∀ ε : ℝ,
      (1 / P.R) • (∑ dir : NeighborDir, edgeLength c dir •
        normalFlux (edgeNormal dir).1 (edgeNormal dir).2
          (augState4 (awbState2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (edgeMidpoint c dir))
            (sigmaCoord (edgeMidpoint c dir).2))) = edgeR ε := by
    intro ε; dsimp only [edgeR]; rw [tildeSiMidpoint2_def, funext_iff]
    simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
      and_true, Fin.isValue, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      normalFlux_zero, normalFlux_one, normalFlux_two, consFluxTheta_zero, consFluxTheta_one,
      consFluxTheta_two, consFluxPhi_zero, consFluxPhi_one, consFluxPhi_two, augState4_zero,
      augState4_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      Finset.sum_const_zero, add_zero]
    refine ⟨trivial, ?_, ?_⟩
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun dir _ ↦ ?_
      have hσ := hσ_dir dir; set σx := sigmaCoord (edgeMidpoint c dir).2
      set hσx := awbState2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (edgeMidpoint c dir) 0
      have hp : -(P.g / 2) * (hσx ^ 2 / σx) * ((edgeNormal dir).1 / (P.R * σx)) =
          -(1 / P.R) * ((edgeNormal dir).1 * (P.g * hσx ^ 2 / (2 * σx ^ 2))) := by field_simp
      rw [hp]; ring
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun dir _ ↦ ?_
      have hσ := hσ_dir dir; set σx := sigmaCoord (edgeMidpoint c dir).2
      set hσx := awbState2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc (edgeMidpoint c dir) 0
      have hp : -(P.g / 2) * (hσx ^ 2 / σx) * ((edgeNormal dir).2 / P.R) =
          -(1 / P.R) * ((edgeNormal dir).2 * (P.g * hσx ^ 2 / (2 * σx))) := by field_simp
      rw [hp]; ring
  have hvol_eq : ∀ ε : ℝ,
      let w0 := awbState2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc
      let tildeEta := awbTildeEtaSigma2 P hi H0 p0a ε u0 u1 u2 v0 v1 c.θc c.φc
      semidiscreteVolumeIntegrand P (fun x ↦ sigmaCoord x.2) (fun x ↦ -Real.sin x.2)
        w0 tildeEta (fun x ↦ deriv (fun θ' ↦ tildeEta (θ', x.2)) x.1)
        (fun x ↦ deriv (fun φ' ↦ tildeEta (x.1, φ')) x.2) (c.θc, c.φc) = ε ^ 2 • volVec := by
    intro ε w0 tildeEta
    set c0 := -H0 + p0a / (P.ρ * P.g)
    set hσ0 : ℝ × ℝ → ℝ := fun x ↦
      awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc x.1 x.2 * sigmaCoord x.2
    have ht : tildeEta = fun y ↦ hσ0 y + c0 * sigmaCoord y.2 := by
      ext y; dsimp only [tildeEta, hσ0, c0]; rw [awbTildeEtaSigma2_def]; ring
    have hdθ : (fun x : ℝ × ℝ ↦ deriv (fun θ' ↦ tildeEta (θ', x.2)) x.1) =
        fun x ↦ deriv (fun θ' ↦ hσ0 (θ', x.2)) x.1 := by
      ext x
      have hf := ((differentiableAt_awbHeight2_theta P hi ε u0 u1 u2 v0 v1 c.θc c.φc x.1 x.2
        ).mul_const (sigmaCoord x.2)).hasDerivAt
      rw [ht]; exact (hf.add_const (c0 * sigmaCoord x.2)).deriv
    have hdφ : (fun x : ℝ × ℝ ↦ deriv (fun φ' ↦ tildeEta (x.1, φ')) x.2) =
        fun x ↦ deriv (fun φ' ↦ hσ0 (x.1, φ')) x.2 + c0 * -Real.sin x.2 := by
      ext x
      have hcos : HasDerivAt sigmaCoord (-Real.sin x.2) x.2 := by
        rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]; exact Real.hasDerivAt_cos x.2
      have hf := ((differentiableAt_awbHeight2_phi P hi ε u0 u1 u2 v0 v1 c.θc c.φc x.1 x.2).mul
        hcos.differentiableAt).hasDerivAt
      rw [ht]; exact (hf.fun_add (hcos.const_mul c0)).deriv
    rw [hdθ, hdφ, ht, semidiscreteVolumeIntegrand_shift_sigma P (fun x ↦ sigmaCoord x.2)
      (fun x ↦ -Real.sin x.2) w0 hσ0 _ _ c0 (c.θc, c.φc) hσc]
    obtain ⟨hid1, hid2, _⟩ :=
      awb2_geostrophic_identities P hi ε u0 u1 u2 v0 v1 c.θc c.φc c.θc c.φc
    have hdθ_c : deriv (fun θ' ↦ hσ0 (θ', c.φc)) c.θc =
        (P.R * coriolisParam P.Ω c.φc / P.g) * (ε * v0) * sigmaCoord c.φc := by
      have hf := (differentiableAt_awbHeight2_theta P hi ε u0 u1 u2 v0 v1 c.θc c.φc
        c.θc c.φc).hasDerivAt.mul_const (sigmaCoord c.φc)
      have hv : awbSigmaVelPhi2 ε v0 v1 u1 c.θc c.φc c.θc c.φc = ε * v0 := by
        rw [awbSigmaVelPhi2_def, localSigmaVelPhi2_def]; ring
      rw [hv] at hid2
      have hd : deriv (fun θ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc θ' c.φc) c.θc =
          (P.R * coriolisParam P.Ω c.φc / P.g) * (ε * v0) := by field_simp; linarith
      dsimp only [hσ0]; rw [hf.deriv, hd]
    have hdφ_c : deriv (fun φ' ↦ hσ0 (c.θc, φ')) c.φc =
        -(P.R * coriolisParam P.Ω c.φc / P.g) * (ε * u0) * sigmaCoord c.φc -
          hi * Real.sin c.φc := by
      have hcos : HasDerivAt sigmaCoord (-Real.sin c.φc) c.φc := by
        rw [show sigmaCoord = Real.cos from funext sigmaCoord_def]; exact Real.hasDerivAt_cos c.φc
      have hf : HasDerivAt (fun φ' ↦ hσ0 (c.θc, φ')) _ c.φc :=
        ((differentiableAt_awbHeight2_phi P hi ε u0 u1 u2 v0 v1 c.θc c.φc
          c.θc c.φc).hasDerivAt.mul hcos).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hu : awbVelTheta2 ε u0 u1 u2 c.θc c.φc c.θc c.φc = ε * u0 := by
        rw [awbVelTheta2_def, localVelTheta2_def]; ring
      rw [hu] at hid1
      have hd : deriv (fun φ' ↦ awbHeight2 P hi ε u0 u1 u2 v0 v1 c.θc c.φc c.θc φ') c.φc =
          -(P.R * coriolisParam P.Ω c.φc / P.g) * (ε * u0) := by field_simp; linarith
      rw [hf.deriv, hd, awbHeight2_center]; ring
    rw [semidiscreteVolumeIntegrand_def]; dsimp only [w0, hσ0, volVec]
    rw [hdθ_c, hdφ_c, coriolisParam_def, funext_iff]
    simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff,
      and_true, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dimPressureTheta_zero,
      dimPressureTheta_one, dimPressureTheta_two, dimPressurePhi_zero, dimPressurePhi_one,
      dimPressurePhi_two, sourcePhi1_zero, sourcePhi1_one, sourcePhi1_two, dimSourcePhi2_zero,
      dimSourcePhi2_one, dimSourcePhi2_two, augState4_zero, augState4_one, augState4_two,
      augState4_three, awbState2_zero, awbState2_one, awbState2_two, awbHeight2_center,
      awbVelTheta2_def, awbSigmaVelPhi2_def, localVelTheta2_def, localSigmaVelPhi2_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨by ring, ?_, ?_⟩ <;> (field_simp; ring)
  have hedgeO := Asymptotics.isBigO_pi.mp
    (awb2_midpoint_source_approx P c hσc hσB hσT hi hhi u0 u1 u2 v0 v1)
  rw [Asymptotics.isBigO_pi]; intro k
  refine (((hedgeO k).const_mul_left (-(1 / cellArea c))).add
    (isBigO_sq_add_cube (-(1 / P.R) * volVec k) 0)).congr' ?_ Filter.EventuallyEq.rfl
  refine Filter.Eventually.of_forall fun ε ↦ ?_
  dsimp only; rw [semidiscreteRHSOrder2_def, semidiscreteRHS_def]
  simp only [unitRuleApplyOn_eq_sum, Fin.sum_univ_one, midpointRule1D_weights,
    edgeQuadPoint_midpoint, one_smul, semidiscreteEdgeIntegrand_def, numericalFlux2D_consistent,
    CellQuadRule.applyOn_def, midpointCellRule_weights, cellQuadPoint_midpoint]
  rw [hvol_eq ε]
  have hek := congrFun (hedge_eq ε) k
  dsimp only [edgeR] at hek
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hek ⊢
  rw [← hek]; field_simp; ring

end SecondOrderAWBTheorem

end Papers.arxiv_2510_16002
