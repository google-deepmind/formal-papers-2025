module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. V. Peskov, T. M. Lysak, "Simple
   numerical scheme for solving the impregnation equations in a porous pellet",
   arXiv:2501.18939, https://arxiv.org/abs/2501.18939. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18939.Defs
public import PaperLib.NumericalAnalysis.FiniteDifference.EquidistributedMesh.OneDim

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arc-Length Coordinated Space-Time Grid

Construction and geometric properties of the arc-length coordinated space-time finite-difference
grid for the moving-front spherical pellet impregnation model (`arXiv:2501.18939`).

## Main declarations

- `frontArcSpeed`, `frontArcWeight`, `frontArcLength`, `frontTotalArcLength`:
  arc-length speed `sqrt (1 + (deriv ρf τ) ^ 2)`, reciprocal equidistribution weight, cumulative
  arc length along the front trajectory `(τ, ρf τ)`, and total trajectory arc length on `[0, τe]`.
- `timeGridNode`, `timeStep`, `frontGridNode`, `radialMidNode`, `radialCellWidth`:
  nonuniform temporal nodes `τ_i`, time step sizes `Δτ_i`, front positions `ρ_i = ρf τ_i`,
  cell-centered spatial nodes `ρ̄_j = (ρ_j + ρ_{j+1}) / 2`, and spatial cell widths.
- `frontArcSpeed_ge_one`, `frontArcWeight_pos`, `frontArcWeight_le_one`,
  `continuousOn_frontArcWeight`, `intervalIntegrable_frontArcSpeed`,
  `frontTotalArcLength_ge_time`: analytic regularity and lower-bound properties of arc speed and
  total trajectory arc length.
- `timeGridNode_zero`, `timeGridNode_last`, `strictMono_timeGridNode`, `timeGridNode_mem_Icc`,
  `timeStep_pos`, `sum_timeStep_eq`, `subinterval_arcLength_eq`, `timeStep_le_arcLength_div`,
  `timeStep_ge_of_deriv_le`: endpoint, ordering, equidistribution, and step-size bounds for the
  arc-length temporal mesh.
- `frontGridNode_zero`, `frontGridNode_last`, `mono_frontGridNode`, `strictMono_frontGridNode`,
  `radialMidNode_mem_Ioo`, `strictMono_radialMidNode`, `radialMidNode_lt_frontGridNode_of_le`,
  `radialCellWidth_pos`, `sum_radialCellWidth_eq`: spatial monotonicity and wet-region containment
  of cell-centered radial nodes.
- `paramCurveArcSpeed`, `paramCurveArcWeight`, `paramCurveTotalArcLength`,
  `paramCurveParamNode`, `paramCurveTimeNode`, `paramCurveFrontNode`, `paramCurveMidNode`,
  `paramCurveSubinterval_arcLength_eq`, `paramCurveTimeNode_zero`, `paramCurveTimeNode_last`,
  `paramCurveFrontNode_zero`, `paramCurveFrontNode_last`, `strictMono_paramCurveTimeNode`,
  `strictMono_paramCurveFrontNode`, `paramCurveMidNode_mem_Ioo`,
  `paramCurveTotalArcLength_eq_frontTotalArcLength`: regular parametric curve division handling
  vertical endpoint tangents and arc-length invariance under reparametrization.
- `linearFront_arcSpeed`, `linearFront_totalArcLength`, `linearFront_timeGridNode`,
  `linearFront_radialMidNode`, `linearFront_nonvacuity`, `capillaryFrontCurve_nonvacuity`:
  closed-form linear-front evaluation and joint non-vacuity witnesses including the capillary
  impregnation curve with vertical endpoint tangents.

## Source correspondence

- `sim_sol_imp_02.tex`, Section 3 (lines 85–86): equal-arc-length
  division of `(τ, ρf(τ))` into `N` segments and midpoint radial grid `ρ̄_j`.
- `sim_sol_imp_02.tex`, Section 5 (line 142): parametric curve
  division `(τ(r), ρ(r))` accommodating vertical endpoint tangents as in Section 4.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set PaperLib

namespace Papers.arxiv_2501_18939

/-! ### 1. Arc-Length Coordinated Space-Time Grid Definitions -/

section GridDefinitions

/-- Instantaneous Euclidean arc-length speed `sqrt (1 + (deriv ρf τ) ^ 2)` along the moving-front
graph `(τ, ρf τ)`. -/
noncomputable def frontArcSpeed (ρf : ℝ → ℝ) (τ : ℝ) : ℝ :=
  Real.sqrt (1 + (deriv ρf τ) ^ 2)

@[simp, grind =]
theorem frontArcSpeed_def (ρf : ℝ → ℝ) (τ : ℝ) :
    frontArcSpeed ρf τ = Real.sqrt (1 + (deriv ρf τ) ^ 2) :=
  rfl

/-- Reciprocal arc-length weight `(frontArcSpeed ρf τ)⁻¹` passed to the one-dimensional
equidistribution machinery so that `equidistCumul` integrates `frontArcSpeed ρf`. -/
noncomputable def frontArcWeight (ρf : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (frontArcSpeed ρf τ)⁻¹

@[simp, grind =]
theorem frontArcWeight_def (ρf : ℝ → ℝ) (τ : ℝ) :
    frontArcWeight ρf τ = (frontArcSpeed ρf τ)⁻¹ :=
  rfl

/-- Cumulative arc length along the front trajectory `(t, ρf t)` from `0` to `τ`. -/
noncomputable def frontArcLength (ρf : ℝ → ℝ) (τ : ℝ) : ℝ :=
  NumericalAnalysis.equidistCumul (frontArcWeight ρf) 0 τ

@[grind =]
theorem frontArcLength_def (ρf : ℝ → ℝ) (τ : ℝ) :
    frontArcLength ρf τ = NumericalAnalysis.equidistCumul (frontArcWeight ρf) 0 τ :=
  rfl

/-- Integral representation of the cumulative front arc length from `0` to `τ`. -/
@[simp]
theorem frontArcLength_eq_integral (ρf : ℝ → ℝ) (τ : ℝ) :
    frontArcLength ρf τ = ∫ s in (0 : ℝ)..τ, frontArcSpeed ρf s := by
  simp [frontArcLength_def, NumericalAnalysis.equidistCumul_def]

/-- Total Euclidean arc length `L` of the front trajectory `(τ, ρf τ)` over `0 ≤ τ ≤ τe`. -/
noncomputable def frontTotalArcLength (ρf : ℝ → ℝ) (τe : ℝ) : ℝ :=
  NumericalAnalysis.equidistTotal (frontArcWeight ρf) 0 τe

@[grind =]
theorem frontTotalArcLength_def (ρf : ℝ → ℝ) (τe : ℝ) :
    frontTotalArcLength ρf τe = NumericalAnalysis.equidistTotal (frontArcWeight ρf) 0 τe :=
  rfl

/-- Integral representation of the total front arc length over `0 ≤ τ ≤ τe`. -/
@[simp]
theorem frontTotalArcLength_eq_integral (ρf : ℝ → ℝ) (τe : ℝ) :
    frontTotalArcLength ρf τe = ∫ s in (0 : ℝ)..τe, frontArcSpeed ρf s := by
  simp [frontTotalArcLength_def, NumericalAnalysis.equidistTotal_def,
    NumericalAnalysis.equidistCumul_def]

/-- Temporal grid node `τ_i` obtained by dividing the front trajectory into `N` equal-arc-length
segments. -/
noncomputable def timeGridNode (ρf : ℝ → ℝ) (τe : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  NumericalAnalysis.equidistNode (frontArcWeight ρf) 0 τe N i

@[grind =]
theorem timeGridNode_def (ρf : ℝ → ℝ) (τe : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    timeGridNode ρf τe N i = NumericalAnalysis.equidistNode (frontArcWeight ρf) 0 τe N i :=
  rfl

/-- Temporal step size `Δτ_i = τ_{i+1} - τ_i` between consecutive equal-arc-length time nodes. -/
noncomputable def timeStep (ρf : ℝ → ℝ) (τe : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  NumericalAnalysis.equidistStep (frontArcWeight ρf) 0 τe N i

@[grind =]
theorem timeStep_def (ρf : ℝ → ℝ) (τe : ℝ) (N : ℕ) (i : Fin N) :
    timeStep ρf τe N i = NumericalAnalysis.equidistStep (frontArcWeight ρf) 0 τe N i :=
  rfl

/-- Liquid front position `ρ_i = ρf τ_i` at temporal grid node `τ_i`. -/
noncomputable def frontGridNode (ρf : ℝ → ℝ) (τe : ℝ) (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  ρf (timeGridNode ρf τe N i)

@[grind =]
theorem frontGridNode_def (ρf : ℝ → ℝ) (τe : ℝ) (N : ℕ) (i : Fin (N + 1)) :
    frontGridNode ρf τe N i = ρf (timeGridNode ρf τe N i) :=
  rfl

/-- Cell-centered radial spatial node `(ρ_j + ρ_{j+1}) / 2` in the `j`-th wet shell. -/
noncomputable def radialMidNode (ρf : ℝ → ℝ) (τe : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  (frontGridNode ρf τe N j.castSucc + frontGridNode ρf τe N j.succ) / 2

@[grind =]
theorem radialMidNode_def (ρf : ℝ → ℝ) (τe : ℝ) (N : ℕ) (j : Fin N) :
    radialMidNode ρf τe N j =
      (frontGridNode ρf τe N j.castSucc + frontGridNode ρf τe N j.succ) / 2 :=
  rfl

/-- Radial spatial cell width `ρ_{j+1} - ρ_j` of the `j`-th wet shell. -/
noncomputable def radialCellWidth (ρf : ℝ → ℝ) (τe : ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  frontGridNode ρf τe N j.succ - frontGridNode ρf τe N j.castSucc

@[grind =]
theorem radialCellWidth_def (ρf : ℝ → ℝ) (τe : ℝ) (N : ℕ) (j : Fin N) :
    radialCellWidth ρf τe N j =
      frontGridNode ρf τe N j.succ - frontGridNode ρf τe N j.castSucc :=
  rfl

end GridDefinitions

/-! ### 2. Core Arc-Length Grid Properties -/

section CoreGridTheorems

/-- The front arc-length speed is everywhere at least `1`. -/
theorem frontArcSpeed_ge_one (ρf : ℝ → ℝ) (τ : ℝ) : 1 ≤ frontArcSpeed ρf τ := by
  rw [frontArcSpeed_def]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + (deriv ρf τ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg (deriv ρf τ)])

private theorem frontArcSpeed_pos (ρf : ℝ → ℝ) (τ : ℝ) : 0 < frontArcSpeed ρf τ :=
  lt_of_lt_of_le zero_lt_one (frontArcSpeed_ge_one ρf τ)

/-- The reciprocal arc-length weight is strictly positive everywhere. -/
theorem frontArcWeight_pos (ρf : ℝ → ℝ) (τ : ℝ) : 0 < frontArcWeight ρf τ := by
  rw [frontArcWeight_def]
  exact inv_pos.mpr (frontArcSpeed_pos ρf τ)

/-- The reciprocal arc-length weight is bounded above by `1` everywhere. -/
theorem frontArcWeight_le_one (ρf : ℝ → ℝ) (τ : ℝ) : frontArcWeight ρf τ ≤ 1 := by
  rw [frontArcWeight_def]
  exact inv_le_one_of_one_le₀ (frontArcSpeed_ge_one ρf τ)

private theorem continuousOn_frontArcSpeed {ρf : ℝ → ℝ} {τe : ℝ}
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) :
    ContinuousOn (frontArcSpeed ρf) (Icc 0 τe) := by
  have h_eq : frontArcSpeed ρf = fun τ ↦ Real.sqrt (1 + (deriv ρf τ) ^ 2) :=
    funext (frontArcSpeed_def ρf)
  rw [h_eq]
  exact (continuousOn_const.add (hderiv.pow 2)).sqrt

/-- Continuity of the reciprocal arc-length weight on `[0, τe]` when `deriv ρf` is continuous on
`[0, τe]`. -/
theorem continuousOn_frontArcWeight {ρf : ℝ → ℝ} {τe : ℝ}
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) :
    ContinuousOn (frontArcWeight ρf) (Icc 0 τe) := by
  have h_eq : frontArcWeight ρf = fun τ ↦ (frontArcSpeed ρf τ)⁻¹ :=
    funext (frontArcWeight_def ρf)
  rw [h_eq]
  exact (continuousOn_frontArcSpeed hderiv).inv₀ fun τ _ ↦ (frontArcSpeed_pos ρf τ).ne'

private theorem intervalIntegrable_inv_frontArcWeight {ρf : ℝ → ℝ} {τe : ℝ} (hτe : 0 ≤ τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) :
    IntervalIntegrable (fun τ ↦ (frontArcWeight ρf τ)⁻¹) volume 0 τe :=
  NumericalAnalysis.intervalIntegrable_inv_of_continuousOn
    (continuousOn_frontArcWeight hderiv) (fun τ _ ↦ frontArcWeight_pos ρf τ) hτe

/-- Interval integrability of `frontArcSpeed ρf` on `[0, τe]` when `0 ≤ τe` and `deriv ρf` is
continuous on `[0, τe]`. -/
theorem intervalIntegrable_frontArcSpeed {ρf : ℝ → ℝ} {τe : ℝ} (hτe : 0 ≤ τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) :
    IntervalIntegrable (frontArcSpeed ρf) volume 0 τe := by
  simpa only [frontArcWeight_def, inv_inv] using
    intervalIntegrable_inv_frontArcWeight hτe hderiv

/-- Total trajectory arc length is at least the elapsed time `τe`. -/
theorem frontTotalArcLength_ge_time {ρf : ℝ → ℝ} {τe : ℝ} (hτe : 0 ≤ τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) :
    τe ≤ frontTotalArcLength ρf τe := by
  rw [frontTotalArcLength_eq_integral]
  have h_one : (∫ _ in (0 : ℝ)..τe, (1 : ℝ)) = τe := by simp
  calc
    τe = ∫ _ in (0 : ℝ)..τe, (1 : ℝ) := h_one.symm
    _ ≤ ∫ τ in (0 : ℝ)..τe, frontArcSpeed ρf τ :=
      intervalIntegral.integral_mono_on hτe intervalIntegrable_const
        (intervalIntegrable_frontArcSpeed hτe hderiv) fun τ _ ↦ frontArcSpeed_ge_one ρf τ

/-- Initial temporal grid node `τ_0 = 0`. -/
@[simp]
theorem timeGridNode_zero {ρf : ℝ → ℝ} {τe : ℝ} (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) (N : ℕ) :
    timeGridNode ρf τe N 0 = 0 :=
  NumericalAnalysis.equidistNode_zero hτe (fun τ _ ↦ frontArcWeight_pos ρf τ)
    (intervalIntegrable_inv_frontArcWeight hτe.le hderiv)

/-- Final temporal grid node `τ_N = τe` for `N ≥ 1`. -/
@[simp]
theorem timeGridNode_last {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) :
    timeGridNode ρf τe N (Fin.last N) = τe :=
  NumericalAnalysis.equidistNode_last hN hτe (fun τ _ ↦ frontArcWeight_pos ρf τ)
    (intervalIntegrable_inv_frontArcWeight hτe.le hderiv)

/-- Strict monotonicity `τ_0 < τ_1 < ... < τ_N` of the arc-length temporal grid nodes. -/
theorem strictMono_timeGridNode {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) :
    StrictMono (timeGridNode ρf τe N) :=
  NumericalAnalysis.strictMono_equidistNode hN hτe (fun τ _ ↦ frontArcWeight_pos ρf τ)
    (intervalIntegrable_inv_frontArcWeight hτe.le hderiv)

/-- Containment of every temporal grid node `τ_i` in `[0, τe]`. -/
theorem timeGridNode_mem_Icc {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) (i : Fin (N + 1)) :
    timeGridNode ρf τe N i ∈ Icc 0 τe :=
  NumericalAnalysis.equidistNode_mem_Icc hN hτe (fun τ _ ↦ frontArcWeight_pos ρf τ)
    (intervalIntegrable_inv_frontArcWeight hτe.le hderiv) i

/-- Positivity of every temporal step size `Δτ_i > 0`. -/
theorem timeStep_pos {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) (i : Fin N) :
    0 < timeStep ρf τe N i :=
  NumericalAnalysis.equidistStep_pos hN hτe (fun τ _ ↦ frontArcWeight_pos ρf τ)
    (intervalIntegrable_inv_frontArcWeight hτe.le hderiv) i

/-- The temporal step sizes partition `[0, τe]`: `∑ i, Δτ_i = τe`. -/
theorem sum_timeStep_eq {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) :
    ∑ i : Fin N, timeStep ρf τe N i = τe := by
  have hsum := NumericalAnalysis.sum_equidistStep_eq hN hτe (fun τ _ ↦ frontArcWeight_pos ρf τ)
    (intervalIntegrable_inv_frontArcWeight hτe.le hderiv)
  simpa only [timeStep_def, sub_zero] using hsum

/-- Equal-arc-length property on each subinterval `[τ_i, τ_{i+1}]`: the front trajectory arc
length over `[τ_i, τ_{i+1}]` equals `L / N`. -/
theorem subinterval_arcLength_eq {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) (i : Fin N) :
    ∫ τ in (timeGridNode ρf τe N i.castSucc)..(timeGridNode ρf τe N i.succ),
        frontArcSpeed ρf τ =
      frontTotalArcLength ρf τe / N := by
  have hint := NumericalAnalysis.integral_inv_equidistNode hN hτe
    (fun τ _ ↦ frontArcWeight_pos ρf τ) (intervalIntegrable_inv_frontArcWeight hτe.le hderiv) i
  simpa only [timeGridNode_def, frontTotalArcLength_def, frontArcWeight_def, inv_inv] using hint

/-- Upper bound on each temporal step size: `Δτ_i ≤ L / N`. -/
theorem timeStep_le_arcLength_div {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) (i : Fin N) :
    timeStep ρf τe N i ≤ frontTotalArcLength ρf τe / N := by
  set τL := timeGridNode ρf τe N i.castSucc
  set τR := timeGridNode ρf τe N i.succ
  have hle : τL ≤ τR :=
    (strictMono_timeGridNode hN hτe hderiv (Fin.castSucc_lt_succ (i := i))).le
  have hint_sub : IntervalIntegrable (frontArcSpeed ρf) volume τL τR :=
    (intervalIntegrable_frontArcSpeed hτe.le hderiv).mono_set
      (uIcc_subset_uIcc
        (Icc_subset_uIcc (timeGridNode_mem_Icc hN hτe hderiv i.castSucc))
        (Icc_subset_uIcc (timeGridNode_mem_Icc hN hτe hderiv i.succ)))
  have hmono : (∫ _ in τL..τR, (1 : ℝ)) ≤ ∫ τ in τL..τR, frontArcSpeed ρf τ :=
    intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_sub
      fun τ _ ↦ frontArcSpeed_ge_one ρf τ
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
    subinterval_arcLength_eq hN hτe hderiv i] at hmono
  rw [timeStep_def, NumericalAnalysis.equidistStep_def, ← timeGridNode_def, ← timeGridNode_def]
  exact hmono

/-- Lower bound on each temporal step size when `|deriv ρf τ| ≤ M` on `[τ_i, τ_{i+1}]`:
`L / (N * sqrt (1 + M ^ 2)) ≤ Δτ_i`. -/
theorem timeStep_ge_of_deriv_le {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) (i : Fin N) {M : ℝ}
    (hM : ∀ τ ∈ Icc (timeGridNode ρf τe N i.castSucc) (timeGridNode ρf τe N i.succ),
      |deriv ρf τ| ≤ M) :
    frontTotalArcLength ρf τe / (N * Real.sqrt (1 + M ^ 2)) ≤ timeStep ρf τe N i := by
  have hm : 0 < (Real.sqrt (1 + M ^ 2))⁻¹ := by positivity
  have hbounds := NumericalAnalysis.equidistStep_bounds hN hτe
    (fun τ _ ↦ frontArcWeight_pos ρf τ) (intervalIntegrable_inv_frontArcWeight hτe.le hderiv) i
    (m := (Real.sqrt (1 + M ^ 2))⁻¹) (M := 1) hm fun τ hτ ↦ by
      rw [← timeGridNode_def, ← timeGridNode_def] at hτ
      refine ⟨?_, frontArcWeight_le_one ρf τ⟩
      rw [frontArcWeight_def]
      refine inv_anti₀ (frontArcSpeed_pos ρf τ) ?_
      rw [frontArcSpeed_def]
      refine Real.sqrt_le_sqrt ?_
      have hsq : (deriv ρf τ) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM τ hτ) 2
      linarith
  have h_eq : frontTotalArcLength ρf τe / (N * Real.sqrt (1 + M ^ 2)) =
      (NumericalAnalysis.equidistTotal (frontArcWeight ρf) 0 τe / N) *
        (Real.sqrt (1 + M ^ 2))⁻¹ := by
    rw [frontTotalArcLength_def, div_mul_eq_div_div, div_eq_mul_inv]
  rw [h_eq, timeStep_def]
  exact hbounds.1

/-- Initial front grid node `ρ_0 = ρf 0`. -/
@[simp]
theorem frontGridNode_zero {ρf : ℝ → ℝ} {τe : ℝ} (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) (N : ℕ) :
    frontGridNode ρf τe N 0 = ρf 0 := by
  rw [frontGridNode_def, timeGridNode_zero hτe hderiv N]

/-- Final front grid node `ρ_N = ρf τe` for `N ≥ 1`. -/
@[simp]
theorem frontGridNode_last {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) :
    frontGridNode ρf τe N (Fin.last N) = ρf τe := by
  rw [frontGridNode_def, timeGridNode_last hN hτe hderiv]

/-- Monotonicity of front grid nodes `ρ_0 ≤ ρ_1 ≤ ... ≤ ρ_N` when `ρf` is monotone on
`[0, τe]`. -/
theorem mono_frontGridNode {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) (hmono : MonotoneOn ρf (Icc 0 τe)) :
    Monotone (frontGridNode ρf τe N) := fun i j hij ↦ by
  rw [frontGridNode_def, frontGridNode_def]
  exact hmono (timeGridNode_mem_Icc hN hτe hderiv i) (timeGridNode_mem_Icc hN hτe hderiv j)
    ((strictMono_timeGridNode hN hτe hderiv).monotone hij)

/-- Strict monotonicity of front grid nodes `ρ_0 < ρ_1 < ... < ρ_N` when `ρf` is strictly
increasing on `[0, τe]`. -/
theorem strictMono_frontGridNode {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) (hmono : StrictMonoOn ρf (Icc 0 τe)) :
    StrictMono (frontGridNode ρf τe N) := fun i j hij ↦ by
  rw [frontGridNode_def, frontGridNode_def]
  exact hmono (timeGridNode_mem_Icc hN hτe hderiv i) (timeGridNode_mem_Icc hN hτe hderiv j)
    (strictMono_timeGridNode hN hτe hderiv hij)

/-- Every cell-centered radial node `ρ̄_j` lies strictly between `ρ_j` and `ρ_{j+1}`. -/
theorem radialMidNode_mem_Ioo {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe))
    (hmono : StrictMonoOn ρf (Icc 0 τe)) (j : Fin N) :
    frontGridNode ρf τe N j.castSucc < radialMidNode ρf τe N j ∧
      radialMidNode ρf τe N j < frontGridNode ρf τe N j.succ := by
  have hlt := strictMono_frontGridNode hN hτe hderiv hmono (Fin.castSucc_lt_succ (i := j))
  rw [radialMidNode_def]
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity `ρ̄_0 < ρ̄_1 < ... < ρ̄_{N-1}` of the cell-centered radial nodes. -/
theorem strictMono_radialMidNode {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) (hmono : StrictMonoOn ρf (Icc 0 τe)) :
    StrictMono (radialMidNode ρf τe N) := fun j₁ j₂ hj ↦ by
  have h1 := (radialMidNode_mem_Ioo hN hτe hderiv hmono j₁).2
  have h2 := (radialMidNode_mem_Ioo hN hτe hderiv hmono j₂).1
  have hle : j₁.succ ≤ j₂.castSucc := Fin.succ_le_castSucc_iff.mpr hj
  have h3 := (strictMono_frontGridNode hN hτe hderiv hmono).monotone hle
  linarith

/-- Active wet-region containment: for every `j ≤ i`, the midpoint `ρ̄_j` lies strictly behind the
front position `ρ_{i+1}` at time `τ_{i+1}`. -/
theorem radialMidNode_lt_frontGridNode_of_le {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hτe : 0 < τe) (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe))
    (hmono : StrictMonoOn ρf (Icc 0 τe)) {j i : Fin N} (hji : j.1 ≤ i.1) :
    radialMidNode ρf τe N j < frontGridNode ρf τe N i.succ := by
  have h1 := (radialMidNode_mem_Ioo hN hτe hderiv hmono j).2
  have hle : j.succ ≤ i.succ := Fin.succ_le_succ_iff.mpr hji
  have h2 := (strictMono_frontGridNode hN hτe hderiv hmono).monotone hle
  linarith

/-- Positivity of every radial spatial cell width `ρ_{j+1} - ρ_j > 0`. -/
theorem radialCellWidth_pos {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe))
    (hmono : StrictMonoOn ρf (Icc 0 τe)) (j : Fin N) :
    0 < radialCellWidth ρf τe N j := by
  rw [radialCellWidth_def]
  exact sub_pos.mpr
    (strictMono_frontGridNode hN hτe hderiv hmono (Fin.castSucc_lt_succ (i := j)))

private theorem sum_sub_fin : ∀ (N : ℕ) (f : Fin (N + 1) → ℝ),
    ∑ i : Fin N, (f i.succ - f i.castSucc) = f (Fin.last N) - f 0
  | 0, f => by simp
  | N + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_sub_fin N (fun j ↦ f j.castSucc)
      change ∑ i : Fin N, (f i.castSucc.succ - f i.castSucc.castSucc) =
          f (Fin.last N).castSucc - f 0 at ih
      rw [ih, Fin.succ_last]
      ring

/-- Telescoping sum of radial cell widths: `∑ j, (ρ_{j+1} - ρ_j) = ρf τe - ρf 0`. -/
theorem sum_radialCellWidth_eq {ρf : ℝ → ℝ} {τe : ℝ} {N : ℕ} (hN : 1 ≤ N) (hτe : 0 < τe)
    (hderiv : ContinuousOn (deriv ρf) (Icc 0 τe)) :
    ∑ j : Fin N, radialCellWidth ρf τe N j = ρf τe - ρf 0 := by
  have htel := sum_sub_fin N (frontGridNode ρf τe N)
  rw [frontGridNode_zero hτe hderiv N, frontGridNode_last hN hτe hderiv] at htel
  simpa only [radialCellWidth_def] using htel

end CoreGridTheorems

/-! ### 3. Regular Parametric Curve Division (Vertical Endpoint Tangents) -/

section ParametricCurveDivision

/-- Euclidean speed `sqrt ((deriv τCurve r) ^ 2 + (deriv ρCurve r) ^ 2)` of a parametric front
curve `r ↦ (τCurve r, ρCurve r)`. -/
noncomputable def paramCurveArcSpeed (τCurve ρCurve : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.sqrt ((deriv τCurve r) ^ 2 + (deriv ρCurve r) ^ 2)

@[simp, grind =]
theorem paramCurveArcSpeed_def (τCurve ρCurve : ℝ → ℝ) (r : ℝ) :
    paramCurveArcSpeed τCurve ρCurve r =
      Real.sqrt ((deriv τCurve r) ^ 2 + (deriv ρCurve r) ^ 2) :=
  rfl

/-- Reciprocal parametric curve speed `(paramCurveArcSpeed τCurve ρCurve r)⁻¹` used as the
equidistribution weight on the parameter domain `[0, 1]`. -/
noncomputable def paramCurveArcWeight (τCurve ρCurve : ℝ → ℝ) (r : ℝ) : ℝ :=
  (paramCurveArcSpeed τCurve ρCurve r)⁻¹

@[simp, grind =]
theorem paramCurveArcWeight_def (τCurve ρCurve : ℝ → ℝ) (r : ℝ) :
    paramCurveArcWeight τCurve ρCurve r = (paramCurveArcSpeed τCurve ρCurve r)⁻¹ :=
  rfl

/-- Total arc length of the parametric front curve `(τCurve r, ρCurve r)` over `0 ≤ r ≤ 1`. -/
noncomputable def paramCurveTotalArcLength (τCurve ρCurve : ℝ → ℝ) : ℝ :=
  NumericalAnalysis.equidistTotal (paramCurveArcWeight τCurve ρCurve) 0 1

@[grind =]
theorem paramCurveTotalArcLength_def (τCurve ρCurve : ℝ → ℝ) :
    paramCurveTotalArcLength τCurve ρCurve =
      NumericalAnalysis.equidistTotal (paramCurveArcWeight τCurve ρCurve) 0 1 :=
  rfl

/-- Integral representation of the total parametric curve arc length over `[0, 1]`. -/
@[simp]
theorem paramCurveTotalArcLength_eq_integral (τCurve ρCurve : ℝ → ℝ) :
    paramCurveTotalArcLength τCurve ρCurve =
      ∫ r in (0 : ℝ)..1, paramCurveArcSpeed τCurve ρCurve r := by
  simp [paramCurveTotalArcLength_def, NumericalAnalysis.equidistTotal_def,
    NumericalAnalysis.equidistCumul_def]

/-- Parameter node `r_i ∈ [0, 1]` dividing the parametric front curve into `N` equal-arc-length
segments. -/
noncomputable def paramCurveParamNode (τCurve ρCurve : ℝ → ℝ) (N : ℕ)
    (i : Fin (N + 1)) : ℝ :=
  NumericalAnalysis.equidistNode (paramCurveArcWeight τCurve ρCurve) 0 1 N i

@[grind =]
theorem paramCurveParamNode_def (τCurve ρCurve : ℝ → ℝ) (N : ℕ) (i : Fin (N + 1)) :
    paramCurveParamNode τCurve ρCurve N i =
      NumericalAnalysis.equidistNode (paramCurveArcWeight τCurve ρCurve) 0 1 N i :=
  rfl

/-- Temporal grid node `τ_i = τCurve r_i` induced by the parametric curve division. -/
noncomputable def paramCurveTimeNode (τCurve ρCurve : ℝ → ℝ) (N : ℕ)
    (i : Fin (N + 1)) : ℝ :=
  τCurve (paramCurveParamNode τCurve ρCurve N i)

@[grind =]
theorem paramCurveTimeNode_def (τCurve ρCurve : ℝ → ℝ) (N : ℕ) (i : Fin (N + 1)) :
    paramCurveTimeNode τCurve ρCurve N i =
      τCurve (paramCurveParamNode τCurve ρCurve N i) :=
  rfl

/-- Spatial front node `ρ_i = ρCurve r_i` induced by the parametric curve division. -/
noncomputable def paramCurveFrontNode (τCurve ρCurve : ℝ → ℝ) (N : ℕ)
    (i : Fin (N + 1)) : ℝ :=
  ρCurve (paramCurveParamNode τCurve ρCurve N i)

@[grind =]
theorem paramCurveFrontNode_def (τCurve ρCurve : ℝ → ℝ) (N : ℕ) (i : Fin (N + 1)) :
    paramCurveFrontNode τCurve ρCurve N i =
      ρCurve (paramCurveParamNode τCurve ρCurve N i) :=
  rfl

/-- Cell-centered radial spatial node `(ρ_j + ρ_{j+1}) / 2` induced by the parametric curve
division. -/
noncomputable def paramCurveMidNode (τCurve ρCurve : ℝ → ℝ) (N : ℕ) (j : Fin N) : ℝ :=
  (paramCurveFrontNode τCurve ρCurve N j.castSucc +
    paramCurveFrontNode τCurve ρCurve N j.succ) / 2

@[grind =]
theorem paramCurveMidNode_def (τCurve ρCurve : ℝ → ℝ) (N : ℕ) (j : Fin N) :
    paramCurveMidNode τCurve ρCurve N j =
      (paramCurveFrontNode τCurve ρCurve N j.castSucc +
        paramCurveFrontNode τCurve ρCurve N j.succ) / 2 :=
  rfl

private theorem paramCurveArcWeight_pos {τCurve ρCurve : ℝ → ℝ}
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r)
    {r : ℝ} (hr : r ∈ Icc 0 1) :
    0 < paramCurveArcWeight τCurve ρCurve r := by
  rw [paramCurveArcWeight_def]
  exact inv_pos.mpr (hreg r hr)

private theorem continuousOn_paramCurveArcWeight {τCurve ρCurve : ℝ → ℝ}
    (hτ_deriv : ContinuousOn (deriv τCurve) (Icc 0 1))
    (hρ_deriv : ContinuousOn (deriv ρCurve) (Icc 0 1))
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r) :
    ContinuousOn (paramCurveArcWeight τCurve ρCurve) (Icc 0 1) := by
  have h_speed : ContinuousOn (paramCurveArcSpeed τCurve ρCurve) (Icc 0 1) := by
    rw [show paramCurveArcSpeed τCurve ρCurve =
        fun r ↦ Real.sqrt ((deriv τCurve r) ^ 2 + (deriv ρCurve r) ^ 2) from
      funext (paramCurveArcSpeed_def τCurve ρCurve)]
    exact ((hτ_deriv.pow 2).add (hρ_deriv.pow 2)).sqrt
  rw [show paramCurveArcWeight τCurve ρCurve = fun r ↦ (paramCurveArcSpeed τCurve ρCurve r)⁻¹ from
    funext (paramCurveArcWeight_def τCurve ρCurve)]
  exact h_speed.inv₀ fun r hr ↦ (hreg r hr).ne'

private theorem intervalIntegrable_inv_paramCurveArcWeight {τCurve ρCurve : ℝ → ℝ}
    (hτ_deriv : ContinuousOn (deriv τCurve) (Icc 0 1))
    (hρ_deriv : ContinuousOn (deriv ρCurve) (Icc 0 1))
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r) :
    IntervalIntegrable (fun r ↦ (paramCurveArcWeight τCurve ρCurve r)⁻¹) volume 0 1 :=
  NumericalAnalysis.intervalIntegrable_inv_of_continuousOn
    (continuousOn_paramCurveArcWeight hτ_deriv hρ_deriv hreg)
    (fun _ hr ↦ paramCurveArcWeight_pos hreg hr) zero_le_one

private theorem paramCurveParamNode_mem_Icc {τCurve ρCurve : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hτ_deriv : ContinuousOn (deriv τCurve) (Icc 0 1))
    (hρ_deriv : ContinuousOn (deriv ρCurve) (Icc 0 1))
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r) (i : Fin (N + 1)) :
    paramCurveParamNode τCurve ρCurve N i ∈ Icc 0 1 :=
  NumericalAnalysis.equidistNode_mem_Icc hN zero_lt_one
    (fun _ hr ↦ paramCurveArcWeight_pos hreg (Ioo_subset_Icc_self hr))
    (intervalIntegrable_inv_paramCurveArcWeight hτ_deriv hρ_deriv hreg) i

private theorem strictMono_paramCurveParamNode {τCurve ρCurve : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hτ_deriv : ContinuousOn (deriv τCurve) (Icc 0 1))
    (hρ_deriv : ContinuousOn (deriv ρCurve) (Icc 0 1))
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r) :
    StrictMono (paramCurveParamNode τCurve ρCurve N) :=
  NumericalAnalysis.strictMono_equidistNode hN zero_lt_one
    (fun _ hr ↦ paramCurveArcWeight_pos hreg (Ioo_subset_Icc_self hr))
    (intervalIntegrable_inv_paramCurveArcWeight hτ_deriv hρ_deriv hreg)

/-- Equal-arc-length property on each parameter subinterval `[r_i, r_{i+1}]` of a regular
parametric front curve (allowing vertical endpoint tangents). -/
theorem paramCurveSubinterval_arcLength_eq {τCurve ρCurve : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hτ_deriv : ContinuousOn (deriv τCurve) (Icc 0 1))
    (hρ_deriv : ContinuousOn (deriv ρCurve) (Icc 0 1))
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r) (i : Fin N) :
    ∫ r in (paramCurveParamNode τCurve ρCurve N i.castSucc)..
        (paramCurveParamNode τCurve ρCurve N i.succ),
      paramCurveArcSpeed τCurve ρCurve r =
    paramCurveTotalArcLength τCurve ρCurve / N := by
  have hint := NumericalAnalysis.integral_inv_equidistNode hN zero_lt_one
    (fun r hr ↦ paramCurveArcWeight_pos hreg (Ioo_subset_Icc_self hr))
    (intervalIntegrable_inv_paramCurveArcWeight hτ_deriv hρ_deriv hreg) i
  have h_eq : (fun r ↦ (paramCurveArcWeight τCurve ρCurve r)⁻¹) =
      paramCurveArcSpeed τCurve ρCurve :=
    funext fun r ↦ by rw [paramCurveArcWeight_def, inv_inv]
  rw [h_eq, ← paramCurveParamNode_def, ← paramCurveParamNode_def,
    ← paramCurveTotalArcLength_def] at hint
  exact hint

/-- Initial temporal node `τ_0 = τCurve 0` of a regular parametric curve division. -/
theorem paramCurveTimeNode_zero {τCurve ρCurve : ℝ → ℝ}
    (hτ_deriv : ContinuousOn (deriv τCurve) (Icc 0 1))
    (hρ_deriv : ContinuousOn (deriv ρCurve) (Icc 0 1))
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r) (N : ℕ) :
    paramCurveTimeNode τCurve ρCurve N 0 = τCurve 0 := by
  rw [paramCurveTimeNode_def, paramCurveParamNode_def]
  congr 1
  exact NumericalAnalysis.equidistNode_zero zero_lt_one
    (fun r hr ↦ paramCurveArcWeight_pos hreg (Ioo_subset_Icc_self hr))
    (intervalIntegrable_inv_paramCurveArcWeight hτ_deriv hρ_deriv hreg)

/-- Final temporal node `τ_N = τCurve 1` of a regular parametric curve division. -/
theorem paramCurveTimeNode_last {τCurve ρCurve : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hτ_deriv : ContinuousOn (deriv τCurve) (Icc 0 1))
    (hρ_deriv : ContinuousOn (deriv ρCurve) (Icc 0 1))
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r) :
    paramCurveTimeNode τCurve ρCurve N (Fin.last N) = τCurve 1 := by
  rw [paramCurveTimeNode_def, paramCurveParamNode_def]
  congr 1
  exact NumericalAnalysis.equidistNode_last hN zero_lt_one
    (fun r hr ↦ paramCurveArcWeight_pos hreg (Ioo_subset_Icc_self hr))
    (intervalIntegrable_inv_paramCurveArcWeight hτ_deriv hρ_deriv hreg)

/-- Initial spatial front node `ρ_0 = ρCurve 0` of a regular parametric curve division. -/
theorem paramCurveFrontNode_zero {τCurve ρCurve : ℝ → ℝ}
    (hτ_deriv : ContinuousOn (deriv τCurve) (Icc 0 1))
    (hρ_deriv : ContinuousOn (deriv ρCurve) (Icc 0 1))
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r) (N : ℕ) :
    paramCurveFrontNode τCurve ρCurve N 0 = ρCurve 0 := by
  rw [paramCurveFrontNode_def, paramCurveParamNode_def]
  congr 1
  exact NumericalAnalysis.equidistNode_zero zero_lt_one
    (fun r hr ↦ paramCurveArcWeight_pos hreg (Ioo_subset_Icc_self hr))
    (intervalIntegrable_inv_paramCurveArcWeight hτ_deriv hρ_deriv hreg)

/-- Final spatial front node `ρ_N = ρCurve 1` of a regular parametric curve division. -/
theorem paramCurveFrontNode_last {τCurve ρCurve : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hτ_deriv : ContinuousOn (deriv τCurve) (Icc 0 1))
    (hρ_deriv : ContinuousOn (deriv ρCurve) (Icc 0 1))
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r) :
    paramCurveFrontNode τCurve ρCurve N (Fin.last N) = ρCurve 1 := by
  rw [paramCurveFrontNode_def, paramCurveParamNode_def]
  congr 1
  exact NumericalAnalysis.equidistNode_last hN zero_lt_one
    (fun r hr ↦ paramCurveArcWeight_pos hreg (Ioo_subset_Icc_self hr))
    (intervalIntegrable_inv_paramCurveArcWeight hτ_deriv hρ_deriv hreg)

/-- Strict monotonicity of the induced temporal grid nodes `τ_0 < τ_1 < ... < τ_N` for a
regular parametric curve with strictly increasing `τCurve` on `[0, 1]`. -/
theorem strictMono_paramCurveTimeNode {τCurve ρCurve : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hτ_deriv : ContinuousOn (deriv τCurve) (Icc 0 1))
    (hρ_deriv : ContinuousOn (deriv ρCurve) (Icc 0 1))
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r)
    (hτ_mono : StrictMonoOn τCurve (Icc 0 1)) :
    StrictMono (paramCurveTimeNode τCurve ρCurve N) := fun i j hij ↦ by
  rw [paramCurveTimeNode_def, paramCurveTimeNode_def]
  exact hτ_mono
    (paramCurveParamNode_mem_Icc hN hτ_deriv hρ_deriv hreg i)
    (paramCurveParamNode_mem_Icc hN hτ_deriv hρ_deriv hreg j)
    (strictMono_paramCurveParamNode hN hτ_deriv hρ_deriv hreg hij)

/-- Strict monotonicity of the induced spatial front nodes `ρ_0 < ρ_1 < ... < ρ_N` for a
regular parametric curve with strictly increasing `ρCurve` on `[0, 1]`. -/
theorem strictMono_paramCurveFrontNode {τCurve ρCurve : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hτ_deriv : ContinuousOn (deriv τCurve) (Icc 0 1))
    (hρ_deriv : ContinuousOn (deriv ρCurve) (Icc 0 1))
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r)
    (hρ_mono : StrictMonoOn ρCurve (Icc 0 1)) :
    StrictMono (paramCurveFrontNode τCurve ρCurve N) := fun i j hij ↦ by
  rw [paramCurveFrontNode_def, paramCurveFrontNode_def]
  exact hρ_mono
    (paramCurveParamNode_mem_Icc hN hτ_deriv hρ_deriv hreg i)
    (paramCurveParamNode_mem_Icc hN hτ_deriv hρ_deriv hreg j)
    (strictMono_paramCurveParamNode hN hτ_deriv hρ_deriv hreg hij)

/-- Every cell-centered radial node induced by a regular parametric curve lies strictly between
the enclosing front nodes `ρ_j` and `ρ_{j+1}`. -/
theorem paramCurveMidNode_mem_Ioo {τCurve ρCurve : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hτ_deriv : ContinuousOn (deriv τCurve) (Icc 0 1))
    (hρ_deriv : ContinuousOn (deriv ρCurve) (Icc 0 1))
    (hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r)
    (hρ_mono : StrictMonoOn ρCurve (Icc 0 1)) (j : Fin N) :
    paramCurveFrontNode τCurve ρCurve N j.castSucc < paramCurveMidNode τCurve ρCurve N j ∧
      paramCurveMidNode τCurve ρCurve N j < paramCurveFrontNode τCurve ρCurve N j.succ := by
  have hlt := strictMono_paramCurveFrontNode hN hτ_deriv hρ_deriv hreg hρ_mono
    (Fin.castSucc_lt_succ (i := j))
  rw [paramCurveMidNode_def]
  exact ⟨by linarith, by linarith⟩

/-- Arc-length invariance under reparametrization: if `(τCurve, ρCurve)` parameterizes the graph
`(τ, ρf τ)` on `[0, 1]` with `τCurve 0 = 0`, `τCurve 1 = τe`, `deriv τCurve > 0` on `(0, 1)`,
and `ρCurve r = ρf (τCurve r)`, then the parametric total arc length equals
`frontTotalArcLength ρf τe`. -/
theorem paramCurveTotalArcLength_eq_frontTotalArcLength
    {τCurve ρCurve ρf : ℝ → ℝ} {τe : ℝ}
    (hτ0 : τCurve 0 = 0) (hτ1 : τCurve 1 = τe)
    (hτ_cont : ContinuousOn τCurve (Icc 0 1))
    (hτ_diff : ∀ r ∈ Ioo 0 1, DifferentiableAt ℝ τCurve r)
    (hτ_pos : ∀ r ∈ Ioo 0 1, 0 < deriv τCurve r)
    (hρf_diff : ∀ τ ∈ Ioo 0 τe, DifferentiableAt ℝ ρf τ)
    (hcomp : ∀ r ∈ Ioo 0 1, ρCurve r = ρf (τCurve r)) :
    paramCurveTotalArcLength τCurve ρCurve = frontTotalArcLength ρf τe := by
  have hτ_mono : StrictMonoOn τCurve (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) hτ_cont fun r hr ↦ ?_
    rw [interior_Icc] at hr
    exact hτ_pos r hr
  have h_ae : ∀ᵐ r ∂volume, r ∈ uIoc (0 : ℝ) 1 →
      paramCurveArcSpeed τCurve ρCurve r =
        (frontArcSpeed ρf ∘ τCurve) r * deriv τCurve r := by
    have h_ne1 : ∀ᵐ r ∂volume, r ≠ (1 : ℝ) := ae_iff.2 (by simp)
    filter_upwards [h_ne1] with r hr1 hr_u
    rw [uIoc_of_le zero_le_one] at hr_u
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hr_u.1, lt_of_le_of_ne hr_u.2 hr1⟩
    have hτr_mem : τCurve r ∈ Ioo 0 τe := by
      refine ⟨?_, ?_⟩
      · rw [← hτ0]
        exact hτ_mono (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hr) hr.1
      · rw [← hτ1]
        exact hτ_mono (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr zero_le_one) hr.2
    have h1 : HasDerivAt τCurve (deriv τCurve r) r := (hτ_diff r hr).hasDerivAt
    have h2 : HasDerivAt ρf (deriv ρf (τCurve r)) (τCurve r) :=
      (hρf_diff (τCurve r) hτr_mem).hasDerivAt
    have h_ev : ρCurve =ᶠ[nhds r] ρf ∘ τCurve := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      exact hcomp s hs
    have hρ_der : deriv ρCurve r = deriv ρf (τCurve r) * deriv τCurve r :=
      ((h2.comp r h1).congr_of_eventuallyEq h_ev).deriv
    dsimp only [Function.comp_apply]
    rw [paramCurveArcSpeed_def, frontArcSpeed_def, hρ_der]
    have h_alg : (deriv τCurve r) ^ 2 + (deriv ρf (τCurve r) * deriv τCurve r) ^ 2 =
        (1 + (deriv ρf (τCurve r)) ^ 2) * (deriv τCurve r) ^ 2 := by
      ring
    rw [h_alg, Real.sqrt_mul (by positivity), Real.sqrt_sq (hτ_pos r hr).le]
  have h_cov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := τCurve) (f' := deriv τCurve) (g := frontArcSpeed ρf)
    (by simpa only [uIcc_of_le zero_le_one] using hτ_cont)
    (by simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one] using
      fun r hr ↦ (hτ_diff r hr).hasDerivAt)
    (by simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one] using
      fun r hr ↦ (hτ_pos r hr).le)
  rw [paramCurveTotalArcLength_eq_integral, intervalIntegral.integral_congr_ae h_ae, h_cov,
    hτ0, hτ1, frontTotalArcLength_eq_integral]

end ParametricCurveDivision

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Constant arc-length speed `sqrt (1 + c ^ 2)` for a linear moving front `ρf τ = c * τ`. -/
theorem linearFront_arcSpeed (c τ : ℝ) :
    frontArcSpeed (fun t ↦ c * t) τ = Real.sqrt (1 + c ^ 2) := by
  have hd : HasDerivAt (fun t : ℝ ↦ c * t) c τ := by
    simpa using (hasDerivAt_id τ).const_mul c
  rw [frontArcSpeed_def, hd.deriv]

/-- Closed-form total arc length `τe * sqrt (1 + c ^ 2)` for a linear moving front `ρf τ = c * τ`
over `[0, τe]`. -/
theorem linearFront_totalArcLength (c τe : ℝ) :
    frontTotalArcLength (fun t ↦ c * t) τe = τe * Real.sqrt (1 + c ^ 2) := by
  rw [frontTotalArcLength_eq_integral]
  simp_rw [linearFront_arcSpeed]
  simp

/-- Exact uniform temporal nodes `τ_i = (i / N) * τe` produced by arc-length equidistribution for
a linear moving front `ρf τ = c * τ`. -/
theorem linearFront_timeGridNode {c τe : ℝ} (hτe : 0 < τe) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin (N + 1)) :
    timeGridNode (fun τ ↦ c * τ) τe N i = (i : ℝ) / N * τe := by
  have hw : frontArcWeight (fun τ ↦ c * τ) = fun _ ↦ (Real.sqrt (1 + c ^ 2))⁻¹ :=
    funext fun τ ↦ by rw [frontArcWeight_def, linearFront_arcSpeed]
  have hk : 0 < (Real.sqrt (1 + c ^ 2))⁻¹ := by positivity
  rw [timeGridNode_def, hw, NumericalAnalysis.equidistNode_const hk hτe hN i]
  ring

/-- Exact cell-centered radial nodes `ρ̄_j = ((2 * j + 1) / (2 * N)) * (c * τe)` for a linear
moving front `ρf τ = c * τ`. -/
theorem linearFront_radialMidNode {c τe : ℝ} (hτe : 0 < τe) {N : ℕ} (hN : 1 ≤ N)
    (j : Fin N) :
    radialMidNode (fun τ ↦ c * τ) τe N j = ((2 * (j : ℝ) + 1) / (2 * N)) * (c * τe) := by
  rw [radialMidNode_def, frontGridNode_def, frontGridNode_def,
    linearFront_timeGridNode hτe hN j.castSucc, linearFront_timeGridNode hτe hN j.succ]
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

/-- Joint non-vacuity witness showing that the linear moving front `ρf τ = c * τ` (`c > 0`,
`τe > 0`, `N ≥ 1`) satisfies all continuity and strict-monotonicity hypotheses of the coordinated
grid theorems. -/
theorem linearFront_nonvacuity {c τe : ℝ} (hc : 0 < c) (hτe : 0 < τe) {N : ℕ} (hN : 1 ≤ N) :
    let ρf : ℝ → ℝ := fun τ ↦ c * τ
    ContinuousOn (deriv ρf) (Icc 0 τe) ∧
      StrictMonoOn ρf (Icc 0 τe) ∧
      ρf 0 = 0 ∧
      StrictMono (timeGridNode ρf τe N) ∧
      StrictMono (frontGridNode ρf τe N) ∧
      StrictMono (radialMidNode ρf τe N) := by
  intro ρf
  have hderiv_eq : deriv ρf = fun _ ↦ c := funext fun τ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ c * t) c τ := by
      simpa using (hasDerivAt_id τ).const_mul c
    exact hd.deriv
  have hcont : ContinuousOn (deriv ρf) (Icc 0 τe) := by
    rw [hderiv_eq]
    exact continuousOn_const
  have hmono : StrictMonoOn ρf (Icc 0 τe) := fun x _ y _ hxy ↦
    mul_lt_mul_of_pos_left hxy hc
  refine ⟨hcont, hmono, mul_zero c,
    strictMono_timeGridNode hN hτe hcont,
    strictMono_frontGridNode hN hτe hcont hmono,
    strictMono_radialMidNode hN hτe hcont hmono⟩

/-- Joint non-vacuity witness for the parametric curve division on the capillary imbibition
trajectory `τCurve r = (3 * r ^ 2 - 2 * r ^ 3) / (6 * σ)`, `ρCurve r = r` (`σ > 0`, `N ≥ 1`),
which has vertical tangents (`deriv τCurve = 0`) at both endpoints `r = 0` and `r = 1` yet
remains regular everywhere on `[0, 1]`. -/
theorem capillaryFrontCurve_nonvacuity {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    let τCurve : ℝ → ℝ := fun r ↦ (3 * r ^ 2 - 2 * r ^ 3) / (6 * σ)
    let ρCurve : ℝ → ℝ := fun r ↦ r
    τCurve 0 = 0 ∧
      τCurve 1 = 1 / (6 * σ) ∧
      deriv τCurve 0 = 0 ∧
      deriv τCurve 1 = 0 ∧
      ContinuousOn (deriv τCurve) (Icc 0 1) ∧
      ContinuousOn (deriv ρCurve) (Icc 0 1) ∧
      (∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r) ∧
      StrictMonoOn τCurve (Icc 0 1) ∧
      StrictMonoOn ρCurve (Icc 0 1) ∧
      StrictMono (paramCurveTimeNode τCurve ρCurve N) ∧
      StrictMono (paramCurveFrontNode τCurve ρCurve N) := by
  intro τCurve ρCurve
  have hτ_hasDeriv : ∀ r : ℝ, HasDerivAt τCurve (r * (1 - r) / σ) r := fun r ↦ by
    have h2 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul 3
    have h3 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3) (2 * (3 * r ^ 2)) r := by
      simpa using (hasDerivAt_pow 3 r).const_mul 2
    have hdiv := (h2.sub h3).div_const (6 * σ)
    refine hdiv.congr_deriv ?_
    have hσ0 : σ ≠ 0 := hσ.ne'
    field_simp
    ring
  have hτ_deriv_eq : deriv τCurve = fun r ↦ r * (1 - r) / σ :=
    funext fun r ↦ (hτ_hasDeriv r).deriv
  have hρ_deriv_eq : deriv ρCurve = fun _ ↦ (1 : ℝ) :=
    funext fun r ↦ (hasDerivAt_id r).deriv
  have hτ_cont : ContinuousOn (deriv τCurve) (Icc 0 1) := by
    rw [hτ_deriv_eq]
    exact ((continuous_id.mul (continuous_const.sub continuous_id)).div_const σ).continuousOn
  have hρ_cont : ContinuousOn (deriv ρCurve) (Icc 0 1) := by
    rw [hρ_deriv_eq]
    exact continuousOn_const
  have hreg : ∀ r ∈ Icc 0 1, 0 < paramCurveArcSpeed τCurve ρCurve r := fun r _ ↦ by
    rw [paramCurveArcSpeed_def, hρ_deriv_eq]
    exact Real.sqrt_pos.mpr (by positivity)
  have hτ_curve_cont : ContinuousOn τCurve (Icc 0 1) := by
    have hpoly : Continuous τCurve :=
      (((continuous_const.mul (continuous_pow 2)).sub
        (continuous_const.mul (continuous_pow 3))).div_const (6 * σ))
    exact hpoly.continuousOn
  have hτ_mono : StrictMonoOn τCurve (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) hτ_curve_cont fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [hτ_deriv_eq]
    exact div_pos (mul_pos hr.1 (sub_pos.mpr hr.2)) hσ
  have hρ_mono : StrictMonoOn ρCurve (Icc 0 1) := fun _ _ _ _ hxy ↦ hxy
  refine ⟨?_, ?_, ?_, ?_, hτ_cont, hρ_cont, hreg, hτ_mono, hρ_mono,
    strictMono_paramCurveTimeNode hN hτ_cont hρ_cont hreg hτ_mono,
    strictMono_paramCurveFrontNode hN hτ_cont hρ_cont hreg hρ_mono⟩
  · simp [τCurve]
  · simp only [τCurve]
    ring
  · simp [hτ_deriv_eq]
  · simp [hτ_deriv_eq]

end Witnesses

end Papers.arxiv_2501_18939

end
