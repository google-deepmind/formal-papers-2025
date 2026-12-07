module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dargaville, R. P. Smedley-Stevenson, P.
   N. Smith, C. C. Pain, "Solving advection equations with reduction multigrids on GPUs",
   arXiv:2508.17517v3, https://arxiv.org/abs/2508.17517. Original paper copyright (c) 2025 the
   author(s) (UK Ministry of Defence © Crown owned copyright 2025/AWE), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.Card

/-!
# 2D Steady Advection PDE, Upwind Discretization, and Wavefront Efficiency

Formalization of the 2D steady constant-direction advection PDE, structured upwind FD matrices
(eliminated-BC and uneliminated-BC), Gauss–Seidel single-sweep exactness, grid-aligned 1D
decoupling, 2D KBA wavefront efficiency, and concrete benchmark witnesses.

## Main declarations

- **Continuous PDE**: `advectionDomain`, `inflowLeftBoundary`, `inflowBottomBoundary`,
  `inflowRightBoundary`, `inflowTopBoundary`, `inflowBoundary`, `inflowBoundary_eq_union`,
  `inflowBoundary_eq_union_of_pos`, `advectionOp`, `characteristicTime`, `characteristicExitTime`,
  `eq_characteristic_exit_of_advectionOp_eq_zero`, `advection_eq_zero_of_inflow_zero`,
  `advection_eq_zero_of_hasFDerivAt_of_inflow_zero`, `advection_uniqueness`,
  `advection_uniqueness_oblique`.
- **Upwind FD & uneliminated BC**: `upwindFDMatrix`, `upwindFDMatrixUnelim`, `upwindFDNormalized`,
  `diagonal_smul_upwindFDMatrix_uniform`, `diagonal_inv_mul_upwindFDMatrix`,
  `rectangular_weak_scaling_step_sizes`, `upwindFDMatrix_isLowerTriangular`,
  `upwindFDMatrix_isRowDiagDominant`, `upwindFDMatrix_not_isStrictlyRowDiagDominant`,
  `upwindFDMatrix_det`, `upwindFDMatrix_isUnit`, `upwindFDMatrix_gaussSeidel_one_sweep_exact`,
  `upwindFDMatrixUnelim_isLowerTriangular`, `upwindFDMatrixUnelim_isRowDiagDominant`,
  `upwindFDMatrixUnelim_not_isStrictlyRowDiagDominant`, `upwindFDMatrixUnelim_det`,
  `upwindFDMatrixUnelim_isUnit`, `upwindFDMatrixUnelim_gaussSeidel_one_sweep_exact`,
  `upwindFDMatrixUnelim_interior_submatrix`, `upwindFDMatrixUnelim_vy_zero_slice_isTridiagonal`.
- **Decoupling, KBA & witnesses**: `upwindFDMatrix_vy_zero_slice_isTridiagonal`,
  `upwindFDMatrix_vx_zero_slice_isTridiagonal`, `kbaActiveRanks`, `kba2DEfficiency`,
  `kba2DEfficiency_not_le_half`, `tendsto_kba2DEfficiency_atTop`, `advection_zero_witness`,
  `advection_nonFirstQuadrant_witness`, `advection_gridAligned_witness`,
  `upwindFD_piDivFour_witness`, `upwindFDUnelim_piDivFour_witness`,
  `upwindFD_sqrtTwoThirds_witness`, `upwindFD_gridAligned_witness`, `kba_four_ranks_witness`.

## Source correspondence (`paper.tex`, `arXiv:2508.17517v3`)

- Sec. 1 (Eq. (1)–(2)): `advectionDomain`, `inflowBoundary`, `advectionOp`, `advection_uniqueness`.
- Sec. 1.1: `upwindFDMatrix_isLowerTriangular`, `upwindFDMatrix_isRowDiagDominant`,
  `upwindFDMatrix_gaussSeidel_one_sweep_exact`, `kbaActiveRanks`, `kba2DEfficiency`,
  `kba2DEfficiency_not_le_half`, `tendsto_kba2DEfficiency_atTop`.
- Sec. 3 (l. 341): `upwindFDMatrixUnelim`, `upwindFDMatrixUnelim_interior_submatrix`,
  `upwindFDNormalized`, `diagonal_smul_upwindFDMatrix_uniform`,
  `upwindFDMatrix_vy_zero_slice_isTridiagonal`, `rectangular_weak_scaling_step_sizes`,
  `upwindFD_piDivFour_witness`, `upwindFDUnelim_piDivFour_witness`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2508_17517

/-! ### 1. Continuous 2D steady constant-direction advection PDE -/

section ContinuousPDE

/-- The closed rectangular spatial domain `[0, L_x] × [0, L_y]` in `ℝ²`. -/
def advectionDomain (Lx Ly : ℝ) : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Icc 0 Lx ∧ x 1 ∈ Set.Icc 0 Ly}

/-- Definitional expansion of `advectionDomain`. -/
theorem advectionDomain_def (Lx Ly : ℝ) :
    advectionDomain Lx Ly = {x : Fin 2 → ℝ | x 0 ∈ Set.Icc 0 Lx ∧ x 1 ∈ Set.Icc 0 Ly} := by rfl

/-- Membership characterization for `advectionDomain`. -/
@[simp, grind =] theorem mem_advectionDomain_iff {Lx Ly : ℝ} {x : Fin 2 → ℝ} :
    x ∈ advectionDomain Lx Ly ↔ (0 ≤ x 0 ∧ x 0 ≤ Lx) ∧ (0 ≤ x 1 ∧ x 1 ≤ Ly) := Iff.rfl

/-- The left face `{x ∈ [0, L_x] × [0, L_y] | x_0 = 0}` (inflow for `v_x > 0`). -/
def inflowLeftBoundary (Lx Ly : ℝ) : Set (Fin 2 → ℝ) := {x ∈ advectionDomain Lx Ly | x 0 = 0}

/-- Definitional expansion of `inflowLeftBoundary`. -/
theorem inflowLeftBoundary_def (Lx Ly : ℝ) :
    inflowLeftBoundary Lx Ly = {x ∈ advectionDomain Lx Ly | x 0 = 0} := by rfl

/-- Membership characterization for `inflowLeftBoundary`. -/
@[simp, grind =] theorem mem_inflowLeftBoundary_iff {Lx Ly : ℝ} {x : Fin 2 → ℝ} :
    x ∈ inflowLeftBoundary Lx Ly ↔ x ∈ advectionDomain Lx Ly ∧ x 0 = 0 := Iff.rfl

/-- The bottom face `{x ∈ [0, L_x] × [0, L_y] | x_1 = 0}` (inflow for `v_y > 0`). -/
def inflowBottomBoundary (Lx Ly : ℝ) : Set (Fin 2 → ℝ) := {x ∈ advectionDomain Lx Ly | x 1 = 0}

/-- Definitional expansion of `inflowBottomBoundary`. -/
theorem inflowBottomBoundary_def (Lx Ly : ℝ) :
    inflowBottomBoundary Lx Ly = {x ∈ advectionDomain Lx Ly | x 1 = 0} := by rfl

/-- Membership characterization for `inflowBottomBoundary`. -/
@[simp, grind =] theorem mem_inflowBottomBoundary_iff {Lx Ly : ℝ} {x : Fin 2 → ℝ} :
    x ∈ inflowBottomBoundary Lx Ly ↔ x ∈ advectionDomain Lx Ly ∧ x 1 = 0 := Iff.rfl

/-- The right face `{x ∈ [0, L_x] × [0, L_y] | x_0 = L_x}` (inflow for `v_x < 0`). -/
def inflowRightBoundary (Lx Ly : ℝ) : Set (Fin 2 → ℝ) := {x ∈ advectionDomain Lx Ly | x 0 = Lx}

/-- Membership characterization for `inflowRightBoundary`. -/
@[simp, grind =] theorem mem_inflowRightBoundary_iff {Lx Ly : ℝ} {x : Fin 2 → ℝ} :
    x ∈ inflowRightBoundary Lx Ly ↔ x ∈ advectionDomain Lx Ly ∧ x 0 = Lx := Iff.rfl

/-- The top face `{x ∈ [0, L_x] × [0, L_y] | x_1 = L_y}` (inflow for `v_y < 0`). -/
def inflowTopBoundary (Lx Ly : ℝ) : Set (Fin 2 → ℝ) := {x ∈ advectionDomain Lx Ly | x 1 = Ly}

/-- Membership characterization for `inflowTopBoundary`. -/
@[simp, grind =] theorem mem_inflowTopBoundary_iff {Lx Ly : ℝ} {x : Fin 2 → ℝ} :
    x ∈ inflowTopBoundary Lx Ly ↔ x ∈ advectionDomain Lx Ly ∧ x 1 = Ly := Iff.rfl

/-- The inflow boundary `Γ_in = {x ∈ ∂Ω : v · n(x) < 0}` of `Ω = [0, L_x] × [0, L_y]`
(Eq. (2)). -/
def inflowBoundary (Lx Ly : ℝ) (v : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {x ∈ advectionDomain Lx Ly |
    (x 0 = 0 ∧ v ⬝ᵥ ![-1, 0] < 0) ∨ (x 0 = Lx ∧ v ⬝ᵥ ![1, 0] < 0) ∨
      (x 1 = 0 ∧ v ⬝ᵥ ![0, -1] < 0) ∨ (x 1 = Ly ∧ v ⬝ᵥ ![0, 1] < 0)}

/-- Definitional expansion of `inflowBoundary`. -/
theorem inflowBoundary_def (Lx Ly : ℝ) (v : Fin 2 → ℝ) :
    inflowBoundary Lx Ly v = {x ∈ advectionDomain Lx Ly |
      (x 0 = 0 ∧ v ⬝ᵥ ![-1, 0] < 0) ∨ (x 0 = Lx ∧ v ⬝ᵥ ![1, 0] < 0) ∨
        (x 1 = 0 ∧ v ⬝ᵥ ![0, -1] < 0) ∨ (x 1 = Ly ∧ v ⬝ᵥ ![0, 1] < 0)} := by rfl

/-- Membership characterization for `inflowBoundary` in terms of velocity components. -/
@[simp, grind =] theorem mem_inflowBoundary_iff {Lx Ly : ℝ} {v x : Fin 2 → ℝ} :
    x ∈ inflowBoundary Lx Ly v ↔ x ∈ advectionDomain Lx Ly ∧
      ((x 0 = 0 ∧ 0 < v 0) ∨ (x 0 = Lx ∧ v 0 < 0) ∨
        (x 1 = 0 ∧ 0 < v 1) ∨ (x 1 = Ly ∧ v 1 < 0)) := by
  simp [inflowBoundary, dotProduct, Fin.sum_univ_two]

/-- Every point of `inflowBoundary Lx Ly v` lies in `advectionDomain Lx Ly`. -/
theorem inflowBoundary_subset_advectionDomain (Lx Ly : ℝ) (v : Fin 2 → ℝ) :
    inflowBoundary Lx Ly v ⊆ advectionDomain Lx Ly := fun _ hx ↦ hx.1

/-- Decomposition of `inflowBoundary Lx Ly v` into the union of active inflow faces. -/
theorem inflowBoundary_eq_union (Lx Ly : ℝ) (v : Fin 2 → ℝ) :
    inflowBoundary Lx Ly v =
      (if 0 < v 0 then inflowLeftBoundary Lx Ly else ∅) ∪
      (if v 0 < 0 then inflowRightBoundary Lx Ly else ∅) ∪
      (if 0 < v 1 then inflowBottomBoundary Lx Ly else ∅) ∪
      (if v 1 < 0 then inflowTopBoundary Lx Ly else ∅) := by
  ext x; by_cases h0p : 0 < v 0 <;> by_cases h0n : v 0 < 0 <;>
    by_cases h1p : 0 < v 1 <;> by_cases h1n : v 1 < 0
  all_goals first | linarith | simp [h0p, h0n, h1p, h1n, and_or_left]

/-- First-quadrant (`v_0 > 0, v_1 > 0`) inflow boundary: left union bottom. -/
theorem inflowBoundary_eq_union_of_pos {Lx Ly : ℝ} {v : Fin 2 → ℝ} (hv0 : 0 < v 0) (hv1 : 0 < v 1) :
    inflowBoundary Lx Ly v = inflowLeftBoundary Lx Ly ∪ inflowBottomBoundary Lx Ly := by
  ext x; simp [hv0, hv1, hv0.not_gt, hv1.not_gt, and_or_left]

/-- Second-quadrant (`v_0 < 0, v_1 > 0`) inflow boundary: right union bottom. -/
theorem inflowBoundary_eq_union_of_neg_pos {Lx Ly : ℝ} {v : Fin 2 → ℝ}
    (hv0 : v 0 < 0) (hv1 : 0 < v 1) :
    inflowBoundary Lx Ly v = inflowRightBoundary Lx Ly ∪ inflowBottomBoundary Lx Ly := by
  ext x; simp [hv0, hv1, hv0.not_gt, hv1.not_gt, and_or_left]

/-- Fourth-quadrant (`v_0 > 0, v_1 < 0`) inflow boundary: left union top. -/
theorem inflowBoundary_eq_union_of_pos_neg {Lx Ly : ℝ} {v : Fin 2 → ℝ}
    (hv0 : 0 < v 0) (hv1 : v 1 < 0) :
    inflowBoundary Lx Ly v = inflowLeftBoundary Lx Ly ∪ inflowTopBoundary Lx Ly := by
  ext x; simp [hv0, hv1, hv0.not_gt, hv1.not_gt, and_or_left]

/-- Third-quadrant (`v_0 < 0, v_1 < 0`) inflow boundary: right union top. -/
theorem inflowBoundary_eq_union_of_neg_neg {Lx Ly : ℝ} {v : Fin 2 → ℝ}
    (hv0 : v 0 < 0) (hv1 : v 1 < 0) :
    inflowBoundary Lx Ly v = inflowRightBoundary Lx Ly ∪ inflowTopBoundary Lx Ly := by
  ext x; simp [hv0, hv1, hv0.not_gt, hv1.not_gt, and_or_left]

/-- Grid-aligned (`v_0 > 0, v_1 = 0`) inflow boundary: left face. -/
theorem inflowBoundary_eq_left_of_pos_zero {Lx Ly : ℝ} {v : Fin 2 → ℝ} (hv0 : 0 < v 0)
    (hv1 : v 1 = 0) : inflowBoundary Lx Ly v = inflowLeftBoundary Lx Ly := by
  ext x; simp [hv0, hv0.not_gt, hv1]

/-- Grid-aligned (`v_0 < 0, v_1 = 0`) inflow boundary: right face. -/
theorem inflowBoundary_eq_right_of_neg_zero {Lx Ly : ℝ} {v : Fin 2 → ℝ} (hv0 : v 0 < 0)
    (hv1 : v 1 = 0) : inflowBoundary Lx Ly v = inflowRightBoundary Lx Ly := by
  ext x; simp [hv0, hv0.not_gt, hv1]

/-- Grid-aligned (`v_0 = 0, v_1 > 0`) inflow boundary: bottom face. -/
theorem inflowBoundary_eq_bottom_of_zero_pos {Lx Ly : ℝ} {v : Fin 2 → ℝ} (hv0 : v 0 = 0)
    (hv1 : 0 < v 1) : inflowBoundary Lx Ly v = inflowBottomBoundary Lx Ly := by
  ext x; simp [hv0, hv1, hv1.not_gt]

/-- Grid-aligned (`v_0 = 0, v_1 < 0`) inflow boundary: top face. -/
theorem inflowBoundary_eq_top_of_zero_neg {Lx Ly : ℝ} {v : Fin 2 → ℝ} (hv0 : v 0 = 0)
    (hv1 : v 1 < 0) : inflowBoundary Lx Ly v = inflowTopBoundary Lx Ly := by
  ext x; simp [hv0, hv1, hv1.not_gt]

/-- Steady constant-direction advection operator `v · ∇u` via `fderiv ℝ u x v`. -/
noncomputable def advectionOp (v : Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ u x v

/-- Definitional formula for `advectionOp`. -/
theorem advectionOp_def (v : Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ) :
    advectionOp v u = fun x ↦ fderiv ℝ u x v := by rfl

/-- Pointwise evaluation of `advectionOp`. -/
@[simp, grind =] theorem advectionOp_apply (v : Fin 2 → ℝ) (u : (Fin 2 → ℝ) → ℝ)
    (x : Fin 2 → ℝ) : advectionOp v u x = fderiv ℝ u x v := by rfl

/-- First-quadrant backward characteristic travel time `min (x_0 / v_0) (x_1 / v_1)`. -/
noncomputable def characteristicTime (v x : Fin 2 → ℝ) : ℝ := min (x 0 / v 0) (x 1 / v 1)

/-- Definitional formula for `characteristicTime`. -/
theorem characteristicTime_def (v x : Fin 2 → ℝ) :
    characteristicTime v x = min (x 0 / v 0) (x 1 / v 1) := by rfl

/-- Generalized backward characteristic exit time from `x ∈ [0, L_x] × [0, L_y]` to
`inflowBoundary Lx Ly v` along `-v` for any nonzero constant velocity `v ≠ 0`. -/
noncomputable def characteristicExitTime (Lx Ly : ℝ) (v x : Fin 2 → ℝ) : ℝ :=
  let tx := if 0 < v 0 then x 0 / v 0 else (Lx - x 0) / (-v 0)
  let ty := if 0 < v 1 then x 1 / v 1 else (Ly - x 1) / (-v 1)
  if v 0 = 0 then if v 1 = 0 then 0 else ty else if v 1 = 0 then tx else min tx ty

/-- Definitional formula for `characteristicExitTime`. -/
theorem characteristicExitTime_def (Lx Ly : ℝ) (v x : Fin 2 → ℝ) :
    characteristicExitTime Lx Ly v x =
      let tx := if 0 < v 0 then x 0 / v 0 else (Lx - x 0) / (-v 0)
      let ty := if 0 < v 1 then x 1 / v 1 else (Ly - x 1) / (-v 1)
      if v 0 = 0 then if v 1 = 0 then 0 else ty else if v 1 = 0 then tx else min tx ty := by rfl

/-- For `v_0 > 0, v_1 > 0`, `characteristicExitTime Lx Ly v x` equals `characteristicTime v x`. -/
theorem characteristicExitTime_eq_characteristicTime_of_pos {Lx Ly : ℝ} {v x : Fin 2 → ℝ}
    (hv0 : 0 < v 0) (hv1 : 0 < v 1) :
    characteristicExitTime Lx Ly v x = characteristicTime v x := by
  simp [characteristicExitTime_def, characteristicTime_def, hv0, hv1, hv0.ne', hv1.ne']

private lemma advectionDomain_mem_nhds_of_interior {Lx Ly : ℝ} {y : Fin 2 → ℝ}
    (hy0 : y 0 ∈ Set.Ioo 0 Lx) (hy1 : y 1 ∈ Set.Ioo 0 Ly) : advectionDomain Lx Ly ∈ nhds y :=
  Filter.mem_of_superset (((isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_Ioo.preimage (continuous_apply 1))).mem_nhds ⟨hy0, hy1⟩)
    fun _ hz ↦ ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩

private lemma coordExit_nonneg {L w z : ℝ} (hz : z ∈ Set.Icc 0 L) (hw : w ≠ 0) :
    0 ≤ if 0 < w then z / w else (L - z) / (-w) := by
  split_ifs with h
  · exact div_nonneg hz.1 h.le
  · exact div_nonneg (sub_nonneg.mpr hz.2) (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hw)).le

private lemma coordExit_mem_Icc {L w z t : ℝ} (hz : z ∈ Set.Icc 0 L) (hw : w ≠ 0)
    (ht : t ∈ Set.Icc 0 (if 0 < w then z / w else (L - z) / (-w))) : z - t * w ∈ Set.Icc 0 L := by
  split_ifs at ht with h
  · have := (mul_le_mul_of_nonneg_right ht.2 h.le).trans_eq (div_mul_cancel₀ z h.ne')
    exact ⟨by linarith, by nlinarith [ht.1, h, hz.2]⟩
  · have hnw : 0 < -w := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hw)
    have := (mul_le_mul_of_nonneg_right ht.2 hnw.le).trans_eq (div_mul_cancel₀ (L - z) hnw.ne')
    exact ⟨by nlinarith [ht.1, hnw, hz.1], by linarith⟩

private lemma coordExit_mem_Ioo {L w z t : ℝ} (hz : z ∈ Set.Icc 0 L) (hw : w ≠ 0)
    (ht : t ∈ Set.Ioo 0 (if 0 < w then z / w else (L - z) / (-w))) : z - t * w ∈ Set.Ioo 0 L := by
  split_ifs at ht with h
  · have := (mul_lt_mul_of_pos_right ht.2 h).trans_eq (div_mul_cancel₀ z h.ne')
    exact ⟨by linarith, by nlinarith [ht.1, h, hz.2]⟩
  · have hnw : 0 < -w := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hw)
    have := (mul_lt_mul_of_pos_right ht.2 hnw).trans_eq (div_mul_cancel₀ (L - z) hnw.ne')
    exact ⟨by nlinarith [ht.1, hnw, hz.1], by linarith⟩

private lemma coordExit_hit_pos {L w z : ℝ} (hw : 0 < w) :
    z - (if 0 < w then z / w else (L - z) / (-w)) * w = 0 := by simp [hw, div_mul_cancel₀ _ hw.ne']

private lemma coordExit_hit_neg {L w z : ℝ} (hw : w < 0) :
    z - (if 0 < w then z / w else (L - z) / (-w)) * w = L := by
  simp only [hw.not_gt, ↓reduceIte, div_neg, neg_mul]; rw [div_mul_cancel₀ _ hw.ne]; ring

/-- Nonnegativity of `characteristicExitTime` on `advectionDomain Lx Ly`. -/
theorem characteristicExitTime_nonneg {Lx Ly : ℝ} {v x : Fin 2 → ℝ}
    (hx : x ∈ advectionDomain Lx Ly) : 0 ≤ characteristicExitTime Lx Ly v x := by
  have hx' := mem_advectionDomain_iff.mp hx; rw [characteristicExitTime_def]
  by_cases hv0 : v 0 = 0 <;> by_cases hv1 : v 1 = 0 <;> simp only [hv0, hv1, ↓reduceIte]
  · exact le_rfl
  · exact coordExit_nonneg hx'.2 hv1
  · exact coordExit_nonneg hx'.1 hv0
  · exact le_min (coordExit_nonneg hx'.1 hv0) (coordExit_nonneg hx'.2 hv1)

/-- Backward characteristic segment `{x - t • v | 0 ≤ t ≤ characteristicExitTime Lx Ly v x}`
stays inside `advectionDomain Lx Ly`. -/
theorem characteristicExit_ray_mem_advectionDomain {Lx Ly : ℝ} {v x : Fin 2 → ℝ}
    (hx : x ∈ advectionDomain Lx Ly)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (characteristicExitTime Lx Ly v x)) :
    x - t • v ∈ advectionDomain Lx Ly := by
  have hx' := mem_advectionDomain_iff.mp hx; rw [characteristicExitTime_def] at ht
  by_cases hv0 : v 0 = 0 <;> by_cases hv1 : v 1 = 0 <;> simp only [hv0, hv1, ↓reduceIte] at ht
  · simpa [le_antisymm ht.2 ht.1] using hx
  · exact ⟨by simpa [hv0] using hx'.1, coordExit_mem_Icc hx'.2 hv1 ht⟩
  · exact ⟨coordExit_mem_Icc hx'.1 hv0 ht, by simpa [hv1] using hx'.2⟩
  · exact ⟨coordExit_mem_Icc hx'.1 hv0 ⟨ht.1, ht.2.trans (min_le_left _ _)⟩,
      coordExit_mem_Icc hx'.2 hv1 ⟨ht.1, ht.2.trans (min_le_right _ _)⟩⟩

/-- First-quadrant backward characteristic segment stays inside `advectionDomain Lx Ly`. -/
theorem characteristic_ray_mem_advectionDomain {Lx Ly : ℝ} {v x : Fin 2 → ℝ}
    (hv0 : 0 < v 0) (hv1 : 0 < v 1) (hx : x ∈ advectionDomain Lx Ly)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (characteristicTime v x)) : x - t • v ∈ advectionDomain Lx Ly :=
  characteristicExit_ray_mem_advectionDomain hx
    (by rwa [characteristicExitTime_eq_characteristicTime_of_pos hv0 hv1])

/-- For `v_0 ≠ 0, v_1 ≠ 0` and `0 < t < characteristicExitTime Lx Ly v x`, `x - t • v` lies in the
open interior `(0, L_x) × (0, L_y)`. -/
theorem characteristicExit_ray_mem_interior {Lx Ly : ℝ} {v x : Fin 2 → ℝ}
    (hv0 : v 0 ≠ 0) (hv1 : v 1 ≠ 0) (hx : x ∈ advectionDomain Lx Ly)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (characteristicExitTime Lx Ly v x)) :
    (x - t • v) 0 ∈ Set.Ioo 0 Lx ∧ (x - t • v) 1 ∈ Set.Ioo 0 Ly := by
  have hx' := mem_advectionDomain_iff.mp hx
  rw [characteristicExitTime_def] at ht; simp only [hv0, hv1, ↓reduceIte] at ht
  exact ⟨coordExit_mem_Ioo hx'.1 hv0 ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
    coordExit_mem_Ioo hx'.2 hv1 ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩

/-- First-quadrant backward characteristic interior membership. -/
theorem characteristic_ray_mem_interior {Lx Ly : ℝ} {v x : Fin 2 → ℝ}
    (hv0 : 0 < v 0) (hv1 : 0 < v 1) (hx : x ∈ advectionDomain Lx Ly)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (characteristicTime v x)) :
    (x - t • v) 0 ∈ Set.Ioo 0 Lx ∧ (x - t • v) 1 ∈ Set.Ioo 0 Ly :=
  characteristicExit_ray_mem_interior hv0.ne' hv1.ne' hx
    (by rwa [characteristicExitTime_eq_characteristicTime_of_pos hv0 hv1])

/-- For any `v ≠ 0`, `x - characteristicExitTime Lx Ly v x • v ∈ inflowBoundary Lx Ly v`. -/
theorem characteristicExit_mem_inflowBoundary {Lx Ly : ℝ} {v x : Fin 2 → ℝ}
    (hv : v ≠ 0) (hx : x ∈ advectionDomain Lx Ly) :
    x - characteristicExitTime Lx Ly v x • v ∈ inflowBoundary Lx Ly v := by
  refine mem_inflowBoundary_iff.mpr
    ⟨characteristicExit_ray_mem_advectionDomain hx ⟨characteristicExitTime_nonneg hx, le_rfl⟩, ?_⟩
  rw [characteristicExitTime_def]
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    simp only [hv0, hv1, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne hv1 with h1 | h1 <;>
      [exact Or.inr (Or.inr (Or.inr ⟨coordExit_hit_neg h1, h1⟩));
       exact Or.inr (Or.inr (Or.inl ⟨coordExit_hit_pos h1, h1⟩))]
  · by_cases hv1 : v 1 = 0
    · simp only [hv0, hv1, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases lt_or_gt_of_ne hv0 with h0 | h0 <;>
        [exact Or.inr (Or.inl ⟨coordExit_hit_neg h0, h0⟩); exact Or.inl ⟨coordExit_hit_pos h0, h0⟩]
    · simp only [hv0, hv1, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases le_total (if 0 < v 0 then x 0 / v 0 else (Lx - x 0) / (-v 0))
          (if 0 < v 1 then x 1 / v 1 else (Ly - x 1) / (-v 1)) with hmin | hmin
      · rw [min_eq_left hmin]; rcases lt_or_gt_of_ne hv0 with h0 | h0
        · exact Or.inr (Or.inl ⟨coordExit_hit_neg h0, h0⟩)
        · exact Or.inl ⟨coordExit_hit_pos h0, h0⟩
      · rw [min_eq_right hmin]; rcases lt_or_gt_of_ne hv1 with h1 | h1
        · exact Or.inr (Or.inr (Or.inr ⟨coordExit_hit_neg h1, h1⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨coordExit_hit_pos h1, h1⟩))

/-- First-quadrant specialization of `characteristicExit_mem_inflowBoundary`. -/
theorem characteristic_exit_mem_inflowBoundary {Lx Ly : ℝ} {v x : Fin 2 → ℝ}
    (hv0 : 0 < v 0) (hv1 : 0 < v 1) (hx : x ∈ advectionDomain Lx Ly) :
    x - characteristicTime v x • v ∈ inflowBoundary Lx Ly v := by
  rw [← characteristicExitTime_eq_characteristicTime_of_pos (Lx := Lx) (Ly := Ly) hv0 hv1]
  exact characteristicExit_mem_inflowBoundary (fun h0 ↦ hv0.ne' (congrFun h0 0)) hx

private lemma eq_characteristicExit_of_ray_interior {Lx Ly : ℝ} {v : Fin 2 → ℝ}
    {u : (Fin 2 → ℝ) → ℝ} (hu_diff : DifferentiableOn ℝ u (advectionDomain Lx Ly))
    (hu_pde : ∀ y : Fin 2 → ℝ, y 0 ∈ Set.Ioo 0 Lx → y 1 ∈ Set.Ioo 0 Ly → advectionOp v u y = 0)
    {y : Fin 2 → ℝ} (hy : y ∈ advectionDomain Lx Ly)
    (h_int : ∀ t ∈ Set.Ioo 0 (characteristicExitTime Lx Ly v y),
      (y - t • v) 0 ∈ Set.Ioo 0 Lx ∧ (y - t • v) 1 ∈ Set.Ioo 0 Ly) :
    u y = u (y - characteristicExitTime Lx Ly v y • v) := by
  set t₀ : ℝ := characteristicExitTime Lx Ly v y
  rcases eq_or_lt_of_le (characteristicExitTime_nonneg hy (v := v)) with ht₀_zero | ht₀_pos
  · have ht₀' : t₀ = 0 := ht₀_zero.symm; rw [ht₀', zero_smul, sub_zero]
  · let g : ℝ → Fin 2 → ℝ := fun t ↦ y - t • v
    have hg_maps : Set.MapsTo g (Set.Icc 0 t₀) (advectionDomain Lx Ly) := fun t ht ↦
      characteristicExit_ray_mem_advectionDomain hy ht
    have hcomp_deriv : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt (u ∘ g) 0 t := fun t ht ↦ by
      have ht_int := h_int t ht
      have hu_at := (hu_diff (g t) (hg_maps (Set.Ioo_subset_Icc_self ht))).differentiableAt
        (advectionDomain_mem_nhds_of_interior ht_int.1 ht_int.2)
      have hderiv := hu_at.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t y).sub ((hasDerivAt_id t).smul_const v))
      have hpde : (fderiv ℝ u (g t)) (0 - (1 : ℝ) • v) = 0 := by
        rw [zero_sub, one_smul, map_neg, ← advectionOp_apply, hu_pde (g t) ht_int.1 ht_int.2,
          neg_zero]
      rwa [hpde] at hderiv
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (u ∘ g) (fun _ ↦ 0) ht₀_pos
      (hu_diff.continuousOn.comp (by fun_prop) hg_maps) hcomp_deriv
    have hsub : (u ∘ g) t₀ - (u ∘ g) 0 = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht₀_pos.ne')
    simpa [g, t₀] using (sub_eq_zero.mp hsub).symm

private lemma eq_characteristicExit_of_slice_limit {Lx Ly : ℝ} {v : Fin 2 → ℝ}
    {u : (Fin 2 → ℝ) → ℝ} (hu_diff : DifferentiableOn ℝ u (advectionDomain Lx Ly))
    {x : Fin 2 → ℝ} (hx : x ∈ advectionDomain Lx Ly) {S : Set ℝ} {z₀ : ℝ} (hz₀ : z₀ ∈ closure S)
    (γ₁ γ₂ : ℝ → Fin 2 → ℝ) (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hγ₁_at : γ₁ z₀ = x) (hγ₂_at : γ₂ z₀ = x - characteristicExitTime Lx Ly v x • v)
    (hmaps₁ : Set.MapsTo γ₁ S (advectionDomain Lx Ly))
    (hmaps₂ : Set.MapsTo γ₂ S (advectionDomain Lx Ly)) (heq : ∀ z ∈ S, u (γ₁ z) = u (γ₂ z)) :
    u x = u (x - characteristicExitTime Lx Ly v x • v) := by
  have : Filter.NeBot (nhdsWithin z₀ S) := mem_closure_iff_nhdsWithin_neBot.mp hz₀
  have hx_exit := characteristicExit_ray_mem_advectionDomain (v := v) hx
    ⟨characteristicExitTime_nonneg hx, le_rfl⟩
  have hT1 : Filter.Tendsto (u ∘ γ₁) (nhdsWithin z₀ S) (nhds (u x)) :=
    (hu_diff.continuousOn.continuousWithinAt hx).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨(hγ₁_at ▸ hγ₁_cont.tendsto z₀).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall hmaps₁⟩
  have hT2 : Filter.Tendsto (u ∘ γ₂) (nhdsWithin z₀ S)
      (nhds (u (x - characteristicExitTime Lx Ly v x • v))) :=
    (hu_diff.continuousOn.continuousWithinAt hx_exit).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨(hγ₂_at ▸ hγ₂_cont.tendsto z₀).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall hmaps₂⟩
  exact tendsto_nhds_unique hT1
    (hT2.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (heq z hz).symm))

/-- **Oblique characteristic invariance on the open interior** (`v_0 ≠ 0, v_1 ≠ 0`, without
positivity hypotheses on `L_x, L_y`). -/
theorem eq_characteristic_exit_of_advectionOp_eq_zero_interior_oblique {Lx Ly : ℝ}
    {v : Fin 2 → ℝ} (hv0 : v 0 ≠ 0) (hv1 : v 1 ≠ 0)
    {u : (Fin 2 → ℝ) → ℝ} (hu_diff : DifferentiableOn ℝ u (advectionDomain Lx Ly))
    (hu_pde : ∀ y : Fin 2 → ℝ, y 0 ∈ Set.Ioo 0 Lx → y 1 ∈ Set.Ioo 0 Ly → advectionOp v u y = 0)
    {x : Fin 2 → ℝ} (hx : x ∈ advectionDomain Lx Ly) :
    u x = u (x - characteristicExitTime Lx Ly v x • v) :=
  eq_characteristicExit_of_ray_interior hu_diff hu_pde hx
    (fun _ ht ↦ characteristicExit_ray_mem_interior hv0 hv1 hx ht)

/-- **Characteristic invariance on the open interior** for any `L_x, L_y > 0` and `v ≠ 0`
(all four quadrants and axis-aligned velocities). -/
theorem eq_characteristic_exit_of_advectionOp_eq_zero_interior {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    {u : (Fin 2 → ℝ) → ℝ} (hu_diff : DifferentiableOn ℝ u (advectionDomain Lx Ly))
    (hu_pde : ∀ y : Fin 2 → ℝ, y 0 ∈ Set.Ioo 0 Lx → y 1 ∈ Set.Ioo 0 Ly → advectionOp v u y = 0)
    {x : Fin 2 → ℝ} (hx : x ∈ advectionDomain Lx Ly) :
    u x = u (x - characteristicExitTime Lx Ly v x • v) := by
  have hx' := mem_advectionDomain_iff.mp hx; set t₀ : ℝ := characteristicExitTime Lx Ly v x
  have hx_exit := mem_advectionDomain_iff.mp (characteristicExit_ray_mem_advectionDomain (v := v)
    hx ⟨characteristicExitTime_nonneg hx, le_rfl⟩)
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    refine eq_characteristicExit_of_slice_limit hu_diff hx (S := Set.Ioo 0 Lx) (z₀ := x 0)
      (by rw [closure_Ioo hLx.ne]; exact hx'.1) (fun ξ ↦ ![ξ, x 1]) (fun ξ ↦ ![ξ, x 1 - t₀ * v 1])
      (by fun_prop) (by fun_prop) (by ext i; fin_cases i <;> rfl)
      (by ext i; fin_cases i <;> simp [hv0, t₀])
      (fun ξ hξ ↦ ⟨Set.Ioo_subset_Icc_self hξ, hx'.2⟩)
      (fun ξ hξ ↦ ⟨Set.Ioo_subset_Icc_self hξ, by simpa [t₀] using hx_exit.2⟩) fun ξ hξ ↦ ?_
    have hy : ![ξ, x 1] ∈ advectionDomain Lx Ly := ⟨Set.Ioo_subset_Icc_self hξ, hx'.2⟩
    have ht_eq : characteristicExitTime Lx Ly v ![ξ, x 1] = t₀ := by
      simp [characteristicExitTime_def, hv0, hv1, t₀]
    have hinv := eq_characteristicExit_of_ray_interior hu_diff hu_pde hy fun t ht ↦ by
      rw [ht_eq] at ht
      have ht' : t ∈ Set.Ioo 0 (if 0 < v 1 then x 1 / v 1 else (Ly - x 1) / (-v 1)) := by
        simpa [t₀, characteristicExitTime_def, hv0, hv1] using ht
      exact ⟨by simpa [hv0] using hξ, by simpa using coordExit_mem_Ioo hx'.2 hv1 ht'⟩
    rwa [show ![ξ, x 1] - characteristicExitTime Lx Ly v ![ξ, x 1] • v = ![ξ, x 1 - t₀ * v 1] from
      by rw [ht_eq]; ext i; fin_cases i <;> simp [hv0]] at hinv
  · by_cases hv1 : v 1 = 0
    · refine eq_characteristicExit_of_slice_limit hu_diff hx (S := Set.Ioo 0 Ly) (z₀ := x 1)
        (by rw [closure_Ioo hLy.ne]; exact hx'.2) (fun η ↦ ![x 0, η]) (fun η ↦ ![x 0 - t₀ * v 0, η])
        (by fun_prop) (by fun_prop) (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> simp [hv1, t₀])
        (fun η hη ↦ ⟨hx'.1, Set.Ioo_subset_Icc_self hη⟩)
        (fun η hη ↦ ⟨by simpa [t₀] using hx_exit.1, Set.Ioo_subset_Icc_self hη⟩) fun η hη ↦ ?_
      have hy : ![x 0, η] ∈ advectionDomain Lx Ly := ⟨hx'.1, Set.Ioo_subset_Icc_self hη⟩
      have ht_eq : characteristicExitTime Lx Ly v ![x 0, η] = t₀ := by
        simp [characteristicExitTime_def, hv0, hv1, t₀]
      have hinv := eq_characteristicExit_of_ray_interior hu_diff hu_pde hy fun t ht ↦ by
        rw [ht_eq] at ht
        have ht' : t ∈ Set.Ioo 0 (if 0 < v 0 then x 0 / v 0 else (Lx - x 0) / (-v 0)) := by
          simpa [t₀, characteristicExitTime_def, hv0, hv1] using ht
        exact ⟨by simpa using coordExit_mem_Ioo hx'.1 hv0 ht', by simpa [hv1] using hη⟩
      rwa [show ![x 0, η] - characteristicExitTime Lx Ly v ![x 0, η] • v =
          ![x 0 - t₀ * v 0, η] from by rw [ht_eq]; ext i; fin_cases i <;> simp [hv1]] at hinv
    · exact eq_characteristic_exit_of_advectionOp_eq_zero_interior_oblique hv0 hv1 hu_diff
        hu_pde hx

/-- **Characteristic invariance**: if `u` is `DifferentiableOn` on `advectionDomain Lx Ly`
(`L_x, L_y > 0`) and `advectionOp v u = 0` on `advectionDomain Lx Ly` for `v ≠ 0`, then
`u x = u (x - characteristicExitTime Lx Ly v x • v)`. -/
theorem eq_characteristic_exit_of_advectionOp_eq_zero {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    {u : (Fin 2 → ℝ) → ℝ} (hu_diff : DifferentiableOn ℝ u (advectionDomain Lx Ly))
    (hu_pde : ∀ y ∈ advectionDomain Lx Ly, advectionOp v u y = 0)
    {x : Fin 2 → ℝ} (hx : x ∈ advectionDomain Lx Ly) :
    u x = u (x - characteristicExitTime Lx Ly v x • v) :=
  eq_characteristic_exit_of_advectionOp_eq_zero_interior hLx hLy hv hu_diff
    (fun y hy0 hy1 ↦ hu_pde y ⟨Set.Ioo_subset_Icc_self hy0, Set.Ioo_subset_Icc_self hy1⟩) hx

/-- **Characteristic uniqueness / zero-inflow theorem**: for `L_x, L_y > 0` and `v ≠ 0`,
`advectionOp v u = 0` on `advectionDomain Lx Ly` and `u = 0` on `inflowBoundary Lx Ly v` imply
`u = 0` on `advectionDomain Lx Ly`. -/
theorem advection_eq_zero_of_inflow_zero {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    {u : (Fin 2 → ℝ) → ℝ} (hu_diff : DifferentiableOn ℝ u (advectionDomain Lx Ly))
    (hu_pde : ∀ y ∈ advectionDomain Lx Ly, advectionOp v u y = 0)
    (hu_bc : ∀ y ∈ inflowBoundary Lx Ly v, u y = 0) :
    ∀ x ∈ advectionDomain Lx Ly, u x = 0 := fun x hx ↦ by
  rw [eq_characteristic_exit_of_advectionOp_eq_zero hLx hLy hv hu_diff hu_pde hx]
  exact hu_bc _ (characteristicExit_mem_inflowBoundary hv hx)

/-- Variant of `advection_eq_zero_of_inflow_zero` phrased with pointwise `HasFDerivAt`. -/
theorem advection_eq_zero_of_hasFDerivAt_of_inflow_zero {Lx Ly : ℝ}
    (hLx : 0 < Lx) (hLy : 0 < Ly) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    {u : (Fin 2 → ℝ) → ℝ} (hu_fderiv : ∀ x ∈ advectionDomain Lx Ly, HasFDerivAt u (fderiv ℝ u x) x)
    (hu_pde : ∀ y ∈ advectionDomain Lx Ly, advectionOp v u y = 0)
    (hu_bc : ∀ y ∈ inflowBoundary Lx Ly v, u y = 0) :
    ∀ x ∈ advectionDomain Lx Ly, u x = 0 :=
  advection_eq_zero_of_inflow_zero hLx hLy hv
    (fun x hx ↦ (hu_fderiv x hx).differentiableAt.differentiableWithinAt) hu_pde hu_bc

private lemma advectionOp_sub_interior_eq_zero {Lx Ly : ℝ} {v : Fin 2 → ℝ}
    {u₁ u₂ : (Fin 2 → ℝ) → ℝ} (hu₁ : DifferentiableOn ℝ u₁ (advectionDomain Lx Ly))
    (hu₂ : DifferentiableOn ℝ u₂ (advectionDomain Lx Ly))
    (hpde : ∀ y ∈ advectionDomain Lx Ly, advectionOp v u₁ y = advectionOp v u₂ y) :
    ∀ y : Fin 2 → ℝ, y 0 ∈ Set.Ioo 0 Lx → y 1 ∈ Set.Ioo 0 Ly → advectionOp v (u₁ - u₂) y = 0 :=
  fun y hy0 hy1 ↦ by
    have hy : y ∈ advectionDomain Lx Ly :=
      ⟨Set.Ioo_subset_Icc_self hy0, Set.Ioo_subset_Icc_self hy1⟩
    have hy_nhds := advectionDomain_mem_nhds_of_interior hy0 hy1
    rw [advectionOp_apply, fderiv_sub ((hu₁ y hy).differentiableAt hy_nhds)
        ((hu₂ y hy).differentiableAt hy_nhds), sub_apply, ← advectionOp_apply, ← advectionOp_apply,
      hpde y hy, sub_self]

/-- **Uniqueness for the steady inhomogeneous advection BVP** (`L_x, L_y > 0`, `v ≠ 0`). -/
theorem advection_uniqueness {Lx Ly : ℝ} (hLx : 0 < Lx) (hLy : 0 < Ly) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    {u₁ u₂ : (Fin 2 → ℝ) → ℝ} (hu₁ : DifferentiableOn ℝ u₁ (advectionDomain Lx Ly))
    (hu₂ : DifferentiableOn ℝ u₂ (advectionDomain Lx Ly))
    (hpde : ∀ y ∈ advectionDomain Lx Ly, advectionOp v u₁ y = advectionOp v u₂ y)
    (hbc : ∀ y ∈ inflowBoundary Lx Ly v, u₁ y = u₂ y) :
    ∀ x ∈ advectionDomain Lx Ly, u₁ x = u₂ x := fun x hx ↦ by
  have hchar := eq_characteristic_exit_of_advectionOp_eq_zero_interior hLx hLy hv (hu₁.sub hu₂)
    (advectionOp_sub_interior_eq_zero hu₁ hu₂ hpde) hx
  exact sub_eq_zero.mp (hchar.trans
    (sub_eq_zero.mpr (hbc _ (characteristicExit_mem_inflowBoundary hv hx))))

/-- **Oblique uniqueness for the steady advection BVP** (`v_0 ≠ 0, v_1 ≠ 0`, no `L_x, L_y > 0`). -/
theorem advection_uniqueness_oblique {Lx Ly : ℝ} {v : Fin 2 → ℝ} (hv0 : v 0 ≠ 0) (hv1 : v 1 ≠ 0)
    {u₁ u₂ : (Fin 2 → ℝ) → ℝ} (hu₁ : DifferentiableOn ℝ u₁ (advectionDomain Lx Ly))
    (hu₂ : DifferentiableOn ℝ u₂ (advectionDomain Lx Ly))
    (hpde : ∀ y ∈ advectionDomain Lx Ly, advectionOp v u₁ y = advectionOp v u₂ y)
    (hbc : ∀ y ∈ inflowBoundary Lx Ly v, u₁ y = u₂ y) :
    ∀ x ∈ advectionDomain Lx Ly, u₁ x = u₂ x := fun x hx ↦ by
  have hv : v ≠ 0 := fun h0 ↦ hv0 (congrFun h0 0)
  have hchar := eq_characteristic_exit_of_advectionOp_eq_zero_interior_oblique hv0 hv1 (hu₁.sub hu₂)
    (advectionOp_sub_interior_eq_zero hu₁ hu₂ hpde) hx
  exact sub_eq_zero.mp (hchar.trans
    (sub_eq_zero.mpr (hbc _ (characteristicExit_mem_inflowBoundary hv hx))))

end ContinuousPDE

/-! ### 2. Structured upwind finite-difference matrix and scaling -/

section UpwindMatrix

/-- Upwind finite-difference matrix on `Fin N_x ×ₗ Fin N_y` with steps `h_x, h_y`, velocity
`(v_x, v_y)`. -/
noncomputable def upwindFDMatrix (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    Matrix (Fin Nx ×ₗ Fin Ny) (Fin Nx ×ₗ Fin Ny) ℝ :=
  Matrix.of fun p q ↦ if p = q then vx / hx + vy / hy
    else if ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2 then -(vx / hx)
    else if (ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1 then -(vy / hy)
    else 0

/-- Definitional expansion of `upwindFDMatrix`. -/
theorem upwindFDMatrix_def (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    upwindFDMatrix Nx Ny hx hy vx vy = Matrix.of fun p q ↦ if p = q then vx / hx + vy / hy
      else if ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2 then
        -(vx / hx)
      else if (ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1 then
        -(vy / hy)
      else 0 := by rfl

/-- Entrywise formula for `upwindFDMatrix`. -/
theorem upwindFDMatrix_apply (Nx Ny : ℕ) (hx hy vx vy : ℝ) (p q : Fin Nx ×ₗ Fin Ny) :
    upwindFDMatrix Nx Ny hx hy vx vy p q = if p = q then vx / hx + vy / hy
      else if ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2 then
        -(vx / hx)
      else if (ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1 then
        -(vy / hy)
      else 0 := by rfl

/-- Diagonal entries of `upwindFDMatrix` equal `v_x / h_x + v_y / h_y`. -/
@[simp, grind =] theorem upwindFDMatrix_apply_self (Nx Ny : ℕ) (hx hy vx vy : ℝ)
    (p : Fin Nx ×ₗ Fin Ny) : upwindFDMatrix Nx Ny hx hy vx vy p p = vx / hx + vy / hy := by
  simp [upwindFDMatrix_apply]

/-- Diagonal vector of `upwindFDMatrix`. -/
theorem upwindFDMatrix_diag (Nx Ny : ℕ) (hx hy vx vy : ℝ) (p : Fin Nx ×ₗ Fin Ny) :
    (upwindFDMatrix Nx Ny hx hy vx vy).diag p = vx / hx + vy / hy := by simp [Matrix.diag_apply]

/-- West-neighbor subdiagonal entries of `upwindFDMatrix` equal `-(v_x / h_x)`. -/
theorem upwindFDMatrix_apply_west {Nx Ny : ℕ} (hx hy vx vy : ℝ) {p q : Fin Nx ×ₗ Fin Ny}
    (hi : ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1) (hj : (ofLex p).2 = (ofLex q).2) :
    upwindFDMatrix Nx Ny hx hy vx vy p q = -(vx / hx) := by
  have hpq : p ≠ q := fun h ↦ by subst h; omega
  rw [upwindFDMatrix_apply]; split_ifs with h1 h2 h3 <;>
    [exact absurd h1 hpq; rfl; (rw [h3.1] at hi; omega); exact absurd ⟨hi, hj⟩ h2]

/-- South-neighbor subdiagonal entries of `upwindFDMatrix` equal `-(v_y / h_y)`. -/
theorem upwindFDMatrix_apply_south {Nx Ny : ℕ} (hx hy vx vy : ℝ) {p q : Fin Nx ×ₗ Fin Ny}
    (hi : (ofLex p).1 = (ofLex q).1) (hj : ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1) :
    upwindFDMatrix Nx Ny hx hy vx vy p q = -(vy / hy) := by
  have hpq : p ≠ q := fun h ↦ by subst h; omega
  rw [upwindFDMatrix_apply]; split_ifs with h1 h2 h3 <;>
    [exact absurd h1 hpq; (rw [hi] at h2; omega); rfl; exact absurd ⟨hi, hj⟩ h3]

/-- Entries of `upwindFDMatrix` outside diagonal, west, and south vanish. -/
theorem upwindFDMatrix_apply_of_ne {Nx Ny : ℕ} (hx hy vx vy : ℝ) {p q : Fin Nx ×ₗ Fin Ny}
    (hdiag : p ≠ q)
    (hwest : ¬(((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2))
    (hsouth : ¬((ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1)) :
    upwindFDMatrix Nx Ny hx hy vx vy p q = 0 := by
  simp only [upwindFDMatrix_apply, hdiag, hwest, hsouth, ↓reduceIte]

/-- Uneliminated-boundary-DOF upwind FD matrix (`paper.tex:341`): inflow boundary rows carry
identity rows, while interior rows carry `upwindFDMatrix Nx Ny hx hy vx vy p q`. -/
noncomputable def upwindFDMatrixUnelim (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    Matrix (Fin Nx ×ₗ Fin Ny) (Fin Nx ×ₗ Fin Ny) ℝ :=
  Matrix.of fun p q ↦ if (((ofLex p).1 : ℕ) = 0 ∧ 0 < vx) ∨ (((ofLex p).2 : ℕ) = 0 ∧ 0 < vy) then
    if p = q then 1 else 0 else upwindFDMatrix Nx Ny hx hy vx vy p q

/-- Entrywise formula for `upwindFDMatrixUnelim`. -/
theorem upwindFDMatrixUnelim_apply (Nx Ny : ℕ) (hx hy vx vy : ℝ) (p q : Fin Nx ×ₗ Fin Ny) :
    upwindFDMatrixUnelim Nx Ny hx hy vx vy p q =
      if (((ofLex p).1 : ℕ) = 0 ∧ 0 < vx) ∨ (((ofLex p).2 : ℕ) = 0 ∧ 0 < vy) then
        if p = q then 1 else 0 else upwindFDMatrix Nx Ny hx hy vx vy p q := by rfl

/-- Diagonal entries of `upwindFDMatrixUnelim`. -/
@[simp, grind =] theorem upwindFDMatrixUnelim_apply_self (Nx Ny : ℕ) (hx hy vx vy : ℝ)
    (p : Fin Nx ×ₗ Fin Ny) : upwindFDMatrixUnelim Nx Ny hx hy vx vy p p =
      if (((ofLex p).1 : ℕ) = 0 ∧ 0 < vx) ∨ (((ofLex p).2 : ℕ) = 0 ∧ 0 < vy) then 1
      else vx / hx + vy / hy := by simp [upwindFDMatrixUnelim_apply]

/-- Non-dimensionalized upwind FD stencil with weights `α, β` on `h_x = h_y = 1`. -/
noncomputable def upwindFDNormalized (Nx Ny : ℕ) (α β : ℝ) :
    Matrix (Fin Nx ×ₗ Fin Ny) (Fin Nx ×ₗ Fin Ny) ℝ := upwindFDMatrix Nx Ny 1 1 α β

/-- Definitional formula for `upwindFDNormalized`. -/
theorem upwindFDNormalized_def (Nx Ny : ℕ) (α β : ℝ) :
    upwindFDNormalized Nx Ny α β = upwindFDMatrix Nx Ny 1 1 α β := by rfl

/-- Diagonal entries of `upwindFDNormalized` equal `α + β`. -/
@[simp, grind =] theorem upwindFDNormalized_apply_self (Nx Ny : ℕ) (α β : ℝ)
    (p : Fin Nx ×ₗ Fin Ny) : upwindFDNormalized Nx Ny α β p p = α + β := by
  simp [upwindFDNormalized_def]

/-- Left-scaling `upwindFDMatrix Nx Ny h h vx vy` by `h • 1` yields `upwindFDNormalized`. -/
theorem diagonal_smul_upwindFDMatrix_uniform (Nx Ny : ℕ) {h : ℝ} (hh : h ≠ 0) (vx vy : ℝ) :
    Matrix.diagonal (fun _ ↦ h) * upwindFDMatrix Nx Ny h h vx vy =
      upwindFDNormalized Nx Ny vx vy := by
  ext p q
  rw [Matrix.diagonal_mul, upwindFDNormalized_def, upwindFDMatrix_apply, upwindFDMatrix_apply]
  split_ifs <;> simp [div_one]; all_goals field_simp

/-- Row-wise diagonal scaling by `(v_x / h_x + v_y / h_y)⁻¹` yields `upwindFDNormalized` (`α+β=1`).
-/
theorem diagonal_inv_mul_upwindFDMatrix (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hd : vx / hx + vy / hy ≠ 0) :
    let d := vx / hx + vy / hy
    Matrix.diagonal (fun _ ↦ d⁻¹) * upwindFDMatrix Nx Ny hx hy vx vy =
        upwindFDNormalized Nx Ny ((vx / hx) / d) ((vy / hy) / d) ∧
      (vx / hx) / d + (vy / hy) / d = 1 := by
  intro d; refine ⟨?_, by rw [← add_div, div_self hd]⟩; ext p q
  rw [Matrix.diagonal_mul, upwindFDNormalized_def, upwindFDMatrix_apply, upwindFDMatrix_apply]
  split_ifs
  · simp only [div_one]; rw [inv_mul_cancel₀ hd, ← add_div, div_self hd]
  · simp only [div_one]; ring
  · simp only [div_one]; ring
  · ring

/-- Under proportional `y`-scaling `(k * L_y, k * N_y)`, `h_y` stays constant (`= L_x / N_x`). -/
theorem rectangular_weak_scaling_step_sizes {Lx Ly : ℝ} {Nx Ny k : ℕ}
    (hk : (k : ℝ) ≠ 0) (hxy : Lx / Nx = Ly / Ny) :
    ((k : ℝ) * Ly) / ((k : ℝ) * Ny) = Lx / Nx := by rw [mul_div_mul_left _ _ hk, hxy]

end UpwindMatrix

/-! ### 3. Lower-triangularity, diagonal dominance, invertibility, and Gauss–Seidel exactness -/

section TriangularAndGaussSeidel

/-- Every `upwindFDMatrix` is lower triangular with respect to `Prod.Lex`. -/
theorem upwindFDMatrix_isLowerTriangular (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrix Nx Ny hx hy vx vy).IsLowerTriangular := by
  intro p q hpq; have hpq' : p < q := OrderDual.toDual_lt_toDual.mp hpq
  rcases Prod.Lex.lt_iff.mp hpq' with h1 | ⟨h1, h2⟩
  · have h1' : ((ofLex p).1 : ℕ) < ((ofLex q).1 : ℕ) := h1
    exact upwindFDMatrix_apply_of_ne hx hy vx vy hpq'.ne (fun ⟨h, _⟩ ↦ by omega)
      (fun ⟨h, _⟩ ↦ by rw [h] at h1'; omega)
  · have h2' : ((ofLex p).2 : ℕ) < ((ofLex q).2 : ℕ) := h2
    exact upwindFDMatrix_apply_of_ne hx hy vx vy hpq'.ne
      (fun ⟨h, _⟩ ↦ by rw [h1] at h; omega) (fun ⟨_, h⟩ ↦ by omega)

/-- Every `upwindFDMatrix` lies in the lower-triangular matrix sparsity subspace. -/
theorem upwindFDMatrix_mem_lowerTriangularSparsity (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    upwindFDMatrix Nx Ny hx hy vx vy ∈
      Matrix.sparsitySubmodule ℝ (Matrix.lowerTriangularSparsity (Fin Nx ×ₗ Fin Ny)) :=
  Matrix.mem_sparsitySubmodule_lowerTriangular_iff.mpr
    (upwindFDMatrix_isLowerTriangular Nx Ny hx hy vx vy)

/-- Exact off-diagonal row sum of `upwindFDMatrix` when `0 ≤ v_x / h_x` and `0 ≤ v_y / hy`. -/
theorem upwindFDMatrix_offDiagRowSum {Nx Ny : ℕ} {hx hy vx vy : ℝ}
    (hcx : 0 ≤ vx / hx) (hcy : 0 ≤ vy / hy) (p : Fin Nx ×ₗ Fin Ny) :
    (upwindFDMatrix Nx Ny hx hy vx vy).offDiagRowSum p =
      (if 0 < ((ofLex p).1 : ℕ) then vx / hx else 0) +
        (if 0 < ((ofLex p).2 : ℕ) then vy / hy else 0) := by
  let f : (Fin Nx ×ₗ Fin Ny) → ℝ := fun q ↦
    (if ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2 then vx / hx else 0) +
    (if (ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1 then vy / hy else 0)
  have hmatch : ∀ q ∈ Finset.univ.erase p, ‖upwindFDMatrix Nx Ny hx hy vx vy p q‖ = f q := by
    intro q hq; have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
    by_cases hw : ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2
    · simp [upwindFDMatrix_apply_west hx hy vx vy hw.1 hw.2, norm_neg, Real.norm_of_nonneg hcx,
        f, hw]
    · by_cases hs : (ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1
      · simp [upwindFDMatrix_apply_south hx hy vx vy hs.1 hs.2, norm_neg, Real.norm_of_nonneg hcy,
          f, hs]
      · simp [upwindFDMatrix_apply_of_ne hx hy vx vy hpq hw hs, f, hw, hs]
  have hsum : ∑ q ∈ Finset.univ.erase p, f q = ∑ q : Fin Nx ×ₗ Fin Ny, f q := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ p), show f p = 0 by simp [f],
      zero_add]
  rw [Matrix.offDiagRowSum_def, Finset.sum_congr rfl hmatch, hsum]
  simp only [f, Finset.sum_add_distrib]
  congr 1
  · by_cases hi : 0 < ((ofLex p).1 : ℕ)
    · let qW : Fin Nx ×ₗ Fin Ny := toLex (⟨((ofLex p).1 : ℕ) - 1, by omega⟩, (ofLex p).2)
      have hiff (q : Fin Nx ×ₗ Fin Ny) :
          (((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 ∧ (ofLex p).2 = (ofLex q).2) ↔ q = qW :=
        ⟨fun ⟨h1, h2⟩ ↦ ofLex.injective (Prod.ext (Fin.ext (by dsimp [qW]; omega)) h2.symm),
          fun hq ↦ hq ▸ ⟨by dsimp [qW]; omega, rfl⟩⟩
      simp [hi, hiff]
    · simp only [hi, ↓reduceIte]; exact Finset.sum_eq_zero fun q _ ↦ by split_ifs <;> [omega; rfl]
  · by_cases hj : 0 < ((ofLex p).2 : ℕ)
    · let qS : Fin Nx ×ₗ Fin Ny := toLex ((ofLex p).1, ⟨((ofLex p).2 : ℕ) - 1, by omega⟩)
      have hiff (q : Fin Nx ×ₗ Fin Ny) :
          ((ofLex p).1 = (ofLex q).1 ∧ ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1) ↔ q = qS :=
        ⟨fun ⟨h1, h2⟩ ↦ ofLex.injective (Prod.ext h1.symm (Fin.ext (by dsimp [qS]; omega))),
          fun hq ↦ hq ▸ ⟨rfl, by dsimp [qS]; omega⟩⟩
      simp [hj, hiff]
    · simp only [hj, ↓reduceIte]; exact Finset.sum_eq_zero fun q _ ↦ by split_ifs <;> [omega; rfl]

/-- Exact row diagonal-dominance margin of `upwindFDMatrix` under nonnegative advection rates. -/
theorem upwindFDMatrix_rowDomMargin {Nx Ny : ℕ} {hx hy vx vy : ℝ}
    (hcx : 0 ≤ vx / hx) (hcy : 0 ≤ vy / hy) (p : Fin Nx ×ₗ Fin Ny) :
    (upwindFDMatrix Nx Ny hx hy vx vy).rowDomMargin p =
      (if ((ofLex p).1 : ℕ) = 0 then vx / hx else 0) +
        (if ((ofLex p).2 : ℕ) = 0 then vy / hy else 0) := by
  rw [Matrix.rowDomMargin_def, upwindFDMatrix_apply_self,
    Real.norm_of_nonneg (add_nonneg hcx hcy), upwindFDMatrix_offDiagRowSum hcx hcy p]
  by_cases hi : ((ofLex p).1 : ℕ) = 0 <;> by_cases hj : ((ofLex p).2 : ℕ) = 0 <;>
    simp [hi, hj, Nat.pos_of_ne_zero]

/-- Weak row diagonal dominance of `upwindFDMatrix` (`0 ≤ v_x, 0 ≤ v_y, 0 < h_x, 0 < h_y`). -/
theorem upwindFDMatrix_isRowDiagDominant (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) :
    (upwindFDMatrix Nx Ny hx hy vx vy).IsRowDiagDominant := by
  refine Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg.mpr fun p ↦ ?_
  rw [upwindFDMatrix_rowDomMargin (div_nonneg hvx hhx.le) (div_nonneg hvy hhy.le) p]; positivity

/-- On `N_x ≥ 2, N_y ≥ 2`, `upwindFDMatrix` fails strict row diagonal dominance at `(1, 1)`. -/
theorem upwindFDMatrix_not_isStrictlyRowDiagDominant {Nx Ny : ℕ} (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    {hx hy vx vy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) :
    ¬ (upwindFDMatrix Nx Ny hx hy vx vy).IsStrictlyRowDiagDominant := fun hstrict ↦ by
  let p : Fin Nx ×ₗ Fin Ny := toLex (⟨1, by omega⟩, ⟨1, by omega⟩)
  have hpos := Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mp hstrict p
  rw [upwindFDMatrix_rowDomMargin (div_nonneg hvx hhx.le) (div_nonneg hvy hhy.le) p] at hpos
  simp [p] at hpos

/-- Exact determinant of `upwindFDMatrix`: `(v_x / h_x + v_y / h_y) ^ (N_x * N_y)`. -/
@[simp] theorem upwindFDMatrix_det (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrix Nx Ny hx hy vx vy).det = (vx / hx + vy / hy) ^ (Nx * Ny) := by
  rw [Matrix.det_of_isLowerTriangular _ (upwindFDMatrix_isLowerTriangular Nx Ny hx hy vx vy)]
  simp only [upwindFDMatrix_apply_self, Finset.prod_const, Finset.card_univ, Fintype.card_lex,
    Fintype.card_prod, Fintype.card_fin]

/-- Invertibility characterization of `upwindFDMatrix`. -/
theorem upwindFDMatrix_isUnit_iff (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    IsUnit (upwindFDMatrix Nx Ny hx hy vx vy) ↔ Nx = 0 ∨ Ny = 0 ∨ vx / hx + vy / hy ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, upwindFDMatrix_det, isUnit_iff_ne_zero, ne_eq, pow_eq_zero_iff']
  exact ⟨fun h ↦ by by_contra! hn; exact h ⟨hn.2.2, mul_ne_zero hn.1 hn.2.1⟩,
    by rintro (rfl | rfl | hd) <;> simp [*]⟩

/-- Under `h_x, h_y > 0`, `v_x, v_y ≥ 0`, and `v_x + v_y > 0`, `upwindFDMatrix` is nonsingular. -/
theorem upwindFDMatrix_isUnit (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hv : 0 < vx + vy) :
    IsUnit (upwindFDMatrix Nx Ny hx hy vx vy) := by
  refine (upwindFDMatrix_isUnit_iff Nx Ny hx hy vx vy).mpr (Or.inr (Or.inr ?_))
  rcases eq_or_lt_of_le hvx with rfl | _
  · exact (show 0 < 0 / hx + vy / hy from by
      rw [zero_div, zero_add]; exact div_pos (by simpa using hv) hhy).ne'
  · exact (show 0 < vx / hx + vy / hy by positivity).ne'

/-- The negated strictly upper-triangular part `U` of `upwindFDMatrix` vanishes identically. -/
@[simp, grind =] theorem upwindFDMatrix_strictUpperNegPart (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrix Nx Ny hx hy vx vy).strictUpperNegPart = 0 := by
  ext p q; rw [Matrix.strictUpperNegPart_apply, Matrix.zero_apply]; split_ifs with hpq
  · rw [upwindFDMatrix_isLowerTriangular Nx Ny hx hy vx vy (OrderDual.toDual_lt_toDual.mpr hpq),
      neg_zero]
  · rfl

/-- The Gauss–Seidel preconditioner `D - L` equals `upwindFDMatrix` itself. -/
@[simp] theorem upwindFDMatrix_diagPart_sub_strictLowerNegPart (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrix Nx Ny hx hy vx vy).diagPart -
        (upwindFDMatrix Nx Ny hx hy vx vy).strictLowerNegPart =
      upwindFDMatrix Nx Ny hx hy vx vy := by
  conv_rhs => rw [Matrix.eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart
    (upwindFDMatrix Nx Ny hx hy vx vy)]
  rw [upwindFDMatrix_strictUpperNegPart, sub_zero]

/-- The forward Gauss–Seidel iteration matrix of `upwindFDMatrix` vanishes identically. -/
@[simp, grind =] theorem upwindFDMatrix_gaussSeidelMatrix (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrix Nx Ny hx hy vx vy).gaussSeidelMatrix = 0 := by
  rw [Matrix.gaussSeidelMatrix_def, upwindFDMatrix_strictUpperNegPart, Matrix.mul_zero]

/-- `(D - L, U)` is a valid matrix splitting of `upwindFDMatrix`. -/
theorem upwindFDMatrix_isMatrixSplitting_gaussSeidel (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hv : 0 < vx + vy) :
    (upwindFDMatrix Nx Ny hx hy vx vy).IsMatrixSplitting
      ((upwindFDMatrix Nx Ny hx hy vx vy).diagPart -
        (upwindFDMatrix Nx Ny hx hy vx vy).strictLowerNegPart)
      (upwindFDMatrix Nx Ny hx hy vx vy).strictUpperNegPart := by
  rw [Matrix.isMatrixSplitting_iff, upwindFDMatrix_diagPart_sub_strictLowerNegPart]
  exact ⟨upwindFDMatrix_isUnit Nx Ny hhx hhy hvx hvy hv, by simp⟩

/-- **Single Gauss–Seidel sweep exactness** for `upwindFDMatrix`. -/
theorem upwindFDMatrix_gaussSeidel_one_sweep_exact (Nx Ny : ℕ) (hx hy vx vy : ℝ)
    (b x₀ : (Fin Nx ×ₗ Fin Ny) → ℝ) :
    let A := upwindFDMatrix Nx Ny hx hy vx vy
    Matrix.splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x₀ =
      A⁻¹ *ᵥ b := by
  intro A; rw [Matrix.splittingStep_def, upwindFDMatrix_diagPart_sub_strictLowerNegPart,
    upwindFDMatrix_strictUpperNegPart, Matrix.zero_mulVec, zero_add]

/-- One lexicographic Gauss–Seidel sweep yields the unique exact solution of `A *ᵥ x = b`. -/
theorem upwindFDMatrix_mulVec_gaussSeidel_one_sweep (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hv : 0 < vx + vy)
    (b x₀ : (Fin Nx ×ₗ Fin Ny) → ℝ) :
    let A := upwindFDMatrix Nx Ny hx hy vx vy
    let x₁ := Matrix.splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x₀
    A *ᵥ x₁ = b ∧ ∀ x, A *ᵥ x = b → x = x₁ := by
  intro A x₁
  have hdet := A.isUnit_iff_isUnit_det.mp (upwindFDMatrix_isUnit Nx Ny hhx hhy hvx hvy hv)
  have hx₁ : x₁ = A⁻¹ *ᵥ b := upwindFDMatrix_gaussSeidel_one_sweep_exact Nx Ny hx hy vx vy b x₀
  exact ⟨by rw [hx₁, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec],
    fun x hx ↦ by rw [hx₁, ← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet,
      Matrix.one_mulVec]⟩

/-- `upwindFDMatrixUnelim` is lower triangular with respect to `Prod.Lex`. -/
theorem upwindFDMatrixUnelim_isLowerTriangular (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrixUnelim Nx Ny hx hy vx vy).IsLowerTriangular := by
  intro p q hpq; have hne : p ≠ q := (OrderDual.toDual_lt_toDual.mp hpq).ne
  rw [upwindFDMatrixUnelim_apply]; split_ifs
  · simp
  · exact upwindFDMatrix_isLowerTriangular Nx Ny hx hy vx vy hpq

/-- Row diagonal-dominance margin of `upwindFDMatrixUnelim`. -/
theorem upwindFDMatrixUnelim_rowDomMargin (Nx Ny : ℕ) (hx hy vx vy : ℝ) (p : Fin Nx ×ₗ Fin Ny) :
    (upwindFDMatrixUnelim Nx Ny hx hy vx vy).rowDomMargin p =
      if (((ofLex p).1 : ℕ) = 0 ∧ 0 < vx) ∨ (((ofLex p).2 : ℕ) = 0 ∧ 0 < vy) then 1
      else (upwindFDMatrix Nx Ny hx hy vx vy).rowDomMargin p := by
  by_cases h : (((ofLex p).1 : ℕ) = 0 ∧ 0 < vx) ∨ (((ofLex p).2 : ℕ) = 0 ∧ 0 < vy)
  · have hoff : (upwindFDMatrixUnelim Nx Ny hx hy vx vy).offDiagRowSum p = 0 := by
      rw [Matrix.offDiagRowSum_def]; exact Finset.sum_eq_zero fun q hq ↦ by
        simp [upwindFDMatrixUnelim_apply, h, (Finset.mem_erase.mp hq).1.symm]
    simp only [h, ↓reduceIte, Matrix.rowDomMargin_def, upwindFDMatrixUnelim_apply_self, hoff,
      norm_one, sub_zero]
  · have hoff : (upwindFDMatrixUnelim Nx Ny hx hy vx vy).offDiagRowSum p =
        (upwindFDMatrix Nx Ny hx hy vx vy).offDiagRowSum p := by
      rw [Matrix.offDiagRowSum_def, Matrix.offDiagRowSum_def]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [upwindFDMatrixUnelim_apply, h]
    simp only [h, ↓reduceIte, Matrix.rowDomMargin_def, upwindFDMatrixUnelim_apply_self,
      upwindFDMatrix_apply_self, hoff]

/-- Weak row diagonal dominance of `upwindFDMatrixUnelim` (`0 ≤ v_x, 0 ≤ v_y, 0 < h_x, 0 < h_y`).
-/
theorem upwindFDMatrixUnelim_isRowDiagDominant (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) :
    (upwindFDMatrixUnelim Nx Ny hx hy vx vy).IsRowDiagDominant := by
  refine Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg.mpr fun p ↦ ?_
  rw [upwindFDMatrixUnelim_rowDomMargin]; split_ifs
  · norm_num
  · exact Matrix.isRowDiagDominant_iff_rowDomMargin_nonneg.mp
      (upwindFDMatrix_isRowDiagDominant Nx Ny hhx hhy hvx hvy) p

/-- On `N_x ≥ 2, N_y ≥ 2`, `upwindFDMatrixUnelim` fails strict row diagonal dominance. -/
theorem upwindFDMatrixUnelim_not_isStrictlyRowDiagDominant {Nx Ny : ℕ} (hNx : 2 ≤ Nx) (hNy : 2 ≤ Ny)
    {hx hy vx vy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) :
    ¬ (upwindFDMatrixUnelim Nx Ny hx hy vx vy).IsStrictlyRowDiagDominant := fun hstrict ↦ by
  let p : Fin Nx ×ₗ Fin Ny := toLex (⟨1, by omega⟩, ⟨1, by omega⟩)
  have hpos := Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mp hstrict p
  rw [upwindFDMatrixUnelim_rowDomMargin] at hpos
  have hzero : (upwindFDMatrix Nx Ny hx hy vx vy).rowDomMargin p = 0 := by
    rw [upwindFDMatrix_rowDomMargin (div_nonneg hvx hhx.le) (div_nonneg hvy hhy.le) p]; simp [p]
  simp [p, hzero] at hpos

private lemma prod_ite_fin_zero_and_pos (N : ℕ) (w c : ℝ) :
    (∏ i : Fin N, if (i : ℕ) = 0 ∧ 0 < w then (1 : ℝ) else c) =
      c ^ (if 0 < w then N - 1 else N) := by
  by_cases hw : 0 < w
  · rcases N with _ | n
    · simp [hw]
    · rw [Fin.prod_univ_succ]; simp [hw, Finset.prod_const]
  · simp [hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact determinant of `upwindFDMatrixUnelim`. -/
@[simp] theorem upwindFDMatrixUnelim_det (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrixUnelim Nx Ny hx hy vx vy).det =
      (vx / hx + vy / hy) ^ ((if 0 < vx then Nx - 1 else Nx) *
        (if 0 < vy then Ny - 1 else Ny)) := by
  rw [Matrix.det_of_isLowerTriangular _ (upwindFDMatrixUnelim_isLowerTriangular Nx Ny hx hy vx vy),
    ← Fintype.prod_equiv toLex (fun p ↦ upwindFDMatrixUnelim Nx Ny hx hy vx vy (toLex p) (toLex p))
      (fun q ↦ upwindFDMatrixUnelim Nx Ny hx hy vx vy q q) (fun _ ↦ rfl), Fintype.prod_prod_type]
  have hinner (i : Fin Nx) :
      (∏ j : Fin Ny, upwindFDMatrixUnelim Nx Ny hx hy vx vy (toLex (i, j)) (toLex (i, j))) =
      if (i : ℕ) = 0 ∧ 0 < vx then 1
      else (vx / hx + vy / hy) ^ (if 0 < vy then Ny - 1 else Ny) := by
    simp only [upwindFDMatrixUnelim_apply_self, ofLex_toLex]
    by_cases hi : (i : ℕ) = 0 ∧ 0 < vx
    · simp [hi]
    · simp only [hi, false_or]; exact prod_ite_fin_zero_and_pos Ny vy (vx / hx + vy / hy)
  simp_rw [hinner]; rw [prod_ite_fin_zero_and_pos Nx vx _, ← pow_mul, mul_comm]

/-- For `v_x > 0, v_y > 0`, `(upwindFDMatrixUnelim Nx Ny hx hy vx vy).det` equals
`(v_x / h_x + v_y / h_y) ^ ((N_x - 1) * (N_y - 1))`. -/
theorem upwindFDMatrixUnelim_det_of_pos (Nx Ny : ℕ) (hx hy : ℝ) {vx vy : ℝ}
    (hvx : 0 < vx) (hvy : 0 < vy) :
    (upwindFDMatrixUnelim Nx Ny hx hy vx vy).det = (vx / hx + vy / hy) ^ ((Nx - 1) * (Ny - 1)) := by
  simp [hvx, hvy]

/-- Under `h_x, h_y > 0`, `v_x, v_y ≥ 0`, and `v_x + v_y > 0`, `upwindFDMatrixUnelim` is
nonsingular (`IsUnit`). -/
theorem upwindFDMatrixUnelim_isUnit (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hv : 0 < vx + vy) :
    IsUnit (upwindFDMatrixUnelim Nx Ny hx hy vx vy) := by
  rw [Matrix.isUnit_iff_isUnit_det, upwindFDMatrixUnelim_det, isUnit_iff_ne_zero]
  refine pow_ne_zero _ ?_
  rcases eq_or_lt_of_le hvx with rfl | _
  · exact (show 0 < 0 / hx + vy / hy by
      rw [zero_div, zero_add]; exact div_pos (by simpa using hv) hhy).ne'
  · exact (show 0 < vx / hx + vy / hy by positivity).ne'

/-- The negated strictly upper-triangular part of `upwindFDMatrixUnelim` vanishes identically. -/
@[simp, grind =] theorem upwindFDMatrixUnelim_strictUpperNegPart (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrixUnelim Nx Ny hx hy vx vy).strictUpperNegPart = 0 := by
  ext p q; rw [Matrix.strictUpperNegPart_apply, Matrix.zero_apply]; split_ifs with hpq
  · rw [upwindFDMatrixUnelim_isLowerTriangular Nx Ny hx hy vx vy
      (OrderDual.toDual_lt_toDual.mpr hpq), neg_zero]
  · rfl

/-- **Single Gauss–Seidel sweep exactness** for `upwindFDMatrixUnelim`. -/
theorem upwindFDMatrixUnelim_gaussSeidel_one_sweep_exact (Nx Ny : ℕ) (hx hy vx vy : ℝ)
    (b x₀ : (Fin Nx ×ₗ Fin Ny) → ℝ) :
    let A := upwindFDMatrixUnelim Nx Ny hx hy vx vy
    Matrix.splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x₀ =
      A⁻¹ *ᵥ b := by
  intro A
  have hdl : A.diagPart - A.strictLowerNegPart = A := by
    conv_rhs => rw [Matrix.eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A]
    rw [upwindFDMatrixUnelim_strictUpperNegPart, sub_zero]
  rw [Matrix.splittingStep_def, hdl, upwindFDMatrixUnelim_strictUpperNegPart, Matrix.zero_mulVec,
    zero_add]

/-- Restricting `upwindFDMatrixUnelim Nx Ny hx hy vx vy` to interior indices `(i + 1, j + 1)`
recovers `upwindFDMatrix (N_x - 1) (N_y - 1) hx hy vx vy`. -/
theorem upwindFDMatrixUnelim_interior_submatrix (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    (upwindFDMatrixUnelim Nx Ny hx hy vx vy).submatrix
        (fun p : Fin (Nx - 1) ×ₗ Fin (Ny - 1) ↦
          toLex (⟨((ofLex p).1 : ℕ) + 1, by omega⟩, ⟨((ofLex p).2 : ℕ) + 1, by omega⟩))
        (fun q : Fin (Nx - 1) ×ₗ Fin (Ny - 1) ↦
          toLex (⟨((ofLex q).1 : ℕ) + 1, by omega⟩, ⟨((ofLex q).2 : ℕ) + 1, by omega⟩)) =
      upwindFDMatrix (Nx - 1) (Ny - 1) hx hy vx vy := by
  let emb (r : Fin (Nx - 1) ×ₗ Fin (Ny - 1)) : Fin Nx ×ₗ Fin Ny :=
    toLex (⟨((ofLex r).1 : ℕ) + 1, by omega⟩, ⟨((ofLex r).2 : ℕ) + 1, by omega⟩)
  ext p q
  change upwindFDMatrixUnelim Nx Ny hx hy vx vy (emb p) (emb q) =
    upwindFDMatrix (Nx - 1) (Ny - 1) hx hy vx vy p q
  have hnot : ((((ofLex (emb p)).1 : ℕ) = 0 ∧ 0 < vx) ∨
      (((ofLex (emb p)).2 : ℕ) = 0 ∧ 0 < vy)) = False := by simp [emb]
  have heq : emb p = emb q ↔ p = q := by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
    have h1 : ((ofLex (emb p)).1 : ℕ) = ((ofLex (emb q)).1 : ℕ) :=
      congrArg (fun z ↦ ((ofLex z).1 : ℕ)) h
    have h2 : ((ofLex (emb p)).2 : ℕ) = ((ofLex (emb q)).2 : ℕ) :=
      congrArg (fun z ↦ ((ofLex z).2 : ℕ)) h
    exact ofLex.injective (Prod.ext (Fin.ext (by dsimp [emb] at h1; omega))
      (Fin.ext (by dsimp [emb] at h2; omega)))
  have h1 : ((ofLex (emb p)).1 : ℕ) = ((ofLex (emb q)).1 : ℕ) + 1 ↔
      ((ofLex p).1 : ℕ) = ((ofLex q).1 : ℕ) + 1 := by simp [emb]
  have h2 : (ofLex (emb p)).2 = (ofLex (emb q)).2 ↔ (ofLex p).2 = (ofLex q).2 := by
    simp [emb, Fin.ext_iff]
  have h3 : (ofLex (emb p)).1 = (ofLex (emb q)).1 ↔ (ofLex p).1 = (ofLex q).1 := by
    simp [emb, Fin.ext_iff]
  have h4 : ((ofLex (emb p)).2 : ℕ) = ((ofLex (emb q)).2 : ℕ) + 1 ↔
      ((ofLex p).2 : ℕ) = ((ofLex q).2 : ℕ) + 1 := by simp [emb]
  simp only [upwindFDMatrixUnelim_apply, hnot, ite_false, upwindFDMatrix_apply,
    heq, h1, h2, h3, h4]

end TriangularAndGaussSeidel

/-! ### 4. Grid-aligned decoupling (`v_y = 0` and `v_x = 0`) -/

section GridAlignedDecoupling

/-- When `v_y = 0`, entries of `upwindFDMatrix` coupling distinct `y`-indices vanish. -/
theorem upwindFDMatrix_vy_zero_apply_ne (Nx Ny : ℕ) (hx hy vx : ℝ) {p q : Fin Nx ×ₗ Fin Ny}
    (hj : (ofLex p).2 ≠ (ofLex q).2) : upwindFDMatrix Nx Ny hx hy vx 0 p q = 0 := by
  have hpq : p ≠ q := fun h ↦ hj (by subst h; rfl)
  rw [upwindFDMatrix_apply]
  split_ifs with h1 h2 <;> [exact absurd h1 hpq; exact absurd h2.2 hj; simp; rfl]

/-- When `v_y = 0`, `upwindFDMatrix` lies in the `j`-partitioned block-diagonal submodule. -/
theorem upwindFDMatrix_vy_zero_mem_blockDiagSparsity (Nx Ny : ℕ) (hx hy vx : ℝ) :
    upwindFDMatrix Nx Ny hx hy vx 0 ∈
      Matrix.sparsitySubmodule ℝ
        (Matrix.blockDiagSparsity fun p : Fin Nx ×ₗ Fin Ny ↦ (ofLex p).2) :=
  fun _ _ hij ↦ upwindFDMatrix_vy_zero_apply_ne Nx Ny hx hy vx hij

/-- When `v_y = 0`, each `j`-slice of `upwindFDMatrix` equals `lowerBidiag`. -/
theorem upwindFDMatrix_vy_zero_slice_eq_lowerBidiag (Nx Ny : ℕ) (hx hy vx : ℝ) (j : Fin Ny) :
    (upwindFDMatrix Nx Ny hx hy vx 0).submatrix (fun i ↦ toLex (i, j)) (fun i' ↦ toLex (i', j)) =
      Matrix.lowerBidiag (fun _ : Fin Nx ↦ vx / hx) (fun _ : Fin (Nx - 1) ↦ -(vx / hx)) := by
  ext i i'; rw [Matrix.submatrix_apply]
  by_cases hii' : (i : ℕ) = (i' : ℕ)
  · obtain rfl : i = i' := Fin.ext hii'
    rw [upwindFDMatrix_apply_self, Matrix.lowerBidiag_apply_self, zero_div, add_zero]
  · by_cases hsub : (i : ℕ) = (i' : ℕ) + 1
    · rw [upwindFDMatrix_apply_west hx hy vx 0 (p := toLex (i, j)) (q := toLex (i', j)) hsub rfl,
        Matrix.lowerBidiag_apply_of_eq_add_one _ _ hsub]
    · have hne : toLex (i, j) ≠ toLex (i', j) := fun h ↦
        hii' (congrArg Fin.val (congrArg Prod.fst (toLex.injective h)))
      rw [upwindFDMatrix_apply_of_ne hx hy vx 0 hne
          (fun ⟨h1, _⟩ ↦ hsub h1) (fun ⟨h1, _⟩ ↦ hii' (congrArg Fin.val h1)),
        Matrix.lowerBidiag_apply_ne _ _ ⟨hii', hsub⟩]

/-- Each `j`-slice of `upwindFDMatrix Nx Ny hx hy vx 0` is lower bidiagonal. -/
theorem upwindFDMatrix_vy_zero_slice_isLowerBidiagonal (Nx Ny : ℕ) (hx hy vx : ℝ) (j : Fin Ny) :
    ((upwindFDMatrix Nx Ny hx hy vx 0).submatrix
      (fun i ↦ toLex (i, j)) (fun i' ↦ toLex (i', j))).IsLowerBidiagonal := by
  rw [upwindFDMatrix_vy_zero_slice_eq_lowerBidiag]; exact Matrix.isLowerBidiagonal_lowerBidiag _ _

/-- Each `j`-slice of `upwindFDMatrix Nx Ny hx hy vx 0` is tridiagonal. -/
theorem upwindFDMatrix_vy_zero_slice_isTridiagonal (Nx Ny : ℕ) (hx hy vx : ℝ) (j : Fin Ny) :
    ((upwindFDMatrix Nx Ny hx hy vx 0).submatrix
      (fun i ↦ toLex (i, j)) (fun i' ↦ toLex (i', j))).IsTridiagonal := by
  rw [upwindFDMatrix_vy_zero_slice_eq_lowerBidiag]
  exact Matrix.isTridiagonal_iff.mpr fun _ _ _ ↦
    Matrix.lowerBidiag_apply_ne _ _ ⟨by omega, by omega⟩

/-- When `v_y = 0`, each `j`-slice of `upwindFDMatrixUnelim` equals a modified 1D `lowerBidiag`. -/
theorem upwindFDMatrixUnelim_vy_zero_slice_eq_lowerBidiag (Nx Ny : ℕ) (hx hy vx : ℝ) (j : Fin Ny) :
    (upwindFDMatrixUnelim Nx Ny hx hy vx 0).submatrix
        (fun i ↦ toLex (i, j)) (fun i' ↦ toLex (i', j)) =
      Matrix.lowerBidiag (fun i : Fin Nx ↦ if (i : ℕ) = 0 ∧ 0 < vx then 1 else vx / hx)
        (fun _ : Fin (Nx - 1) ↦ -(vx / hx)) := by
  ext i i'; rw [Matrix.submatrix_apply, upwindFDMatrixUnelim_apply]
  simp only [ofLex_toLex, lt_self_iff_false, and_false, or_false]
  split_ifs with hi hii'
  · obtain rfl : i = i' := Fin.ext (congrArg Fin.val (congrArg Prod.fst (toLex.injective hii')))
    simp [hi]
  · have hne : (i : ℕ) ≠ (i' : ℕ) := fun h ↦ hii' (congrArg (fun k ↦ toLex (k, j)) (Fin.ext h))
    rw [Matrix.lowerBidiag_apply_ne _ _ ⟨hne, by omega⟩]
  · by_cases h : (i : ℕ) = (i' : ℕ)
    · obtain rfl : i = i' := Fin.ext h; simp [hi]
    · by_cases hsub : (i : ℕ) = (i' : ℕ) + 1
      · rw [upwindFDMatrix_apply_west hx hy vx 0 (p := toLex (i, j)) (q := toLex (i', j)) hsub rfl,
          Matrix.lowerBidiag_apply_of_eq_add_one _ _ hsub]
      · have hne : toLex (i, j) ≠ toLex (i', j) := fun hc ↦
          h (congrArg Fin.val (congrArg Prod.fst (toLex.injective hc)))
        rw [upwindFDMatrix_apply_of_ne hx hy vx 0 hne
            (fun ⟨h1, _⟩ ↦ hsub h1) (fun ⟨h1, _⟩ ↦ h (congrArg Fin.val h1)),
          Matrix.lowerBidiag_apply_ne _ _ ⟨h, hsub⟩]

/-- When `v_y = 0`, each `j`-slice of `upwindFDMatrixUnelim` is tridiagonal. -/
theorem upwindFDMatrixUnelim_vy_zero_slice_isTridiagonal (Nx Ny : ℕ) (hx hy vx : ℝ) (j : Fin Ny) :
    ((upwindFDMatrixUnelim Nx Ny hx hy vx 0).submatrix
      (fun i ↦ toLex (i, j)) (fun i' ↦ toLex (i', j))).IsTridiagonal := by
  rw [upwindFDMatrixUnelim_vy_zero_slice_eq_lowerBidiag]
  exact Matrix.isTridiagonal_iff.mpr fun _ _ _ ↦
    Matrix.lowerBidiag_apply_ne _ _ ⟨by omega, by omega⟩

/-- Matrix-vector product decoupling at `v_y = 0`. -/
theorem upwindFDMatrix_vy_zero_mulVec_slice (Nx Ny : ℕ) (hx hy vx : ℝ)
    (u : (Fin Nx ×ₗ Fin Ny) → ℝ) (i : Fin Nx) (j : Fin Ny) :
    (upwindFDMatrix Nx Ny hx hy vx 0 *ᵥ u) (toLex (i, j)) =
      (Matrix.lowerBidiag (fun _ : Fin Nx ↦ vx / hx) (fun _ : Fin (Nx - 1) ↦ -(vx / hx)) *ᵥ
        fun i' ↦ u (toLex (i', j))) i := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Fintype.sum_equiv toLex
    (fun p ↦ upwindFDMatrix Nx Ny hx hy vx 0 (toLex (i, j)) (toLex p) * u (toLex p))
    (fun q ↦ upwindFDMatrix Nx Ny hx hy vx 0 (toLex (i, j)) q * u q) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_; rw [Finset.sum_eq_single j]
  · have hslice := congrFun (congrFun
      (upwindFDMatrix_vy_zero_slice_eq_lowerBidiag Nx Ny hx hy vx j) i) i'
    simpa only [Matrix.submatrix_apply] using congrArg (· * u (toLex (i', j))) hslice
  · intro j' _ hj'
    rw [upwindFDMatrix_vy_zero_apply_ne Nx Ny hx hy vx (by simpa using hj'.symm), zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Symmetrically, when `v_x = 0`, entries coupling distinct `x`-indices vanish. -/
theorem upwindFDMatrix_vx_zero_apply_ne (Nx Ny : ℕ) (hx hy vy : ℝ) {p q : Fin Nx ×ₗ Fin Ny}
    (hi : (ofLex p).1 ≠ (ofLex q).1) : upwindFDMatrix Nx Ny hx hy 0 vy p q = 0 := by
  have hpq : p ≠ q := fun h ↦ hi (by subst h; rfl)
  rw [upwindFDMatrix_apply]
  split_ifs with h1 _ h3 <;> [exact absurd h1 hpq; simp; exact absurd h3.1 hi; rfl]

/-- When `v_x = 0`, `upwindFDMatrix` lies in the `i`-partitioned block-diagonal submodule. -/
theorem upwindFDMatrix_vx_zero_mem_blockDiagSparsity (Nx Ny : ℕ) (hx hy vy : ℝ) :
    upwindFDMatrix Nx Ny hx hy 0 vy ∈
      Matrix.sparsitySubmodule ℝ
        (Matrix.blockDiagSparsity fun p : Fin Nx ×ₗ Fin Ny ↦ (ofLex p).1) :=
  fun _ _ hij ↦ upwindFDMatrix_vx_zero_apply_ne Nx Ny hx hy vy hij

/-- When `v_x = 0`, each `i`-slice of `upwindFDMatrix` equals `lowerBidiag`. -/
theorem upwindFDMatrix_vx_zero_slice_eq_lowerBidiag (Nx Ny : ℕ) (hx hy vy : ℝ) (i : Fin Nx) :
    (upwindFDMatrix Nx Ny hx hy 0 vy).submatrix (fun j ↦ toLex (i, j)) (fun j' ↦ toLex (i, j')) =
      Matrix.lowerBidiag (fun _ : Fin Ny ↦ vy / hy) (fun _ : Fin (Ny - 1) ↦ -(vy / hy)) := by
  ext j j'; rw [Matrix.submatrix_apply]
  by_cases hjj' : (j : ℕ) = (j' : ℕ)
  · obtain rfl : j = j' := Fin.ext hjj'
    rw [upwindFDMatrix_apply_self, Matrix.lowerBidiag_apply_self, zero_div, zero_add]
  · by_cases hsub : (j : ℕ) = (j' : ℕ) + 1
    · rw [upwindFDMatrix_apply_south hx hy 0 vy (p := toLex (i, j)) (q := toLex (i, j')) rfl hsub,
        Matrix.lowerBidiag_apply_of_eq_add_one _ _ hsub]
    · have hne : toLex (i, j) ≠ toLex (i, j') := fun h ↦
        hjj' (congrArg Fin.val (congrArg Prod.snd (toLex.injective h)))
      rw [upwindFDMatrix_apply_of_ne hx hy 0 vy hne
          (fun ⟨_, h2⟩ ↦ hjj' (congrArg Fin.val h2)) (fun ⟨_, h2⟩ ↦ hsub h2),
        Matrix.lowerBidiag_apply_ne _ _ ⟨hjj', hsub⟩]

/-- Each `i`-slice of `upwindFDMatrix Nx Ny hx hy 0 vy` is lower bidiagonal. -/
theorem upwindFDMatrix_vx_zero_slice_isLowerBidiagonal (Nx Ny : ℕ) (hx hy vy : ℝ) (i : Fin Nx) :
    ((upwindFDMatrix Nx Ny hx hy 0 vy).submatrix
      (fun j ↦ toLex (i, j)) (fun j' ↦ toLex (i, j'))).IsLowerBidiagonal := by
  rw [upwindFDMatrix_vx_zero_slice_eq_lowerBidiag]; exact Matrix.isLowerBidiagonal_lowerBidiag _ _

/-- Each `i`-slice of `upwindFDMatrix Nx Ny hx hy 0 vy` is tridiagonal. -/
theorem upwindFDMatrix_vx_zero_slice_isTridiagonal (Nx Ny : ℕ) (hx hy vy : ℝ) (i : Fin Nx) :
    ((upwindFDMatrix Nx Ny hx hy 0 vy).submatrix
      (fun j ↦ toLex (i, j)) (fun j' ↦ toLex (i, j'))).IsTridiagonal := by
  rw [upwindFDMatrix_vx_zero_slice_eq_lowerBidiag]
  exact Matrix.isTridiagonal_iff.mpr fun _ _ _ ↦
    Matrix.lowerBidiag_apply_ne _ _ ⟨by omega, by omega⟩

/-- Matrix-vector product decoupling at `v_x = 0`. -/
theorem upwindFDMatrix_vx_zero_mulVec_slice (Nx Ny : ℕ) (hx hy vy : ℝ)
    (u : (Fin Nx ×ₗ Fin Ny) → ℝ) (i : Fin Nx) (j : Fin Ny) :
    (upwindFDMatrix Nx Ny hx hy 0 vy *ᵥ u) (toLex (i, j)) =
      (Matrix.lowerBidiag (fun _ : Fin Ny ↦ vy / hy) (fun _ : Fin (Ny - 1) ↦ -(vy / hy)) *ᵥ
        fun j' ↦ u (toLex (i, j'))) j := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Fintype.sum_equiv toLex
    (fun p ↦ upwindFDMatrix Nx Ny hx hy 0 vy (toLex (i, j)) (toLex p) * u (toLex p))
    (fun q ↦ upwindFDMatrix Nx Ny hx hy 0 vy (toLex (i, j)) q * u q) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hslice := congrFun (congrFun
      (upwindFDMatrix_vx_zero_slice_eq_lowerBidiag Nx Ny hx hy vy i) j) j'
    simpa only [Matrix.submatrix_apply] using congrArg (· * u (toLex (i, j'))) hslice
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ ↦ by
      rw [upwindFDMatrix_vx_zero_apply_ne Nx Ny hx hy vy (by simpa using hi'.symm), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end GridAlignedDecoupling

/-! ### 5. 2D KBA / pencil wavefront parallel efficiency -/

section KBAParallelEfficiency

/-- Number of active MPI ranks at wavefront stage `s` in a balanced `P × P` 2D KBA sweep. -/
def kbaActiveRanks (P s : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin P × Fin P ↦ (p.1 : ℕ) + (p.2 : ℕ) = s).card

/-- Definitional expansion of `kbaActiveRanks`. -/
theorem kbaActiveRanks_def (P s : ℕ) :
    kbaActiveRanks P s =
      (Finset.univ.filter fun p : Fin P × Fin P ↦ (p.1 : ℕ) + (p.2 : ℕ) = s).card := by rfl

/-- At most `P` ranks are active at any wavefront stage `s`. -/
theorem kbaActiveRanks_le (P s : ℕ) : kbaActiveRanks P s ≤ P := by
  let S := Finset.univ.filter fun p : Fin P × Fin P ↦ (p.1 : ℕ) + (p.2 : ℕ) = s
  have hinj : Set.InjOn Prod.fst (S : Set (Fin P × Fin P)) := fun p hp q hq hpq ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hp hq
    exact Prod.ext hpq (Fin.ext (by rw [hpq] at hp; omega))
  simpa [kbaActiveRanks_def, S] using
    Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) hinj

/-- In a `P × P` 2D KBA sweep (`P ≥ 1`), `s = P - 1` is the unique stage with all `P` active. -/
theorem kbaActiveRanks_eq_self_iff {P s : ℕ} (hP : 1 ≤ P) : kbaActiveRanks P s = P ↔ s = P - 1 := by
  let S := Finset.univ.filter fun p : Fin P × Fin P ↦ (p.1 : ℕ) + (p.2 : ℕ) = s
  constructor
  · intro hcard
    have himage : S.image Prod.fst = (Finset.univ : Finset (Fin P)) := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_image_of_injOn]
      · simpa [S, kbaActiveRanks_def] using hcard.ge
      · intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hp hq
        exact Prod.ext hpq (Fin.ext (by rw [hpq] at hp; omega))
    rcases Finset.mem_image.mp (himage ▸ Finset.mem_univ (⟨0, hP⟩ : Fin P)) with ⟨p0, hp0, h0⟩
    rcases Finset.mem_image.mp (himage ▸ Finset.mem_univ (⟨P - 1, by omega⟩ : Fin P)) with
      ⟨pl, hpl, hl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hp0 hpl
    have h0' : (p0.1 : ℕ) = 0 := congrArg Fin.val h0
    have hl' : (pl.1 : ℕ) = P - 1 := congrArg Fin.val hl; omega
  · rintro rfl; refine le_antisymm (kbaActiveRanks_le P (P - 1)) ?_
    let f : Fin P → Fin P × Fin P := fun i ↦ (i, ⟨P - 1 - (i : ℕ), by omega⟩)
    have hmaps : Set.MapsTo f ((Finset.univ : Finset (Fin P)) : Set (Fin P))
        (S : Set (Fin P × Fin P)) :=
      fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by dsimp only [f]; exact Nat.add_sub_of_le (Nat.le_sub_one_of_lt i.isLt)⟩)
    have hle := Finset.card_le_card_of_injOn f hmaps (fun _ _ _ _ hij ↦ congrArg Prod.fst hij)
    simpa [kbaActiveRanks_def, S] using hle

/-- Total active rank-stage work across all `2 * P - 1` wavefront stages equals `P ^ 2`. -/
theorem sum_kbaActiveRanks_eq_sq (P : ℕ) :
    ∑ s ∈ Finset.range (2 * P - 1), kbaActiveRanks P s = P ^ 2 := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  · have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin P × Fin P ↦ (p.1 : ℕ) + (p.2 : ℕ))
      (s := (Finset.univ : Finset (Fin P × Fin P))) (t := Finset.range (2 * P - 1))
      (fun p _ ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega)))
    simpa [kbaActiveRanks_def, sq] using hfib.symm

/-- Total active tile work `P²` in a balanced `P × P` 2D KBA sweep. -/
def kbaTotalActiveWork (P : ℕ) : ℕ := P ^ 2

/-- Definitional formula for `kbaTotalActiveWork`. -/
theorem kbaTotalActiveWork_def (P : ℕ) : kbaTotalActiveWork P = P ^ 2 := by rfl

/-- Total available rank-stages `P * (2 * P - 1)` across `2 * P - 1` stages on `P` ranks. -/
def kbaTotalRankStages (P : ℕ) : ℕ := P * (2 * P - 1)

/-- Definitional formula for `kbaTotalRankStages`. -/
theorem kbaTotalRankStages_def (P : ℕ) : kbaTotalRankStages P = P * (2 * P - 1) := by rfl

/-- Parallel efficiency `P / (2 * P - 1)` of a balanced 2D KBA pencil sweep on `P` ranks. -/
noncomputable def kba2DEfficiency (P : ℕ) : ℝ := (P : ℝ) / (2 * (P : ℝ) - 1)

/-- Definitional formula for `kba2DEfficiency`. -/
theorem kba2DEfficiency_def (P : ℕ) : kba2DEfficiency P = (P : ℝ) / (2 * (P : ℝ) - 1) := by rfl

/-- For `P ≥ 1`, `kba2DEfficiency P` equals `kbaTotalActiveWork P / kbaTotalRankStages P`. -/
theorem kba2DEfficiency_eq_work_div_rankStages {P : ℕ} (hP : 1 ≤ P) :
    (kbaTotalActiveWork P : ℝ) / (kbaTotalRankStages P : ℝ) = kba2DEfficiency P := by
  rw [kbaTotalActiveWork_def, kbaTotalRankStages_def, kba2DEfficiency_def]
  have hcast : ((2 * P - 1 : ℕ) : ℝ) = 2 * (P : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [Nat.cast_pow, Nat.cast_mul, hcast, sq]
  exact mul_div_mul_left (P : ℝ) (2 * (P : ℝ) - 1) (Nat.cast_ne_zero.mpr (by omega))

/-- Exact decomposition `kba2DEfficiency P = 1 / 2 + 1 / (2 * (2 * P - 1))` for `P ≥ 1`. -/
theorem kba2DEfficiency_eq_one_half_add {P : ℕ} (hP : 1 ≤ P) :
    kba2DEfficiency P = (1 : ℝ) / 2 + 1 / (2 * (2 * (P : ℝ) - 1)) := by
  rw [kba2DEfficiency_def]; have hP' : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hden : 2 * (P : ℝ) - 1 ≠ 0 := by linarith
  have hhalf : (1 : ℝ) / (2 * (2 * (P : ℝ) - 1)) * (2 * (P : ℝ) - 1) = 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff (mul_ne_zero two_ne_zero hden)]; ring
  rw [div_eq_iff hden, add_mul, hhalf]; ring

/-- Upper bound `kba2DEfficiency P ≤ 1 / 2 + 1 / (2 * (2 * P - 1))` for `P ≥ 1`. -/
theorem kba2DEfficiency_le {P : ℕ} (hP : 1 ≤ P) :
    kba2DEfficiency P ≤ (1 : ℝ) / 2 + 1 / (2 * (2 * (P : ℝ) - 1)) :=
  (kba2DEfficiency_eq_one_half_add hP).le

/-- For every `P ≥ 1`, `1 / 2 < kba2DEfficiency P ≤ 1`. -/
theorem kba2DEfficiency_gt_half_and_le_one {P : ℕ} (hP : 1 ≤ P) :
    (1 : ℝ) / 2 < kba2DEfficiency P ∧ kba2DEfficiency P ≤ 1 := by
  rw [kba2DEfficiency_eq_one_half_add hP]; have hP' : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hrec : 1 / (2 * (2 * (P : ℝ) - 1)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact ⟨lt_add_of_pos_right _ (one_div_pos.mpr (by linarith)), by linarith⟩

/-- For every finite rank count `P ≥ 1`, `kba2DEfficiency P` exceeds `1 / 2` (50%). -/
theorem kba2DEfficiency_not_le_half {P : ℕ} (hP : 1 ≤ P) : ¬ (kba2DEfficiency P ≤ (1 : ℝ) / 2) :=
  (kba2DEfficiency_gt_half_and_le_one hP).1.not_ge

/-- Concrete `P = 4` counterexample to the finite-`P` `≤ 50%` bound (`4 / 7 > 1 / 2`). -/
theorem kba2DEfficiency_four_not_le_half : ¬ (kba2DEfficiency 4 ≤ (1 : ℝ) / 2) :=
  kba2DEfficiency_not_le_half (by decide)

/-- As `P → ∞`, the 2D KBA parallel efficiency converges to `1 / 2` (50%). -/
theorem tendsto_kba2DEfficiency_atTop :
    Filter.Tendsto kba2DEfficiency Filter.atTop (nhds ((1 : ℝ) / 2)) := by
  refine Filter.Tendsto.congr'
    (Filter.eventually_atTop.mpr ⟨1, fun _ hP ↦ (kba2DEfficiency_eq_one_half_add hP).symm⟩) ?_
  have hsub : Filter.Tendsto (fun P : ℕ ↦ 2 * (P : ℝ) - 1) Filter.atTop Filter.atTop := by
    simpa [sub_eq_add_neg] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ)))
  have hden : Filter.Tendsto (fun P : ℕ ↦ 2 * (2 * (P : ℝ) - 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (r := (2 : ℝ)) (by norm_num) hsub
  have hrec : Filter.Tendsto (fun P : ℕ ↦ (1 : ℝ) / (2 * (2 * (P : ℝ) - 1))) Filter.atTop
      (nhds 0) := tendsto_const_nhds.div_atTop hden
  simpa using tendsto_const_nhds.add hrec

end KBAParallelEfficiency

/-! ### 6. Concrete benchmark and non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for `advectionOp` on `[0, 1] × [0, 1]` with `v = (1, 1)`. -/
theorem advection_zero_witness :
    let v : Fin 2 → ℝ := ![1, 1]
    let u : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    DifferentiableOn ℝ u (advectionDomain 1 1) ∧
      (∀ x ∈ advectionDomain 1 1, advectionOp v u x = 0) ∧
      (∀ x ∈ inflowBoundary 1 1 v, u x = 0) ∧ (∀ x ∈ advectionDomain 1 1, u x = 0) :=
  ⟨differentiableOn_const 0, fun _ _ ↦ by simp [advectionOp_apply], fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Non-first-quadrant continuous PDE witness at `v = (-1, 2)`. -/
theorem advection_nonFirstQuadrant_witness :
    let v : Fin 2 → ℝ := ![-1, 2]
    inflowBoundary 1 1 v = inflowRightBoundary 1 1 ∪ inflowBottomBoundary 1 1 ∧
      characteristicExitTime 1 1 v ![1 / 2, 1 / 2] = 1 / 4 ∧
      (![1 / 2, 1 / 2] - characteristicExitTime 1 1 v ![1 / 2, 1 / 2] • v) ∈ inflowBoundary 1 1 v ∧
      (∀ u₁ u₂ : (Fin 2 → ℝ) → ℝ, DifferentiableOn ℝ u₁ (advectionDomain 1 1) →
        DifferentiableOn ℝ u₂ (advectionDomain 1 1) →
        (∀ y ∈ advectionDomain 1 1, advectionOp v u₁ y = advectionOp v u₂ y) →
        (∀ y ∈ inflowBoundary 1 1 v, u₁ y = u₂ y) →
        ∀ x ∈ advectionDomain 1 1, u₁ x = u₂ x) := by
  intro v
  have hv0 : v 0 < 0 := by norm_num [v]
  have hv1 : 0 < v 1 := by norm_num [v]
  have hv_ne : v ≠ 0 := fun h0 ↦ hv0.ne (congrFun h0 0)
  refine ⟨inflowBoundary_eq_union_of_neg_pos hv0 hv1, by norm_num [characteristicExitTime_def, v],
    characteristicExit_mem_inflowBoundary hv_ne (mem_advectionDomain_iff.mpr ⟨by norm_num,
      by norm_num⟩), fun u₁ u₂ hu₁ hu₂ hpde hbc ↦
      advection_uniqueness zero_lt_one zero_lt_one hv_ne hu₁ hu₂ hpde hbc⟩

/-- Grid-aligned continuous PDE witness at `v = (1, 0)`. -/
theorem advection_gridAligned_witness :
    let v : Fin 2 → ℝ := ![1, 0]
    inflowBoundary 1 1 v = inflowLeftBoundary 1 1 ∧
      characteristicExitTime 1 1 v ![1 / 2, 0] = 1 / 2 ∧
      (![1 / 2, 0] - characteristicExitTime 1 1 v ![1 / 2, 0] • v) ∈ inflowBoundary 1 1 v ∧
      (∀ u₁ u₂ : (Fin 2 → ℝ) → ℝ, DifferentiableOn ℝ u₁ (advectionDomain 1 1) →
        DifferentiableOn ℝ u₂ (advectionDomain 1 1) →
        (∀ y ∈ advectionDomain 1 1, advectionOp v u₁ y = advectionOp v u₂ y) →
        (∀ y ∈ inflowBoundary 1 1 v, u₁ y = u₂ y) →
        ∀ x ∈ advectionDomain 1 1, u₁ x = u₂ x) := by
  intro v; have hv0 : 0 < v 0 := by norm_num [v]
  have hv_ne : v ≠ 0 := fun h0 ↦ hv0.ne' (congrFun h0 0)
  refine ⟨inflowBoundary_eq_left_of_pos_zero hv0 rfl, by norm_num [characteristicExitTime_def, v],
    characteristicExit_mem_inflowBoundary hv_ne (mem_advectionDomain_iff.mpr ⟨by norm_num,
      by norm_num⟩), fun u₁ u₂ hu₁ hu₂ hpde hbc ↦
      advection_uniqueness zero_lt_one zero_lt_one hv_ne hu₁ hu₂ hpde hbc⟩

/-- Non-tautology characteristic-coordinate witness for `advectionOp`. -/
theorem advectionOp_characteristic_coord_witness :
    let v : Fin 2 → ℝ := ![Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)]
    let u : (Fin 2 → ℝ) → ℝ := fun x ↦ v 1 * x 0 - v 0 * x 1
    (∀ x ∈ advectionDomain 1 1, advectionOp v u x = 0) ∧
      (![1, 0] : Fin 2 → ℝ) ∈ advectionDomain 1 1 ∧ u ![1, 0] ≠ 0 := by
  intro v u
  have hu (x : Fin 2 → ℝ) : HasFDerivAt u
      (v 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
       v 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.const_smul
      (v 1)).sub ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
        1).hasFDerivAt.const_smul (v 0))
  refine ⟨fun x _ ↦ ?_, mem_advectionDomain_iff.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
  · rw [advectionOp_apply, (hu x).fderiv]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  · dsimp [u, v]; rw [mul_one, mul_zero, sub_zero, Real.sin_pi_div_four]; positivity

/-- Non-tautology witness showing `advectionOp` does not vanish identically. -/
theorem advectionOp_coord_zero_witness (x : Fin 2 → ℝ) :
    advectionOp ![1, 1] (fun z : Fin 2 → ℝ ↦ z 0) x = 1 := by
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  rw [advectionOp_apply, h0.fderiv]; simp

/-- Concrete `3 × 3` grid benchmark witness for `v = (cos(π/4), sin(π/4))` with `h = 1 / 3`. -/
theorem upwindFD_piDivFour_witness :
    let vx := Real.cos (Real.pi / 4); let vy := Real.sin (Real.pi / 4)
    let A := upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy
    A.IsLowerTriangular ∧
      A ∈ Matrix.sparsitySubmodule ℝ (Matrix.lowerTriangularSparsity (Fin 3 ×ₗ Fin 3)) ∧
      A.IsRowDiagDominant ∧ ¬ A.IsStrictlyRowDiagDominant ∧ IsUnit A ∧
      A.det = (3 * Real.sqrt 2) ^ 9 ∧ A.strictUpperNegPart = 0 ∧ A.gaussSeidelMatrix = 0 ∧
      Matrix.diagonal (fun _ ↦ (vx / (1 / 3) + vy / (1 / 3))⁻¹) * A =
        upwindFDNormalized 3 3 (1 / 2) (1 / 2) ∧
      ∀ b x₀ : (Fin 3 ×ₗ Fin 3) → ℝ,
        let x₁ := Matrix.splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b x₀
        x₁ = A⁻¹ *ᵥ b ∧ A *ᵥ x₁ = b := by
  intro vx vy A
  have hvx_eq : vx = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hvy_eq : vy = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hvx : 0 < vx := by rw [hvx_eq]; positivity
  have hvy : 0 < vy := by rw [hvy_eq]; positivity
  have hh : (0 : ℝ) < 1 / 3 := by norm_num
  have hd_eq : vx / (1 / 3) + vy / (1 / 3) = 3 * Real.sqrt 2 := by rw [hvx_eq, hvy_eq]; ring
  have hd_ne : vx / (1 / 3) + vy / (1 / 3) ≠ 0 := by rw [hd_eq]; positivity
  have hsq : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨upwindFDMatrix_isLowerTriangular 3 3 (1 / 3) (1 / 3) vx vy,
    upwindFDMatrix_mem_lowerTriangularSparsity 3 3 (1 / 3) (1 / 3) vx vy,
    upwindFDMatrix_isRowDiagDominant 3 3 hh hh hvx.le hvy.le,
    upwindFDMatrix_not_isStrictlyRowDiagDominant (by decide) (by decide) hh hh hvx.le hvy.le,
    upwindFDMatrix_isUnit 3 3 hh hh hvx.le hvy.le (add_pos hvx hvy),
    by rw [upwindFDMatrix_det, hd_eq], upwindFDMatrix_strictUpperNegPart 3 3 (1 / 3) (1 / 3) vx vy,
    upwindFDMatrix_gaussSeidelMatrix 3 3 (1 / 3) (1 / 3) vx vy, ?_, fun b x₀ ↦
      ⟨upwindFDMatrix_gaussSeidel_one_sweep_exact 3 3 (1 / 3) (1 / 3) vx vy b x₀,
        (upwindFDMatrix_mulVec_gaussSeidel_one_sweep 3 3 hh hh hvx.le hvy.le
          (add_pos hvx hvy) b x₀).1⟩⟩
  simpa only [show (vx / (1 / 3)) / (vx / (1 / 3) + vy / (1 / 3)) = 1 / 2 by
      rw [hd_eq, hvx_eq]; field_simp,
    show (vy / (1 / 3)) / (vx / (1 / 3) + vy / (1 / 3)) = 1 / 2 by
      rw [hd_eq, hvy_eq]; field_simp] using (diagonal_inv_mul_upwindFDMatrix 3 3 hd_ne).1

/-- Concrete `3 × 3` uneliminated-BC upwind witness at `v = (cos(π/4), sin(π/4))`. -/
theorem upwindFDUnelim_piDivFour_witness :
    let vx := Real.cos (Real.pi / 4); let vy := Real.sin (Real.pi / 4)
    let U := upwindFDMatrixUnelim 3 3 (1 / 3) (1 / 3) vx vy
    U.IsLowerTriangular ∧ U.IsRowDiagDominant ∧ ¬ U.IsStrictlyRowDiagDominant ∧ IsUnit U ∧
      U.det = (3 * Real.sqrt 2) ^ 4 ∧ U.strictUpperNegPart = 0 ∧
      U.submatrix
          (fun p : Fin 2 ×ₗ Fin 2 ↦
            toLex (⟨((ofLex p).1 : ℕ) + 1, by omega⟩, ⟨((ofLex p).2 : ℕ) + 1, by omega⟩))
          (fun q : Fin 2 ×ₗ Fin 2 ↦
            toLex (⟨((ofLex q).1 : ℕ) + 1, by omega⟩, ⟨((ofLex q).2 : ℕ) + 1, by omega⟩)) =
        upwindFDMatrix 2 2 (1 / 3) (1 / 3) vx vy ∧
      ∀ b x₀ : (Fin 3 ×ₗ Fin 3) → ℝ,
        Matrix.splittingStep (U.diagPart - U.strictLowerNegPart) U.strictUpperNegPart b x₀ =
          U⁻¹ *ᵥ b := by
  intro vx vy U
  have hvx_eq : vx = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hvy_eq : vy = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hvx : 0 < vx := by rw [hvx_eq]; positivity
  have hvy : 0 < vy := by rw [hvy_eq]; positivity
  have hh : (0 : ℝ) < 1 / 3 := by norm_num
  have hd_eq : vx / (1 / 3) + vy / (1 / 3) = 3 * Real.sqrt 2 := by rw [hvx_eq, hvy_eq]; ring
  refine ⟨upwindFDMatrixUnelim_isLowerTriangular 3 3 (1 / 3) (1 / 3) vx vy,
    upwindFDMatrixUnelim_isRowDiagDominant 3 3 hh hh hvx.le hvy.le,
    upwindFDMatrixUnelim_not_isStrictlyRowDiagDominant (by decide) (by decide) hh hh hvx.le hvy.le,
    upwindFDMatrixUnelim_isUnit 3 3 hh hh hvx.le hvy.le (add_pos hvx hvy),
    by rw [upwindFDMatrixUnelim_det_of_pos 3 3 (1 / 3) (1 / 3) hvx hvy, hd_eq],
    upwindFDMatrixUnelim_strictUpperNegPart 3 3 (1 / 3) (1 / 3) vx vy,
    upwindFDMatrixUnelim_interior_submatrix 3 3 (1 / 3) (1 / 3) vx vy,
    fun b x₀ ↦ upwindFDMatrixUnelim_gaussSeidel_one_sweep_exact 3 3 (1 / 3) (1 / 3) vx vy b x₀⟩

/-- Concrete `3 × 3` grid benchmark witness for `v = (√(2/3), √(1/3))` with `h = 1 / 3`. -/
theorem upwindFD_sqrtTwoThirds_witness :
    let vx := Real.sqrt (2 / 3); let vy := Real.sqrt (1 / 3)
    let B := upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy
    B.IsLowerTriangular ∧ B.IsRowDiagDominant ∧ ¬ B.IsStrictlyRowDiagDominant ∧ IsUnit B ∧
      B.strictUpperNegPart = 0 ∧ B.gaussSeidelMatrix = 0 ∧
      ∀ b x₀ : (Fin 3 ×ₗ Fin 3) → ℝ,
        let x₁ := Matrix.splittingStep (B.diagPart - B.strictLowerNegPart) B.strictUpperNegPart b x₀
        x₁ = B⁻¹ *ᵥ b ∧ B *ᵥ x₁ = b := by
  intro vx vy B
  have hvx : 0 < vx := Real.sqrt_pos.mpr (by norm_num)
  have hvy : 0 < vy := Real.sqrt_pos.mpr (by norm_num)
  have hh : (0 : ℝ) < 1 / 3 := by norm_num
  exact ⟨upwindFDMatrix_isLowerTriangular 3 3 (1 / 3) (1 / 3) vx vy,
    upwindFDMatrix_isRowDiagDominant 3 3 hh hh hvx.le hvy.le,
    upwindFDMatrix_not_isStrictlyRowDiagDominant (by decide) (by decide) hh hh hvx.le hvy.le,
    upwindFDMatrix_isUnit 3 3 hh hh hvx.le hvy.le (add_pos hvx hvy),
    upwindFDMatrix_strictUpperNegPart 3 3 (1 / 3) (1 / 3) vx vy,
    upwindFDMatrix_gaussSeidelMatrix 3 3 (1 / 3) (1 / 3) vx vy, fun b x₀ ↦
      ⟨upwindFDMatrix_gaussSeidel_one_sweep_exact 3 3 (1 / 3) (1 / 3) vx vy b x₀,
        (upwindFDMatrix_mulVec_gaussSeidel_one_sweep 3 3 hh hh hvx.le hvy.le
          (add_pos hvx hvy) b x₀).1⟩⟩

/-- Concrete `3 × 3` grid-aligned decoupling witness at `v = (1, 0)`. -/
theorem upwindFD_gridAligned_witness (j : Fin 3) :
    let C := upwindFDMatrix 3 3 (1 / 3) (1 / 3) 1 0
    let S := C.submatrix (fun i ↦ toLex (i, j)) (fun i' ↦ toLex (i', j))
    C ∈ Matrix.sparsitySubmodule ℝ
        (Matrix.blockDiagSparsity fun p : Fin 3 ×ₗ Fin 3 ↦ (ofLex p).2) ∧
      S.IsLowerBidiagonal ∧ S.IsTridiagonal ∧ S.det = 27 ∧ IsUnit S := by
  intro C S
  have hS_eq : S = Matrix.lowerBidiag (fun _ : Fin 3 ↦ (3 : ℝ)) (fun _ : Fin 2 ↦ (-3 : ℝ)) := by
    simpa [C, S, show (1 : ℝ) / (1 / 3) = 3 by norm_num] using
      upwindFDMatrix_vy_zero_slice_eq_lowerBidiag 3 3 (1 / 3) (1 / 3) 1 j
  refine ⟨upwindFDMatrix_vy_zero_mem_blockDiagSparsity 3 3 (1 / 3) (1 / 3) 1,
    upwindFDMatrix_vy_zero_slice_isLowerBidiagonal 3 3 (1 / 3) (1 / 3) 1 j,
    upwindFDMatrix_vy_zero_slice_isTridiagonal 3 3 (1 / 3) (1 / 3) 1 j,
    by rw [hS_eq, Matrix.det_lowerBidiag]; norm_num,
    by rw [hS_eq, Matrix.isUnit_lowerBidiag_iff]; intro _; norm_num⟩

/-- Concrete `P = 4` witness for 2D KBA parallel efficiency. -/
theorem kba_four_ranks_witness :
    kbaTotalActiveWork 4 = 16 ∧ kbaTotalRankStages 4 = 28 ∧ kba2DEfficiency 4 = 4 / 7 ∧
      kbaActiveRanks 4 3 = 4 ∧ (∀ s, kbaActiveRanks 4 s = 4 ↔ s = 3) ∧
      kba2DEfficiency 4 ≤ (1 : ℝ) / 2 + 1 / 14 := by
  refine ⟨rfl, rfl, by rw [kba2DEfficiency_def]; norm_num,
    (kbaActiveRanks_eq_self_iff (P := 4) (s := 3) (by decide)).mpr rfl,
    fun s ↦ kbaActiveRanks_eq_self_iff (P := 4) (s := s) (by decide), ?_⟩
  have h := kba2DEfficiency_le (P := 4) (by decide); norm_num at h ⊢; linarith

end NonVacuityWitnesses

end Papers.arxiv_2508_17517
