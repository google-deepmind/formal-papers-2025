module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Garner, Amir Mirzendehdel, "Automatic
   Ply Partitioning for Laminar Composite Process Planning", arXiv:2502.04586 (v1),
   https://arxiv.org/abs/2502.04586v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04586.SeamGeometry
public import Papers.arxiv_2502_04586.Optimization
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact

/-!
# Manufacturing Cost Formulation, Trim-Loss Identities, and Spool-Width Optimization

This module formalizes the manufacturing cost model, rectangular sub-ply overlap and trim-loss
decomposition, continuous seam-count surrogate, reduced manufacturing cost objective, fixed-spool
equivalence with seam coverage maximization, joint quadratic structure in `(x, ws)` and in the
spool width `ws`, strict convexity in `ws`, joint non-convexity/indefiniteness in `(x, ws)`,
unique compact attainment in `ws`, joint compact polyhedral QP attainment in `(x, ws)`, and
closed-form stationary point from Garner and Mirzendehdel (`arXiv:2502.04586v1`), proved under
standard Lean axioms.

## Main declarations

* **Manufacturing cost and material decomposition**: `manufacturingCost`, `materialUnitCost`,
  `materialUnitCost_strictMono`, `totalMaterialArea`, `approxOverlapArea`.
* **Rectangular sub-ply trim-loss and excess-material identities**: `subPlyOverlapRectArea`,
  `subPlyTrimWasteRectArea`, `subPlyExcessRectArea`,
  `subPlyOverlapRectArea_add_subPlyTrimWasteRectArea`, `subPlyTrimWasteRectArea_nonneg`,
  `subPlyOverlapRectArea_le_subPlyExcessRectArea`, `subPlyTrimWasteRectArea_eq_zero_iff`,
  `rectExcessMaterialArea`, `rectExcessMaterialArea_eq_sum`,
  `rectExcessMaterialArea_eq_sum_of_zero`, `paperPrintedTrimLoss`, `paperPrintedTrimLoss_one`,
  `paperPrintedTrimLoss_eq_sum`, `paperPrintedTrimLoss_neg_counterexample`.
* **Reduced cost, printed discrepancy, and fixed-spool equivalence**: `seamCostSurrogate`,
  `seamCostSurrogate_eq_sum_sub`, `seamCostSurrogate_nonneg`, `reducedManufacturingCost`,
  `reducedManufacturingCost_nonneg`, `paperPrintedReducedCost`,
  `paperPrintedReducedCost_eq_reducedManufacturingCost`,
  `paperPrintedReducedCost_discrepancy_cSeam`, `paperPrintedReducedCost_discrepancy_hSp`,
  `reducedManufacturingCost_eq_affine_of_zero`, `reducedManufacturingCost_le_iff_neg_sum_le`.
* **Quadratic optimization in spool width `ws`**: `costQuadCoeff₂`, `costQuadCoeff₂_def`,
  `costQuadCoeff₁`, `costQuadCoeff₁_def`, `costQuadCoeff₁_of_zero`, `costQuadCoeff₀`,
  `costQuadCoeff₀_def`, `costQuadCoeff₀_of_zero`, `reducedManufacturingCost_eq_quadratic`,
  `costQuadCoeff₂_pos`, `strictConvexOn_reducedManufacturingCost`,
  `reducedManufacturingCost_eq_vertex_form`, `isLeast_range_reducedManufacturingCost_stationary`,
  `hasDerivAt_reducedManufacturingCost`, `hasDerivAt_reducedManufacturingCost_stationary`,
  `existsUnique_isLeast_reducedManufacturingCost_Icc`,
  `isLeast_reducedManufacturingCost_Icc_clamped`, `stationary_le_half_wsMin_of_feasible`,
  `benchmark_fig14_interior_stationary`, `benchmark_fig14_feasible_wing_bundle`.
* **Joint `(x, ws)` polyhedral QP decomposition, attainment, and indefiniteness**:
  `jointPolyhedralFeasibleSet`, `jointBranchSubdomain`,
  `iUnion_jointBranchSubdomain_eq_jointPolyhedralFeasibleSet`, `isClosed_jointBranchSubdomain`,
  `convex_jointBranchSubdomain`, `isCompact_jointPolyhedralFeasibleSet`,
  `isCompact_jointBranchSubdomain`, `exists_isLeast_reducedManufacturingCost_joint_on_branch`,
  `exists_branch_isLeast_reducedManufacturingCost_joint`,
  `not_convexOn_reducedManufacturingCost_joint`,
  `not_convexOn_reducedManufacturingCost_joint_feasible_witness`.

## Source correspondence

* `method.tex` (`arXiv:2502.04586v1`):
  - Lines 225–234 (Eq. (14)): linear manufacturing cost model
    $C := A_{\mathrm{mat}} \hat{c}_{\mathrm{mat}} + n_{\mathrm{seam}} \hat{c}_{\mathrm{seam}}$,
    linear spool-width dependence of $\hat{c}_{\mathrm{mat}}$, material decomposition
    $A_{\mathrm{mat}} = A_d + A_l + A_{\mathrm{trim}}$, and linear overlap-area approximation.
  - Lines 234–246 (Eq. (15)): rectangular sub-ply trim loss and overlap-width cancellation.
  - Lines 247–258 (Eq. (16)): continuous seam-count surrogate,
    reduced manufacturing cost, fixed-spool equivalence with Eq. (12), and quadratic optimization
    over `(x, ws)` with $w_s \in [w_s^{\min}, w_s^{\max}]$.
* `results.tex` (`arXiv:2502.04586v1`):
  - Lines 60–70 (Fig. 14): parameters $\hat{a} = 5.0$, $\hat{b} = 1.0$,
    $\hat{c}_{\mathrm{seam}} = 0.01$.

## Formalization Notes

* **Unparenthesized trim-loss summand (`method.tex:244`, Eq. (15) in `arXiv:2502.04586v1`)**:
  Eq. (15) omits parentheses around $w_s - (x_{i+1}^j - x_i^j)$. Under standard precedence
  (`paperPrintedTrimLoss`), it agrees with `rectExcessMaterialArea` when $\bar{h}_{sp} = 1$, but
  for $\bar{h}_{sp} = 2$ on a feasible configuration ($w_s = 1$, $w_l = 1/10$, $w_{\min} = 1/5$,
  $x_0^0 = 0$, $x_1^0 = 3/5$) it yields $-1/5 < 0$ (`paperPrintedTrimLoss_neg_counterexample`),
  whereas the parenthesized excess area is $4/5 > 0$.
* **Unparenthesized seam-cost term (`method.tex:253–255`, Eq. (16) in `arXiv:2502.04586v1`)**:
  Eq. (16) also omits parentheses around $w_s \cdot (n^j - 1) - x_n^j$. Under literal precedence
  (`paperPrintedReducedCost`), agreement with `reducedManufacturingCost` requires both
  $\bar{h}_{sp} = 1$ and $\hat{c}_{\mathrm{seam}} = 1$; at $\hat{c}_{\mathrm{seam}} = 0.01$
  (`results.tex:68`), they differ (`paperPrintedReducedCost_discrepancy_cSeam`).
* **Joint indefiniteness in `(x, ws)` (`method.tex:250–257`, Eq. (16))**: Because Eq. (16)
  contains the bilinear cross-term $-\bar{h}_{sp}\hat{a}_{\mathrm{mat}} w_s \sum_j x_{n^j}^j$,
  the objective is strictly convex in `ws` for fixed `x` and affine in `x` for fixed `ws`,
  but not jointly convex in `(x, ws)` even on a single convex `jointBranchSubdomain`
  (`not_convexOn_reducedManufacturingCost_joint_feasible_witness`); nevertheless, compactness of
  `jointPolyhedralFeasibleSet` guarantees global and per-branch QP attainment
  (`exists_branch_isLeast_reducedManufacturingCost_joint`).
-/

public section

namespace Papers.arxiv_2502_04586

open Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Section 1: General Manufacturing Cost and Material Decomposition -/

/-- Total manufacturing cost `aMat * cMat + nSeam * cSeam` combining material and seam costs. -/
def manufacturingCost (aMat cMat nSeam cSeam : ℝ) : ℝ := aMat * cMat + nSeam * cSeam
/-- Definitional expansion of `manufacturingCost`. -/
theorem manufacturingCost_def (aMat cMat nSeam cSeam : ℝ) :
    manufacturingCost aMat cMat nSeam cSeam = aMat * cMat + nSeam * cSeam := by rfl
/-- Evaluation of `manufacturingCost`. -/
@[simp, grind =] theorem manufacturingCost_apply (aMat cMat nSeam cSeam : ℝ) :
    manufacturingCost aMat cMat nSeam cSeam = aMat * cMat + nSeam * cSeam := by rfl

/-- `manufacturingCost` is monotone in `aMat` and `nSeam` when unit costs are nonnegative. -/
theorem manufacturingCost_mono {aMat₁ aMat₂ cMat nSeam₁ nSeam₂ cSeam : ℝ}
    (hcMat : 0 ≤ cMat) (hcSeam : 0 ≤ cSeam) (ha : aMat₁ ≤ aMat₂) (hn : nSeam₁ ≤ nSeam₂) :
    manufacturingCost aMat₁ cMat nSeam₁ cSeam ≤ manufacturingCost aMat₂ cMat nSeam₂ cSeam := by
  rw [manufacturingCost_def, manufacturingCost_def]; gcongr

/-- Linear material unit cost `aHat * ws + bHat` as a function of spool width `ws`. -/
def materialUnitCost (aHat bHat ws : ℝ) : ℝ := aHat * ws + bHat
/-- Definitional expansion of `materialUnitCost`. -/
theorem materialUnitCost_def (aHat bHat ws : ℝ) :
    materialUnitCost aHat bHat ws = aHat * ws + bHat := by rfl
/-- Evaluation of `materialUnitCost`. -/
@[simp, grind =] theorem materialUnitCost_apply (aHat bHat ws : ℝ) :
    materialUnitCost aHat bHat ws = aHat * ws + bHat := by rfl

/-- `materialUnitCost aHat bHat` is strictly increasing in spool width when `0 < aHat`. -/
theorem materialUnitCost_strictMono {aHat : ℝ} (ha : 0 < aHat) (bHat : ℝ) :
    StrictMono (materialUnitCost aHat bHat) := fun _ _ hws ↦ by
  rw [materialUnitCost_def, materialUnitCost_def]; linarith [mul_lt_mul_of_pos_left hws ha]

/-- `materialUnitCost aHat bHat` is monotone in spool width when `0 ≤ aHat`. -/
theorem materialUnitCost_mono {aHat : ℝ} (ha : 0 ≤ aHat) (bHat : ℝ) :
    Monotone (materialUnitCost aHat bHat) := fun _ _ _ ↦ by
  rw [materialUnitCost_def, materialUnitCost_def]; gcongr

/-- Order equivalence for `materialUnitCost aHat bHat` when `0 < aHat`. -/
theorem materialUnitCost_le_iff {aHat : ℝ} (ha : 0 < aHat) (bHat ws₁ ws₂ : ℝ) :
    materialUnitCost aHat bHat ws₁ ≤ materialUnitCost aHat bHat ws₂ ↔ ws₁ ≤ ws₂ :=
  (materialUnitCost_strictMono ha bHat).le_iff_le

/-- Total consumed material area `aDesign + aOverlap + aTrim`. -/
def totalMaterialArea (aDesign aOverlap aTrim : ℝ) : ℝ := aDesign + aOverlap + aTrim
/-- Definitional expansion of `totalMaterialArea`. -/
theorem totalMaterialArea_def (aDesign aOverlap aTrim : ℝ) :
    totalMaterialArea aDesign aOverlap aTrim = aDesign + aOverlap + aTrim := by rfl
/-- Evaluation of `totalMaterialArea`. -/
@[simp, grind =] theorem totalMaterialArea_apply (aDesign aOverlap aTrim : ℝ) :
    totalMaterialArea aDesign aOverlap aTrim = aDesign + aOverlap + aTrim := by rfl

/-- Manufacturing cost under the additive material area decomposition. -/
theorem manufacturingCost_totalMaterialArea (aDesign aOverlap aTrim cMat nSeam cSeam : ℝ) :
    manufacturingCost (totalMaterialArea aDesign aOverlap aTrim) cMat nSeam cSeam =
      (aDesign + aOverlap + aTrim) * cMat + nSeam * cSeam := by
  rw [manufacturingCost_def, totalMaterialArea_def]

/-- Linear rectangular overlap-area approximation `k * (wl * hLap)` for `k` overlaps. -/
def approxOverlapArea (k wl hLap : ℝ) : ℝ := k * (wl * hLap)
/-- Definitional expansion of `approxOverlapArea`. -/
theorem approxOverlapArea_def (k wl hLap : ℝ) : approxOverlapArea k wl hLap = k * (wl * hLap) := by
  rfl
/-- Evaluation of `approxOverlapArea`. -/
@[simp, grind =] theorem approxOverlapArea_apply (k wl hLap : ℝ) :
    approxOverlapArea k wl hLap = k * (wl * hLap) := by rfl

/-- Additivity of `approxOverlapArea` in the overlap count. -/
theorem approxOverlapArea_add (k₁ k₂ wl hLap : ℝ) :
    approxOverlapArea (k₁ + k₂) wl hLap =
      approxOverlapArea k₁ wl hLap + approxOverlapArea k₂ wl hLap := by
  rw [approxOverlapArea_def, approxOverlapArea_def, approxOverlapArea_def]; ring

/-! ### Section 2: Rectangular Sub-Ply Trim Loss, Excess Material, and Telescoping -/

/-- Rectangular overlap area `wl * hSp` contributed per sub-ply of length `hSp` and overlap `wl`. -/
def subPlyOverlapRectArea (wl hSp : ℝ) : ℝ := wl * hSp
/-- Definitional expansion of `subPlyOverlapRectArea`. -/
theorem subPlyOverlapRectArea_def (wl hSp : ℝ) : subPlyOverlapRectArea wl hSp = wl * hSp := by rfl
/-- Evaluation of `subPlyOverlapRectArea`. -/
@[simp, grind =] theorem subPlyOverlapRectArea_apply (wl hSp : ℝ) :
    subPlyOverlapRectArea wl hSp = wl * hSp := by rfl

/-- Rectangular trim-waste area `(ws - subPlyWidth xLeft xRight wl) * hSp` above a sub-ply. -/
def subPlyTrimWasteRectArea (xLeft xRight wl ws hSp : ℝ) : ℝ :=
  (ws - subPlyWidth xLeft xRight wl) * hSp
/-- Definitional expansion of `subPlyTrimWasteRectArea`. -/
theorem subPlyTrimWasteRectArea_def (xLeft xRight wl ws hSp : ℝ) :
    subPlyTrimWasteRectArea xLeft xRight wl ws hSp = (ws - subPlyWidth xLeft xRight wl) * hSp := by
  rfl
/-- Evaluation of `subPlyTrimWasteRectArea` expanded in coordinates. -/
@[simp, grind =] theorem subPlyTrimWasteRectArea_apply (xLeft xRight wl ws hSp : ℝ) :
    subPlyTrimWasteRectArea xLeft xRight wl ws hSp = (ws - (xRight - xLeft + wl)) * hSp := by
  rw [subPlyTrimWasteRectArea_def, subPlyWidth_apply]

/-- Rectangular excess material area `(ws - (xRight - xLeft)) * hSp` for span `xRight - xLeft`.
-/
def subPlyExcessRectArea (xLeft xRight ws hSp : ℝ) : ℝ := (ws - (xRight - xLeft)) * hSp
/-- Definitional expansion of `subPlyExcessRectArea`. -/
theorem subPlyExcessRectArea_def (xLeft xRight ws hSp : ℝ) :
    subPlyExcessRectArea xLeft xRight ws hSp = (ws - (xRight - xLeft)) * hSp := by rfl
/-- Evaluation of `subPlyExcessRectArea`. -/
@[simp, grind =] theorem subPlyExcessRectArea_apply (xLeft xRight ws hSp : ℝ) :
    subPlyExcessRectArea xLeft xRight ws hSp = (ws - (xRight - xLeft)) * hSp := by rfl

/-- Exact overlap-width cancellation: rectangular overlap area plus trim-waste area equals
rectangular excess material area. -/
theorem subPlyOverlapRectArea_add_subPlyTrimWasteRectArea (xLeft xRight wl ws hSp : ℝ) :
    subPlyOverlapRectArea wl hSp + subPlyTrimWasteRectArea xLeft xRight wl ws hSp =
      subPlyExcessRectArea xLeft xRight ws hSp := by
  rw [subPlyOverlapRectArea_def, subPlyTrimWasteRectArea_def, subPlyExcessRectArea_def,
    subPlyWidth_def]; ring

/-- Nonnegativity of rectangular trim waste under `subPlyWidth ≤ ws` and `0 ≤ hSp`. -/
theorem subPlyTrimWasteRectArea_nonneg {xLeft xRight wl ws hSp : ℝ}
    (hws : subPlyWidth xLeft xRight wl ≤ ws) (hh : 0 ≤ hSp) :
    0 ≤ subPlyTrimWasteRectArea xLeft xRight wl ws hSp := by
  rw [subPlyTrimWasteRectArea_def]; exact mul_nonneg (sub_nonneg.mpr hws) hh

/-- Under `subPlyWidth ≤ ws` and `0 ≤ hSp`, rectangular excess material area is at least `wl * hSp`.
-/
theorem subPlyOverlapRectArea_le_subPlyExcessRectArea {xLeft xRight wl ws hSp : ℝ}
    (hws : subPlyWidth xLeft xRight wl ≤ ws) (hh : 0 ≤ hSp) :
    subPlyOverlapRectArea wl hSp ≤ subPlyExcessRectArea xLeft xRight ws hSp := by
  have hwaste := subPlyTrimWasteRectArea_nonneg hws hh
  linarith [subPlyOverlapRectArea_add_subPlyTrimWasteRectArea xLeft xRight wl ws hSp]

/-- Under `subPlyWidth ≤ ws`, `0 ≤ hSp`, and `0 ≤ wl`, rectangular excess area is nonnegative. -/
theorem subPlyExcessRectArea_nonneg {xLeft xRight wl ws hSp : ℝ}
    (hws : subPlyWidth xLeft xRight wl ≤ ws) (hh : 0 ≤ hSp) (hwl : 0 ≤ wl) :
    0 ≤ subPlyExcessRectArea xLeft xRight ws hSp :=
  (show (0 : ℝ) ≤ subPlyOverlapRectArea wl hSp by rw [subPlyOverlapRectArea_def]; positivity).trans
    (subPlyOverlapRectArea_le_subPlyExcessRectArea hws hh)

/-- Rectangular trim waste vanishes iff the sub-ply fills the spool width or has zero length. -/
theorem subPlyTrimWasteRectArea_eq_zero_iff (xLeft xRight wl ws hSp : ℝ) :
    subPlyTrimWasteRectArea xLeft xRight wl ws hSp = 0 ↔
      subPlyWidth xLeft xRight wl = ws ∨ hSp = 0 := by
  rw [subPlyTrimWasteRectArea_def, mul_eq_zero, sub_eq_zero, eq_comm]

/-- Multi-ply rectangular excess material area summed over all plies and sub-plies. -/
def rectExcessMaterialArea {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws hSp : ℝ) : ℝ :=
  ∑ j : Fin m, ∑ i : Fin (numSeams j), (ws - (x j i.succ - x j i.castSucc)) * hSp
/-- Definitional expansion of `rectExcessMaterialArea`. -/
theorem rectExcessMaterialArea_def {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws hSp : ℝ) :
    rectExcessMaterialArea x ws hSp =
      ∑ j : Fin m, ∑ i : Fin (numSeams j), (ws - (x j i.succ - x j i.castSucc)) * hSp := by rfl
/-- Evaluation of `rectExcessMaterialArea`. -/
@[simp, grind =] theorem rectExcessMaterialArea_apply {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws hSp : ℝ) :
    rectExcessMaterialArea x ws hSp =
      ∑ j : Fin m, ∑ i : Fin (numSeams j), (ws - (x j i.succ - x j i.castSucc)) * hSp := by rfl

/-- Multi-ply overlap-plus-trim decomposition: total rectangular overlap area plus total
rectangular trim waste equals `rectExcessMaterialArea`. -/
theorem approxOverlapArea_add_sum_subPlyTrimWasteRectArea {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (wl ws hSp : ℝ) :
    approxOverlapArea (∑ j : Fin m, (numSeams j : ℝ)) wl hSp +
        ∑ j : Fin m, ∑ i : Fin (numSeams j),
          subPlyTrimWasteRectArea (x j i.castSucc) (x j i.succ) wl ws hSp =
      rectExcessMaterialArea x ws hSp := by
  rw [approxOverlapArea_def, Finset.sum_mul, rectExcessMaterialArea_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : (numSeams j : ℝ) * (wl * hSp) =
      ∑ _i : Fin (numSeams j), subPlyOverlapRectArea wl hSp := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, subPlyOverlapRectArea_def]
  rw [hconst, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← subPlyExcessRectArea_def]
  exact subPlyOverlapRectArea_add_subPlyTrimWasteRectArea (x j i.castSucc) (x j i.succ) wl ws hSp

private lemma sum_fin_succ_sub (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun j : Fin (k + 1) ↦ f j.castSucc)
    have hsum : ∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin k, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
    rw [hsum, ih', h0, hlast]; ring

/-- Telescoping identity for `rectExcessMaterialArea`. -/
theorem rectExcessMaterialArea_eq_sum {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws hSp : ℝ) :
    rectExcessMaterialArea x ws hSp =
      ∑ j : Fin m, ((numSeams j : ℝ) * ws - (x j (Fin.last (numSeams j)) - x j 0)) * hSp := by
  rw [rectExcessMaterialArea_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    sum_fin_succ_sub]

/-- Telescoping identity for `rectExcessMaterialArea` when each initial seam lies at origin `0`. -/
theorem rectExcessMaterialArea_eq_sum_of_zero {m : ℕ} {numSeams : Fin m → ℕ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} (hx0 : ∀ j : Fin m, x j 0 = 0) (ws hSp : ℝ) :
    rectExcessMaterialArea x ws hSp =
      ∑ j : Fin m, ((numSeams j : ℝ) * ws - x j (Fin.last (numSeams j))) * hSp := by
  rw [rectExcessMaterialArea_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hx0 j, sub_zero]

/-- Nonnegativity of `rectExcessMaterialArea` when `subPlyWidth ≤ ws`, `0 ≤ hSp`, `0 ≤ wl`. -/
theorem rectExcessMaterialArea_nonneg {m : ℕ} {numSeams : Fin m → ℕ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} {wl ws hSp : ℝ}
    (hws : ∀ j : Fin m, ∀ i : Fin (numSeams j),
      subPlyWidth (x j i.castSucc) (x j i.succ) wl ≤ ws)
    (hh : 0 ≤ hSp) (hwl : 0 ≤ wl) : 0 ≤ rectExcessMaterialArea x ws hSp := by
  rw [rectExcessMaterialArea_def]
  refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
  rw [← subPlyExcessRectArea_def]; exact subPlyExcessRectArea_nonneg (hws j i) hh hwl

/-- Literal unparenthesized rectangular trim-loss expression `ws - (x_{i+1}^j - x_i^j) * hSp`. -/
def paperPrintedTrimLoss {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws hSp : ℝ) : ℝ :=
  ∑ j : Fin m, ∑ i : Fin (numSeams j), (ws - (x j i.succ - x j i.castSucc) * hSp)
/-- Definitional expansion of `paperPrintedTrimLoss`. -/
theorem paperPrintedTrimLoss_def {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws hSp : ℝ) :
    paperPrintedTrimLoss x ws hSp =
      ∑ j : Fin m, ∑ i : Fin (numSeams j), (ws - (x j i.succ - x j i.castSucc) * hSp) := by rfl
/-- Evaluation of `paperPrintedTrimLoss`. -/
@[simp, grind =] theorem paperPrintedTrimLoss_apply {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws hSp : ℝ) :
    paperPrintedTrimLoss x ws hSp =
      ∑ j : Fin m, ∑ i : Fin (numSeams j), (ws - (x j i.succ - x j i.castSucc) * hSp) := by rfl

/-- When `hSp = 1`, `paperPrintedTrimLoss` agrees identically with `rectExcessMaterialArea`. -/
theorem paperPrintedTrimLoss_one {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) :
    paperPrintedTrimLoss x ws 1 = rectExcessMaterialArea x ws 1 := by
  rw [paperPrintedTrimLoss_def, rectExcessMaterialArea_def]; simp only [mul_one]

/-- Telescoping identity for `paperPrintedTrimLoss` showing that `hSp` multiplies only the span
`x j (Fin.last (numSeams j)) - x j 0` and not `(numSeams j : ℝ) * ws`. -/
theorem paperPrintedTrimLoss_eq_sum {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws hSp : ℝ) :
    paperPrintedTrimLoss x ws hSp =
      ∑ j : Fin m, ((numSeams j : ℝ) * ws - (x j (Fin.last (numSeams j)) - x j 0) * hSp) := by
  rw [paperPrintedTrimLoss_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, sum_fin_succ_sub]

/-- Explicit feasible 1-ply, 1-sub-ply counterexample showing that for `hSp = 2`, the literal
unparenthesized `paperPrintedTrimLoss` is strictly negative (`-1 / 5`) even though minimum width,
spool-width feasibility, positive trim waste, and positive excess area (`4 / 5`) all hold. -/
theorem paperPrintedTrimLoss_neg_counterexample :
    let numSeams : Fin 1 → ℕ := ![1]
    let ws : ℝ := 1; let wl : ℝ := 1 / 10; let wMin : ℝ := 1 / 5; let hSp : ℝ := 2
    let x : ∀ j : Fin 1, Fin (numSeams j + 1) → ℝ := fun _ i ↦ if i.val = 0 then 0 else 3 / 5
    wMin ≤ x 0 1 - x 0 0 ∧ subPlyWidth (x 0 0) (x 0 1) wl ≤ ws ∧
      0 < subPlyTrimWasteRectArea (x 0 0) (x 0 1) wl ws hSp ∧
      rectExcessMaterialArea x ws hSp = 4 / 5 ∧
      paperPrintedTrimLoss x ws hSp = -1 / 5 ∧ paperPrintedTrimLoss x ws hSp < 0 := by
  intro numSeams ws wl wMin hSp x
  have h1 : numSeams 0 = 1 := rfl
  have hx0 : x 0 0 = 0 := rfl; have hx1 : x 0 1 = 3 / 5 := rfl
  have hxlast : x 0 (Fin.last (numSeams 0)) = 3 / 5 := rfl
  have hsum1 : rectExcessMaterialArea x ws hSp = 4 / 5 := by
    rw [rectExcessMaterialArea_eq_sum, Fin.sum_univ_one, hx0, hxlast, h1]
    dsimp only [ws, hSp]; norm_num
  have hsum2 : paperPrintedTrimLoss x ws hSp = -1 / 5 := by
    rw [paperPrintedTrimLoss_eq_sum, Fin.sum_univ_one, hx0, hxlast, h1]
    dsimp only [ws, hSp]; norm_num
  rw [subPlyWidth_def, subPlyTrimWasteRectArea_def, subPlyWidth_def, hsum1, hsum2, hx0, hx1]
  dsimp only [ws, wl, wMin, hSp]; norm_num

/-! ### Section 3: Reduced Cost, Printed Discrepancy, and Fixed-Spool Equivalence -/

/-- Continuous seam-count surrogate `∑ j, (numSeams j * ws - x j (Fin.last (numSeams j)))`. -/
def seamCostSurrogate {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) : ℝ :=
  ∑ j : Fin m, ((numSeams j : ℝ) * ws - x j (Fin.last (numSeams j)))
/-- Definitional expansion of `seamCostSurrogate`. -/
theorem seamCostSurrogate_def {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) :
    seamCostSurrogate x ws =
      ∑ j : Fin m, ((numSeams j : ℝ) * ws - x j (Fin.last (numSeams j))) := by rfl
/-- Evaluation of `seamCostSurrogate`. -/
@[simp, grind =] theorem seamCostSurrogate_apply {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) :
    seamCostSurrogate x ws =
      ∑ j : Fin m, ((numSeams j : ℝ) * ws - x j (Fin.last (numSeams j))) := by rfl

/-- When each ply starts at `x j 0 = 0`, `seamCostSurrogate` telescopes into the double sum
`∑ j, ∑ i, (ws - (x j i.succ - x j i.castSucc))`. -/
theorem seamCostSurrogate_eq_sum_sub {m : ℕ} {numSeams : Fin m → ℕ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} (hx0 : ∀ j : Fin m, x j 0 = 0) (ws : ℝ) :
    seamCostSurrogate x ws =
      ∑ j : Fin m, ∑ i : Fin (numSeams j), (ws - (x j i.succ - x j i.castSucc)) := by
  rw [seamCostSurrogate_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sum_fin_succ_sub,
    hx0 j, sub_zero]

/-- Nonnegativity of `seamCostSurrogate` when `∀ j, x j 0 = 0` and each span is at most `ws`. -/
theorem seamCostSurrogate_nonneg {m : ℕ} {numSeams : Fin m → ℕ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} {ws : ℝ} (hx0 : ∀ j : Fin m, x j 0 = 0)
    (hstep : ∀ j : Fin m, ∀ i : Fin (numSeams j), x j i.succ - x j i.castSucc ≤ ws) :
    0 ≤ seamCostSurrogate x ws := by
  rw [seamCostSurrogate_eq_sum_sub hx0]
  exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hstep j i)

/-- Nonnegativity of `seamCostSurrogate` from `subPlyWidth ≤ ws` with `0 ≤ wl` and `x j 0 = 0`. -/
theorem seamCostSurrogate_nonneg_of_subPlyWidth {m : ℕ} {numSeams : Fin m → ℕ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} {wl ws : ℝ} (hx0 : ∀ j : Fin m, x j 0 = 0)
    (hws : ∀ j : Fin m, ∀ i : Fin (numSeams j),
      subPlyWidth (x j i.castSucc) (x j i.succ) wl ≤ ws)
    (hwl : 0 ≤ wl) : 0 ≤ seamCostSurrogate x ws :=
  seamCostSurrogate_nonneg hx0 fun j i ↦ by
    linarith [(subPlyWidth_le_iff (x j i.castSucc) (x j i.succ) wl ws).mp (hws j i)]

/-- Reduced manufacturing cost combining design area, rectangular excess material area, linear
material unit cost, and continuous seam-count surrogate. -/
def reducedManufacturingCost (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) : ℝ :=
  (aDesign + rectExcessMaterialArea x ws hSp) * materialUnitCost aHat bHat ws +
    cSeam * seamCostSurrogate x ws
/-- Definitional expansion of `reducedManufacturingCost`. -/
theorem reducedManufacturingCost_def (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ}
    {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) :
    reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws =
      (aDesign + rectExcessMaterialArea x ws hSp) * materialUnitCost aHat bHat ws +
        cSeam * seamCostSurrogate x ws := by rfl
/-- Evaluation of `reducedManufacturingCost` expanded into elementary sums. -/
@[simp, grind =] theorem reducedManufacturingCost_apply (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ}
    {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) :
    reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws =
      (aDesign +
          ∑ j : Fin m, ∑ i : Fin (numSeams j), (ws - (x j i.succ - x j i.castSucc)) * hSp) *
        (aHat * ws + bHat) +
        cSeam * ∑ j : Fin m, ((numSeams j : ℝ) * ws - x j (Fin.last (numSeams j))) := by
  rw [reducedManufacturingCost_def, rectExcessMaterialArea_def, materialUnitCost_def,
    seamCostSurrogate_def]

/-- `reducedManufacturingCost` coincides with `manufacturingCost` on total material area
`aDesign + rectExcessMaterialArea x ws hSp` and seam-count surrogate `seamCostSurrogate x ws`. -/
theorem reducedManufacturingCost_eq_manufacturingCost (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ}
    {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) :
    reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws =
      manufacturingCost (aDesign + rectExcessMaterialArea x ws hSp) (materialUnitCost aHat bHat ws)
        (seamCostSurrogate x ws) cSeam := by
  rw [reducedManufacturingCost_def, manufacturingCost_def]; ring

/-- Nonnegativity of `reducedManufacturingCost` for feasible designs under nonnegative parameters.
-/
theorem reducedManufacturingCost_nonneg {aDesign aHat bHat cSeam hSp wl ws : ℝ} {m : ℕ}
    {numSeams : Fin m → ℕ} {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (haD : 0 ≤ aDesign) (ha : 0 ≤ aHat) (hb : 0 ≤ bHat) (hc : 0 ≤ cSeam)
    (hh : 0 ≤ hSp) (hwl : 0 ≤ wl) (hws0 : 0 ≤ ws) (hx0 : ∀ j : Fin m, x j 0 = 0)
    (hws : ∀ j : Fin m, ∀ i : Fin (numSeams j),
      subPlyWidth (x j i.castSucc) (x j i.succ) wl ≤ ws) :
    0 ≤ reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws := by
  rw [reducedManufacturingCost_def, materialUnitCost_def]
  have hex := rectExcessMaterialArea_nonneg hws hh hwl
  have hsur := seamCostSurrogate_nonneg_of_subPlyWidth hx0 hws hwl
  exact add_nonneg (mul_nonneg (add_nonneg haD hex) (add_nonneg (mul_nonneg ha hws0) hb))
    (mul_nonneg hc hsur)

/-- Literal unparenthesized printed reduced cost function. -/
def paperPrintedReducedCost (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) : ℝ :=
  (aDesign + paperPrintedTrimLoss x ws hSp) * materialUnitCost aHat bHat ws +
    cSeam * ∑ j : Fin m, ws * (numSeams j : ℝ) - ∑ j : Fin m, x j (Fin.last (numSeams j))
/-- Definitional expansion of `paperPrintedReducedCost`. -/
theorem paperPrintedReducedCost_def (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ}
    {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) :
    paperPrintedReducedCost aDesign aHat bHat cSeam hSp x ws =
      (aDesign + paperPrintedTrimLoss x ws hSp) * materialUnitCost aHat bHat ws +
        cSeam * ∑ j : Fin m, ws * (numSeams j : ℝ) - ∑ j : Fin m, x j (Fin.last (numSeams j)) := by
  rfl
/-- Evaluation of `paperPrintedReducedCost` expanded into elementary sums. -/
@[simp, grind =] theorem paperPrintedReducedCost_apply (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ}
    {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) :
    paperPrintedReducedCost aDesign aHat bHat cSeam hSp x ws =
      (aDesign +
          ∑ j : Fin m, ∑ i : Fin (numSeams j), (ws - (x j i.succ - x j i.castSucc) * hSp)) *
        (aHat * ws + bHat) +
        cSeam * ∑ j : Fin m, ws * (numSeams j : ℝ) - ∑ j : Fin m, x j (Fin.last (numSeams j)) := by
  rw [paperPrintedReducedCost_def, paperPrintedTrimLoss_def, materialUnitCost_def]

/-- `paperPrintedReducedCost` agrees with `reducedManufacturingCost` when `hSp = 1` and
`cSeam = 1`. -/
theorem paperPrintedReducedCost_eq_reducedManufacturingCost {aDesign aHat bHat cSeam hSp : ℝ}
    {m : ℕ} {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ)
    (hh : hSp = 1) (hc : cSeam = 1) :
    paperPrintedReducedCost aDesign aHat bHat cSeam hSp x ws =
      reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws := by
  subst hh; subst hc
  rw [paperPrintedReducedCost_def, reducedManufacturingCost_def, paperPrintedTrimLoss_one,
    seamCostSurrogate_def, one_mul, one_mul, Finset.sum_sub_distrib]
  have hcomm : ∑ j : Fin m, ws * (numSeams j : ℝ) = ∑ j : Fin m, (numSeams j : ℝ) * ws :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm]; ring

private lemma single_ply_cost_eval (aDesign aHat bHat cSeam hSp ws x₁ : ℝ)
    (numSeams : Fin 1 → ℕ) (h1 : numSeams 0 = 1) (x : ∀ j : Fin 1, Fin (numSeams j + 1) → ℝ)
    (hx0 : x 0 0 = 0) (hxlast : x 0 (Fin.last (numSeams 0)) = x₁) :
    reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws =
        (aDesign + (ws - x₁) * hSp) * (aHat * ws + bHat) + cSeam * (ws - x₁) ∧
      paperPrintedReducedCost aDesign aHat bHat cSeam hSp x ws =
        (aDesign + (ws - x₁ * hSp)) * (aHat * ws + bHat) + cSeam * ws - x₁ := by
  constructor
  · rw [reducedManufacturingCost_def, rectExcessMaterialArea_eq_sum, materialUnitCost_def,
      seamCostSurrogate_def, Fin.sum_univ_one, Fin.sum_univ_one, hx0, hxlast, h1]; simp
  · rw [paperPrintedReducedCost_def, paperPrintedTrimLoss_eq_sum, materialUnitCost_def,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, hx0, hxlast, h1]; simp

/-- Explicit discrepancy witness at `cSeam = 1 / 100` (`hSp = 1`, `aHat = 5`, `bHat = 1`) where
`paperPrintedReducedCost` differs strictly from `reducedManufacturingCost`. -/
theorem paperPrintedReducedCost_discrepancy_cSeam :
    let numSeams : Fin 1 → ℕ := ![1]
    let ws : ℝ := 1; let wl : ℝ := 1 / 10; let hSp : ℝ := 1
    let aDesign : ℝ := 9 / 10; let aHat : ℝ := 5; let bHat : ℝ := 1; let cSeam : ℝ := 1 / 100
    let x : ∀ j : Fin 1, Fin (numSeams j + 1) → ℝ := fun _ i ↦ if i.val = 0 then 0 else 9 / 10
    subPlyWidth (x 0 0) (x 0 1) wl ≤ ws ∧
      reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws = 6001 / 1000 ∧
      paperPrintedReducedCost aDesign aHat bHat cSeam hSp x ws = 511 / 100 ∧
      paperPrintedReducedCost aDesign aHat bHat cSeam hSp x ws ≠
        reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws := by
  intro numSeams ws wl hSp aDesign aHat bHat cSeam x
  obtain ⟨hred, hpr⟩ := single_ply_cost_eval aDesign aHat bHat cSeam hSp ws (9 / 10)
    numSeams rfl x rfl rfl
  have hx0 : x 0 0 = 0 := rfl; have hx1 : x 0 1 = 9 / 10 := rfl
  rw [subPlyWidth_def, hred, hpr, hx0, hx1]
  dsimp only [ws, wl, hSp, aDesign, aHat, bHat, cSeam]; norm_num

/-- Explicit discrepancy witness at `hSp = 2` (`cSeam = 1`, `aHat = 5`, `bHat = 1`) where
`paperPrintedReducedCost` differs strictly from `reducedManufacturingCost`. -/
theorem paperPrintedReducedCost_discrepancy_hSp :
    let numSeams : Fin 1 → ℕ := ![1]
    let ws : ℝ := 1; let wl : ℝ := 1 / 10; let hSp : ℝ := 2
    let aDesign : ℝ := 6 / 5; let aHat : ℝ := 5; let bHat : ℝ := 1; let cSeam : ℝ := 1
    let x : ∀ j : Fin 1, Fin (numSeams j + 1) → ℝ := fun _ i ↦ if i.val = 0 then 0 else 3 / 5
    subPlyWidth (x 0 0) (x 0 1) wl ≤ ws ∧
      reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws = 62 / 5 ∧
      paperPrintedReducedCost aDesign aHat bHat cSeam hSp x ws = 32 / 5 ∧
      paperPrintedReducedCost aDesign aHat bHat cSeam hSp x ws ≠
        reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws := by
  intro numSeams ws wl hSp aDesign aHat bHat cSeam x
  obtain ⟨hred, hpr⟩ := single_ply_cost_eval aDesign aHat bHat cSeam hSp ws (3 / 5)
    numSeams rfl x rfl rfl
  have hx0 : x 0 0 = 0 := rfl; have hx1 : x 0 1 = 3 / 5 := rfl
  rw [subPlyWidth_def, hred, hpr, hx0, hx1]
  dsimp only [ws, wl, hSp, aDesign, aHat, bHat, cSeam]; norm_num

/-- Fixed-spool affine representation of `reducedManufacturingCost` in terms of total seam reach
`∑ j, x j (Fin.last (numSeams j))` when `∀ j, x j 0 = 0`. -/
theorem reducedManufacturingCost_eq_affine_of_zero (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ}
    {numSeams : Fin m → ℕ} {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (hx0 : ∀ j : Fin m, x j 0 = 0) (ws : ℝ) :
    reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws =
      (aDesign + hSp * ws * ∑ j : Fin m, (numSeams j : ℝ)) * (aHat * ws + bHat) +
        cSeam * ws * (∑ j : Fin m, (numSeams j : ℝ)) -
        (hSp * (aHat * ws + bHat) + cSeam) * ∑ j : Fin m, x j (Fin.last (numSeams j)) := by
  rw [reducedManufacturingCost_def, rectExcessMaterialArea_eq_sum_of_zero hx0,
    materialUnitCost_def, seamCostSurrogate_def]
  have h1 : ∑ j : Fin m, ((numSeams j : ℝ) * ws - x j (Fin.last (numSeams j))) * hSp =
      ((∑ j : Fin m, (numSeams j : ℝ)) * ws - ∑ j : Fin m, x j (Fin.last (numSeams j))) * hSp := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h2 : ∑ j : Fin m, ((numSeams j : ℝ) * ws - x j (Fin.last (numSeams j))) =
      (∑ j : Fin m, (numSeams j : ℝ)) * ws - ∑ j : Fin m, x j (Fin.last (numSeams j)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [h1, h2]; ring

/-- Fixed-spool order isomorphism: when `0 < hSp * (aHat * ws + bHat) + cSeam`, minimizing
`reducedManufacturingCost` over designs with `∀ j, x j 0 = 0` is equivalent to minimizing
`-∑ j, x j (Fin.last (numSeams j))`. -/
theorem reducedManufacturingCost_le_iff_neg_sum_le {aDesign aHat bHat cSeam hSp ws : ℝ} {m : ℕ}
    {numSeams : Fin m → ℕ} {x y : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (hslope : 0 < hSp * (aHat * ws + bHat) + cSeam)
    (hx0 : ∀ j : Fin m, x j 0 = 0) (hy0 : ∀ j : Fin m, y j 0 = 0) :
    reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws ≤
        reducedManufacturingCost aDesign aHat bHat cSeam hSp y ws ↔
      (-∑ j : Fin m, x j (Fin.last (numSeams j))) ≤
        (-∑ j : Fin m, y j (Fin.last (numSeams j))) := by
  rw [reducedManufacturingCost_eq_affine_of_zero aDesign aHat bHat cSeam hSp hx0 ws,
    reducedManufacturingCost_eq_affine_of_zero aDesign aHat bHat cSeam hSp hy0 ws]
  set k : ℝ := hSp * (aHat * ws + bHat) + cSeam
  set c₀ : ℝ :=
    (aDesign + hSp * ws * ∑ j : Fin m, (numSeams j : ℝ)) * (aHat * ws + bHat) +
      cSeam * ws * (∑ j : Fin m, (numSeams j : ℝ))
  have hrw : ∀ S : ℝ, c₀ - k * S = c₀ + k * (-S) := fun S ↦ by ring
  rw [hrw, hrw]
  exact ⟨fun h ↦ (mul_le_mul_iff_right₀ hslope).mp (by linarith),
    fun h ↦ by linarith [(mul_le_mul_iff_right₀ hslope).mpr h]⟩

/-- Strict fixed-spool order isomorphism between `reducedManufacturingCost` and negative total
coverage `-∑ j, x j (Fin.last (numSeams j))`. -/
theorem reducedManufacturingCost_lt_iff_neg_sum_lt {aDesign aHat bHat cSeam hSp ws : ℝ} {m : ℕ}
    {numSeams : Fin m → ℕ} {x y : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (hslope : 0 < hSp * (aHat * ws + bHat) + cSeam)
    (hx0 : ∀ j : Fin m, x j 0 = 0) (hy0 : ∀ j : Fin m, y j 0 = 0) :
    reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws <
        reducedManufacturingCost aDesign aHat bHat cSeam hSp y ws ↔
      (-∑ j : Fin m, x j (Fin.last (numSeams j))) <
        (-∑ j : Fin m, y j (Fin.last (numSeams j))) := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge,
    reducedManufacturingCost_le_iff_neg_sum_le hslope hx0 hy0,
    reducedManufacturingCost_le_iff_neg_sum_le hslope hy0 hx0]

/-! ### Section 4: Joint Quadratic Expansion, Strict Convexity, and Optimal Spool Width -/

/-- Quadratic-term coefficient `aHat * hSp * ∑ j, numSeams j` of `reducedManufacturingCost` in
the spool width `ws`. -/
def costQuadCoeff₂ {m : ℕ} (numSeams : Fin m → ℕ) (aHat hSp : ℝ) : ℝ :=
  aHat * hSp * ∑ j : Fin m, (numSeams j : ℝ)
/-- Definitional expansion of `costQuadCoeff₂`. -/
theorem costQuadCoeff₂_def {m : ℕ} (numSeams : Fin m → ℕ) (aHat hSp : ℝ) :
    costQuadCoeff₂ numSeams aHat hSp = aHat * hSp * ∑ j : Fin m, (numSeams j : ℝ) := by rfl
/-- Evaluation of `costQuadCoeff₂`. -/
@[simp, grind =] theorem costQuadCoeff₂_apply {m : ℕ} (numSeams : Fin m → ℕ) (aHat hSp : ℝ) :
    costQuadCoeff₂ numSeams aHat hSp = aHat * hSp * ∑ j : Fin m, (numSeams j : ℝ) := by rfl

/-- Linear-term coefficient of `reducedManufacturingCost` in the spool width `ws`. -/
def costQuadCoeff₁ (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) : ℝ :=
  (aDesign - hSp * ∑ j : Fin m, (x j (Fin.last (numSeams j)) - x j 0)) * aHat +
    (bHat * hSp + cSeam) * ∑ j : Fin m, (numSeams j : ℝ)
/-- Definitional expansion of `costQuadCoeff₁`. -/
theorem costQuadCoeff₁_def (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :
    costQuadCoeff₁ aDesign aHat bHat cSeam hSp x =
      (aDesign - hSp * ∑ j : Fin m, (x j (Fin.last (numSeams j)) - x j 0)) * aHat +
        (bHat * hSp + cSeam) * ∑ j : Fin m, (numSeams j : ℝ) := by rfl
/-- Evaluation of `costQuadCoeff₁`. -/
@[simp, grind =] theorem costQuadCoeff₁_apply (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ}
    {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :
    costQuadCoeff₁ aDesign aHat bHat cSeam hSp x =
      (aDesign - hSp * ∑ j : Fin m, (x j (Fin.last (numSeams j)) - x j 0)) * aHat +
        (bHat * hSp + cSeam) * ∑ j : Fin m, (numSeams j : ℝ) := by rfl

/-- Simplified `costQuadCoeff₁` when each initial seam lies at origin `0`. -/
theorem costQuadCoeff₁_of_zero (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ} {numSeams : Fin m → ℕ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} (hx0 : ∀ j : Fin m, x j 0 = 0) :
    costQuadCoeff₁ aDesign aHat bHat cSeam hSp x =
      (aDesign - hSp * ∑ j : Fin m, x j (Fin.last (numSeams j))) * aHat +
        (bHat * hSp + cSeam) * ∑ j : Fin m, (numSeams j : ℝ) := by
  rw [costQuadCoeff₁_def, Finset.sum_congr rfl fun j _ ↦ by rw [hx0 j, sub_zero]]

/-- Constant-term coefficient of `reducedManufacturingCost` as a quadratic in `ws`. -/
def costQuadCoeff₀ (aDesign bHat cSeam hSp : ℝ) {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) : ℝ :=
  (aDesign - hSp * ∑ j : Fin m, (x j (Fin.last (numSeams j)) - x j 0)) * bHat -
    cSeam * ∑ j : Fin m, x j (Fin.last (numSeams j))
/-- Definitional expansion of `costQuadCoeff₀`. -/
theorem costQuadCoeff₀_def (aDesign bHat cSeam hSp : ℝ) {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :
    costQuadCoeff₀ aDesign bHat cSeam hSp x =
      (aDesign - hSp * ∑ j : Fin m, (x j (Fin.last (numSeams j)) - x j 0)) * bHat -
        cSeam * ∑ j : Fin m, x j (Fin.last (numSeams j)) := by rfl
/-- Evaluation of `costQuadCoeff₀`. -/
@[simp, grind =] theorem costQuadCoeff₀_apply (aDesign bHat cSeam hSp : ℝ) {m : ℕ}
    {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :
    costQuadCoeff₀ aDesign bHat cSeam hSp x =
      (aDesign - hSp * ∑ j : Fin m, (x j (Fin.last (numSeams j)) - x j 0)) * bHat -
        cSeam * ∑ j : Fin m, x j (Fin.last (numSeams j)) := by rfl

/-- Simplified `costQuadCoeff₀` when each initial seam lies at origin `0`. -/
theorem costQuadCoeff₀_of_zero (aDesign bHat cSeam hSp : ℝ) {m : ℕ} {numSeams : Fin m → ℕ}
    {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ} (hx0 : ∀ j : Fin m, x j 0 = 0) :
    costQuadCoeff₀ aDesign bHat cSeam hSp x =
      (aDesign - hSp * ∑ j : Fin m, x j (Fin.last (numSeams j))) * bHat -
        cSeam * ∑ j : Fin m, x j (Fin.last (numSeams j)) := by
  rw [costQuadCoeff₀_def, Finset.sum_congr rfl fun j _ ↦ by rw [hx0 j, sub_zero]]

/-- Exact quadratic representation of `reducedManufacturingCost` as a function of spool width `ws`.
-/
theorem reducedManufacturingCost_eq_quadratic (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ}
    {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) :
    reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws =
      costQuadCoeff₂ numSeams aHat hSp * ws ^ 2 +
        costQuadCoeff₁ aDesign aHat bHat cSeam hSp x * ws +
        costQuadCoeff₀ aDesign bHat cSeam hSp x := by
  rw [reducedManufacturingCost_def, rectExcessMaterialArea_eq_sum, materialUnitCost_def,
    seamCostSurrogate_def, costQuadCoeff₂_def, costQuadCoeff₁_def, costQuadCoeff₀_def]
  have h1 : ∑ j : Fin m, ((numSeams j : ℝ) * ws - (x j (Fin.last (numSeams j)) - x j 0)) * hSp =
      ((∑ j : Fin m, (numSeams j : ℝ)) * ws -
        ∑ j : Fin m, (x j (Fin.last (numSeams j)) - x j 0)) * hSp := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h2 : ∑ j : Fin m, ((numSeams j : ℝ) * ws - x j (Fin.last (numSeams j))) =
      (∑ j : Fin m, (numSeams j : ℝ)) * ws - ∑ j : Fin m, x j (Fin.last (numSeams j)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [h1, h2]; ring

/-- Continuity of `reducedManufacturingCost` with respect to spool width `ws`. -/
theorem continuous_reducedManufacturingCost (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ}
    {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) :
    Continuous (fun ws ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws) := by
  have heq : (fun ws ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws) =
      fun ws ↦ costQuadCoeff₂ numSeams aHat hSp * ws ^ 2 +
        costQuadCoeff₁ aDesign aHat bHat cSeam hSp x * ws +
        costQuadCoeff₀ aDesign bHat cSeam hSp x :=
    funext (reducedManufacturingCost_eq_quadratic aDesign aHat bHat cSeam hSp x)
  rw [heq]; fun_prop

/-- Positivity of `costQuadCoeff₂` when `0 < aHat`, `0 < hSp`, and `∃ j, 0 < numSeams j`. -/
theorem costQuadCoeff₂_pos {m : ℕ} {numSeams : Fin m → ℕ} {aHat hSp : ℝ}
    (ha : 0 < aHat) (hh : 0 < hSp) (hne : ∃ j : Fin m, 0 < numSeams j) :
    0 < costQuadCoeff₂ numSeams aHat hSp := by
  obtain ⟨j₀, hj₀⟩ := hne
  have hsum : 0 < ∑ j : Fin m, (numSeams j : ℝ) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (numSeams j)) (Finset.mem_univ j₀))
  rw [costQuadCoeff₂_def]; positivity

private lemma strictConvexOn_quadratic {c₂ c₁ c₀ : ℝ} (hc₂ : 0 < c₂) :
    StrictConvexOn ℝ Set.univ (fun w : ℝ ↦ c₂ * w ^ 2 + c₁ * w + c₀) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb1 : b = 1 - a := by linarith
  have hdiff : a * (c₂ * x ^ 2 + c₁ * x + c₀) + (1 - a) * (c₂ * y ^ 2 + c₁ * y + c₀) -
      (c₂ * (a * x + (1 - a) * y) ^ 2 + c₁ * (a * x + (1 - a) * y) + c₀) =
      c₂ * a * (1 - a) * (x - y) ^ 2 := by ring
  rw [hb1]
  have hpos : 0 < c₂ * a * (1 - a) * (x - y) ^ 2 := by
    have hxy2 : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    have h1a : 0 < 1 - a := by linarith
    positivity
  linarith

/-- Strict convexity of `reducedManufacturingCost` over all real spool widths `ws` when
`0 < aHat`, `0 < hSp`, and `∃ j, 0 < numSeams j`. -/
theorem strictConvexOn_reducedManufacturingCost (aDesign : ℝ) {aHat : ℝ} (bHat cSeam : ℝ)
    {hSp : ℝ} {m : ℕ} {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ)
    (ha : 0 < aHat) (hh : 0 < hSp) (hne : ∃ j : Fin m, 0 < numSeams j) :
    StrictConvexOn ℝ Set.univ
      (fun ws ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws) := by
  have heq : EqOn (fun ws ↦ costQuadCoeff₂ numSeams aHat hSp * ws ^ 2 +
      costQuadCoeff₁ aDesign aHat bHat cSeam hSp x * ws +
      costQuadCoeff₀ aDesign bHat cSeam hSp x)
      (fun ws ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws) Set.univ :=
    fun ws _ ↦ (reducedManufacturingCost_eq_quadratic aDesign aHat bHat cSeam hSp x ws).symm
  exact (strictConvexOn_quadratic (costQuadCoeff₂_pos ha hh hne)).congr heq

/-- Completing-the-square vertex form of `reducedManufacturingCost` around its unconstrained
stationary point `-costQuadCoeff₁ / (2 * costQuadCoeff₂)`. -/
theorem reducedManufacturingCost_eq_vertex_form (aDesign : ℝ) {aHat : ℝ} (bHat cSeam : ℝ)
    {hSp : ℝ} {m : ℕ} {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ)
    (ha : 0 < aHat) (hh : 0 < hSp) (hne : ∃ j : Fin m, 0 < numSeams j) (ws : ℝ) :
    let wsStar : ℝ :=
      -(costQuadCoeff₁ aDesign aHat bHat cSeam hSp x) / (2 * costQuadCoeff₂ numSeams aHat hSp)
    reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws =
      reducedManufacturingCost aDesign aHat bHat cSeam hSp x wsStar +
        costQuadCoeff₂ numSeams aHat hSp * (ws - wsStar) ^ 2 := by
  intro wsStar
  have hc₂ : costQuadCoeff₂ numSeams aHat hSp ≠ 0 := (costQuadCoeff₂_pos ha hh hne).ne'
  rw [reducedManufacturingCost_eq_quadratic aDesign aHat bHat cSeam hSp x ws,
    reducedManufacturingCost_eq_quadratic aDesign aHat bHat cSeam hSp x wsStar]
  dsimp only [wsStar]; field_simp; ring

/-- Global unconstrained optimality of `-costQuadCoeff₁ / (2 * costQuadCoeff₂)`. -/
theorem isLeast_range_reducedManufacturingCost_stationary (aDesign : ℝ) {aHat : ℝ}
    (bHat cSeam : ℝ) {hSp : ℝ} {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ)
    (ha : 0 < aHat) (hh : 0 < hSp) (hne : ∃ j : Fin m, 0 < numSeams j) :
    let wsStar : ℝ :=
      -(costQuadCoeff₁ aDesign aHat bHat cSeam hSp x) / (2 * costQuadCoeff₂ numSeams aHat hSp)
    IsLeast (Set.range (fun ws ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws))
      (reducedManufacturingCost aDesign aHat bHat cSeam hSp x wsStar) := by
  intro wsStar
  refine ⟨⟨wsStar, rfl⟩, ?_⟩
  rintro _ ⟨ws, rfl⟩; dsimp only
  have hpos : 0 < costQuadCoeff₂ numSeams aHat hSp := costQuadCoeff₂_pos ha hh hne
  rw [reducedManufacturingCost_eq_vertex_form aDesign bHat cSeam x ha hh hne ws]
  linarith [show (0 : ℝ) ≤ costQuadCoeff₂ numSeams aHat hSp * (ws - wsStar) ^ 2 by positivity]

/-- Uniqueness of the global unconstrained minimizer at the stationary point. -/
theorem reducedManufacturingCost_eq_stationary_iff (aDesign : ℝ) {aHat : ℝ} (bHat cSeam : ℝ)
    {hSp : ℝ} {m : ℕ} {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ)
    (ha : 0 < aHat) (hh : 0 < hSp) (hne : ∃ j : Fin m, 0 < numSeams j) (ws : ℝ) :
    let wsStar : ℝ :=
      -(costQuadCoeff₁ aDesign aHat bHat cSeam hSp x) / (2 * costQuadCoeff₂ numSeams aHat hSp)
    reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws =
        reducedManufacturingCost aDesign aHat bHat cSeam hSp x wsStar ↔
      ws = wsStar := by
  intro wsStar
  have hc₂ : 0 < costQuadCoeff₂ numSeams aHat hSp := costQuadCoeff₂_pos ha hh hne
  rw [reducedManufacturingCost_eq_vertex_form aDesign bHat cSeam x ha hh hne ws]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_self, sq, mul_zero, mul_zero, add_zero]⟩
  rcases mul_eq_zero.mp (by linarith : costQuadCoeff₂ numSeams aHat hSp * (ws - wsStar) ^ 2 = 0)
    with h0 | hsq0
  · exact absurd h0 hc₂.ne'
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Exact derivative of `reducedManufacturingCost` with respect to spool width `ws`. -/
theorem hasDerivAt_reducedManufacturingCost (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ}
    {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ) (ws : ℝ) :
    HasDerivAt (fun w ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x w)
      (2 * costQuadCoeff₂ numSeams aHat hSp * ws + costQuadCoeff₁ aDesign aHat bHat cSeam hSp x)
      ws := by
  set c₂ := costQuadCoeff₂ numSeams aHat hSp
  set c₁ := costQuadCoeff₁ aDesign aHat bHat cSeam hSp x
  set c₀ := costQuadCoeff₀ aDesign bHat cSeam hSp x
  have hquad : (fun w ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x w) =
      fun w ↦ c₂ * w ^ 2 + c₁ * w + c₀ :=
    funext (reducedManufacturingCost_eq_quadratic aDesign aHat bHat cSeam hSp x)
  rw [hquad]
  have hd2 := (hasDerivAt_pow 2 ws).const_mul c₂
  have hd1 : HasDerivAt (fun w : ℝ ↦ c₁ * w) c₁ ws := by
    simpa using (hasDerivAt_id ws).const_mul c₁
  convert (hd2.add hd1).add_const c₀ using 1; ring

/-- Vanishing derivative at `-costQuadCoeff₁ / (2 * costQuadCoeff₂)`. -/
theorem hasDerivAt_reducedManufacturingCost_stationary (aDesign : ℝ) {aHat : ℝ} (bHat cSeam : ℝ)
    {hSp : ℝ} {m : ℕ} {numSeams : Fin m → ℕ} (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ)
    (ha : 0 < aHat) (hh : 0 < hSp) (hne : ∃ j : Fin m, 0 < numSeams j) :
    let wsStar : ℝ :=
      -(costQuadCoeff₁ aDesign aHat bHat cSeam hSp x) / (2 * costQuadCoeff₂ numSeams aHat hSp)
    HasDerivAt (fun w ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x w) 0 wsStar := by
  intro wsStar
  have hc₂ : costQuadCoeff₂ numSeams aHat hSp ≠ 0 := (costQuadCoeff₂_pos ha hh hne).ne'
  have hd := hasDerivAt_reducedManufacturingCost aDesign aHat bHat cSeam hSp x wsStar
  have hzero : 2 * costQuadCoeff₂ numSeams aHat hSp * wsStar +
      costQuadCoeff₁ aDesign aHat bHat cSeam hSp x = 0 := by
    dsimp only [wsStar]; field_simp; ring
  rwa [hzero] at hd

/-- Existence and uniqueness of the optimal spool width minimizing `reducedManufacturingCost` on
any nonempty compact interval `Set.Icc wsMin wsMax`. -/
theorem existsUnique_isLeast_reducedManufacturingCost_Icc (aDesign : ℝ) {aHat : ℝ}
    (bHat cSeam : ℝ) {hSp wsMin wsMax : ℝ} {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ)
    (ha : 0 < aHat) (hh : 0 < hSp) (hne : ∃ j : Fin m, 0 < numSeams j)
    (hbounds : wsMin ≤ wsMax) :
    ∃! wsOpt : ℝ, wsOpt ∈ Set.Icc wsMin wsMax ∧
      IsLeast ((fun ws ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws) ''
          Set.Icc wsMin wsMax)
        (reducedManufacturingCost aDesign aHat bHat cSeam hSp x wsOpt) := by
  set f : ℝ → ℝ := fun ws ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws
  obtain ⟨ws₀, hws₀_mem, hws₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hbounds)
    (continuous_reducedManufacturingCost aDesign aHat bHat cSeam hSp x).continuousOn
  refine ⟨ws₀, ⟨hws₀_mem, Set.mem_image_of_mem f hws₀_mem, Set.forall_mem_image.mpr hws₀_min⟩, ?_⟩
  rintro ws₁ ⟨hws₁_mem, hws₁_least⟩; by_contra hne_ws
  have hsc := strictConvexOn_reducedManufacturingCost aDesign bHat cSeam x ha hh hne
  set mid : ℝ := (1 / 2 : ℝ) • ws₁ + (1 / 2 : ℝ) • ws₀
  have hmid_mem : mid ∈ Set.Icc wsMin wsMax :=
    (convex_Icc wsMin wsMax) hws₁_mem hws₀_mem (by norm_num) (by norm_num) (by norm_num)
  have hlt : f mid < (1 / 2 : ℝ) • f ws₁ + (1 / 2 : ℝ) • f ws₀ :=
    hsc.2 (Set.mem_univ ws₁) (Set.mem_univ ws₀) hne_ws (by norm_num) (by norm_num) (by norm_num)
  have hle0 : f ws₀ ≤ f ws₁ := hws₀_min hws₁_mem
  have hle1 : f ws₁ ≤ f ws₀ := hws₁_least.2 (Set.mem_image_of_mem f hws₀_mem)
  have hle_mid : f ws₀ ≤ f mid := hws₀_min hmid_mem
  simp only [smul_eq_mul] at hlt; linarith

/-- Closed-form clamped optimal spool width `max wsMin (min wsMax wsStar)` uniquely attains the
minimum of `reducedManufacturingCost` on `Set.Icc wsMin wsMax`. -/
theorem isLeast_reducedManufacturingCost_Icc_clamped (aDesign : ℝ) {aHat : ℝ} (bHat cSeam : ℝ)
    {hSp wsMin wsMax : ℝ} {m : ℕ} {numSeams : Fin m → ℕ}
    (x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ)
    (ha : 0 < aHat) (hh : 0 < hSp) (hne : ∃ j : Fin m, 0 < numSeams j)
    (hbounds : wsMin ≤ wsMax) :
    let wsStar : ℝ :=
      -(costQuadCoeff₁ aDesign aHat bHat cSeam hSp x) / (2 * costQuadCoeff₂ numSeams aHat hSp)
    let wsOpt : ℝ := max wsMin (min wsMax wsStar)
    wsOpt ∈ Set.Icc wsMin wsMax ∧
      IsLeast ((fun ws ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws) ''
          Set.Icc wsMin wsMax)
        (reducedManufacturingCost aDesign aHat bHat cSeam hSp x wsOpt) := by
  intro wsStar wsOpt
  have hmem : wsOpt ∈ Set.Icc wsMin wsMax := ⟨le_max_left _ _, max_le hbounds (min_le_left _ _)⟩
  refine ⟨hmem, Set.mem_image_of_mem _ hmem, ?_⟩
  rintro _ ⟨ws, hws_mem, rfl⟩; dsimp only
  have hc₂ : 0 < costQuadCoeff₂ numSeams aHat hSp := costQuadCoeff₂_pos ha hh hne
  rw [reducedManufacturingCost_eq_vertex_form aDesign bHat cSeam x ha hh hne wsOpt,
    reducedManufacturingCost_eq_vertex_form aDesign bHat cSeam x ha hh hne ws]
  suffices hsq : (wsOpt - wsStar) ^ 2 ≤ (ws - wsStar) ^ 2 by
    linarith [mul_le_mul_of_nonneg_left hsq hc₂.le]
  have hws1 := hws_mem.1; have hws2 := hws_mem.2
  rcases le_total wsStar wsMin with hlow | hge_min
  · rw [show wsOpt = wsMin by
      dsimp only [wsOpt]; rw [min_eq_right (hlow.trans hbounds), max_eq_left hlow]]
    nlinarith
  · rcases le_total wsMax wsStar with hhigh | hle_max
    · rw [show wsOpt = wsMax by dsimp only [wsOpt]; rw [min_eq_left hhigh, max_eq_right hbounds]]
      nlinarith
    · rw [show wsOpt = wsStar by
        dsimp only [wsOpt]; rw [min_eq_right hle_max, max_eq_right hge_min],
        sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _

/-- For any fixed design `x` starting at `0` with all sub-ply centerline spans bounded by `wsMin`
and nonnegative parameters, the unconstrained stationary point lies at most `wsMin / 2`. -/
theorem stationary_le_half_wsMin_of_feasible {aDesign aHat bHat cSeam hSp wsMin : ℝ} {m : ℕ}
    {numSeams : Fin m → ℕ} {x : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ}
    (haD : 0 ≤ aDesign) (ha : 0 < aHat) (hb : 0 ≤ bHat) (hc : 0 ≤ cSeam) (hh : 0 < hSp)
    (hne : ∃ j : Fin m, 0 < numSeams j) (hx0 : ∀ j : Fin m, x j 0 = 0)
    (hstep : ∀ j : Fin m, ∀ i : Fin (numSeams j), x j i.succ - x j i.castSucc ≤ wsMin) :
    -(costQuadCoeff₁ aDesign aHat bHat cSeam hSp x) / (2 * costQuadCoeff₂ numSeams aHat hSp) ≤
      wsMin / 2 := by
  have hc₂ : 0 < costQuadCoeff₂ numSeams aHat hSp := costQuadCoeff₂_pos ha hh hne
  have hreach : ∑ j : Fin m, (x j (Fin.last (numSeams j)) - x j 0) ≤
      wsMin * ∑ j : Fin m, (numSeams j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← sum_fin_succ_sub (numSeams j) (x j)]
    have hle : ∑ _i : Fin (numSeams j), wsMin = wsMin * (numSeams j : ℝ) := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
    rw [← hle]; exact Finset.sum_le_sum fun i _ ↦ hstep j i
  have hnum : -(costQuadCoeff₁ aDesign aHat bHat cSeam hSp x) ≤
      (wsMin / 2) * (2 * costQuadCoeff₂ numSeams aHat hSp) := by
    rw [costQuadCoeff₁_def, costQuadCoeff₂_def]
    have hS : 0 ≤ ∑ j : Fin m, (numSeams j : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hda : 0 ≤ aDesign * aHat := mul_nonneg haD ha.le
    have hbc : 0 ≤ (bHat * hSp + cSeam) * ∑ j : Fin m, (numSeams j : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hreach (mul_pos hh ha).le
    have h0 : ∑ j : Fin m, (x j (Fin.last (numSeams j)) - x j 0) =
        ∑ j : Fin m, x j (Fin.last (numSeams j)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hx0 j, sub_zero]
    linarith
  exact (div_le_iff₀ (by positivity)).mpr hnum

/-- Benchmark evaluation with `aHat = 5`, `bHat = 1`, `cSeam = 1 / 100` on a 3-ply configuration
whose unconstrained stationary point `299 / 1000` lies inside `Set.Icc (1 / 5) (1 / 2)` and
attains the unique minimum there. -/
theorem benchmark_fig14_interior_stationary :
    let numSeams : Fin 3 → ℕ := fun _ ↦ 1
    let aDesign : ℝ := 3 / 5; let aHat : ℝ := 5; let bHat : ℝ := 1
    let cSeam : ℝ := 1 / 100; let hSp : ℝ := 1
    let x : ∀ j : Fin 3, Fin (numSeams j + 1) → ℝ := fun _ i ↦ (i.val : ℝ)
    costQuadCoeff₂ numSeams aHat hSp = 15 ∧
      costQuadCoeff₁ aDesign aHat bHat cSeam hSp x = -897 / 100 ∧
      costQuadCoeff₀ aDesign bHat cSeam hSp x = -243 / 100 ∧
      StrictConvexOn ℝ Set.univ
        (fun ws ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws) ∧
      (299 : ℝ) / 1000 ∈ Set.Icc ((1 : ℝ) / 5) (1 / 2) ∧
      IsLeast ((fun ws ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws) ''
          Set.Icc ((1 : ℝ) / 5) (1 / 2))
        (reducedManufacturingCost aDesign aHat bHat cSeam hSp x (299 / 1000)) := by
  intro numSeams aDesign aHat bHat cSeam hSp x
  have hS : ∑ j : Fin 3, (numSeams j : ℝ) = 3 := by rw [Fin.sum_univ_three]; norm_num
  have hx0 : ∀ j : Fin 3, x j 0 = 0 := fun _ ↦ by simp [x]
  have hxlast : ∑ j : Fin 3, x j (Fin.last (numSeams j)) = 3 := by
    rw [Fin.sum_univ_three]
    have hval : ∀ j : Fin 3, x j (Fin.last (numSeams j)) = 1 := fun _ ↦ by
      change ((Fin.last 1 : Fin 2).val : ℝ) = 1; simp
    simp only [hval]; norm_num
  have hc₂ : costQuadCoeff₂ numSeams aHat hSp = 15 := by
    rw [costQuadCoeff₂_def, hS]; dsimp only [aHat, hSp]; norm_num
  have hc₁ : costQuadCoeff₁ aDesign aHat bHat cSeam hSp x = -897 / 100 := by
    rw [costQuadCoeff₁_of_zero aDesign aHat bHat cSeam hSp hx0, hxlast, hS]
    dsimp only [aDesign, aHat, bHat, cSeam, hSp]; norm_num
  have hc₀ : costQuadCoeff₀ aDesign bHat cSeam hSp x = -243 / 100 := by
    rw [costQuadCoeff₀_of_zero aDesign bHat cSeam hSp hx0, hxlast]
    dsimp only [aDesign, bHat, cSeam, hSp]; norm_num
  have hne : ∃ j : Fin 3, 0 < numSeams j := ⟨0, by norm_num⟩
  have hsc := strictConvexOn_reducedManufacturingCost aDesign bHat cSeam x
    (by norm_num : (0 : ℝ) < aHat) (by norm_num : (0 : ℝ) < hSp) hne
  have hclamped := isLeast_reducedManufacturingCost_Icc_clamped aDesign bHat cSeam x
    (by norm_num : (0 : ℝ) < aHat) (by norm_num : (0 : ℝ) < hSp) hne
    (by norm_num : (1 : ℝ) / 5 ≤ 1 / 2)
  dsimp only at hclamped
  have hwsOpt : max ((1 : ℝ) / 5) (min (1 / 2)
      (-(costQuadCoeff₁ aDesign aHat bHat cSeam hSp x) / (2 * costQuadCoeff₂ numSeams aHat hSp))) =
      299 / 1000 := by rw [hc₁, hc₂]; norm_num
  rw [hwsOpt] at hclamped
  exact ⟨hc₂, hc₁, hc₀, hsc, hclamped.1, hclamped.2⟩

/-- Benchmark evaluation with `aHat = 5`, `bHat = 1`, `cSeam = 1 / 100` on a feasible 3-ply
rectangular bundle (`wl = 1 / 100`, `wsMin = 3 / 10`) where every sub-ply satisfies the spool-width
bound and `3 / 10` uniquely attains the constrained minimum cost `11253 / 2500` on
`Set.Icc (3 / 10) (1 / 2)`. -/
theorem benchmark_fig14_feasible_wing_bundle :
    let numSeams : Fin 3 → ℕ := fun _ ↦ 2
    let wl : ℝ := 1 / 100; let aDesign : ℝ := 42 / 25
    let aHat : ℝ := 5; let bHat : ℝ := 1; let cSeam : ℝ := 1 / 100; let hSp : ℝ := 1
    let x : ∀ j : Fin 3, Fin (numSeams j + 1) → ℝ := fun _ i ↦ (i.val : ℝ) * (7 / 25)
    (∀ j : Fin 3, ∀ i : Fin (numSeams j),
        subPlyWidth (x j i.castSucc) (x j i.succ) wl ≤ 3 / 10) ∧
      reducedManufacturingCost aDesign aHat bHat cSeam hSp x (3 / 10) = 11253 / 2500 ∧
      IsLeast ((fun ws ↦ reducedManufacturingCost aDesign aHat bHat cSeam hSp x ws) ''
          Set.Icc ((3 : ℝ) / 10) (1 / 2))
        (reducedManufacturingCost aDesign aHat bHat cSeam hSp x (3 / 10)) := by
  intro numSeams wl aDesign aHat bHat cSeam hSp x
  have hS : ∑ j : Fin 3, (numSeams j : ℝ) = 6 := by rw [Fin.sum_univ_three]; norm_num
  have hx0 : ∀ j : Fin 3, x j 0 = 0 := fun _ ↦ by simp [x]
  have hxstep : ∀ j : Fin 3, ∀ i : Fin (numSeams j), x j i.succ - x j i.castSucc = 7 / 25 := by
    intro j i; dsimp only [x]
    rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  have hsub : ∀ j : Fin 3, ∀ i : Fin (numSeams j),
      subPlyWidth (x j i.castSucc) (x j i.succ) wl ≤ 3 / 10 := fun j i ↦ by
    rw [subPlyWidth_def, hxstep j i]; dsimp only [wl]; norm_num
  have hxlast : ∑ j : Fin 3, x j (Fin.last (numSeams j)) = 42 / 25 := by
    rw [Fin.sum_univ_three]
    have hval : ∀ j : Fin 3, x j (Fin.last (numSeams j)) = 14 / 25 := fun _ ↦ by
      change ((Fin.last 2 : Fin 3).val : ℝ) * (7 / 25) = 14 / 25; simp; norm_num
    simp only [hval]; norm_num
  have heval : reducedManufacturingCost aDesign aHat bHat cSeam hSp x (3 / 10) = 11253 / 2500 := by
    rw [reducedManufacturingCost_eq_affine_of_zero aDesign aHat bHat cSeam hSp hx0, hS, hxlast]
    dsimp only [aDesign, aHat, bHat, cSeam, hSp]; norm_num
  have hne : ∃ j : Fin 3, 0 < numSeams j := ⟨0, by norm_num⟩
  have hstat := stationary_le_half_wsMin_of_feasible (by norm_num : (0 : ℝ) ≤ aDesign)
    (by norm_num : (0 : ℝ) < aHat) (by norm_num : (0 : ℝ) ≤ bHat)
    (by norm_num : (0 : ℝ) ≤ cSeam) (by norm_num : (0 : ℝ) < hSp) hne hx0
    (fun j i ↦ by rw [hxstep j i])
  have hclamped := isLeast_reducedManufacturingCost_Icc_clamped aDesign bHat cSeam x
    (by norm_num : (0 : ℝ) < aHat) (by norm_num : (0 : ℝ) < hSp) hne
    (by norm_num : (3 : ℝ) / 10 ≤ 1 / 2)
  dsimp only at hclamped
  have hwsOpt : max ((3 : ℝ) / 10) (min (1 / 2)
      (-(costQuadCoeff₁ aDesign aHat bHat cSeam hSp x) / (2 * costQuadCoeff₂ numSeams aHat hSp))) =
      3 / 10 := by
    have hle : -(costQuadCoeff₁ aDesign aHat bHat cSeam hSp x) /
        (2 * costQuadCoeff₂ numSeams aHat hSp) ≤ 3 / 10 := by linarith
    rw [min_eq_right (hle.trans (by norm_num)), max_eq_left hle]
  rw [hwsOpt] at hclamped
  exact ⟨hsub, heval, hclamped.2⟩

/-! ### Section 5: Joint `(x, ws)` Polyhedral QP Decomposition, Attainment, and Indefiniteness -/

/-- Joint feasible set of seam-layout and spool-width pairs `(x, ws)` with `ws ∈ Set.Icc wsMin
wsMax` and `x ∈ polyhedralFeasibleSet ... ws ...`. -/
def jointPolyhedralFeasibleSet {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ) :
    Set ((∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ) :=
  {p | p.2 ∈ Set.Icc wsMin wsMax ∧
    p.1 ∈ polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly p.2 wl wMin xFlimMin xSmallMin}

theorem jointPolyhedralFeasibleSet_def {m sCount : ℕ} {vCount : Fin m → ℕ}
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ) :
    jointPolyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
        xSmallMin =
      {p | p.2 ∈ Set.Icc wsMin wsMax ∧
        p.1 ∈ polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly p.2 wl wMin
          xFlimMin xSmallMin} := by rfl

@[simp, grind =] theorem mem_jointPolyhedralFeasibleSet_iff {m sCount : ℕ} {vCount : Fin m → ℕ}
    {numSeams : Fin m → ℕ} {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r)}
    {wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ}
    {p : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ} :
    p ∈ jointPolyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin
        xFlimMin xSmallMin ↔
      p.2 ∈ Set.Icc wsMin wsMax ∧
        p.1 ∈ polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly p.2 wl wMin
          xFlimMin xSmallMin := by rfl

/-- Joint linear polyhedral QP subdomain associated to a disjunctive sign-choice `σ`. -/
def jointBranchSubdomain {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    Set ((∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ) :=
  {p | p.2 ∈ Set.Icc wsMin wsMax ∧
    p.1 ∈ branchSubdomain numSeams O n plyPoly stayOutPoly p.2 wl wMin xFlimMin xSmallMin σ}

theorem jointBranchSubdomain_def {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ)
    {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
        xSmallMin σ =
      {p | p.2 ∈ Set.Icc wsMin wsMax ∧
        p.1 ∈ branchSubdomain numSeams O n plyPoly stayOutPoly p.2 wl wMin
          xFlimMin xSmallMin σ} := by rfl

@[simp, grind =] theorem mem_jointBranchSubdomain_iff {m sCount : ℕ} {vCount : Fin m → ℕ}
    {numSeams : Fin m → ℕ} {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    {O n : Fin m → EuclideanSpace ℝ (Fin 2)}
    {plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j)}
    {stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r)}
    {wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ}
    {σ : SeamBranchChoice m sCount vCount numSeams}
    {p : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ} :
    p ∈ jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
        xSmallMin σ ↔
      p.2 ∈ Set.Icc wsMin wsMax ∧
        p.1 ∈ branchSubdomain numSeams O n plyPoly stayOutPoly p.2 wl wMin
          xFlimMin xSmallMin σ := by rfl

/-- Every joint branch subdomain is contained in `jointPolyhedralFeasibleSet`. -/
theorem jointBranchSubdomain_subset_jointPolyhedralFeasibleSet {m sCount : ℕ}
    {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ}
    [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
        xSmallMin σ ⊆
      jointPolyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
        xSmallMin :=
  fun _ hp ↦ ⟨hp.1, branchSubdomain_subset_polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly
    _ wl wMin xFlimMin xSmallMin σ hp.2⟩

/-- Exact union identity: `jointPolyhedralFeasibleSet` equals the union of
`jointBranchSubdomain ... σ` over the finite branch type `SeamBranchChoice`. -/
theorem iUnion_jointBranchSubdomain_eq_jointPolyhedralFeasibleSet {m sCount : ℕ}
    {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ}
    [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ) :
    (⋃ σ : SeamBranchChoice m sCount vCount numSeams,
      jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
        xSmallMin σ) =
      jointPolyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
        xSmallMin := by
  ext p
  simp only [mem_iUnion, mem_jointBranchSubdomain_iff, mem_jointPolyhedralFeasibleSet_iff]
  constructor
  · rintro ⟨σ, hws, hx⟩
    exact ⟨hws, branchSubdomain_subset_polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly
      p.2 wl wMin xFlimMin xSmallMin σ hx⟩
  · rintro ⟨hws, hx⟩
    have hxU : p.1 ∈ ⋃ σ, branchSubdomain numSeams O n plyPoly stayOutPoly p.2 wl wMin
        xFlimMin xSmallMin σ := by
      rwa [iUnion_branchSubdomain_eq_polyhedralFeasibleSet]
    obtain ⟨σ, hσ⟩ := mem_iUnion.mp hxU
    exact ⟨σ, hws, hσ⟩

private lemma jointBranchSubdomain_eq_inter_wsMax {m sCount : ℕ} {vCount : Fin m → ℕ}
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
        xSmallMin σ =
      (Prod.snd ⁻¹' Set.Icc wsMin wsMax) ∩
        (⋂ j : Fin m, ⋂ i : Fin (numSeams j),
          {p : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ |
            p.1 j i.succ - p.1 j i.castSucc - p.2 ≤ -wl}) ∩
        (Prod.fst ⁻¹' branchSubdomain numSeams O n plyPoly stayOutPoly wsMax wl wMin
          xFlimMin xSmallMin σ) := by
  ext p
  simp only [mem_inter_iff, mem_preimage, mem_iInter, mem_ofPred_eq,
    mem_jointBranchSubdomain_iff, mem_branchSubdomain_iff]
  constructor
  · rintro ⟨hws, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨⟨hws, fun j i ↦ by linarith [(h1 j i).2]⟩,
      fun j i ↦ ⟨(h1 j i).1, by linarith [(h1 j i).2, hws.2]⟩, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨⟨hws, hstep⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨hws, fun j i ↦ ⟨(h1 j i).1, by linarith [hstep j i]⟩, h2, h3, h4, h5, h6, h7, h8⟩

/-- Every joint branch subdomain `jointBranchSubdomain ... σ` is topologically closed. -/
theorem isClosed_jointBranchSubdomain {m sCount : ℕ} {vCount : Fin m → ℕ}
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    IsClosed (jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
      xSmallMin σ) := by
  rw [jointBranchSubdomain_eq_inter_wsMax]
  refine IsClosed.inter (IsClosed.inter (isClosed_Icc.preimage continuous_snd)
    (isClosed_iInter fun j ↦ isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const))
    ((isClosed_branchSubdomain numSeams O n plyPoly stayOutPoly wsMax wl wMin xFlimMin
      xSmallMin σ).preimage continuous_fst)
  fun_prop

private noncomputable def jointSpanDiffLinear {m : ℕ} (numSeams : Fin m → ℕ) (j : Fin m)
    (i : Fin (numSeams j)) : ((∀ k : Fin m, Fin (numSeams k + 1) → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun p := p.1 j i.succ - p.1 j i.castSucc - p.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' c p := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

/-- Every joint branch subdomain `jointBranchSubdomain ... σ` is a convex polyhedron over `ℝ`. -/
theorem convex_jointBranchSubdomain {m sCount : ℕ} {vCount : Fin m → ℕ}
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    Convex ℝ (jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
      xSmallMin σ) := by
  rw [jointBranchSubdomain_eq_inter_wsMax]
  refine Convex.inter (Convex.inter ((convex_Icc wsMin wsMax).linear_preimage
      (LinearMap.snd ℝ (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) ℝ))
    (convex_iInter fun j ↦ convex_iInter fun i ↦ ?_))
    ((convex_branchSubdomain numSeams O n plyPoly stayOutPoly wsMax wl wMin xFlimMin
      xSmallMin σ).linear_preimage (LinearMap.fst ℝ (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) ℝ))
  exact (convex_Iic (-wl)).linear_preimage (jointSpanDiffLinear numSeams j i)

/-- `jointPolyhedralFeasibleSet` is topologically closed. -/
theorem isClosed_jointPolyhedralFeasibleSet {m sCount : ℕ} {vCount : Fin m → ℕ}
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ) :
    IsClosed (jointPolyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin
      xFlimMin xSmallMin) := by
  rw [← iUnion_jointBranchSubdomain_eq_jointPolyhedralFeasibleSet]
  exact isClosed_iUnion_of_finite (isClosed_jointBranchSubdomain numSeams O n plyPoly stayOutPoly
    wsMin wsMax wl wMin xFlimMin xSmallMin)

/-- `jointPolyhedralFeasibleSet` is compact in the joint product topology on `(x, ws)`. -/
theorem isCompact_jointPolyhedralFeasibleSet {m sCount : ℕ} {vCount : Fin m → ℕ}
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ) :
    IsCompact (jointPolyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin
      xFlimMin xSmallMin) := by
  have hprod : IsCompact ((polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMax wl wMin
      xFlimMin xSmallMin) ×ˢ Set.Icc wsMin wsMax) :=
    (isCompact_polyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMax wl wMin
      xFlimMin xSmallMin).prod isCompact_Icc
  refine hprod.of_isClosed_subset (isClosed_jointPolyhedralFeasibleSet numSeams O n plyPoly
    stayOutPoly wsMin wsMax wl wMin xFlimMin xSmallMin) fun p hp ↦ ?_
  rw [mem_jointPolyhedralFeasibleSet_iff, mem_polyhedralFeasibleSet_iff,
    isPolyhedralStayOutFeasible_iff] at hp
  refine ⟨?_, hp.1⟩
  rw [mem_polyhedralFeasibleSet_iff, isPolyhedralStayOutFeasible_iff]
  rcases hp.2 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨fun j i ↦ ⟨(h1 j i).1, by
    have h2 := (h1 j i).2
    rw [subPlyWidth_le_iff] at h2 ⊢
    exact h2.trans (sub_le_sub_right hp.1.2 wl)⟩, h2, h3, h4, h5, h6, h7⟩

/-- Every joint branch subdomain `jointBranchSubdomain ... σ` is compact. -/
theorem isCompact_jointBranchSubdomain {m sCount : ℕ} {vCount : Fin m → ℕ}
    (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ} [∀ r, NeZero (soVerts r)]
    (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ)
    (σ : SeamBranchChoice m sCount vCount numSeams) :
    IsCompact (jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
      xSmallMin σ) :=
  (isCompact_jointPolyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin
    xFlimMin xSmallMin).of_isClosed_subset
    (isClosed_jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
      xSmallMin σ)
    (jointBranchSubdomain_subset_jointPolyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMin
      wsMax wl wMin xFlimMin xSmallMin σ)

/-- Joint continuity of `reducedManufacturingCost` in `(x, ws)`. -/
theorem continuous_reducedManufacturingCost_joint (aDesign aHat bHat cSeam hSp : ℝ) {m : ℕ}
    (numSeams : Fin m → ℕ) :
    Continuous (fun p : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ ↦
      reducedManufacturingCost aDesign aHat bHat cSeam hSp p.1 p.2) := by
  simp_rw [reducedManufacturingCost_apply]
  fun_prop

/-- Every nonempty convex polyhedral joint branch subdomain attains its minimum of
`reducedManufacturingCost`. -/
theorem exists_isLeast_reducedManufacturingCost_joint_on_branch (aDesign aHat bHat cSeam hSp : ℝ)
    {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ}
    [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ)
    (σ : SeamBranchChoice m sCount vCount numSeams)
    (hne : (jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
      xSmallMin σ).Nonempty) :
    ∃ pBranch ∈ jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin
        xFlimMin xSmallMin σ,
      IsLeast ((fun p : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ ↦
          reducedManufacturingCost aDesign aHat bHat cSeam hSp p.1 p.2) ''
          jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
            xSmallMin σ)
        (reducedManufacturingCost aDesign aHat bHat cSeam hSp pBranch.1 pBranch.2) := by
  obtain ⟨_, ⟨pBranch, hp, rfl⟩, hy⟩ :=
    ((isCompact_jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
      xSmallMin σ).image (continuous_reducedManufacturingCost_joint aDesign aHat bHat cSeam hSp
        numSeams)).exists_isLeast (hne.image _)
  exact ⟨pBranch, hp, ⟨mem_image_of_mem _ hp, hy⟩⟩

/-- Global joint attainment and polyhedral QP decomposition over `(x, ws)`: if
`jointPolyhedralFeasibleSet` is nonempty, there exist a branch `σ*` and a joint pair
`(x*, ws*) ∈ jointBranchSubdomain ... σ*` minimizing `reducedManufacturingCost` simultaneously
over `jointPolyhedralFeasibleSet` and over the convex-polyhedral quadratic program
`jointBranchSubdomain ... σ*`. -/
theorem exists_branch_isLeast_reducedManufacturingCost_joint (aDesign aHat bHat cSeam hSp : ℝ)
    {m sCount : ℕ} {vCount : Fin m → ℕ} (numSeams : Fin m → ℕ) {soVerts : Fin sCount → ℕ}
    [∀ r, NeZero (soVerts r)] (O n : Fin m → EuclideanSpace ℝ (Fin 2))
    (plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j))
    (stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r))
    (wsMin wsMax wl wMin xFlimMin xSmallMin : ℝ)
    (hne : (jointPolyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin
      xFlimMin xSmallMin).Nonempty) :
    ∃ σStar : SeamBranchChoice m sCount vCount numSeams,
      ∃ pStar ∈ jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin
          xFlimMin xSmallMin σStar,
        IsLeast ((fun p : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ ↦
            reducedManufacturingCost aDesign aHat bHat cSeam hSp p.1 p.2) ''
            jointPolyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin
              xFlimMin xSmallMin)
          (reducedManufacturingCost aDesign aHat bHat cSeam hSp pStar.1 pStar.2) ∧
        IsLeast ((fun p : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ ↦
            reducedManufacturingCost aDesign aHat bHat cSeam hSp p.1 p.2) ''
            jointBranchSubdomain numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin
              xSmallMin σStar)
          (reducedManufacturingCost aDesign aHat bHat cSeam hSp pStar.1 pStar.2) := by
  obtain ⟨_, ⟨pStar, hp_mem, rfl⟩, hy_le⟩ :=
    ((isCompact_jointPolyhedralFeasibleSet numSeams O n plyPoly stayOutPoly wsMin wsMax wl wMin
      xFlimMin xSmallMin).image (continuous_reducedManufacturingCost_joint aDesign aHat bHat cSeam
        hSp numSeams)).exists_isLeast (hne.image _)
  obtain ⟨σStar, hp_branch⟩ := mem_iUnion.mp (show pStar ∈ ⋃ σ, jointBranchSubdomain numSeams O n
    plyPoly stayOutPoly wsMin wsMax wl wMin xFlimMin xSmallMin σ by
    rwa [iUnion_jointBranchSubdomain_eq_jointPolyhedralFeasibleSet])
  refine ⟨σStar, pStar, hp_branch, ⟨mem_image_of_mem _ hp_mem, hy_le⟩,
    ⟨mem_image_of_mem _ hp_branch, fun z ⟨w, hw_branch, hzw⟩ ↦ hzw ▸ hy_le (mem_image_of_mem _
      (jointBranchSubdomain_subset_jointPolyhedralFeasibleSet numSeams O n plyPoly stayOutPoly
        wsMin wsMax wl wMin xFlimMin xSmallMin σStar hw_branch))⟩⟩

/-- Joint non-convexity (indefiniteness) of `reducedManufacturingCost` in `(x, ws)`: whenever
`0 < aHat`, `0 < hSp`, and at least one ply has `0 < numSeams j₀`, the bilinear cross-term
`-hSp * aHat * ws * ∑ j, x j (Fin.last (numSeams j))` prevents `reducedManufacturingCost` from
being jointly convex on `Set.univ`. -/
theorem not_convexOn_reducedManufacturingCost_joint (aDesign : ℝ) {aHat : ℝ} (bHat cSeam : ℝ)
    {hSp : ℝ} {m : ℕ} {numSeams : Fin m → ℕ}
    (ha : 0 < aHat) (hh : 0 < hSp) (hne : ∃ j : Fin m, 0 < numSeams j) :
    ¬ ConvexOn ℝ Set.univ (fun p : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ ↦
      reducedManufacturingCost aDesign aHat bHat cSeam hSp p.1 p.2) := by
  intro hconv
  obtain ⟨j₀, hj₀⟩ := hne
  let N : ℝ := ∑ j : Fin m, (numSeams j : ℝ)
  have hN_pos : 0 < N := Finset.sum_pos' (fun j _ ↦ Nat.cast_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, Nat.cast_pos.mpr hj₀⟩
  let e : ∀ j : Fin m, Fin (numSeams j + 1) → ℝ := fun j i ↦
    if j = j₀ ∧ i.val = numSeams j₀ then 1 else 0
  have he0 : ∀ j : Fin m, e j 0 = 0 := fun j ↦ by simp [e, hj₀.ne]
  have he_sum : ∑ j : Fin m, e j (Fin.last (numSeams j)) = 1 := by
    rw [Finset.sum_eq_single j₀]
    · simp [e]
    · intro j _ hj; simp [e, hj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j₀))
  let p₁ : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ := (0, 0)
  let p₂ : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ := ((2 * N) • e, 1)
  have hmid := hconv.2 (mem_univ p₁) (mem_univ p₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid_eq : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = (N • e, 1 / 2) := by
    ext j i
    · simp [p₁, p₂, smul_smul]
    · simp [p₁, p₂]
  rw [hmid_eq] at hmid
  have h0_zero : ∀ j : Fin m, (0 : ∀ k : Fin m, Fin (numSeams k + 1) → ℝ) j 0 = 0 := fun _ ↦ rfl
  have h2N_zero : ∀ j : Fin m, ((2 * N) • e) j 0 = 0 := fun j ↦ by
    simp [Pi.smul_apply, he0 j]
  have hN_zero : ∀ j : Fin m, (N • e) j 0 = 0 := fun j ↦ by
    simp [Pi.smul_apply, he0 j]
  have hs0 : ∑ j : Fin m, (0 : ∀ k : Fin m, Fin (numSeams k + 1) → ℝ) j (Fin.last (numSeams j)) =
      0 := by simp
  have hs2N : ∑ j : Fin m, ((2 * N) • e) j (Fin.last (numSeams j)) = 2 * N := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, he_sum, mul_one]
  have hsN : ∑ j : Fin m, (N • e) j (Fin.last (numSeams j)) = N := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, he_sum, mul_one]
  dsimp only [p₁, p₂] at hmid
  rw [reducedManufacturingCost_eq_quadratic, reducedManufacturingCost_eq_quadratic,
    reducedManufacturingCost_eq_quadratic, costQuadCoeff₂_def, costQuadCoeff₁_of_zero _ _ _ _ _
      hN_zero, costQuadCoeff₀_of_zero _ _ _ _ hN_zero, costQuadCoeff₁_of_zero _ _ _ _ _ h0_zero,
    costQuadCoeff₀_of_zero _ _ _ _ h0_zero, costQuadCoeff₁_of_zero _ _ _ _ _ h2N_zero,
    costQuadCoeff₀_of_zero _ _ _ _ h2N_zero, hs0, hs2N, hsN] at hmid
  simp only [smul_eq_mul] at hmid
  have hprod : 0 < aHat * hSp * N := mul_pos (mul_pos ha hh) hN_pos
  linarith

/-- Joint non-convexity holds even inside a single nonempty convex polyhedral branch
`jointBranchSubdomain`: on a 1-ply, 1-seam unit-square configuration (`ws ∈ [4/5, 6/5]`, `wl = 0`,
`wMin = 1/10`), both `(3/10, 9/10)` and `(7/10, 11/10)` lie in the same convex branch `σ`, yet the
midpoint `(1/2, 1)` has strictly larger cost `350/100 > 349/100`. -/
theorem not_convexOn_reducedManufacturingCost_joint_feasible_witness :
    let m : ℕ := 1
    let sCount : ℕ := 0
    let vCount : Fin m → ℕ := fun _ ↦ 4
    let numSeams : Fin m → ℕ := fun _ ↦ 1
    let soVerts : Fin sCount → ℕ := fun _ ↦ 4
    let O : Fin m → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let n : Fin m → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[1, 0]
    let plyPoly : ∀ j, Polygon (EuclideanSpace ℝ (Fin 2)) (vCount j) :=
      fun _ ↦ Polygon.unitSquarePolygon
    let stayOutPoly : ∀ r, Polygon (EuclideanSpace ℝ (Fin 2)) (soVerts r) := fun r ↦ Fin.elim0 r
    let σ : SeamBranchChoice m sCount vCount numSeams :=
      ⟨fun _ _ ↦ true, fun _ _ _ ↦ true, fun _ _ r ↦ Fin.elim0 r,
        fun j _ k ↦ decide (⟪plyPoly j k - O j, n j⟫_ℝ ≤ 0),
        fun j _ k ↦ decide (⟪plyPoly j k - O j, n j⟫_ℝ ≤ 0)⟩
    let D := jointBranchSubdomain numSeams O n plyPoly stayOutPoly (4 / 5) (6 / 5) 0 (1 / 10)
      0 0 σ
    let p₁ : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ :=
      (fun _ i ↦ if i.val = 0 then 0 else 3 / 10, 9 / 10)
    let p₂ : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ :=
      (fun _ i ↦ if i.val = 0 then 0 else 7 / 10, 11 / 10)
    p₁ ∈ D ∧ p₂ ∈ D ∧
      ¬ ConvexOn ℝ D (fun p : (∀ j : Fin m, Fin (numSeams j + 1) → ℝ) × ℝ ↦
        reducedManufacturingCost 1 1 1 1 1 p.1 p.2) := by
  intro m sCount vCount numSeams soVerts O n plyPoly stayOutPoly σ D p₁ p₂
  have hvert : ∀ k : Fin 4, ⟪plyPoly 0 k - O 0, n 0⟫_ℝ = 0 ∨
      ⟪plyPoly 0 k - O 0, n 0⟫_ℝ = 1 := by
    intro k
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases k <;> simp [plyPoly, O, n]
  have hmem_of_bounds : ∀ {x₁ ws : ℝ}, 1 / 10 ≤ x₁ → x₁ ≤ ws → x₁ ≤ 1 →
      4 / 5 ≤ ws → ws ≤ 6 / 5 →
      ((fun (_ : Fin 1) (i : Fin 2) ↦ if i.val = 0 then 0 else x₁), ws) ∈ D := by
    intro x₁ ws hx_lo hx_ws hx_1 hws_lo hws_hi
    rw [mem_jointBranchSubdomain_iff, mem_branchSubdomain_iff]
    refine ⟨⟨hws_lo, hws_hi⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j i
      obtain rfl : j = 0 := Fin.eq_zero j
      obtain rfl : i = 0 := Fin.eq_zero i
      exact ⟨by simp; linarith, by simp; linarith⟩
    · intro s₁ s₂ hne _; exfalso; apply hne
      rcases s₁ with ⟨j₁, i₁⟩; rcases s₂ with ⟨j₂, i₂⟩
      obtain rfl : j₁ = 0 := Fin.eq_zero j₁
      obtain rfl : j₂ = 0 := Fin.eq_zero j₂
      obtain rfl : i₁ = 0 := Fin.eq_zero i₁
      obtain rfl : i₂ = 0 := Fin.eq_zero i₂
      rfl
    · intro s₁ s₂ _ h12 _ _
      have hj1 : s₁.1 = 0 := Fin.eq_zero s₁.1
      have hj2 : s₂.1 = 0 := Fin.eq_zero s₂.1
      rw [hj1, hj2] at h12
      exact False.elim (h12 (lineDet_self _))
    · intro _ _ r; exact Fin.elim0 r
    · intro j i k _
      obtain rfl : j = 0 := Fin.eq_zero j
      obtain rfl : i = 0 := Fin.eq_zero i
      rcases hvert k with hk | hk <;>
        · dsimp [σ]; split_ifs <;> simp_all; linarith
    · intro j i k _
      obtain rfl : j = 0 := Fin.eq_zero j
      obtain rfl : i = 0 := Fin.eq_zero i
      rcases hvert k with hk | hk <;>
        · dsimp [σ]; split_ifs <;> simp_all; linarith
    · intro j i
      obtain rfl : j = 0 := Fin.eq_zero j
      fin_cases i <;> simp; linarith
    · intro j; obtain rfl : j = 0 := Fin.eq_zero j; simp
  have hp₁ : p₁ ∈ D := hmem_of_bounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hp₂ : p₂ ∈ D := hmem_of_bounds (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨hp₁, hp₂, fun hconv ↦ ?_⟩
  have hmid := hconv.2 hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hsum_eval : ∀ x₁ ws : ℝ,
      reducedManufacturingCost 1 1 1 1 1
          (fun (_ : Fin 1) (i : Fin 2) ↦ if i.val = 0 then 0 else x₁) ws =
        (1 + (ws - x₁)) * (ws + 1) + (ws - x₁) := fun x₁ ws ↦ by
    rw [reducedManufacturingCost_apply]
    have hs1 : (∑ j : Fin 1, ∑ i : Fin (numSeams j),
        (ws - ((if i.succ.val = 0 then (0 : ℝ) else x₁) -
          (if i.castSucc.val = 0 then (0 : ℝ) else x₁))) * 1) = ws - x₁ := by
      rw [Fin.sum_univ_one]
      simp [numSeams]
    have hs2 : (∑ j : Fin 1, ((numSeams j : ℝ) * ws -
        (if (Fin.last (numSeams j)).val = 0 then (0 : ℝ) else x₁))) = ws - x₁ := by
      rw [Fin.sum_univ_one]
      simp [numSeams]
    rw [hs1, hs2]; ring
  have hmid_val : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) =
      ((fun (_ : Fin 1) (i : Fin 2) ↦ if i.val = 0 then 0 else (1 / 2 : ℝ)), 1) := by
    ext j i
    · fin_cases j; fin_cases i <;> simp [p₁, p₂]; norm_num
    · simp [p₁, p₂]; norm_num
  rw [hmid_val] at hmid
  dsimp only [p₁, p₂] at hmid
  rw [hsum_eval, hsum_eval, hsum_eval] at hmid
  norm_num at hmid

end Papers.arxiv_2502_04586
