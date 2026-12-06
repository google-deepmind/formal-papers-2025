module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Åkerstedt, Harald Hultin, B. L. G.
   Jonsson, "An Array Decomposition Method for Finite Arrays with Electrically Connected
   Elements for fast Toeplitz Solvers", arXiv:2506.04710 (v1), https://arxiv.org/abs/2506.04710,
   DOI: https://doi.org/10.1109/TAP.2025.3634975. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Euclidean.Volume.Def
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Rao-Wilton-Glisson Basis Functions and EFIE Impedance Matrix

This module formalizes under standard Lean axioms the 3D Euclidean triangle geometry,
Rao-Wilton-Glisson (RWG) edge basis functions, and Electric Field Integral Equation (EFIE)
Method of Moments (MoM) impedance matrix entries from Section II of Åkerstedt, Hultin, and
Jonsson (arXiv:2506.04710v1):

1. **3D Euclidean triangle geometry**: `Point3`, `Tri3`, spatial translation `translateTri`,
   measurability and compactness of `T.closedInterior`, and finiteness of the 2D Euclidean
   Hausdorff measure `μHE[2]` on `T.closedInterior`.
2. **RWG edge basis functions**: `RWGElement`, edge length `RWGElement.edgeLength`, support
   `RWGElement.support`, vector basis function `RWGElement.eval`, surface divergence
   `RWGElement.div`, the zero net charge theorem `RWGElement.integral_div_eq_zero`, and
   spatial translation `translateRWG`.
3. **EFIE impedance matrix and invariances**: free-space Helmholtz Green's function
   `helmholtzGreen`, EFIE kernel `efieKernel`, MoM impedance matrix entry `efieImpedance`,
   unconditional product-support integrability `integrableOn_efieKernel` (including overlapping
   and self-interaction triangles), translation invariance `efieImpedance_translate`, complex
   symmetry / reciprocity `efieImpedance_symm`, and the four-term supporting-triangle
   decomposition `efieImpedance_eq_sum_triPairs`.
4. **Concrete non-degenerate witness**: `unitBowtieRWG`, an explicit planar bowtie RWG element in
   `Point3` with unit shared edge length and triangles of area `1 / 2`.

## Main declarations

* `Papers.«arxiv-2506.04710».Point3`, `Papers.«arxiv-2506.04710».Tri3`,
  `Papers.«arxiv-2506.04710».translateTri`,
  `Papers.«arxiv-2506.04710».euclideanHausdorffMeasure_closedInterior_lt_top`.
* `Papers.«arxiv-2506.04710».RWGElement`, `Papers.«arxiv-2506.04710».RWGElement.edgeLength`,
  `Papers.«arxiv-2506.04710».RWGElement.support`, `Papers.«arxiv-2506.04710».RWGElement.eval`,
  `Papers.«arxiv-2506.04710».RWGElement.div`,
  `Papers.«arxiv-2506.04710».RWGElement.integral_div_eq_zero`,
  `Papers.«arxiv-2506.04710».translateRWG`.
* `Papers.«arxiv-2506.04710».helmholtzGreen`, `Papers.«arxiv-2506.04710».efieKernel`,
  `Papers.«arxiv-2506.04710».efieImpedance`,
  `Papers.«arxiv-2506.04710».integrableOn_efieKernel`,
  `Papers.«arxiv-2506.04710».efieImpedance_translate`,
  `Papers.«arxiv-2506.04710».efieImpedance_symm`,
  `Papers.«arxiv-2506.04710».efieImpedance_symm_of_disjoint`,
  `Papers.«arxiv-2506.04710».triPairImpedance`,
  `Papers.«arxiv-2506.04710».efieImpedance_eq_sum_triPairs`.
* `Papers.«arxiv-2506.04710».unitBowtieRWG`.

## Source correspondence

* `main.tex` (Section II, `sec:Theory`):
  * Lines 240–255 (`eq:currentSum`, Eq. (1)): RWG edge basis functions and supporting triangle
    pairs (`RWGElement`, `RWGElement.support`, `RWGElement.eval`, `RWGElement.div`).
  * Lines 266–290 (`eq:MoMimpedanceMatrix`, Eqs. (2)–(3)): EFIE MoM impedance matrix entry
    `z_{mn}` and free-space Green's function (`helmholtzGreen`, `efieKernel`, `efieImpedance`).
  * Line 292 (Section II-A): symmetry of the EFIE impedance matrix (`efieImpedance_symm`,
    `efieImpedance_symm_of_disjoint`).
  * Lines 370–379: decomposition of `z_{mn}` over pairs of supporting triangles
    (`triPairImpedance`, `efieImpedance_eq_sum_triPairs`).
  * Lines 763–770 (Section II.C, `sec:Toeplitz`): translation invariance of the Green's function
    and MoM impedance entries (`helmholtzGreen_translate`, `efieImpedance_translate`).
-/

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

public section

namespace Papers.arxiv_2506_04710

/-! ### Section 1: 3D Euclidean Triangle Geometry -/

/-- Three-dimensional Euclidean space `ℝ^3`. -/
abbrev Point3 := EuclideanSpace ℝ (Fin 3)

/-- A non-degenerate triangle in `ℝ^3`, modeled as an affine `2`-simplex. -/
abbrev Tri3 := Affine.Triangle ℝ Point3

/-- Translate a triangle `T` in `ℝ^3` by a displacement vector `d`. -/
@[expose]
noncomputable def translateTri (d : Point3) (T : Tri3) : Tri3 :=
  T.map (AffineIsometryEquiv.vaddConst ℝ d).toAffineMap
    (AffineIsometryEquiv.vaddConst ℝ d).injective

/-- The vertices of `translateTri d T` are `i ↦ d + T.points i`. -/
@[simp]
theorem translateTri_points (d : Point3) (T : Tri3) (i : Fin 3) :
    (translateTri d T).points i = d + T.points i := by
  simp [translateTri, add_comm]

/-- Translating a triangle translates its closed interior by `x ↦ d + x`. -/
@[simp]
theorem translateTri_closedInterior (d : Point3) (T : Tri3) :
    (translateTri d T).closedInterior = (fun x ↦ d + x) '' T.closedInterior := by
  rw [translateTri, T.closedInterior_map (AffineIsometryEquiv.vaddConst ℝ d).injective]
  ext x
  simp [add_comm]

/-- Translating a triangle preserves its area (`Affine.Simplex.volume`). -/
@[simp]
theorem translateTri_volume (d : Point3) (T : Tri3) :
    (translateTri d T).volume = T.volume := by
  rw [Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
    Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
    translateTri_closedInterior]
  let φ : Point3 ≃ᵢ Point3 := IsometryEquiv.vaddConst d
  have hmp : MeasurePreserving φ.symm μHE[2] μHE[2] :=
    φ.symm.measurePreserving_euclideanHausdorffMeasure 2
  have hpre : (φ.symm : Point3 → Point3) ⁻¹' T.closedInterior =
      (fun x ↦ d + x) '' T.closedInterior := by
    ext x
    simp [φ, sub_eq_add_neg, add_comm]
  simp only [Measure.real, ← hpre,
    hmp.measure_preimage T.measurableSet_closedInterior.nullMeasurableSet]

/-- The closed interior of a triangle in `ℝ^3` is Borel measurable. -/
theorem measurableSet_closedInterior (T : Tri3) : MeasurableSet T.closedInterior :=
  T.measurableSet_closedInterior

/-- The closed interior of a triangle in `ℝ^3` is compact. -/
theorem isCompact_closedInterior (T : Tri3) : IsCompact T.closedInterior :=
  T.isCompact_closedInterior

private theorem euclideanHausdorffMeasure_simplex_closedInterior_lt_top :
    ∀ {n : ℕ} (s : Affine.Simplex ℝ Point3 n), μHE[n] s.closedInterior < ⊤
  | 0, s => by
      rw [s.euclideanHausdorffMeasure_closedInterior_eq_one]
      exact ENNReal.one_lt_top
  | n + 1, s => by
      rw [s.euclideanHausdorffMeasure_closedInterior 0]
      refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
        (euclideanHausdorffMeasure_simplex_closedInterior_lt_top (s.faceOpposite 0))
      exact ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))

/-- The 2D Euclidean Hausdorff measure of a triangle's closed interior is finite. -/
theorem euclideanHausdorffMeasure_closedInterior_lt_top (T : Tri3) :
    μHE[2] T.closedInterior < ⊤ :=
  euclideanHausdorffMeasure_simplex_closedInterior_lt_top T

/-- Restricting `μHE[2]` to a triangle's closed interior yields a finite measure. -/
theorem isFiniteMeasure_restrict_closedInterior (T : Tri3) :
    IsFiniteMeasure (μHE[2].restrict T.closedInterior) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact euclideanHausdorffMeasure_closedInterior_lt_top T⟩

scoped instance (T : Tri3) : IsFiniteMeasure (μHE[2].restrict T.closedInterior) :=
  isFiniteMeasure_restrict_closedInterior T

/-! ### Section 2: Rao-Wilton-Glisson (RWG) Edge Basis Functions -/

/-- A Rao-Wilton-Glisson (RWG) internal-edge basis element in `ℝ^3`, consisting of a shared
directed edge from `edgeVert0` to `edgeVert1` and two non-degenerate supporting triangles
`triPlus` and `triMinus` with opposite free vertices `freePlus` and `freeMinus` whose closed
interiors intersect in a set of 2D Euclidean Hausdorff measure zero. -/
@[ext]
structure RWGElement where
  /-- Positive supporting triangle `T^+` of the RWG basis element. -/
  triPlus : Tri3
  /-- Negative supporting triangle `T^-` of the RWG basis element. -/
  triMinus : Tri3
  /-- First endpoint of the shared internal RWG edge. -/
  edgeVert0 : Point3
  /-- Second endpoint of the shared internal RWG edge. -/
  edgeVert1 : Point3
  /-- Free vertex `r^+` of `triPlus` opposite the shared edge. -/
  freePlus : Point3
  /-- Free vertex `r^-` of `triMinus` opposite the shared edge. -/
  freeMinus : Point3
  /-- Vertex ordering of `triPlus`: `![freePlus, edgeVert0, edgeVert1]`. -/
  triPlus_eq : triPlus.points = ![freePlus, edgeVert0, edgeVert1]
  /-- Vertex ordering of `triMinus`: `![freeMinus, edgeVert1, edgeVert0]`. -/
  triMinus_eq : triMinus.points = ![freeMinus, edgeVert1, edgeVert0]
  /-- Non-degeneracy of the shared edge: `edgeVert0 ≠ edgeVert1`. -/
  edge_ne : edgeVert0 ≠ edgeVert1
  /-- Strictly positive 2D area of `triPlus`. -/
  areaPlus_pos : 0 < triPlus.volume
  /-- Strictly positive 2D area of `triMinus`. -/
  areaMinus_pos : 0 < triMinus.volume
  /-- Null overlap condition: `μHE[2] (triPlus.closedInterior ∩ triMinus.closedInterior) = 0`. -/
  inter_measure_zero : μHE[2] (triPlus.closedInterior ∩ triMinus.closedInterior) = 0

/-- Length `‖edgeVert1 - edgeVert0‖` of the shared RWG edge. -/
@[expose]
noncomputable def RWGElement.edgeLength (e : RWGElement) : ℝ :=
  ‖e.edgeVert1 - e.edgeVert0‖

/-- Unfolding lemma for `RWGElement.edgeLength`. -/
theorem RWGElement.edgeLength_def (e : RWGElement) :
    e.edgeLength = ‖e.edgeVert1 - e.edgeVert0‖ :=
  rfl

/-- The shared edge of an RWG element has strictly positive length. -/
theorem RWGElement.edgeLength_pos (e : RWGElement) : 0 < e.edgeLength :=
  norm_pos_iff.mpr (sub_ne_zero.mpr e.edge_ne.symm)

/-- Geometric support `T^+ ∪ T^-` of an RWG basis element. -/
@[expose]
noncomputable def RWGElement.support (e : RWGElement) : Set Point3 :=
  e.triPlus.closedInterior ∪ e.triMinus.closedInterior

/-- Unfolding lemma for `RWGElement.support`. -/
theorem RWGElement.support_def (e : RWGElement) :
    e.support = e.triPlus.closedInterior ∪ e.triMinus.closedInterior :=
  rfl

/-- The support of an RWG element is Borel measurable. -/
theorem RWGElement.measurableSet_support (e : RWGElement) : MeasurableSet e.support :=
  e.triPlus.measurableSet_closedInterior.union e.triMinus.measurableSet_closedInterior

/-- The support of an RWG element is compact. -/
theorem RWGElement.isCompact_support (e : RWGElement) : IsCompact e.support :=
  e.triPlus.isCompact_closedInterior.union e.triMinus.isCompact_closedInterior

/-- The support of an RWG element is closed. -/
theorem RWGElement.isClosed_support (e : RWGElement) : IsClosed e.support :=
  e.isCompact_support.isClosed

/-- The support of an RWG element is nonempty. -/
theorem RWGElement.nonempty_support (e : RWGElement) : e.support.Nonempty :=
  e.triPlus.nonempty_closedInterior.mono Set.subset_union_left

/-- The 2D Euclidean Hausdorff measure of an RWG element's support is finite. -/
theorem RWGElement.euclideanHausdorffMeasure_support_lt_top (e : RWGElement) :
    μHE[2] e.support < ⊤ :=
  measure_union_lt_top (euclideanHausdorffMeasure_closedInterior_lt_top e.triPlus)
    (euclideanHausdorffMeasure_closedInterior_lt_top e.triMinus)

/-- Restricting `μHE[2]` to `e.support` yields a finite measure. -/
instance (e : RWGElement) : IsFiniteMeasure (μHE[2].restrict e.support) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact e.euclideanHausdorffMeasure_support_lt_top⟩

/-- Evaluation `f_e(r)` of an RWG vector basis function in `ℝ^3`:
`(l / (2 A^+)) (r - r^+)` on `T^+`, `(l / (2 A^-)) (r^- - r)` on `T^- \ T^+`, and `0`
elsewhere. -/
@[expose]
noncomputable def RWGElement.eval (e : RWGElement) (r : Point3) : Point3 :=
  @ite _ (r ∈ e.triPlus.closedInterior) (Classical.propDecidable _)
    ((e.edgeLength / (2 * e.triPlus.volume)) • (r - e.freePlus))
    (@ite _ (r ∈ e.triMinus.closedInterior) (Classical.propDecidable _)
      ((e.edgeLength / (2 * e.triMinus.volume)) • (e.freeMinus - r)) 0)

/-- Unfolding lemma for `RWGElement.eval`. -/
theorem RWGElement.eval_def (e : RWGElement) (r : Point3) :
    e.eval r =
      @ite _ (r ∈ e.triPlus.closedInterior) (Classical.propDecidable _)
        ((e.edgeLength / (2 * e.triPlus.volume)) • (r - e.freePlus))
        (@ite _ (r ∈ e.triMinus.closedInterior) (Classical.propDecidable _)
          ((e.edgeLength / (2 * e.triMinus.volume)) • (e.freeMinus - r)) 0) :=
  rfl

/-- Value of `e.eval r` on the positive supporting triangle `T^+`. -/
@[simp]
theorem RWGElement.eval_of_mem_triPlus (e : RWGElement) {r : Point3}
    (hr : r ∈ e.triPlus.closedInterior) :
    e.eval r = (e.edgeLength / (2 * e.triPlus.volume)) • (r - e.freePlus) := by
  classical
  rw [e.eval_def]
  split_ifs
  rfl

/-- Value of `e.eval r` on `T^- \ T^+`. -/
@[simp]
theorem RWGElement.eval_of_mem_triMinus_diff (e : RWGElement) {r : Point3}
    (hr : r ∈ e.triMinus.closedInterior \ e.triPlus.closedInterior) :
    e.eval r = (e.edgeLength / (2 * e.triMinus.volume)) • (e.freeMinus - r) := by
  classical
  rw [e.eval_def]
  split_ifs with h1 h2
  · exact False.elim (hr.2 h1)
  · rfl
  · exact False.elim (h2 hr.1)

/-- `e.eval r` vanishes outside `e.support`. -/
@[simp]
theorem RWGElement.eval_of_notMem_support (e : RWGElement) {r : Point3}
    (hr : r ∉ e.support) :
    e.eval r = 0 := by
  classical
  rw [e.eval_def]
  split_ifs with h1 h2
  · exact False.elim (hr (Set.mem_union_left _ h1))
  · exact False.elim (hr (Set.mem_union_right _ h2))
  · rfl

/-- Surface divergence `∇_S · f_e(r)` of an RWG basis function:
`l / A^+` on `T^+`, `-(l / A^-)` on `T^- \ T^+`, and `0` elsewhere. -/
@[expose]
noncomputable def RWGElement.div (e : RWGElement) (r : Point3) : ℝ :=
  @ite _ (r ∈ e.triPlus.closedInterior) (Classical.propDecidable _)
    (e.edgeLength / e.triPlus.volume)
    (@ite _ (r ∈ e.triMinus.closedInterior) (Classical.propDecidable _)
      (-(e.edgeLength / e.triMinus.volume)) 0)

/-- Unfolding lemma for `RWGElement.div`. -/
theorem RWGElement.div_def (e : RWGElement) (r : Point3) :
    e.div r =
      @ite _ (r ∈ e.triPlus.closedInterior) (Classical.propDecidable _)
        (e.edgeLength / e.triPlus.volume)
        (@ite _ (r ∈ e.triMinus.closedInterior) (Classical.propDecidable _)
          (-(e.edgeLength / e.triMinus.volume)) 0) :=
  rfl

/-- Surface divergence `e.div r` on `T^+`. -/
@[simp]
theorem RWGElement.div_of_mem_triPlus (e : RWGElement) {r : Point3}
    (hr : r ∈ e.triPlus.closedInterior) :
    e.div r = e.edgeLength / e.triPlus.volume := by
  classical
  rw [e.div_def]
  split_ifs
  rfl

/-- Surface divergence `e.div r` on `T^- \ T^+`. -/
@[simp]
theorem RWGElement.div_of_mem_triMinus_diff (e : RWGElement) {r : Point3}
    (hr : r ∈ e.triMinus.closedInterior \ e.triPlus.closedInterior) :
    e.div r = -(e.edgeLength / e.triMinus.volume) := by
  classical
  rw [e.div_def]
  split_ifs with h1 h2
  · exact False.elim (hr.2 h1)
  · rfl
  · exact False.elim (h2 hr.1)

/-- `e.div r` vanishes outside `e.support`. -/
@[simp]
theorem RWGElement.div_of_notMem_support (e : RWGElement) {r : Point3}
    (hr : r ∉ e.support) :
    e.div r = 0 := by
  classical
  rw [e.div_def]
  split_ifs with h1 h2
  · exact False.elim (hr (Set.mem_union_left _ h1))
  · exact False.elim (hr (Set.mem_union_right _ h2))
  · rfl

/-- `e.eval` is Borel measurable on `ℝ^3`. -/
theorem RWGElement.measurable_eval (e : RWGElement) : Measurable e.eval := by
  classical
  have h1 : Measurable fun r : Point3 ↦
      (e.edgeLength / (2 * e.triPlus.volume)) • (r - e.freePlus) := by fun_prop
  have h2 : Measurable fun r : Point3 ↦
      (e.edgeLength / (2 * e.triMinus.volume)) • (e.freeMinus - r) := by fun_prop
  rw [funext e.eval_def]
  exact Measurable.ite e.triPlus.measurableSet_closedInterior h1
    (Measurable.ite e.triMinus.measurableSet_closedInterior h2 measurable_const)

/-- `e.div` is Borel measurable on `ℝ^3`. -/
theorem RWGElement.measurable_div (e : RWGElement) : Measurable e.div := by
  classical
  rw [funext e.div_def]
  exact Measurable.ite e.triPlus.measurableSet_closedInterior measurable_const
    (Measurable.ite e.triMinus.measurableSet_closedInterior measurable_const measurable_const)

/-- **RWG Zero Net Charge Theorem**: the integral of the surface divergence `∇_S · f_e` over
the support of an RWG basis element vanishes. -/
theorem RWGElement.integral_div_eq_zero (e : RWGElement) :
    ∫ r in e.support, e.div r ∂μHE[2] = 0 := by
  let A := e.triPlus.closedInterior
  let B := e.triMinus.closedInterior
  have hA : MeasurableSet A := e.triPlus.measurableSet_closedInterior
  have hB : MeasurableSet B := e.triMinus.measurableSet_closedInterior
  have hIntA : IntegrableOn e.div A μHE[2] :=
    (integrableOn_const (euclideanHausdorffMeasure_closedInterior_lt_top e.triPlus).ne).congr_fun
      (fun r hr ↦ (e.div_of_mem_triPlus hr).symm) hA
  have hBA_lt : μHE[2] (B \ A) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset)
      (euclideanHausdorffMeasure_closedInterior_lt_top e.triMinus)
  have hIntBA : IntegrableOn e.div (B \ A) μHE[2] :=
    (integrableOn_const hBA_lt.ne).congr_fun
      (fun r hr ↦ (e.div_of_mem_triMinus_diff hr).symm) (hB.diff hA)
  rw [RWGElement.support_def, ← Set.union_sdiff_self,
    setIntegral_union disjoint_sdiff_self_right (hB.diff hA) hIntA hIntBA]
  have hInt1 : ∫ r in A, e.div r ∂μHE[2] = e.edgeLength := by
    rw [setIntegral_congr_fun hA fun r hr ↦ e.div_of_mem_triPlus hr, setIntegral_const,
      smul_eq_mul, ← Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior,
      mul_div_cancel₀ _ e.areaPlus_pos.ne']
  have hBA_ae : (B \ A : Set Point3) =ᵐ[μHE[2]] B :=
    sdiff_ae_eq_self.mpr (by rw [Set.inter_comm]; exact e.inter_measure_zero)
  have hInt2 : ∫ r in B \ A, e.div r ∂μHE[2] = -e.edgeLength := by
    rw [setIntegral_congr_fun (hB.diff hA) fun r hr ↦ e.div_of_mem_triMinus_diff hr,
      setIntegral_const, smul_eq_mul, measureReal_congr hBA_ae,
      ← Affine.Simplex.volume_eq_euclideanHausdorffMeasure_real_closedInterior, mul_neg,
      mul_div_cancel₀ _ e.areaMinus_pos.ne']
  rw [hInt1, hInt2, add_neg_cancel]

/-- Translate an RWG element `e` in `ℝ^3` by a displacement vector `d`. -/
@[expose]
noncomputable def translateRWG (d : Point3) (e : RWGElement) : RWGElement where
  triPlus := translateTri d e.triPlus
  triMinus := translateTri d e.triMinus
  edgeVert0 := d + e.edgeVert0
  edgeVert1 := d + e.edgeVert1
  freePlus := d + e.freePlus
  freeMinus := d + e.freeMinus
  triPlus_eq := by ext i; fin_cases i <;> simp [e.triPlus_eq]
  triMinus_eq := by ext i; fin_cases i <;> simp [e.triMinus_eq]
  edge_ne := fun h ↦ e.edge_ne (add_left_cancel h)
  areaPlus_pos := by rw [translateTri_volume]; exact e.areaPlus_pos
  areaMinus_pos := by rw [translateTri_volume]; exact e.areaMinus_pos
  inter_measure_zero := by
    rw [translateTri_closedInterior, translateTri_closedInterior,
      ← Set.image_inter (add_right_injective d)]
    have hmp := (IsometryEquiv.vaddConst d).isometry.euclideanHausdorffMeasure_image (d := 2)
      (e.triPlus.closedInterior ∩ e.triMinus.closedInterior)
    have himg : (IsometryEquiv.vaddConst d : Point3 → Point3) ''
        (e.triPlus.closedInterior ∩ e.triMinus.closedInterior) =
        (fun x ↦ d + x) '' (e.triPlus.closedInterior ∩ e.triMinus.closedInterior) := by
      ext x; simp [add_comm]
    rw [← himg, hmp, e.inter_measure_zero]

@[simp]
theorem translateRWG_triPlus (d : Point3) (e : RWGElement) :
    (translateRWG d e).triPlus = translateTri d e.triPlus :=
  rfl

@[simp]
theorem translateRWG_triMinus (d : Point3) (e : RWGElement) :
    (translateRWG d e).triMinus = translateTri d e.triMinus :=
  rfl

@[simp]
theorem translateRWG_edgeVert0 (d : Point3) (e : RWGElement) :
    (translateRWG d e).edgeVert0 = d + e.edgeVert0 :=
  rfl

@[simp]
theorem translateRWG_edgeVert1 (d : Point3) (e : RWGElement) :
    (translateRWG d e).edgeVert1 = d + e.edgeVert1 :=
  rfl

@[simp]
theorem translateRWG_freePlus (d : Point3) (e : RWGElement) :
    (translateRWG d e).freePlus = d + e.freePlus :=
  rfl

@[simp]
theorem translateRWG_freeMinus (d : Point3) (e : RWGElement) :
    (translateRWG d e).freeMinus = d + e.freeMinus :=
  rfl

/-- Translating an RWG element preserves its shared edge length. -/
@[simp]
theorem translateRWG_edgeLength (d : Point3) (e : RWGElement) :
    (translateRWG d e).edgeLength = e.edgeLength := by
  rw [(translateRWG d e).edgeLength_def, e.edgeLength_def]
  simp [add_sub_add_left_eq_sub]

/-- Translating an RWG element translates its support by `x ↦ d + x`. -/
@[simp]
theorem translateRWG_support (d : Point3) (e : RWGElement) :
    (translateRWG d e).support = (fun x ↦ d + x) '' e.support := by
  rw [(translateRWG d e).support_def, e.support_def]
  simp [Set.image_union]

private theorem mem_translateTri_closedInterior_add (d : Point3) (T : Tri3) (r : Point3) :
    d + r ∈ (translateTri d T).closedInterior ↔ r ∈ T.closedInterior := by
  rw [translateTri_closedInterior]
  exact (add_right_injective d).mem_set_image

/-- Translating an RWG element shifts its vector basis function `eval` by `d`. -/
@[simp]
theorem translateRWG_eval (d : Point3) (e : RWGElement) (r : Point3) :
    (translateRWG d e).eval (d + r) = e.eval r := by
  classical
  simp only [RWGElement.eval_def, translateRWG_triPlus, translateRWG_triMinus,
    mem_translateTri_closedInterior_add, translateRWG_edgeLength, translateTri_volume,
    translateRWG_freePlus, translateRWG_freeMinus, add_sub_add_left_eq_sub]

/-- Translating an RWG element shifts its surface divergence `div` by `d`. -/
@[simp]
theorem translateRWG_div (d : Point3) (e : RWGElement) (r : Point3) :
    (translateRWG d e).div (d + r) = e.div r := by
  classical
  simp only [RWGElement.div_def, translateRWG_triPlus, translateRWG_triMinus,
    mem_translateTri_closedInterior_add, translateRWG_edgeLength, translateTri_volume]

/-! ### Section 3: EFIE Free-Space Green's Function and Impedance Matrix -/

/-- Three-dimensional free-space scalar Helmholtz Green's function
`G(r, r') = exp(-j k ‖r - r'‖) / (4 π ‖r - r'‖)`. -/
@[expose]
noncomputable def helmholtzGreen (k : ℝ) (r r' : Point3) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (‖r - r'‖ : ℂ)) /
    (4 * (Real.pi : ℂ) * (‖r - r'‖ : ℂ))

/-- Unfolding lemma for `helmholtzGreen`. -/
theorem helmholtzGreen_def (k : ℝ) (r r' : Point3) :
    helmholtzGreen k r r' =
      Complex.exp (-Complex.I * (k : ℂ) * (‖r - r'‖ : ℂ)) /
        (4 * (Real.pi : ℂ) * (‖r - r'‖ : ℂ)) :=
  rfl

/-- Symmetry of the free-space Helmholtz Green's function: `G(r', r) = G(r, r')`. -/
theorem helmholtzGreen_symm (k : ℝ) (r r' : Point3) :
    helmholtzGreen k r' r = helmholtzGreen k r r' := by
  simp only [helmholtzGreen_def, norm_sub_rev]

/-- Translation invariance of the free-space Helmholtz Green's function:
`G(d + r, d + r') = G(r, r')`. -/
theorem helmholtzGreen_translate (k : ℝ) (d r r' : Point3) :
    helmholtzGreen k (d + r) (d + r') = helmholtzGreen k r r' := by
  simp only [helmholtzGreen_def, add_sub_add_left_eq_sub]

/-- EFIE Method of Moments integrand kernel between RWG elements `em` (testing) and `en` (source):
`-(j η / k) (∇_S' · f_n(r')) G(r, r') (∇_S · f_m(r)) + j k η G(r, r') (f_n(r') · f_m(r))`. -/
@[expose]
noncomputable def efieKernel (k η : ℝ) (em en : RWGElement) (r r' : Point3) : ℂ :=
  -(Complex.I * (η : ℂ) / (k : ℂ)) * (en.div r' : ℂ) * helmholtzGreen k r r' * (em.div r : ℂ) +
    (Complex.I * (k : ℂ) * (η : ℂ)) * helmholtzGreen k r r' * (⟪en.eval r', em.eval r⟫ : ℂ)

/-- Unfolding lemma for `efieKernel`. -/
theorem efieKernel_def (k η : ℝ) (em en : RWGElement) (r r' : Point3) :
    efieKernel k η em en r r' =
      -(Complex.I * (η : ℂ) / (k : ℂ)) * (en.div r' : ℂ) * helmholtzGreen k r r' *
          (em.div r : ℂ) +
        (Complex.I * (k : ℂ) * (η : ℂ)) * helmholtzGreen k r r' * (⟪en.eval r', em.eval r⟫ : ℂ) :=
  rfl

/-- Symmetry of `efieKernel` under simultaneous exchange `(em, r) ↔ (en, r')`. -/
theorem efieKernel_symm (k η : ℝ) (em en : RWGElement) (r r' : Point3) :
    efieKernel k η en em r' r = efieKernel k η em en r r' := by
  simp only [efieKernel_def, helmholtzGreen_symm, real_inner_comm (em.eval r) (en.eval r')]
  ring

/-- Translation invariance of `efieKernel` under simultaneous spatial displacement by `d`. -/
theorem efieKernel_translate (k η : ℝ) (d : Point3) (em en : RWGElement) (r r' : Point3) :
    efieKernel k η (translateRWG d em) (translateRWG d en) (d + r) (d + r') =
      efieKernel k η em en r r' := by
  simp only [efieKernel_def, translateRWG_div, translateRWG_eval, helmholtzGreen_translate]

/-- EFIE Method of Moments impedance matrix entry `z_{mn}` between RWG basis elements `em` and
`en` at wavenumber `k` and free-space wave impedance `η`. -/
@[expose]
noncomputable def efieImpedance (k η : ℝ) (em en : RWGElement) : ℂ :=
  ∫ r' in en.support, ∫ r in em.support, efieKernel k η em en r r' ∂μHE[2] ∂μHE[2]

/-- Unfolding lemma for `efieImpedance`. -/
theorem efieImpedance_def (k η : ℝ) (em en : RWGElement) :
    efieImpedance k η em en =
      ∫ r' in en.support, ∫ r in em.support, efieKernel k η em en r r' ∂μHE[2] ∂μHE[2] :=
  rfl

/-- **Translation Invariance of EFIE Impedance**: displacing both RWG elements `em` and `en` by
the same vector `d` leaves `efieImpedance k η em en` unchanged. -/
theorem efieImpedance_translate (k η : ℝ) (d : Point3) (em en : RWGElement) :
    efieImpedance k η (translateRWG d em) (translateRWG d en) = efieImpedance k η em en := by
  let φ : Point3 ≃ᵢ Point3 := IsometryEquiv.vaddConst d
  have hmp : MeasurePreserving φ μHE[2] μHE[2] :=
    φ.measurePreserving_euclideanHausdorffMeasure 2
  have hemb : MeasurableEmbedding φ := φ.toHomeomorph.measurableEmbedding
  have hφ : ∀ x : Point3, φ x = d + x := fun x ↦ add_comm x d
  simp only [efieImpedance_def, translateRWG_support]
  have himg_n : (fun x ↦ d + x) '' en.support = φ '' en.support := by ext x; simp [hφ]
  have himg_m : (fun x ↦ d + x) '' em.support = φ '' em.support := by ext x; simp [hφ]
  rw [himg_n, hmp.setIntegral_image_emb hemb]
  refine setIntegral_congr_fun en.measurableSet_support fun r' _ ↦ ?_
  rw [himg_m, hmp.setIntegral_image_emb hemb]
  refine setIntegral_congr_fun em.measurableSet_support fun r _ ↦ ?_
  simp only [hφ, efieKernel_translate]

private theorem integrable_prod_of_integrableOn_support (k η : ℝ) (em en : RWGElement)
    (hInt : IntegrableOn (Function.uncurry (efieKernel k η em en))
      (em.support ×ˢ en.support)
      ((μHE[2].restrict em.support).prod (μHE[2].restrict en.support))) :
    Integrable (Function.uncurry (efieKernel k η em en))
      ((μHE[2].restrict em.support).prod (μHE[2].restrict en.support)) := by
  have hprod_eq :
      ((μHE[2].restrict em.support).prod (μHE[2].restrict en.support)).restrict
        (em.support ×ˢ en.support) =
      (μHE[2].restrict em.support).prod (μHE[2].restrict en.support) := by
    rw [← Measure.prod_restrict, Measure.restrict_restrict em.measurableSet_support,
      Measure.restrict_restrict en.measurableSet_support, Set.inter_self, Set.inter_self]
  rwa [IntegrableOn, hprod_eq] at hInt

private theorem measurable_efieKernel (k η : ℝ) (em en : RWGElement) :
    Measurable (Function.uncurry (efieKernel k η em en)) := by
  have hdiv_n : Measurable fun p : Point3 × Point3 ↦ (en.div p.2 : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (en.measurable_div.comp measurable_snd)
  have hdiv_m : Measurable fun p : Point3 × Point3 ↦ (em.div p.1 : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (em.measurable_div.comp measurable_fst)
  have hgreen : Measurable (Function.uncurry (helmholtzGreen k)) :=
    (by fun_prop : Measurable fun p : Point3 × Point3 ↦
      Complex.exp (-Complex.I * (k : ℂ) * (‖p.1 - p.2‖ : ℂ))).div
      (by fun_prop : Measurable fun p : Point3 × Point3 ↦ 4 * (Real.pi : ℂ) * (‖p.1 - p.2‖ : ℂ))
  have hinner : Measurable fun p : Point3 × Point3 ↦ (⟪en.eval p.2, em.eval p.1⟫ : ℂ) :=
    Complex.continuous_ofReal.measurable.comp ((continuous_fst.inner continuous_snd).measurable.comp
      ((en.measurable_eval.comp measurable_snd).prodMk (em.measurable_eval.comp measurable_fst)))
  exact ((measurable_const.mul hdiv_n |>.mul hgreen).mul hdiv_m).add
    ((measurable_const.mul hgreen).mul hinner)

private theorem norm_div_le (e : RWGElement) (r : Point3) :
    ‖e.div r‖ ≤ max (e.edgeLength / e.triPlus.volume) (e.edgeLength / e.triMinus.volume) := by
  classical
  rw [e.div_def]
  split_ifs
  · rw [Real.norm_of_nonneg (div_nonneg e.edgeLength_pos.le e.areaPlus_pos.le)]
    exact le_max_left _ _
  · rw [norm_neg, Real.norm_of_nonneg (div_nonneg e.edgeLength_pos.le e.areaMinus_pos.le)]
    exact le_max_right _ _
  · simp only [norm_zero]
    exact le_trans (div_nonneg e.edgeLength_pos.le e.areaPlus_pos.le) (le_max_left _ _)

private theorem exists_bound_norm_eval (e : RWGElement) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : Point3, ‖e.eval r‖ ≤ C := by
  obtain ⟨Cp, hCp⟩ := e.triPlus.isCompact_closedInterior.exists_bound_of_continuousOn
    (by fun_prop : ContinuousOn
      (fun r : Point3 ↦ (e.edgeLength / (2 * e.triPlus.volume)) • (r - e.freePlus))
      e.triPlus.closedInterior)
  obtain ⟨Cm, hCm⟩ := e.triMinus.isCompact_closedInterior.exists_bound_of_continuousOn
    (by fun_prop : ContinuousOn
      (fun r : Point3 ↦ (e.edgeLength / (2 * e.triMinus.volume)) • (e.freeMinus - r))
      e.triMinus.closedInterior)
  refine ⟨max 0 (max Cp Cm), le_max_left _ _, fun r ↦ ?_⟩
  classical
  rw [e.eval_def]
  split_ifs with h1 h2
  · exact le_trans (hCp r h1) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (hCm r h2) (le_trans (le_max_right _ _) (le_max_right _ _))
  · simp only [norm_zero, le_max_left]

private theorem integrableOn_inv_norm_closedBall_euc2 (R : ℝ) :
    IntegrableOn (fun v : EuclideanSpace ℝ (Fin 2) ↦ (‖v‖)⁻¹) (Metric.closedBall 0 R) volume := by
  have h1d : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) (Set.Icc (-|R|) |R|) volume := by
    have h0R : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 |R| :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hpos : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) (Set.Icc 0 |R|) volume := by
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (abs_nonneg R)).mp h0R).congr_set_ae
        Ioc_ae_eq_Icc.symm |>.congr_fun ?_ measurableSet_Icc
      intro x hx
      simp [abs_of_nonneg hx.1]
    have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ (-(1 / 2 : ℝ))) (Set.Icc (-|R|) 0) volume := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Set.Icc (0 : ℝ) |R| = Set.Icc (-|R|) 0 := by
        ext x; simp [neg_le]
      have hint :=
        (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr hpos
      rw [hpre] at hint
      simpa [Function.comp_def, abs_neg] using hint
    have hunion : Set.Icc (-|R|) |R| = Set.Icc (-|R|) 0 ∪ Set.Icc 0 |R| := by
      ext x; simp only [Set.mem_Icc, Set.mem_union]; constructor
      · rintro ⟨h1, h2⟩; rcases le_total x 0 with hx | hx <;> [left; right] <;> exact ⟨‹_›, ‹_›⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith [abs_nonneg R]
    rw [hunion]
    exact hneg.union hpos
  have h2d : IntegrableOn
      (fun p : ℝ × ℝ ↦ (Real.sqrt 2)⁻¹ * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ))))
      (Set.Icc (-|R|) |R| ×ˢ Set.Icc (-|R|) |R|) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (h1d.integrable.mul_prod h1d.integrable).const_mul _
  have h2d_pi : IntegrableOn
      (fun v : Fin 2 → ℝ ↦ (Real.sqrt 2)⁻¹ * (|v 0| ^ (-(1 / 2 : ℝ)) * |v 1| ^ (-(1 / 2 : ℝ))))
      ((MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) ⁻¹'
        (Set.Icc (-|R|) |R| ×ˢ Set.Icc (-|R|) |R|)) volume := by
    have hmp := MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.piFinTwo _).measurableEmbedding).mpr h2d
  have hmp_lp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (Fin 2 → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have hemb_lp : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toHomeomorph.measurableEmbedding
  have h2d_euc : IntegrableOn (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (Real.sqrt 2)⁻¹ * (|v 0| ^ (-(1 / 2 : ℝ)) * |v 1| ^ (-(1 / 2 : ℝ))))
      (WithLp.ofLp ⁻¹' ((MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) ⁻¹'
        (Set.Icc (-|R|) |R| ×ˢ Set.Icc (-|R|) |R|))) volume :=
    (hmp_lp.integrableOn_comp_preimage hemb_lp).mpr h2d_pi
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ⊆
      WithLp.ofLp ⁻¹' ((MeasurableEquiv.piFinTwo (fun _ ↦ ℝ)) ⁻¹'
        (Set.Icc (-|R|) |R| ×ˢ Set.Icc (-|R|) |R|)) := by
    intro v hv
    simp only [Metric.mem_closedBall, dist_zero_right] at hv
    have hv0 : |v 0| ≤ |R| := (PiLp.norm_apply_le v 0).trans (hv.trans (le_abs_self R))
    have hv1 : |v 1| ≤ |R| := (PiLp.norm_apply_le v 1).trans (hv.trans (le_abs_self R))
    simp only [Set.mem_preimage, MeasurableEquiv.piFinTwo_apply, Set.mem_prod, Set.mem_Icc]
    exact ⟨abs_le.mp hv0, abs_le.mp hv1⟩
  refine (h2d_euc.mono_set hsub).mono' (by fun_prop) ?_
  have hmp_full := (MeasureTheory.volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp hmp_lp
  have hzero0 : volume {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} = 0 := by
    have hpre : (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) ∘
        (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)) ⁻¹' ({0} ×ˢ Set.univ) =
        {v : EuclideanSpace ℝ (Fin 2) | v 0 = 0} := by ext v; simp
    rw [← hpre, hmp_full.measure_preimage (by measurability)]
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have hzero1 : volume {v : EuclideanSpace ℝ (Fin 2) | v 1 = 0} = 0 := by
    have hpre : (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ) ∘
        (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)) ⁻¹' (Set.univ ×ˢ {0}) =
        {v : EuclideanSpace ℝ (Fin 2) | v 1 = 0} := by ext v; simp
    rw [← hpre, hmp_full.measure_preimage (by measurability)]
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  have hae : ∀ᵐ v ∂(volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)),
      v 0 ≠ 0 ∧ v 1 ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_closedBall]
    have h0 : ∀ᵐ v : EuclideanSpace ℝ (Fin 2) ∂volume, v 0 ≠ 0 := ae_iff.mpr (by simpa using hzero0)
    have h1 : ∀ᵐ v : EuclideanSpace ℝ (Fin 2) ∂volume, v 1 ≠ 0 := ae_iff.mpr (by simpa using hzero1)
    filter_upwards [h0, h1] with v hv0 hv1 _ using ⟨hv0, hv1⟩
  filter_upwards [hae] with v ⟨hv0, hv1⟩
  have hnorm_sq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  have hsq_ge : 2 * |v 0| * |v 1| ≤ ‖v‖ ^ 2 := by
    rw [hnorm_sq]
    nlinarith [sq_nonneg (|v 0| - |v 1|), sq_abs (v 0), sq_abs (v 1)]
  have hrhs_pos : 0 < Real.sqrt 2 * (|v 0| ^ (1 / 2 : ℝ) * |v 1| ^ (1 / 2 : ℝ)) := by positivity
  have hrhs_sq :
      (Real.sqrt 2 * (|v 0| ^ (1 / 2 : ℝ) * |v 1| ^ (1 / 2 : ℝ))) ^ 2 = 2 * |v 0| * |v 1| := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    norm_num; ring
  have hle : Real.sqrt 2 * (|v 0| ^ (1 / 2 : ℝ) * |v 1| ^ (1 / 2 : ℝ)) ≤ ‖v‖ := by
    nlinarith [sq_nonneg (‖v‖ - Real.sqrt 2 * (|v 0| ^ (1 / 2 : ℝ) * |v 1| ^ (1 / 2 : ℝ))),
      norm_nonneg v]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
  calc (‖v‖)⁻¹ ≤ (Real.sqrt 2 * (|v 0| ^ (1 / 2 : ℝ) * |v 1| ^ (1 / 2 : ℝ)))⁻¹ :=
        inv_anti₀ hrhs_pos hle
    _ = (Real.sqrt 2)⁻¹ * (|v 0| ^ (-(1 / 2 : ℝ)) * |v 1| ^ (-(1 / 2 : ℝ))) := by
        rw [mul_inv, mul_inv, Real.rpow_neg (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]

private theorem eNorm_eq_ofReal_norm {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖x‖ₑ = ENNReal.ofReal ‖x‖ := by
  rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]
  rfl

private theorem eNorm_inv_real_norm_le {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ‖(‖x‖)⁻¹‖ₑ ≤ (‖x‖ₑ)⁻¹ := by
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
      ENNReal.ofReal_inv_of_pos hpos, eNorm_eq_ofReal_norm]

private theorem eNorm_inv_real_norm_of_ne {E : Type*} [NormedAddCommGroup E] {x : E} (hx : x ≠ 0) :
    (‖x‖ₑ)⁻¹ = ‖(‖x‖)⁻¹‖ₑ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    ENNReal.ofReal_inv_of_pos hpos, eNorm_eq_ofReal_norm]

private theorem exists_lintegral_inv_dist_tri_bound (T : Tri3) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ r' : Point3,
      ∫⁻ r in T.closedInterior, (‖r - r'‖ₑ)⁻¹ ∂μHE[2] ≤ M := by
  let S : AffineSubspace ℝ Point3 := affineSpan ℝ (Set.range T.points)
  let W : Submodule ℝ Point3 := S.direction
  have hfin : Module.finrank ℝ W = 2 := by
    change Module.finrank ℝ (affineSpan ℝ (Set.range T.points)).direction = 2
    rw [direction_affineSpan]
    exact T.independent.finrank_vectorSpan (Fintype.card_fin 3)
  let b : OrthonormalBasis (Fin 2) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hfin)
  let p₀ : Point3 := T.points 0
  let ι : EuclideanSpace ℝ (Fin 2) → Point3 := fun u ↦ p₀ + (b.repr.symm u : Point3)
  have hiso : Isometry ι := by
    refine Isometry.of_dist_eq fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : ι u - ι v = (b.repr.symm (u - v) : Point3) := by
      simp [ι, map_sub]
    rw [hsub]
    exact b.repr.symm.norm_map (u - v)
  have hemb : MeasurableEmbedding ι := hiso.isClosedEmbedding.measurableEmbedding
  have hrange : T.closedInterior ⊆ Set.range ι := by
    intro r hr
    have hrS : r ∈ S := T.closedInterior_subset_affineSpan hr
    have hp0S : p₀ ∈ S := subset_affineSpan ℝ _ (Set.mem_range_self 0)
    have hmem : r -ᵥ p₀ ∈ W := AffineSubspace.vsub_mem_direction hrS hp0S
    refine ⟨b.repr ⟨r -ᵥ p₀, hmem⟩, ?_⟩
    simp [ι, vsub_eq_sub]
  let K : Set (EuclideanSpace ℝ (Fin 2)) := ι ⁻¹' T.closedInterior
  have himgK : ι '' K = T.closedInterior := by
    ext r; constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · intro hr; obtain ⟨u, rfl⟩ := hrange hr; exact ⟨u, hr, rfl⟩
  have hK_meas : MeasurableSet K :=
    T.measurableSet_closedInterior.preimage hiso.continuous.measurable
  have hT_bdd : Bornology.IsBounded T.closedInterior := T.isCompact_closedInterior.isBounded
  obtain ⟨R₀, hR₀⟩ := hT_bdd.subset_closedBall p₀
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_sub : K ⊆ Metric.closedBall 0 R := by
    intro u hu
    have hdist : dist (ι u) p₀ ≤ R₀ := hR₀ hu
    have hnorm : ‖u‖ = dist (ι u) p₀ := by
      rw [dist_eq_norm]
      have : ι u - p₀ = (b.repr.symm u : Point3) := by simp [ι]
      rw [this]
      exact (b.repr.symm.norm_map u).symm
    simp only [Metric.mem_closedBall, dist_zero_right, hnorm]
    exact hdist.trans (le_max_left _ _)
  let M : ℝ≥0∞ :=
    (∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 * R), (‖v‖ₑ)⁻¹ ∂volume) +
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) * (ENNReal.ofReal R)⁻¹
  refine ⟨M, ?_, fun r' ↦ ?_⟩
  · have hInt := integrableOn_inv_norm_closedBall_euc2 (3 * R)
    have h1 : (∫⁻ v in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 * R),
        (‖v‖ₑ)⁻¹ ∂volume) < ⊤ := by
      have hae0 : ∀ᵐ v : EuclideanSpace ℝ (Fin 2) ∂volume, v ≠ 0 := by
        rw [ae_iff]; simp
      have hae : ∀ᵐ v ∂(volume.restrict
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 * R))),
          (‖v‖ₑ)⁻¹ = ‖(‖v‖)⁻¹‖ₑ := by
        filter_upwards [ae_restrict_of_ae hae0] with v hv
        exact eNorm_inv_real_norm_of_ne hv
      rw [lintegral_congr_ae hae]
      exact hInt.2
    have h2 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) < ⊤ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).measure_lt_top
    have h3 : (ENNReal.ofReal R)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hR_pos)
    exact ENNReal.add_lt_top.mpr ⟨h1, ENNReal.mul_lt_top h2 h3⟩
  · have hmap : μHE[2].restrict (ι '' K) = Measure.map ι (volume.restrict K) := by
      ext s hs
      rw [Measure.restrict_apply hs, Measure.map_apply hemb.measurable hs,
        Measure.restrict_apply (hemb.measurable hs)]
      have himg : s ∩ (ι '' K) = ι '' (ι ⁻¹' s ∩ K) := by
        ext x; constructor
        · rintro ⟨hx, u, hu, rfl⟩; exact ⟨u, ⟨hx, hu⟩, rfl⟩
        · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, u, h2, rfl⟩
      rw [himg, hiso.euclideanHausdorffMeasure_image,
        EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    have hlhs : ∫⁻ r in T.closedInterior, (‖r - r'‖ₑ)⁻¹ ∂μHE[2] =
        ∫⁻ u in K, (‖ι u - r'‖ₑ)⁻¹ ∂volume := by
      rw [← himgK, hmap, lintegral_map (by fun_prop) hemb.measurable]
    rw [hlhs]
    let w₀ : W := W.orthogonalProjectionOnto (r' - p₀)
    let u₀ : EuclideanSpace ℝ (Fin 2) := b.repr w₀
    have hle_norm : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u - u₀‖ ≤ ‖ι u - r'‖ := by
      intro u
      have hw_mem : (b.repr.symm (u - u₀) : Point3) ∈ W := (b.repr.symm (u - u₀)).2
      have horth : (r' - p₀) - (w₀ : Point3) ∈ Wᗮ :=
        Submodule.sub_starProjection_mem_orthogonal (r' - p₀)
      have hinner : ⟪(b.repr.symm (u - u₀) : Point3), (r' - p₀) - (w₀ : Point3)⟫ = 0 :=
        (Submodule.mem_orthogonal W _).mp horth _ hw_mem
      have hsplit :
          ι u - r' = (b.repr.symm (u - u₀) : Point3) - ((r' - p₀) - (w₀ : Point3)) := by
        have hw0 : (b.repr.symm u₀ : Point3) = w₀ := by simp [u₀]
        simp only [ι, map_sub, Submodule.coe_sub, hw0]
        abel
      have hsq : ‖ι u - r'‖ ^ 2 =
          ‖(b.repr.symm (u - u₀) : Point3)‖ ^ 2 + ‖(r' - p₀) - (w₀ : Point3)‖ ^ 2 := by
        rw [hsplit, norm_sub_sq_real, hinner]; ring
      have hnorm_u : ‖(b.repr.symm (u - u₀) : Point3)‖ = ‖u - u₀‖ :=
        b.repr.symm.norm_map (u - u₀)
      nlinarith [sq_nonneg ‖(r' - p₀) - (w₀ : Point3)‖, norm_nonneg (u - u₀),
        norm_nonneg (ι u - r')]
    have hle_eNorm : ∀ u : EuclideanSpace ℝ (Fin 2), (‖ι u - r'‖ₑ)⁻¹ ≤ (‖u - u₀‖ₑ)⁻¹ := by
      intro u
      refine ENNReal.inv_le_inv.mpr ?_
      rw [eNorm_eq_ofReal_norm, eNorm_eq_ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hle_norm u)
    calc ∫⁻ u in K, (‖ι u - r'‖ₑ)⁻¹ ∂volume
        ≤ ∫⁻ u in K, (‖u - u₀‖ₑ)⁻¹ ∂volume := setLIntegral_mono' hK_meas fun u _ ↦ hle_eNorm u
      _ ≤ M := by
          rcases le_or_gt ‖u₀‖ (2 * R) with hu0 | hu0
          · let φ := IsometryEquiv.vaddConst (-u₀)
            have hsub : φ '' K ⊆ Metric.closedBall 0 (3 * R) := by
              rintro v ⟨u, hu, rfl⟩
              have huR : ‖u‖ ≤ R := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub hu
              simp only [Metric.mem_closedBall, dist_zero_right, φ, IsometryEquiv.vaddConst_apply,
                vadd_eq_add]
              calc ‖u + -u₀‖ = ‖u - u₀‖ := by rw [sub_eq_add_neg]
                _ ≤ ‖u‖ + ‖u₀‖ := norm_sub_le u u₀
                _ ≤ 3 * R := by linarith
            have hmp :
                MeasurePreserving φ (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume := by
              simpa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using
                φ.measurePreserving_euclideanHausdorffMeasure 2
            have hemb_sub : MeasurableEmbedding φ := φ.toHomeomorph.measurableEmbedding
            have htrans : ∫⁻ u in K, (‖u - u₀‖ₑ)⁻¹ ∂volume =
                ∫⁻ v in φ '' K, (‖v‖ₑ)⁻¹ ∂volume := by
              have hpre : φ ⁻¹' (φ '' K) = K := φ.preimage_image K
              have h1 : ∫⁻ u in K, (‖u - u₀‖ₑ)⁻¹ ∂volume =
                  ∫⁻ u in φ ⁻¹' (φ '' K), (‖φ u‖ₑ)⁻¹ ∂volume := by
                rw [hpre]
                refine setLIntegral_congr_fun hK_meas fun u _ ↦ ?_
                simp [φ, sub_eq_add_neg, vadd_eq_add]
              rw [h1]
              exact hmp.setLIntegral_comp_preimage_emb hemb_sub (fun v ↦ (‖v‖ₑ)⁻¹) (φ '' K)
            rw [htrans]
            exact (lintegral_mono_set hsub).trans le_self_add
          · have hbound : ∀ u ∈ K, (‖u - u₀‖ₑ)⁻¹ ≤ (ENNReal.ofReal R)⁻¹ := by
              intro u hu
              have huR : ‖u‖ ≤ R := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub hu
              have hge : R ≤ ‖u - u₀‖ := by
                have h1 : ‖u₀‖ - ‖u‖ ≤ ‖u - u₀‖ := by
                  rw [norm_sub_rev]; exact norm_sub_norm_le u₀ u
                linarith
              refine ENNReal.inv_le_inv.mpr ?_
              rw [eNorm_eq_ofReal_norm]
              exact ENNReal.ofReal_le_ofReal hge
            calc ∫⁻ u in K, (‖u - u₀‖ₑ)⁻¹ ∂volume
                ≤ ∫⁻ _ in K, (ENNReal.ofReal R)⁻¹ ∂volume := setLIntegral_mono_ae' hK_meas
                    (Filter.Eventually.of_forall fun u hu ↦ hbound u hu)
              _ = (ENNReal.ofReal R)⁻¹ * volume K := by
                  rw [setLIntegral_const, mul_comm]
              _ ≤ (ENNReal.ofReal R)⁻¹ *
                    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
                  mul_le_mul_of_nonneg_left (measure_mono hK_sub) bot_le
              _ = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) *
                    (ENNReal.ofReal R)⁻¹ := mul_comm _ _
              _ ≤ M := le_add_self

private theorem norm_helmholtzGreen (k : ℝ) (r r' : Point3) :
    ‖helmholtzGreen k r r'‖ = (4 * Real.pi)⁻¹ * (‖r - r'‖)⁻¹ := by
  rw [helmholtzGreen_def, norm_div]
  have hexp :
      ‖Complex.exp (-Complex.I * (k : ℂ) * (‖r - r'‖ : ℂ))‖ = 1 := by
    have hrew :
        -Complex.I * (k : ℂ) * (‖r - r'‖ : ℂ) = ((-(k * ‖r - r'‖) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hrew, Complex.norm_exp_ofReal_mul_I]
  have hden : ‖4 * (Real.pi : ℂ) * (‖r - r'‖ : ℂ)‖ = 4 * Real.pi * ‖r - r'‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (norm_nonneg (r - r'))]
    norm_num
  rw [hexp, hden, one_div, mul_inv, mul_comm]

/-- For any two RWG elements `em` and `en` (including overlapping or coinciding triangles), the
EFIE kernel is integrable on `em.support ×ˢ en.support` with respect to the product surface
measure. -/
theorem integrableOn_efieKernel (k η : ℝ) (em en : RWGElement) :
    IntegrableOn (Function.uncurry (efieKernel k η em en))
      (em.support ×ˢ en.support)
      ((μHE[2].restrict em.support).prod (μHE[2].restrict en.support)) := by
  have hinv_supp : Integrable (fun p : Point3 × Point3 ↦ (‖p.1 - p.2‖)⁻¹)
      ((μHE[2].restrict em.support).prod (μHE[2].restrict en.support)) := by
    refine ⟨by fun_prop, ?_⟩
    obtain ⟨Mp, hMp_lt, hMp_le⟩ := exists_lintegral_inv_dist_tri_bound em.triPlus
    obtain ⟨Mm, hMm_lt, hMm_le⟩ := exists_lintegral_inv_dist_tri_bound em.triMinus
    have hM : Mp + Mm < ⊤ := ENNReal.add_lt_top.mpr ⟨hMp_lt, hMm_lt⟩
    have hinner : ∀ r' : Point3, ∫⁻ r in em.support, (‖r - r'‖ₑ)⁻¹ ∂μHE[2] ≤ Mp + Mm := by
      intro r'
      rw [em.support_def]
      calc ∫⁻ r, (‖r - r'‖ₑ)⁻¹ ∂(μHE[2].restrict
              (em.triPlus.closedInterior ∪ em.triMinus.closedInterior))
          ≤ ∫⁻ r, (‖r - r'‖ₑ)⁻¹ ∂(μHE[2].restrict em.triPlus.closedInterior +
              μHE[2].restrict em.triMinus.closedInterior) :=
            lintegral_mono'
              (Measure.restrict_union_le em.triPlus.closedInterior em.triMinus.closedInterior)
              le_rfl
        _ = (∫⁻ r in em.triPlus.closedInterior, (‖r - r'‖ₑ)⁻¹ ∂μHE[2]) +
              (∫⁻ r in em.triMinus.closedInterior, (‖r - r'‖ₑ)⁻¹ ∂μHE[2]) :=
            lintegral_add_measure _ _ _
        _ ≤ Mp + Mm := add_le_add (hMp_le r') (hMm_le r')
    rw [HasFiniteIntegral]
    have hswap : ∫⁻ p : Point3 × Point3, ‖(‖p.1 - p.2‖)⁻¹‖ₑ
        ∂((μHE[2].restrict em.support).prod (μHE[2].restrict en.support)) ≤
        ∫⁻ r' in en.support, ∫⁻ r in em.support, (‖r - r'‖ₑ)⁻¹ ∂μHE[2] ∂μHE[2] := by
      rw [lintegral_prod_symm _ (by fun_prop)]
      exact lintegral_mono fun r' ↦ lintegral_mono fun r ↦ eNorm_inv_real_norm_le (r - r')
    calc ∫⁻ p : Point3 × Point3, ‖(‖p.1 - p.2‖)⁻¹‖ₑ
          ∂((μHE[2].restrict em.support).prod (μHE[2].restrict en.support))
        ≤ ∫⁻ r' in en.support, ∫⁻ r in em.support, (‖r - r'‖ₑ)⁻¹ ∂μHE[2] ∂μHE[2] := hswap
      _ ≤ ∫⁻ _ in en.support, (Mp + Mm) ∂μHE[2] :=
          setLIntegral_mono_ae' en.measurableSet_support
            (Filter.Eventually.of_forall fun r' _ ↦ hinner r')
      _ = (Mp + Mm) * μHE[2] en.support := by rw [setLIntegral_const, mul_comm]
      _ < ⊤ := ENNReal.mul_lt_top hM en.euclideanHausdorffMeasure_support_lt_top
  obtain ⟨Cm_eval, hCm_nonneg, hCm_eval⟩ := exists_bound_norm_eval em
  obtain ⟨Cn_eval, hCn_nonneg, hCn_eval⟩ := exists_bound_norm_eval en
  set Dm := max (em.edgeLength / em.triPlus.volume) (em.edgeLength / em.triMinus.volume)
  set Dn := max (en.edgeLength / en.triPlus.volume) (en.edgeLength / en.triMinus.volume)
  set C := (‖-(Complex.I * (η : ℂ) / (k : ℂ))‖ * Dn * Dm +
      ‖Complex.I * (k : ℂ) * (η : ℂ)‖ * (Cn_eval * Cm_eval)) * (4 * Real.pi)⁻¹
  have hdom : Integrable (fun p : Point3 × Point3 ↦ C * (‖p.1 - p.2‖)⁻¹)
      ((μHE[2].restrict em.support).prod (μHE[2].restrict en.support)) :=
    hinv_supp.const_mul C
  have hprod_eq :
      ((μHE[2].restrict em.support).prod (μHE[2].restrict en.support)).restrict
        (em.support ×ˢ en.support) =
      (μHE[2].restrict em.support).prod (μHE[2].restrict en.support) := by
    rw [← Measure.prod_restrict, Measure.restrict_restrict em.measurableSet_support,
      Measure.restrict_restrict en.measurableSet_support, Set.inter_self, Set.inter_self]
  rw [IntegrableOn, hprod_eq]
  refine hdom.mono' (measurable_efieKernel k η em en).aestronglyMeasurable ?_
  filter_upwards with p
  change ‖efieKernel k η em en p.1 p.2‖ ≤ C * (‖p.1 - p.2‖)⁻¹
  rw [efieKernel_def]
  have hG : ‖helmholtzGreen k p.1 p.2‖ = (4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹ :=
    norm_helmholtzGreen k p.1 p.2
  have h1 : ‖-(Complex.I * (η : ℂ) / (k : ℂ)) * (en.div p.2 : ℂ) *
      helmholtzGreen k p.1 p.2 * (em.div p.1 : ℂ)‖ ≤
      ‖-(Complex.I * (η : ℂ) / (k : ℂ))‖ * Dn * Dm * ((4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hG]
    have hDm : ‖em.div p.1‖ ≤ Dm := norm_div_le em p.1
    have hDn : ‖en.div p.2‖ ≤ Dn := norm_div_le en p.2
    have hDn_nn : 0 ≤ Dn := le_trans (norm_nonneg _) hDn
    have hk : 0 ≤ ‖-(Complex.I * (η : ℂ) / (k : ℂ))‖ := norm_nonneg _
    have hp : 0 ≤ (4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹ := by positivity
    calc ‖-(Complex.I * (η : ℂ) / (k : ℂ))‖ * ‖en.div p.2‖ *
          ((4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹) * ‖em.div p.1‖
        = ‖-(Complex.I * (η : ℂ) / (k : ℂ))‖ * ‖en.div p.2‖ * ‖em.div p.1‖ *
            ((4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹) := by ring
      _ ≤ ‖-(Complex.I * (η : ℂ) / (k : ℂ))‖ * Dn * Dm *
            ((4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹) := by
          gcongr
  have h2 : ‖(Complex.I * (k : ℂ) * (η : ℂ)) * helmholtzGreen k p.1 p.2 *
      (⟪en.eval p.2, em.eval p.1⟫ : ℂ)‖ ≤
      ‖Complex.I * (k : ℂ) * (η : ℂ)‖ * (Cn_eval * Cm_eval) *
        ((4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹) := by
    rw [norm_mul, norm_mul, Complex.norm_real, hG]
    have hinner : ‖⟪en.eval p.2, em.eval p.1⟫‖ ≤ Cn_eval * Cm_eval :=
      le_trans (abs_real_inner_le_norm _ _)
        (mul_le_mul (hCn_eval p.2) (hCm_eval p.1) (norm_nonneg _) hCn_nonneg)
    have hp : 0 ≤ (4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹ := by positivity
    calc ‖Complex.I * (k : ℂ) * (η : ℂ)‖ * ((4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹) *
          ‖⟪en.eval p.2, em.eval p.1⟫‖
        = ‖Complex.I * (k : ℂ) * (η : ℂ)‖ * ‖⟪en.eval p.2, em.eval p.1⟫‖ *
            ((4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹) := by ring
      _ ≤ ‖Complex.I * (k : ℂ) * (η : ℂ)‖ * (Cn_eval * Cm_eval) *
            ((4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹) := by
          gcongr
  calc ‖-(Complex.I * (η : ℂ) / (k : ℂ)) * (en.div p.2 : ℂ) * helmholtzGreen k p.1 p.2 *
          (em.div p.1 : ℂ) +
        (Complex.I * (k : ℂ) * (η : ℂ)) * helmholtzGreen k p.1 p.2 *
          (⟪en.eval p.2, em.eval p.1⟫ : ℂ)‖
      ≤ ‖-(Complex.I * (η : ℂ) / (k : ℂ))‖ * Dn * Dm * ((4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹) +
          ‖Complex.I * (k : ℂ) * (η : ℂ)‖ * (Cn_eval * Cm_eval) *
            ((4 * Real.pi)⁻¹ * (‖p.1 - p.2‖)⁻¹) := le_trans (norm_add_le _ _) (add_le_add h1 h2)
    _ = C * (‖p.1 - p.2‖)⁻¹ := by simp only [C]; ring

/-- When two RWG elements `em` and `en` have disjoint supports, the EFIE kernel is integrable on
`em.support ×ˢ en.support` with respect to the product surface measure. -/
theorem integrableOn_efieKernel_of_disjoint (k η : ℝ) (em en : RWGElement)
    (_hdisj : Disjoint em.support en.support) :
    IntegrableOn (Function.uncurry (efieKernel k η em en))
      (em.support ×ˢ en.support)
      ((μHE[2].restrict em.support).prod (μHE[2].restrict en.support)) :=
  integrableOn_efieKernel k η em en

/-- **Reciprocity / Complex Symmetry of EFIE Impedance**: for any two RWG elements `em` and `en`,
`efieImpedance k η em en = efieImpedance k η en em`. -/
theorem efieImpedance_symm (k η : ℝ) (em en : RWGElement) :
    efieImpedance k η em en = efieImpedance k η en em := by
  have hInt' :=
    integrable_prod_of_integrableOn_support k η em en (integrableOn_efieKernel k η em en)
  have hswap : Integrable (Function.uncurry fun r' r ↦ efieKernel k η em en r r')
      ((μHE[2].restrict en.support).prod (μHE[2].restrict em.support)) :=
    hInt'.swap
  rw [efieImpedance_def, integral_integral_swap hswap, efieImpedance_def]
  refine setIntegral_congr_fun em.measurableSet_support fun r _ ↦ ?_
  refine setIntegral_congr_fun en.measurableSet_support fun r' _ ↦ ?_
  exact (efieKernel_symm k η em en r r').symm

/-- **Reciprocity / Complex Symmetry for Disjoint Supports**: for any two RWG elements with
disjoint supports, `efieImpedance k η em en = efieImpedance k η en em`. -/
theorem efieImpedance_symm_of_disjoint (k η : ℝ) (em en : RWGElement)
    (_hdisj : Disjoint em.support en.support) :
    efieImpedance k η em en = efieImpedance k η en em :=
  efieImpedance_symm k η em en

/-- Triangle-pair EFIE impedance integral over a pair of supporting triangles `(Tm, Tn)`. -/
@[expose]
noncomputable def triPairImpedance (k η : ℝ) (em en : RWGElement) (Tm Tn : Set Point3) : ℂ :=
  ∫ r' in Tn, ∫ r in Tm, efieKernel k η em en r r' ∂μHE[2] ∂μHE[2]

/-- Unfolding lemma for `triPairImpedance`. -/
theorem triPairImpedance_def (k η : ℝ) (em en : RWGElement) (Tm Tn : Set Point3) :
    triPairImpedance k η em en Tm Tn =
      ∫ r' in Tn, ∫ r in Tm, efieKernel k η em en r r' ∂μHE[2] ∂μHE[2] :=
  rfl

private theorem setIntegral_union_of_inter_null {g : Point3 → ℂ} {A B : Set Point3}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : μHE[2] (A ∩ B) = 0)
    (hg : IntegrableOn g (A ∪ B) μHE[2]) :
    ∫ x in A ∪ B, g x ∂μHE[2] = (∫ x in A, g x ∂μHE[2]) + (∫ x in B, g x ∂μHE[2]) := by
  have hBA_ae : (B \ A : Set Point3) =ᵐ[μHE[2]] B :=
    sdiff_ae_eq_self.mpr (by rw [Set.inter_comm]; exact hAB)
  rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right (hB.diff hA)
    (hg.mono_set Set.subset_union_left)
    (hg.mono_set (Set.sdiff_subset.trans Set.subset_union_right)),
    setIntegral_congr_set hBA_ae]

private theorem doubleIntegral_union_left {F : Point3 → Point3 → ℂ} {A B C : Set Point3}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : μHE[2] (A ∩ B) = 0)
    (hA_lt : μHE[2] A < ⊤) (hB_lt : μHE[2] B < ⊤) (hC_lt : μHE[2] C < ⊤)
    (hInt : Integrable (Function.uncurry F)
      ((μHE[2].restrict (A ∪ B)).prod (μHE[2].restrict C))) :
    ∫ r' in C, (∫ r in A ∪ B, F r r' ∂μHE[2]) ∂μHE[2] =
      (∫ r' in C, ∫ r in A, F r r' ∂μHE[2] ∂μHE[2]) +
        (∫ r' in C, ∫ r in B, F r r' ∂μHE[2] ∂μHE[2]) := by
  have : IsFiniteMeasure (μHE[2].restrict (A ∪ B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_union_lt_top hA_lt hB_lt⟩
  have : IsFiniteMeasure (μHE[2].restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hA_lt⟩
  have : IsFiniteMeasure (μHE[2].restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB_lt⟩
  have : IsFiniteMeasure (μHE[2].restrict C) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hC_lt⟩
  have hIntA : Integrable (Function.uncurry F)
      ((μHE[2].restrict A).prod (μHE[2].restrict C)) :=
    hInt.mono_measure
      (Measure.prod_mono (Measure.restrict_mono Set.subset_union_left le_rfl) le_rfl)
  have hIntB : Integrable (Function.uncurry F)
      ((μHE[2].restrict B).prod (μHE[2].restrict C)) :=
    hInt.mono_measure
      (Measure.prod_mono (Measure.restrict_mono Set.subset_union_right le_rfl) le_rfl)
  have hae : ∀ᵐ r' ∂(μHE[2].restrict C),
      (∫ r in A ∪ B, F r r' ∂μHE[2]) =
        (∫ r in A, F r r' ∂μHE[2]) + (∫ r in B, F r r' ∂μHE[2]) := by
    filter_upwards [hInt.prod_left_ae] with r' hr'
    exact setIntegral_union_of_inter_null hA hB hAB hr'
  rw [integral_congr_ae hae]
  exact integral_add hIntA.integral_prod_right hIntB.integral_prod_right

/-- **Four-Term Supporting-Triangle Decomposition**: the EFIE impedance `efieImpedance k η em en`
decomposes as the sum of `triPairImpedance` over `(T_m^+, T_m^-) × (T_n^+, T_n^-)`. -/
theorem efieImpedance_eq_sum_triPairs (k η : ℝ) (em en : RWGElement) :
    efieImpedance k η em en =
      triPairImpedance k η em en em.triPlus.closedInterior en.triPlus.closedInterior +
      triPairImpedance k η em en em.triPlus.closedInterior en.triMinus.closedInterior +
      triPairImpedance k η em en em.triMinus.closedInterior en.triPlus.closedInterior +
      triPairImpedance k η em en em.triMinus.closedInterior en.triMinus.closedInterior := by
  have hInt' :=
    integrable_prod_of_integrableOn_support k η em en (integrableOn_efieKernel k η em en)
  have houter : IntegrableOn (fun r' ↦ ∫ r in em.support, efieKernel k η em en r r' ∂μHE[2])
      en.support μHE[2] :=
    hInt'.integral_prod_right
  rw [efieImpedance_def, RWGElement.support_def en,
    setIntegral_union_of_inter_null en.triPlus.measurableSet_closedInterior
      en.triMinus.measurableSet_closedInterior en.inter_measure_zero houter]
  have hInt_np : Integrable (Function.uncurry (efieKernel k η em en))
      ((μHE[2].restrict em.support).prod (μHE[2].restrict en.triPlus.closedInterior)) :=
    hInt'.mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono Set.subset_union_left le_rfl))
  have hInt_nm : Integrable (Function.uncurry (efieKernel k η em en))
      ((μHE[2].restrict em.support).prod (μHE[2].restrict en.triMinus.closedInterior)) :=
    hInt'.mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono Set.subset_union_right le_rfl))
  have hmp_lt := euclideanHausdorffMeasure_closedInterior_lt_top em.triPlus
  have hmm_lt := euclideanHausdorffMeasure_closedInterior_lt_top em.triMinus
  rw [RWGElement.support_def em,
    doubleIntegral_union_left em.triPlus.measurableSet_closedInterior
      em.triMinus.measurableSet_closedInterior em.inter_measure_zero hmp_lt hmm_lt
      (euclideanHausdorffMeasure_closedInterior_lt_top en.triPlus) hInt_np,
    doubleIntegral_union_left em.triPlus.measurableSet_closedInterior
      em.triMinus.measurableSet_closedInterior em.inter_measure_zero hmp_lt hmm_lt
      (euclideanHausdorffMeasure_closedInterior_lt_top en.triMinus) hInt_nm]
  simp only [triPairImpedance_def]
  ring

/-- Four-term supporting-triangle decomposition when `em` and `en` have disjoint supports. -/
theorem efieImpedance_eq_sum_triPairs_of_disjoint (k η : ℝ) (em en : RWGElement)
    (_hdisj : Disjoint em.support en.support) :
    efieImpedance k η em en =
      triPairImpedance k η em en em.triPlus.closedInterior en.triPlus.closedInterior +
      triPairImpedance k η em en em.triPlus.closedInterior en.triMinus.closedInterior +
      triPairImpedance k η em en em.triMinus.closedInterior en.triPlus.closedInterior +
      triPairImpedance k η em en em.triMinus.closedInterior en.triMinus.closedInterior :=
  efieImpedance_eq_sum_triPairs k η em en

end Papers.arxiv_2506_04710

end

/-! ### Section 4: Concrete Non-Degenerate Intended-Domain Witness (`unitBowtieRWG`) -/

public section

namespace Papers.arxiv_2506_04710

private theorem affineIndependent_three_of_coords {p0 p1 p2 : Point3}
    (h01_0 : (p1 -ᵥ p0) 0 ≠ 0) (h01_1 : (p1 -ᵥ p0) 1 = 0)
    (h02_1 : (p2 -ᵥ p0) 1 ≠ 0) :
    AffineIndependent ℝ ![p0, p1, p2] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    decide
  have h0 := congrArg (· (0 : Fin 3)) hg
  have h1 := congrArg (· (1 : Fin 3)) hg
  simp only [PiLp.zero_apply, huniv,
    Finset.sum_pair (by decide : (⟨1, by decide⟩ : { x : Fin 3 // x ≠ 0 }) ≠ ⟨2, by decide⟩),
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_zero, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] at h0 h1
  rw [h01_1, mul_zero, zero_add] at h1
  have hg2 : g ⟨2, by decide⟩ = 0 := (mul_eq_zero.mp h1).resolve_right h02_1
  rw [hg2, zero_mul, add_zero] at h0
  have hg1 : g ⟨1, by decide⟩ = 0 := (mul_eq_zero.mp h0).resolve_right h01_0
  fin_cases i
  · exact hg1
  · exact hg2

private theorem dist_eq_one_of_norm_sq_eq_one {x y : Point3} (h : ‖x -ᵥ y‖ ^ 2 = 1) :
    dist x y = 1 := by
  rw [dist_eq_norm_vsub]
  nlinarith [norm_nonneg (x -ᵥ y)]

private theorem volume_of_right_angle_at_one (s : Tri3)
    (hortho : ⟪s.points 2 -ᵥ s.points 1, s.points 0 -ᵥ s.points 1⟫ = 0) :
    s.volume = (2 : ℝ)⁻¹ * dist (s.points 0) (s.points 1) * dist (s.points 1) (s.points 2) := by
  have hface_vol : (s.faceOpposite 0).volume = dist (s.points 1) (s.points 2) := by
    rw [Affine.Simplex.volume_eq_dist]
    simp [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
  have halt_mem : s.altitudeFoot 0 ∈ line[ℝ, s.points 1, s.points 2] := by
    have hmem := s.altitudeFoot_mem_affineSpan_image_compl 0
    have himg : s.points '' ({(0 : Fin 3)}ᶜ : Set (Fin 3)) = {s.points 1, s.points 2} := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · exact False.elim (hi rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨1, by decide, rfl⟩
        · exact ⟨2, by decide, rfl⟩
    rwa [himg] at hmem
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp halt_mem
  have hvsub : s.altitudeFoot 0 -ᵥ s.points 1 = t • (s.points 2 -ᵥ s.points 1) := by
    rw [← ht, AffineMap.lineMap_apply, vadd_vsub]
  have hperp1 : ⟪s.altitudeFoot 0 -ᵥ s.points 1, s.points 0 -ᵥ s.altitudeFoot 0⟫ = 0 := by
    rw [← neg_vsub_eq_vsub_rev, inner_neg_left, neg_eq_zero]
    exact s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero (by decide)
  have hdecomp : s.points 0 -ᵥ s.altitudeFoot 0 =
      (s.points 0 -ᵥ s.points 1) - t • (s.points 2 -ᵥ s.points 1) := by
    rw [← hvsub, vsub_sub_vsub_cancel_right]
  simp only [hvsub, hdecomp, inner_smul_left, inner_sub_right, inner_smul_right, hortho,
    real_inner_self_eq_norm_sq, RCLike.conj_to_real] at hperp1
  have hne21 : s.points 2 -ᵥ s.points 1 ≠ 0 :=
    vsub_ne_zero.mpr (s.independent.injective.ne (by decide))
  have ht0 : t = 0 := by
    have hmul : t * (t * ‖s.points 2 -ᵥ s.points 1‖ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact h'
      · exact False.elim (hne21 (norm_eq_zero.mp (sq_eq_zero_iff.mp h')))
  have hfoot : s.altitudeFoot 0 = s.points 1 := by
    rw [← ht, ht0, AffineMap.lineMap_apply_zero]
  rw [Affine.Simplex.volume, Affine.Simplex.height, hfoot, hface_vol]
  norm_num

private theorem unitBowtie_inter_measure_zero (tp tm : Tri3)
    (htp : tp.points = ![!₂[(-1 : ℝ), 0, 0], !₂[(0 : ℝ), 0, 0], !₂[(0 : ℝ), 1, 0]])
    (htm : tm.points = ![!₂[(1 : ℝ), 1, 0], !₂[(0 : ℝ), 1, 0], !₂[(0 : ℝ), 0, 0]]) :
    μHE[2] (tp.closedInterior ∩ tm.closedInterior) = 0 := by
  let f : ℝ → Point3 := fun t ↦ !₂[0, t, 0]
  have hf : Isometry f := by
    refine isometry_iff_dist_eq.mpr fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, Real.dist_eq]
    have hsq : ‖f t₁ - f t₂‖ ^ 2 = |t₁ - t₂| ^ 2 := by
      simp [f, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sq_abs]
    nlinarith [norm_nonneg (f t₁ - f t₂), abs_nonneg (t₁ - t₂)]
  have hsub : tp.closedInterior ∩ tm.closedInterior ⊆ f '' Set.Icc 0 1 := by
    rintro x ⟨hxp, hxm⟩
    obtain ⟨wp, hwp1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (tp.closedInterior_subset_affineSpan hxp)
    have hwp := (tp.affineCombination_mem_closedInterior_iff hwp1).mp hxp
    obtain ⟨wm, hwm1, heq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype
      (tm.closedInterior_subset_affineSpan hxm)
    have hwm := (tm.affineCombination_mem_closedInterior_iff hwm1).mp (heq ▸ hxm)
    have hcoord0 : (Finset.univ.affineCombination ℝ tp.points wp) 0 =
        (Finset.univ.affineCombination ℝ tm.points wm) 0 :=
      congrArg (· (0 : Fin 3)) heq
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwp1,
      Finset.affineCombination_eq_linear_combination _ _ _ hwm1] at hcoord0
    change (∑ i : Fin 3, (wp i • tp.points i) 0) = (∑ i : Fin 3, (wm i • tm.points i) 0)
      at hcoord0
    simp only [Fin.sum_univ_three, htp, htm] at hcoord0
    simp at hcoord0
    have hwp0_nonneg : 0 ≤ wp 0 := (hwp 0).1
    have hwm0_nonneg : 0 ≤ wm 0 := (hwm 0).1
    have hwp0 : wp 0 = 0 := by linarith
    refine ⟨wp 2, hwp 2, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hwp1]
    ext i
    change (f (wp 2)) i = (∑ j : Fin 3, (wp j • tp.points j) i)
    fin_cases i <;> simp [f, hwp0, Fin.sum_univ_three, htp]
  have h1_lt : μHE[1] (f '' Set.Icc 0 1) < ⊤ := by
    rw [hf.euclideanHausdorffMeasure_image,
      show (1 : ℕ) = Module.finrank ℝ ℝ from (Module.finrank_self ℝ).symm,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  rcases Measure.euclideanHausdorffMeasure_zero_or_top (by decide : 1 < 2) (f '' Set.Icc 0 1) with
    h0 | htop
  · exact measure_mono_null hsub h0
  · exact False.elim (h1_lt.ne htop)

/-- Concrete non-degenerate planar bowtie RWG basis element in `ℝ^3` with free vertices
`(-1, 0, 0)` and `(1, 1, 0)` and shared edge from `(0, 0, 0)` to `(0, 1, 0)`. -/
noncomputable def unitBowtieRWG : RWGElement :=
  let freeP : Point3 := !₂[(-1 : ℝ), 0, 0]
  let edge0 : Point3 := !₂[(0 : ℝ), 0, 0]
  let edge1 : Point3 := !₂[(0 : ℝ), 1, 0]
  let freeM : Point3 := !₂[(1 : ℝ), 1, 0]
  let tp : Tri3 := ⟨![freeP, edge0, edge1],
    affineIndependent_three_of_coords (by simp [freeP, edge0]) (by simp [freeP, edge0])
      (by simp [freeP, edge1])⟩
  let tm : Tri3 := ⟨![freeM, edge1, edge0],
    affineIndependent_three_of_coords (by simp [freeM, edge1]) (by simp [freeM, edge1])
      (by simp [freeM, edge0])⟩
  { triPlus := tp
    triMinus := tm
    edgeVert0 := edge0
    edgeVert1 := edge1
    freePlus := freeP
    freeMinus := freeM
    triPlus_eq := rfl
    triMinus_eq := rfl
    edge_ne := by
      intro h
      have h1 := congrArg (· (1 : Fin 3)) h
      simp [edge0, edge1] at h1
    areaPlus_pos := Affine.Simplex.volume_pos tp
    areaMinus_pos := Affine.Simplex.volume_pos tm
    inter_measure_zero := unitBowtie_inter_measure_zero tp tm rfl rfl }

/-- The shared edge of `unitBowtieRWG` has length `1`. -/
theorem unitBowtieRWG_edgeLength : unitBowtieRWG.edgeLength = 1 := by
  rw [RWGElement.edgeLength_def]
  have hsq : ‖unitBowtieRWG.edgeVert1 - unitBowtieRWG.edgeVert0‖ ^ 2 = 1 := by
    simp [unitBowtieRWG, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  nlinarith [norm_nonneg (unitBowtieRWG.edgeVert1 - unitBowtieRWG.edgeVert0)]

/-- The positive supporting triangle of `unitBowtieRWG` has area `1 / 2`. -/
theorem unitBowtieRWG_areaPlus : unitBowtieRWG.triPlus.volume = 1 / 2 := by
  have hortho : ⟪unitBowtieRWG.triPlus.points 2 -ᵥ unitBowtieRWG.triPlus.points 1,
      unitBowtieRWG.triPlus.points 0 -ᵥ unitBowtieRWG.triPlus.points 1⟫ = 0 := by
    simp [unitBowtieRWG, EuclideanSpace.inner_eq_star_dotProduct]
  rw [volume_of_right_angle_at_one unitBowtieRWG.triPlus hortho,
    dist_eq_one_of_norm_sq_eq_one (by
      simp [unitBowtieRWG, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]),
    dist_eq_one_of_norm_sq_eq_one (by
      simp [unitBowtieRWG, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])]
  norm_num

/-- The negative supporting triangle of `unitBowtieRWG` has area `1 / 2`. -/
theorem unitBowtieRWG_areaMinus : unitBowtieRWG.triMinus.volume = 1 / 2 := by
  have hortho : ⟪unitBowtieRWG.triMinus.points 2 -ᵥ unitBowtieRWG.triMinus.points 1,
      unitBowtieRWG.triMinus.points 0 -ᵥ unitBowtieRWG.triMinus.points 1⟫ = 0 := by
    simp [unitBowtieRWG, EuclideanSpace.inner_eq_star_dotProduct]
  rw [volume_of_right_angle_at_one unitBowtieRWG.triMinus hortho,
    dist_eq_one_of_norm_sq_eq_one (by
      simp [unitBowtieRWG, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]),
    dist_eq_one_of_norm_sq_eq_one (by
      simp [unitBowtieRWG, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three])]
  norm_num

end Papers.arxiv_2506_04710

end
