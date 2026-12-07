module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Diatta, M. Ciss, A. S. Diallo, "Ricci
   Solitons on a family of three dimensional Lorentzian Walker manifolds", arXiv:2508.10217,
   https://arxiv.org/abs/2508.10217. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10217.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Coordinate Vector Fields, Christoffel Symbols, and Levi-Civita Connection

This module formalizes smooth coordinate vector fields, Lie brackets of coordinate fields, the
Christoffel symbols of the second kind, and all components of the Levi-Civita connection (`eq2.2`)
for the three-dimensional Walker metrics `walkerMetric U f hf ε hε` from Section 2 of Diatta,
Ciss, and Diallo (`arXiv:2508.10217`).

## Main declarations

* `Papers.arxiv_2508_10217.walkerCoordVec`, `Papers.arxiv_2508_10217.walkerField`,
  `Papers.arxiv_2508_10217.walkerFrameVec`: coordinate tangent vectors, smooth coordinate vector
  fields, and the standard coordinate frame `(∂_t, ∂_x, ∂_y)` on `U : TopologicalSpace.Opens E3`.
* `Papers.arxiv_2508_10217.walkerChristoffelCLM`: bilinear Christoffel map of `g_f` in
  `(t, x, y)` coordinates, matching `christoffelSecondKind`
  (`christoffelSecondKind_walkerBilinCLM`).
* `Papers.arxiv_2508_10217.leviCivitaConnection_walkerField`,
  `Papers.arxiv_2508_10217.leviCivitaConnection_walkerFrameVec`: closed-form covariant
  derivative of arbitrary smooth vector fields and frame fields on `U`.
* `Papers.arxiv_2508_10217.leviCivitaConnection_dt_dy`,
  `Papers.arxiv_2508_10217.leviCivitaConnection_dx_dy`,
  `Papers.arxiv_2508_10217.leviCivitaConnection_dy_dy`,
  `Papers.arxiv_2508_10217.leviCivitaConnection_dt_eq_zero_of_partialT_eq_zero`,
  `Papers.arxiv_2508_10217.leviCivitaConnection_dt_eq_zero_iff`: all components of `eq2.2` and
  the parallel-null strict Walker characterization (`∇ ∂_t = 0 ↔ ∂_t f = 0`).

## Source correspondence

* Section 2 of Diatta, Ciss, and Diallo (`arXiv:2508.10217`):
  - Strict Walker characterization (`f = f(x, y)`):
    `leviCivitaConnection_dt_eq_zero_of_partialT_eq_zero`, `leviCivitaConnection_dt_eq_zero_iff`.
  - Equation (2.2): `walkerChristoffelCLM`, `leviCivitaConnection_dt_dy`,
    `leviCivitaConnection_dx_dy`, `leviCivitaConnection_dy_dy`, and vanishing frame derivatives.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Matrix Metric Set TopologicalSpace VectorField
open TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2508_10217

/-! ### 1. Coordinate Tangent Vectors and Smooth Coordinate Vector Fields on `U` -/

/-- The tangent vector at `p : U` corresponding to a model vector `v : E3`. -/
def walkerCoordVec {U : Opens E3} (p : U) (v : E3) : TangentSpace I3 p :=
  (walkerTangentEquiv p).symm v

theorem walkerCoordVec_def {U : Opens E3} (p : U) (v : E3) :
    walkerCoordVec p v = (walkerTangentEquiv p).symm v := by rfl

@[simp, grind =]
theorem walkerTangentEquiv_walkerCoordVec {U : Opens E3} (p : U) (v : E3) :
    walkerTangentEquiv p (walkerCoordVec p v) = v := by
  rw [walkerCoordVec_def, ContinuousLinearEquiv.apply_symm_apply]

@[simp]
theorem walkerCoordVec_walkerTangentEquiv {U : Opens E3} (p : U) (v : TangentSpace I3 p) :
    walkerCoordVec p (walkerTangentEquiv p v) = v := by
  rw [walkerCoordVec_def, ContinuousLinearEquiv.symm_apply_apply]

@[simp]
theorem walkerCoordVec_zero {U : Opens E3} (p : U) : walkerCoordVec p 0 = 0 := by
  rw [walkerCoordVec_def, map_zero]

@[simp]
theorem walkerCoordVec_add {U : Opens E3} (p : U) (u v : E3) :
    walkerCoordVec p (u + v) = walkerCoordVec p u + walkerCoordVec p v := by
  rw [walkerCoordVec_def, walkerCoordVec_def, walkerCoordVec_def, map_add]

@[simp]
theorem walkerCoordVec_sub {U : Opens E3} (p : U) (u v : E3) :
    walkerCoordVec p (u - v) = walkerCoordVec p u - walkerCoordVec p v := by
  rw [walkerCoordVec_def, walkerCoordVec_def, walkerCoordVec_def, map_sub]

@[simp]
theorem walkerCoordVec_neg {U : Opens E3} (p : U) (u : E3) :
    walkerCoordVec p (-u) = -walkerCoordVec p u := by
  rw [walkerCoordVec_def, walkerCoordVec_def, map_neg]

@[simp]
theorem walkerCoordVec_smul {U : Opens E3} (p : U) (r : ℝ) (u : E3) :
    walkerCoordVec p (r • u) = r • walkerCoordVec p u := by
  rw [walkerCoordVec_def, walkerCoordVec_def, map_smul]

theorem walkerCoordVec_injective {U : Opens E3} (p : U) :
    Function.Injective (walkerCoordVec p) := by
  intro u v h
  simpa using congrArg (walkerTangentEquiv p) h

/-- The vector field on `U : Opens E3` with coordinate components `V : E3 → E3`. -/
def walkerField (U : Opens E3) (V : E3 → E3) (p : U) : TangentSpace I3 p :=
  walkerCoordVec p (V p.1)

theorem walkerField_def (U : Opens E3) (V : E3 → E3) (p : U) :
    walkerField U V p = walkerCoordVec p (V p.1) := by rfl

@[simp, grind =]
theorem walkerTangentEquiv_walkerField (U : Opens E3) (V : E3 → E3) (p : U) :
    walkerTangentEquiv p (walkerField U V p) = V p.1 := by
  rw [walkerField_def, walkerTangentEquiv_walkerCoordVec]

/-- The `i`-th standard coordinate vector field (`∂_t, ∂_x, ∂_y`) on `U : Opens E3`. -/
def walkerFrameVec (U : Opens E3) (i : Fin 3) (p : U) : TangentSpace I3 p :=
  walkerField U (fun _ ↦ walkerBasis i) p

theorem walkerFrameVec_def (U : Opens E3) (i : Fin 3) (p : U) :
    walkerFrameVec U i p = walkerField U (fun _ ↦ walkerBasis i) p := by rfl

@[simp, grind =]
theorem walkerTangentEquiv_walkerFrameVec (U : Opens E3) (i : Fin 3) (p : U) :
    walkerTangentEquiv p (walkerFrameVec U i p) = walkerBasis i := by
  rw [walkerFrameVec_def, walkerTangentEquiv_walkerField]

private theorem eventuallyEq_trivializationAt_symm_walkerCoordVec {U : Opens E3} (p : U) :
    ∀ᶠ q in 𝓝 p, ∀ v : E3,
      (trivializationAt E3 (TangentSpace I3 : U → Type _) p).symm q v = walkerCoordVec q v := by
  filter_upwards [walkerTangentEquiv_trivializationAt_symm p] with q hq v
  exact (walkerTangentEquiv q).injective ((hq v).trans (walkerTangentEquiv_walkerCoordVec q v).symm)

/-- A smooth map `V : E3 → E3` on `U` induces a smooth tangent vector field `walkerField U V`. -/
theorem contMDiff_walkerField {U : Opens E3} {V : E3 → E3}
    (hV : ContDiffOn ℝ ∞ V (U : Set E3)) :
    ContMDiff I3 I3.tangent ∞ (fun p : U ↦ TotalSpace.mk' E3 p (walkerField U V p)) := by
  intro p
  let e := trivializationAt E3 (TangentSpace I3 : U → Type _) p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E3 (TangentSpace I3 : U → Type _) p
  rw [e.contMDiffAt_section_iff (IB := I3) (n := ∞) (s := walkerField U V) hp]
  have hVp : ContMDiffAt I3 𝓘(ℝ, E3) ∞ (fun q : U ↦ V q.1) p :=
    (hV.contDiffAt (U.isOpen.mem_nhds p.2)).contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt
  apply hVp.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp,
    eventuallyEq_trivializationAt_symm_walkerCoordVec p] with q hq hsymm
  rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hq, walkerField_def, ← hsymm (V q.1),
    ← e.symmL_apply (R := ℝ) hq]
  exact e.continuousLinearMapAt_symmL hq (V q.1)

/-- Each standard coordinate vector field `walkerFrameVec U i` is smooth on `U`. -/
theorem contMDiff_walkerFrameVec (U : Opens E3) (i : Fin 3) :
    ContMDiff I3 I3.tangent ∞ (fun p : U ↦ TotalSpace.mk' E3 p (walkerFrameVec U i p)) :=
  contMDiff_walkerField (contDiffOn_const (c := walkerBasis i))

theorem walkerMetric_walkerCoordVec {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) (u v : E3) :
    walkerMetric U f hf ε hε p (walkerCoordVec p u) (walkerCoordVec p v) =
      walkerBilinCLM ε (f p.1) u v := by
  rw [walkerMetric_apply hf hε, walkerTangentEquiv_walkerCoordVec,
    walkerTangentEquiv_walkerCoordVec, walkerBilinCLM_apply]

theorem walkerMetric_walkerFrameVec {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) (i j : Fin 3) :
    walkerMetric U f hf ε hε p (walkerFrameVec U i p) (walkerFrameVec U j p) =
      walkerMatrix ε (f p.1) i j := by
  rw [walkerFrameVec_def, walkerFrameVec_def, walkerField_def, walkerField_def,
    walkerMetric_walkerCoordVec hf hε, ← walkerMatrix_eq_toMatrix₂ ε (f p.1),
    LinearMap.toMatrix₂_apply]
  rfl

/-- Smoothness of the Levi-Civita connection of any smooth Walker metric on `U`. -/
instance instContMDiffCovariantDerivative_walkerMetric {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ContMDiffCovariantDerivative (walkerMetric U f hf ε hε).leviCivitaConnection ∞ :=
  (walkerMetric U f hf ε hε).isLeviCivitaConnection_leviCivitaConnection
    |>.contMDiffCovariantDerivative le_rfl

/-- Compatibility formula for `mlieBracket` on smooth coordinate vector fields `walkerField U V` and
`walkerField U W` on an open set `U`. -/
theorem mlieBracket_walkerField {U : Opens E3} {V W : E3 → E3}
    (hV : ContDiffOn ℝ ∞ V (U : Set E3)) (hW : ContDiffOn ℝ ∞ W (U : Set E3)) (p : U) :
    mlieBracket I3 (walkerField U V) (walkerField U W) p =
      walkerCoordVec p (fderiv ℝ W p.1 (V p.1) - fderiv ℝ V p.1 (W p.1)) := by
  have hVd : MDifferentiableAt I3 I3.tangent
      (fun q : U ↦ TotalSpace.mk' E3 q (walkerField U V q)) p :=
    (contMDiff_walkerField hV).mdifferentiable (by simp) p
  have hWd : MDifferentiableAt I3 I3.tangent
      (fun q : U ↦ TotalSpace.mk' E3 q (walkerField U W q)) p :=
    (contMDiff_walkerField hW).mdifferentiable (by simp) p
  have hext : (extChartAt I3 p : U → E3) = Subtype.val := by
    funext q; rfl
  have hmv (q : U) (u : TangentSpace I3 q) :
      mvfderiv I3 (extChartAt I3 p) q u = walkerTangentEquiv q u := by
    rw [hext, mvfderiv_subtype_val_apply, walkerTangentEquiv_apply]
  have hfield (F : E3 → E3) (hF : ContDiffOn ℝ ∞ F (U : Set E3)) (Z : E3) :
      mvfderiv I3 (fun y : U ↦ mvfderiv I3 (extChartAt I3 p) y (walkerField U F y)) p
          (walkerField U (fun _ ↦ Z) p) =
        fderiv ℝ F p.1 Z := by
    have heq : (fun y : U ↦ mvfderiv I3 (extChartAt I3 p) y (walkerField U F y)) =
        F ∘ (Subtype.val : U → E3) := by
      funext y; rw [hmv, walkerTangentEquiv_walkerField]; rfl
    have hFd : DifferentiableAt ℝ F p.1 :=
      (hF.contDiffAt (U.isOpen.mem_nhds p.2)).differentiableAt (by simp)
    rw [heq, TauCeti.mvfderiv_comp_apply_of_differentiableAt hFd
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      mvfderiv_subtype_val_apply, walkerField_def, walkerCoordVec_def,
      walkerTangentEquiv_symm_apply]
  symm
  refine TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt hVd hWd ?_
  rw [hmv, walkerTangentEquiv_walkerCoordVec]
  have hW' := hfield W hW (V p.1)
  have hV' := hfield V hV (W p.1)
  have hW_eq : walkerField U (fun _ ↦ V p.1) p = walkerField U V p := by
    simp [walkerField_def]
  have hV_eq : walkerField U (fun _ ↦ W p.1) p = walkerField U W p := by
    simp [walkerField_def]
  rw [hW_eq] at hW'
  rw [hV_eq] at hV'
  rw [hW', hV']

/-- Standard coordinate frame fields on `U` commute everywhere under `mlieBracket`. -/
@[simp]
theorem mlieBracket_walkerFrameVec (U : Opens E3) (i j : Fin 3) (p : U) :
    mlieBracket I3 (walkerFrameVec U i) (walkerFrameVec U j) p = 0 := by
  have hfr (k : Fin 3) : walkerFrameVec U k = walkerField U (fun _ ↦ walkerBasis k) := rfl
  rw [hfr i, hfr j]
  have h := mlieBracket_walkerField (contDiffOn_const (c := walkerBasis i))
    (contDiffOn_const (c := walkerBasis j)) p
  simpa using h

/-! ### 2. Christoffel Symbols and Levi-Civita Connection (`eq2.2`) -/

/-- The coordinate Christoffel bilinear map `Γ_p(u, v)` of the Walker metric `g_f` at `p : E3`,
corresponding to `eq2.2`. -/
def walkerChristoffelCLM (f : E3 → ℝ) (ε : ℝ) (p : E3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  ((1 / 2 : ℝ) * partialT f p) •
    ((projE3 0).smulRight ((projE3 2).smulRight (walkerBasis 0)) +
      (projE3 2).smulRight ((projE3 0).smulRight (walkerBasis 0))) +
  ((1 / 2 : ℝ) * partialX f p) •
    ((projE3 1).smulRight ((projE3 2).smulRight (walkerBasis 0)) +
      (projE3 2).smulRight ((projE3 1).smulRight (walkerBasis 0))) +
  ((1 / 2 : ℝ) * (f p * partialT f p + partialY f p)) •
    ((projE3 2).smulRight ((projE3 2).smulRight (walkerBasis 0))) -
  ((1 / (2 * ε)) * partialX f p) •
    ((projE3 2).smulRight ((projE3 2).smulRight (walkerBasis 1))) -
  ((1 / 2 : ℝ) * partialT f p) •
    ((projE3 2).smulRight ((projE3 2).smulRight (walkerBasis 2)))

theorem walkerChristoffelCLM_def (f : E3 → ℝ) (ε : ℝ) (p : E3) :
    walkerChristoffelCLM f ε p =
      ((1 / 2 : ℝ) * partialT f p) •
        ((projE3 0).smulRight ((projE3 2).smulRight (walkerBasis 0)) +
          (projE3 2).smulRight ((projE3 0).smulRight (walkerBasis 0))) +
      ((1 / 2 : ℝ) * partialX f p) •
        ((projE3 1).smulRight ((projE3 2).smulRight (walkerBasis 0)) +
          (projE3 2).smulRight ((projE3 1).smulRight (walkerBasis 0))) +
      ((1 / 2 : ℝ) * (f p * partialT f p + partialY f p)) •
        ((projE3 2).smulRight ((projE3 2).smulRight (walkerBasis 0))) -
      ((1 / (2 * ε)) * partialX f p) •
        ((projE3 2).smulRight ((projE3 2).smulRight (walkerBasis 1))) -
      ((1 / 2 : ℝ) * partialT f p) •
        ((projE3 2).smulRight ((projE3 2).smulRight (walkerBasis 2))) := by
  rfl

@[simp, grind =]
theorem walkerChristoffelCLM_apply_zero (f : E3 → ℝ) (ε : ℝ) (p u v : E3) :
    walkerChristoffelCLM f ε p u v 0 =
      (1 / 2 : ℝ) * partialT f p * (u 0 * v 2 + u 2 * v 0) +
      (1 / 2 : ℝ) * partialX f p * (u 1 * v 2 + u 2 * v 1) +
      (1 / 2 : ℝ) * (f p * partialT f p + partialY f p) * (u 2 * v 2) := by
  simp only [walkerChristoffelCLM_def, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, projE3_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, walkerBasis_apply, Fin.isValue]
  norm_num

@[simp, grind =]
theorem walkerChristoffelCLM_apply_one (f : E3 → ℝ) (ε : ℝ) (p u v : E3) :
    walkerChristoffelCLM f ε p u v 1 =
      -((1 / (2 * ε)) * partialX f p * (u 2 * v 2)) := by
  simp only [walkerChristoffelCLM_def, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, projE3_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, walkerBasis_apply, Fin.isValue]
  norm_num

@[simp, grind =]
theorem walkerChristoffelCLM_apply_two (f : E3 → ℝ) (ε : ℝ) (p u v : E3) :
    walkerChristoffelCLM f ε p u v 2 =
      -((1 / 2 : ℝ) * partialT f p * (u 2 * v 2)) := by
  simp only [walkerChristoffelCLM_def, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, projE3_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, walkerBasis_apply, Fin.isValue]
  norm_num

theorem walkerChristoffelCLM_comm (f : E3 → ℝ) (ε : ℝ) (p u v : E3) :
    walkerChristoffelCLM f ε p u v = walkerChristoffelCLM f ε p v u := by
  ext i
  fin_cases i <;> dsimp
  · simp only [walkerChristoffelCLM_apply_zero]; ring
  · simp only [walkerChristoffelCLM_apply_one]; ring
  · simp only [walkerChristoffelCLM_apply_two]; ring

theorem walkerChristoffelCLM_00 (f : E3 → ℝ) (ε : ℝ) (z : E3) :
    walkerChristoffelCLM f ε z (walkerBasis 0) (walkerBasis 0) = 0 := by
  ext m; fin_cases m <;> simp

theorem walkerChristoffelCLM_01 (f : E3 → ℝ) (ε : ℝ) (z : E3) :
    walkerChristoffelCLM f ε z (walkerBasis 0) (walkerBasis 1) = 0 := by
  ext m; fin_cases m <;> simp

theorem walkerChristoffelCLM_10 (f : E3 → ℝ) (ε : ℝ) (z : E3) :
    walkerChristoffelCLM f ε z (walkerBasis 1) (walkerBasis 0) = 0 := by
  ext m; fin_cases m <;> simp

theorem walkerChristoffelCLM_11 (f : E3 → ℝ) (ε : ℝ) (z : E3) :
    walkerChristoffelCLM f ε z (walkerBasis 1) (walkerBasis 1) = 0 := by
  ext m; fin_cases m <;> simp

theorem walkerChristoffelCLM_02 (f : E3 → ℝ) (ε : ℝ) (z : E3) :
    walkerChristoffelCLM f ε z (walkerBasis 0) (walkerBasis 2) =
      ((1 / 2 : ℝ) * partialT f z) • walkerBasis 0 := by
  ext m; fin_cases m <;> simp

theorem walkerChristoffelCLM_20 (f : E3 → ℝ) (ε : ℝ) (z : E3) :
    walkerChristoffelCLM f ε z (walkerBasis 2) (walkerBasis 0) =
      ((1 / 2 : ℝ) * partialT f z) • walkerBasis 0 := by
  ext m; fin_cases m <;> simp

theorem walkerChristoffelCLM_12 (f : E3 → ℝ) (ε : ℝ) (z : E3) :
    walkerChristoffelCLM f ε z (walkerBasis 1) (walkerBasis 2) =
      ((1 / 2 : ℝ) * partialX f z) • walkerBasis 0 := by
  ext m; fin_cases m <;> simp

theorem walkerChristoffelCLM_21 (f : E3 → ℝ) (ε : ℝ) (z : E3) :
    walkerChristoffelCLM f ε z (walkerBasis 2) (walkerBasis 1) =
      ((1 / 2 : ℝ) * partialX f z) • walkerBasis 0 := by
  ext m; fin_cases m <;> simp

theorem walkerChristoffelCLM_22 (f : E3 → ℝ) (ε : ℝ) (z : E3) :
    walkerChristoffelCLM f ε z (walkerBasis 2) (walkerBasis 2) =
      ((1 / 2 : ℝ) * (f z * partialT f z + partialY f z)) • walkerBasis 0 -
        ((1 / (2 * ε)) * partialX f z) • walkerBasis 1 -
        ((1 / 2 : ℝ) * partialT f z) • walkerBasis 2 := by
  ext m; fin_cases m <;> simp

private theorem fderiv_walkerBilinCLM_apply {f : E3 → ℝ} {p : E3} (hf : DifferentiableAt ℝ f p)
    (ε : ℝ) (u v w : E3) :
    fderiv ℝ (fun z ↦ walkerBilinCLM ε (f z)) p u v w = fderiv ℝ f p u * (v 2 * w 2) := by
  let _ : NormedAddCommGroup (E3 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E3 →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E3 →L[ℝ] E3 →L[ℝ] ℝ) := inferInstance
  let E₂₂ : E3 →L[ℝ] E3 →L[ℝ] ℝ := (projE3 2).smulRight (projE3 2)
  have heq : (fun z ↦ walkerBilinCLM ε (f z)) = fun z ↦ walkerBilinCLM ε 0 + f z • E₂₂ := by
    funext z; ext a b
    simp [E₂₂, walkerBilinCLM_apply]
  have hd : HasFDerivAt (fun z ↦ walkerBilinCLM ε (f z))
      ((fderiv ℝ f p).smulRight E₂₂) p := by
    rw [heq]
    exact (hf.hasFDerivAt.smul_const E₂₂).const_add (walkerBilinCLM ε 0)
  rw [hd.fderiv]
  simp [E₂₂]

private theorem fderiv_apply_walkerBasis_sum (φ : E3 → ℝ) (p u : E3) :
    fderiv ℝ φ p u = u 0 * partialT φ p + u 1 * partialX φ p + u 2 * partialY φ p := by
  conv_lhs => rw [eq_sum_walkerBasis u]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [partialT_def, partialX_def, partialY_def, partialCoord_def, partialCoord_def,
    partialCoord_def]

/-- The Christoffel symbols of the second kind of `z ↦ walkerBilinCLM ε (f z)` coincide with
`walkerChristoffelCLM f ε p`. -/
theorem christoffelSecondKind_walkerBilinCLM {f : E3 → ℝ} {p : E3} (hf : DifferentiableAt ℝ f p)
    {ε : ℝ} (hε : ε ^ 2 = 1) :
    christoffelSecondKind (fun z ↦ walkerBilinCLM ε (f z)) p = walkerChristoffelCLM f ε p := by
  symm
  refine eq_christoffelSecondKind_of_fderiv_apply_eq
    (g := fun z ↦ walkerBilinCLM ε (f z)) (x := p)
    (walkerBilinCLM_isSymm ε (f p)) (walkerBilinCLM_nondegenerate hε (f p))
    (walkerChristoffelCLM_comm f ε p) fun u v w ↦ ?_
  rw [fderiv_walkerBilinCLM_apply hf, fderiv_apply_walkerBasis_sum f p u,
    walkerBilinCLM_apply, walkerBilinCLM_apply,
    walkerChristoffelCLM_apply_zero, walkerChristoffelCLM_apply_one,
    walkerChristoffelCLM_apply_two,
    walkerChristoffelCLM_apply_zero, walkerChristoffelCLM_apply_one,
    walkerChristoffelCLM_apply_two]
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  field_simp [hε0]
  ring

/-- Closed-form formula for the Levi-Civita covariant derivative of any smooth vector field
`walkerField U V` on `U : Opens E3`. -/
theorem leviCivitaConnection_walkerField {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1)
    {V : E3 → E3} (hV : ContDiffOn ℝ ∞ V (U : Set E3)) (p : U) (u : E3) :
    (walkerMetric U f hf ε hε).leviCivitaConnection (walkerField U V) p (walkerCoordVec p u) =
      walkerCoordVec p (fderiv ℝ V p.1 u + walkerChristoffelCLM f ε p.1 (V p.1) u) := by
  let g := walkerMetric U f hf ε hε
  let cov := g.leviCivitaConnection
  have hcov : g.IsLeviCivitaConnection cov := g.isLeviCivitaConnection_leviCivitaConnection
  let e := trivializationAt E3 (TangentSpace I3 : U → Type _) p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E3 (TangentSpace I3 : U → Type _) p
  have heq : (fun q : U ↦ e.symm q (V q.1)) =ᶠ[𝓝 p] walkerField U V := by
    filter_upwards [eventuallyEq_trivializationAt_symm_walkerCoordVec p] with q hq
    exact hq (V q.1)
  have hV1 : MDifferentiableAt I3 I3.tangent
      (fun q : U ↦ TotalSpace.mk' E3 q (e.symm q (V q.1))) p :=
    ((contMDiff_walkerField hV).mdifferentiable (by simp) p).congr_of_eventuallyEq
      (heq.symm.mono fun q hq ↦ by simp [hq])
  have hV2 : MDifferentiableAt I3 I3.tangent
      (fun q : U ↦ TotalSpace.mk' E3 q (walkerField U V q)) p :=
    (contMDiff_walkerField hV).mdifferentiable (by simp) p
  have hcongr := cov.isCovariantDerivativeOn.congr_of_eventuallyEq hV1 hV2 Filter.univ_mem heq
  have hVd : DifferentiableAt ℝ V p.1 :=
    (hV.contDiffAt (U.isOpen.mem_nhds p.2)).differentiableAt (by simp)
  have hVm : MDifferentiableAt I3 𝓘(ℝ, E3) (fun q : U ↦ V q.1) p :=
    hVd.mdifferentiableAt.comp p (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
  have hcomp := covariantDerivative_symm_comp_apply_symm walkerBasis
    (cov.isCovariantDerivativeOn (s := e.baseSet)) hp hVm u
  have hesymm_p (w : E3) : e.symm p w = walkerCoordVec p w := by
    change e.symm p w = (walkerTangentEquiv p).symm w
    rw [TangentBundle.trivializationAt_symm_apply_self, walkerTangentEquiv_symm_apply]
  rw [hcongr, hesymm_p u] at hcomp
  change cov (walkerField U V) p (walkerCoordVec p u) = _
  rw [hcomp, hesymm_p]
  congr 1
  have hmv : mvfderiv I3 (fun q : U ↦ V q.1) p (walkerCoordVec p u) = fderiv ℝ V p.1 u := by
    have hcomp_v : (fun q : U ↦ V q.1) = V ∘ Subtype.val := rfl
    rw [hcomp_v, TauCeti.mvfderiv_comp_apply_of_differentiableAt hVd
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      mvfderiv_subtype_val_apply, walkerCoordVec_def, walkerTangentEquiv_symm_apply]
  have hchr : christoffelMap walkerBasis (cov.isCovariantDerivativeOn (s := e.baseSet))
      p (V p.1) u = walkerChristoffelCLM f ε p.1 (V p.1) u := by
    rw [hcov.christoffelMap_apply_eq_christoffelSecondKind walkerBasis
      (mem_extChartAt_source p) (mem_interior_range_I3 p)]
    have hchart := walkerMetric_chartMetric_eventuallyEq hf hε p
    have hcs : christoffelSecondKind (g.chartMetric p) (extChartAt I3 p p) =
        christoffelSecondKind (fun z ↦ walkerBilinCLM ε (f z)) p.1 := by
      have hp_eq : extChartAt I3 p p = p.1 := rfl
      rw [hp_eq, christoffelSecondKind_def, christoffelSecondKind_def, hchart.eq_of_nhds,
        hchart.fderiv_eq]
    rw [hcs, christoffelSecondKind_walkerBilinCLM (differentiableAt_of_contDiffOn hf p.2) hε]
    exact walkerChristoffelCLM_comm f ε p.1 u (V p.1)
  rw [hmv, hchr]

/-- Specialization of `leviCivitaConnection_walkerField` to the coordinate frame vectors. -/
theorem leviCivitaConnection_walkerFrameVec {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1)
    (p : U) (i j : Fin 3) :
    (walkerMetric U f hf ε hε).leviCivitaConnection (walkerFrameVec U j) p
        (walkerFrameVec U i p) =
      walkerCoordVec p (walkerChristoffelCLM f ε p.1 (walkerBasis i) (walkerBasis j)) := by
  have h := leviCivitaConnection_walkerField hf hε
    (contDiffOn_const (c := walkerBasis j)) p (walkerBasis i)
  have hfr : walkerFrameVec U j = walkerField U (fun _ ↦ walkerBasis j) := rfl
  rw [hfr, walkerFrameVec_def, walkerField_def]
  simp only [fderiv_const_apply, zero_apply, zero_add] at h
  rw [h, walkerChristoffelCLM_comm]

theorem leviCivitaConnection_dt_dt {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection (walkerFrameVec U 0) p
      (walkerFrameVec U 0 p) = 0 := by
  rw [leviCivitaConnection_walkerFrameVec hf hε, ← walkerCoordVec_zero p]
  apply congrArg (walkerCoordVec p)
  ext k; fin_cases k <;> simp

theorem leviCivitaConnection_dt_dx {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection (walkerFrameVec U 1) p
      (walkerFrameVec U 0 p) = 0 := by
  rw [leviCivitaConnection_walkerFrameVec hf hε, ← walkerCoordVec_zero p]
  apply congrArg (walkerCoordVec p)
  ext k; fin_cases k <;> simp

theorem leviCivitaConnection_dx_dt {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection (walkerFrameVec U 0) p
      (walkerFrameVec U 1 p) = 0 := by
  rw [leviCivitaConnection_walkerFrameVec hf hε, ← walkerCoordVec_zero p]
  apply congrArg (walkerCoordVec p)
  ext k; fin_cases k <;> simp

theorem leviCivitaConnection_dx_dx {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection (walkerFrameVec U 1) p
      (walkerFrameVec U 1 p) = 0 := by
  rw [leviCivitaConnection_walkerFrameVec hf hε, ← walkerCoordVec_zero p]
  apply congrArg (walkerCoordVec p)
  ext k; fin_cases k <;> simp

/-- Component `∇_{∂_t} ∂_y = (1/2) f_t ∂_t` (`eq2.2`). -/
theorem leviCivitaConnection_dt_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection (walkerFrameVec U 2) p
        (walkerFrameVec U 0 p) =
      ((1 / 2 : ℝ) * partialT f p.1) • walkerFrameVec U 0 p := by
  rw [leviCivitaConnection_walkerFrameVec hf hε, walkerFrameVec_def, walkerField_def,
    ← walkerCoordVec_smul]
  apply congrArg (walkerCoordVec p)
  ext k; fin_cases k <;> simp

/-- Component `∇_{∂_y} ∂_t = (1/2) f_t ∂_t` (torsion-free partner of `∇_{∂_t} ∂_y`). -/
theorem leviCivitaConnection_dy_dt {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection (walkerFrameVec U 0) p
        (walkerFrameVec U 2 p) =
      ((1 / 2 : ℝ) * partialT f p.1) • walkerFrameVec U 0 p := by
  rw [leviCivitaConnection_walkerFrameVec hf hε, walkerFrameVec_def, walkerField_def,
    ← walkerCoordVec_smul]
  apply congrArg (walkerCoordVec p)
  ext k; fin_cases k <;> simp

/-- Component `∇_{∂_x} ∂_y = (1/2) f_x ∂_t` (`eq2.2`). -/
theorem leviCivitaConnection_dx_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection (walkerFrameVec U 2) p
        (walkerFrameVec U 1 p) =
      ((1 / 2 : ℝ) * partialX f p.1) • walkerFrameVec U 0 p := by
  rw [leviCivitaConnection_walkerFrameVec hf hε, walkerFrameVec_def, walkerField_def,
    ← walkerCoordVec_smul]
  apply congrArg (walkerCoordVec p)
  ext k; fin_cases k <;> simp

/-- Component `∇_{∂_y} ∂_x = (1/2) f_x ∂_t` (torsion-free partner of `∇_{∂_x} ∂_y`). -/
theorem leviCivitaConnection_dy_dx {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection (walkerFrameVec U 1) p
        (walkerFrameVec U 2 p) =
      ((1 / 2 : ℝ) * partialX f p.1) • walkerFrameVec U 0 p := by
  rw [leviCivitaConnection_walkerFrameVec hf hε, walkerFrameVec_def, walkerField_def,
    ← walkerCoordVec_smul]
  apply congrArg (walkerCoordVec p)
  ext k; fin_cases k <;> simp

/-- Component `∇_{∂_y} ∂_y = (1/2)(f f_t + f_y) ∂_t - (1/(2ε)) f_x ∂_x - (1/2) f_t ∂_y`
(`eq2.2`). -/
theorem leviCivitaConnection_dy_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection (walkerFrameVec U 2) p
        (walkerFrameVec U 2 p) =
      ((1 / 2 : ℝ) * (f p.1 * partialT f p.1 + partialY f p.1)) • walkerFrameVec U 0 p -
        ((1 / (2 * ε)) * partialX f p.1) • walkerFrameVec U 1 p -
        ((1 / 2 : ℝ) * partialT f p.1) • walkerFrameVec U 2 p := by
  rw [leviCivitaConnection_walkerFrameVec hf hε]
  simp only [walkerFrameVec_def, walkerField_def, ← walkerCoordVec_smul, ← walkerCoordVec_sub]
  apply congrArg (walkerCoordVec p)
  ext k; fin_cases k <;> simp

/-- In the strict Walker case (`∂_t f = 0`), the null coordinate vector field `∂_t` is parallel
everywhere on `U`. -/
theorem leviCivitaConnection_dt_eq_zero_of_partialT_eq_zero {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1)
    (hft : ∀ p ∈ (U : Set E3), partialT f p = 0) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection (walkerFrameVec U 0) p = 0 := by
  ext v
  have hv : v = walkerCoordVec p (walkerTangentEquiv p v) :=
    (walkerCoordVec_walkerTangentEquiv p v).symm
  have hfr : walkerFrameVec U 0 = walkerField U (fun _ ↦ walkerBasis 0) := rfl
  rw [hv, hfr, leviCivitaConnection_walkerField hf hε
    (contDiffOn_const (c := walkerBasis 0)) p (walkerTangentEquiv p v)]
  simp only [fderiv_const_apply, zero_apply, zero_add]
  rw [← walkerCoordVec_zero p]
  apply congrArg (walkerCoordVec p)
  ext k; fin_cases k <;> simp [hft p.1 p.2]

/-- A 3D Walker manifold `(U, g_f)` admits a parallel null coordinate field `∂_t` (`∇ ∂_t = 0`
everywhere on `U`, i.e., is strictly Walker) if and only if `∂_t f = 0` on `U` (`f = f(x, y)`). -/
theorem leviCivitaConnection_dt_eq_zero_iff {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) :
    (∀ p : U, (walkerMetric U f hf ε hε).leviCivitaConnection (walkerFrameVec U 0) p = 0) ↔
      ∀ p ∈ (U : Set E3), partialT f p = 0 := by
  refine ⟨fun h p hp ↦ ?_, fun h p ↦
    leviCivitaConnection_dt_eq_zero_of_partialT_eq_zero hf hε h p⟩
  let q : U := ⟨p, hp⟩
  have h0 := congrArg (fun L : TangentSpace I3 q →L[ℝ] TangentSpace I3 q ↦
    (walkerTangentEquiv q (L (walkerFrameVec U 2 q))) 0) (h q)
  rw [leviCivitaConnection_dy_dt hf hε q] at h0
  simp only [zero_apply, map_zero, map_smul, PiLp.zero_apply,
    PiLp.smul_apply, smul_eq_mul, walkerTangentEquiv_walkerFrameVec, walkerBasis_zero,
    mkWalkerPt_zero, mul_one] at h0
  linarith

end Papers.arxiv_2508_10217

end
