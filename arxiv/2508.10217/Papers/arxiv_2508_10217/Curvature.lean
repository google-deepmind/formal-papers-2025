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

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Papers.arxiv_2508_10217.Connection

/-!
# Riemann Curvature Tensor, Ricci Tensor, and Einstein Characterization

This module computes the `(1,3)` and `(0,4)` Riemann curvature tensors (`eq2.3`), Ricci tensor
(`eq2.4`), scalar curvature, and Einstein characterization for the three-dimensional Lorentzian
Walker metrics `walkerMetric U f hf ε hε` on an open subset `U ⊆ E3` from Section 2 of Diatta,
Ciss, and Diallo (`arXiv:2508.10217`).

## Main declarations

* `Papers.arxiv_2508_10217.curvatureTensor_dt_dx`,
  `Papers.arxiv_2508_10217.curvatureTensor_dt_dy_dt`,
  `Papers.arxiv_2508_10217.curvatureTensor_dt_dy_dx`,
  `Papers.arxiv_2508_10217.curvatureTensor_dt_dy_dy`,
  `Papers.arxiv_2508_10217.curvatureTensor_dx_dy_dt`,
  `Papers.arxiv_2508_10217.curvatureTensor_dx_dy_dx`,
  `Papers.arxiv_2508_10217.curvatureTensor_dx_dy_dy`: exact `(1,3)` curvature components
  under `R(X, Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`.
* `Papers.arxiv_2508_10217.curvature04_dt_dy_dy_dt` through
  `Papers.arxiv_2508_10217.curvature04_dx_dy_dy_dy`: lowered `(0,4)` curvature evaluations.
* `Papers.arxiv_2508_10217.curvatureTensor_eq_zero_iff`,
  `Papers.arxiv_2508_10217.curvatureTensor_flat_eq_zero`: flatness characterization
  `f_{tt} = f_{tx} = f_{xx} = 0` and specialization to `f(y) = α y² + β y + γ`.
* `Papers.arxiv_2508_10217.ricciTensor_dt_dy`, `Papers.arxiv_2508_10217.ricciTensor_dx_dy`,
  `Papers.arxiv_2508_10217.ricciTensor_dy_dy`,
  `Papers.arxiv_2508_10217.ricciTensor_eq_zero_iff`,
  `Papers.arxiv_2508_10217.isEinstein_walkerMetric_iff`,
  `Papers.arxiv_2508_10217.isEinstein_const_walkerMetric_iff`,
  `Papers.arxiv_2508_10217.scalarCurvature_walkerMetric`: Ricci tensor (`eq2.4`), Einstein
  characterization as Ricci-flatness, and scalar curvature `f_{tt}`.

## Source correspondence

* Section 2 of Diatta, Ciss, and Diallo (`arXiv:2508.10217`):
  - Equation (2.3): repaired `(1,3)` and `(0,4)` curvature tensor formulas.
  - Equation (2.4): `ricciTensor_dy_dy`, `ricciTensor_dx_dy`, `ricciTensor_dt_dy`, and vanishing
    components.

## Formalization Notes

In `arXiv:2508.10217`, equation `eq2.3` states the sign convention
`R(X, Y)Z = ([∇_X, ∇_Y] - ∇_[X,Y]) Z` (matching our sign convention), yet lists all six
curvature components with negated overall sign and includes an extraneous factor of `f` on the
`∂_y`-coefficients of `R(∂_t, ∂_y)∂_y` and `R(∂_x, ∂_y)∂_y` (breaking metric skew-symmetry
whenever `f ≠ 1` and `f_{tt} ≠ 0` or `f_{tx} ≠ 0`). Here we prove the exact formulas derived from
`eq2.2` and verify that their Ricci contraction matches `eq2.4` identically.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Matrix Metric Set TopologicalSpace VectorField
open TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2508_10217

/-! ### 1. Riemann Curvature Tensor (Repaired `eq2.3`) -/

private theorem curvatureTensor_walkerFrameVec_eq {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1)
    (p : U) (i j k : Fin 3) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
        (walkerFrameVec U i p) (walkerFrameVec U j p) (walkerFrameVec U k p) =
      walkerCoordVec p
        (fderiv ℝ (fun z ↦ walkerChristoffelCLM f ε z (walkerBasis k) (walkerBasis j)) p.1
            (walkerBasis i) +
          walkerChristoffelCLM f ε p.1
            (walkerChristoffelCLM f ε p.1 (walkerBasis k) (walkerBasis j)) (walkerBasis i) -
          fderiv ℝ (fun z ↦ walkerChristoffelCLM f ε z (walkerBasis k) (walkerBasis i)) p.1
            (walkerBasis j) -
          walkerChristoffelCLM f ε p.1
            (walkerChristoffelCLM f ε p.1 (walkerBasis k) (walkerBasis i)) (walkerBasis j)) := by
  let g := walkerMetric U f hf ε hε
  let cov := g.leviCivitaConnection
  let C (a b : Fin 3) (z : E3) : E3 := walkerChristoffelCLM f ε z (walkerBasis a) (walkerBasis b)
  have hC_smooth (a b : Fin 3) : ContDiffOn ℝ ∞ (C a b) (U : Set E3) := by
    have h0 : ContDiffOn ℝ ∞ (fun z ↦ (C a b z) 0) (U : Set E3) := by
      simp only [C, walkerChristoffelCLM_apply_zero]
      exact ((contDiffOn_const.mul (contDiffOn_partialT hf)).mul contDiffOn_const).add
        ((contDiffOn_const.mul (contDiffOn_partialX hf)).mul contDiffOn_const) |>.add
        ((contDiffOn_const.mul ((hf.mul (contDiffOn_partialT hf)).add
          (contDiffOn_partialY hf))).mul contDiffOn_const)
    have h1 : ContDiffOn ℝ ∞ (fun z ↦ (C a b z) 1) (U : Set E3) := by
      simp only [C, walkerChristoffelCLM_apply_one]
      exact ((contDiffOn_const.mul (contDiffOn_partialX hf)).mul contDiffOn_const).neg
    have h2 : ContDiffOn ℝ ∞ (fun z ↦ (C a b z) 2) (U : Set E3) := by
      simp only [C, walkerChristoffelCLM_apply_two]
      exact ((contDiffOn_const.mul (contDiffOn_partialT hf)).mul contDiffOn_const).neg
    have hsum : C a b = fun z ↦
        ((C a b z 0) • walkerBasis 0 + (C a b z 1) • walkerBasis 1) +
          (C a b z 2) • walkerBasis 2 := by
      funext z; exact (eq_sum_walkerBasis (C a b z)).trans (by abel)
    rw [hsum]
    exact ((h0.smul contDiffOn_const).add (h1.smul contDiffOn_const)).add
      (h2.smul contDiffOn_const)
  have hinner (a b : Fin 3) :
      (fun q : U ↦ cov (walkerFrameVec U a) q (walkerFrameVec U b q)) =
        walkerField U (C a b) := by
    funext q
    rw [leviCivitaConnection_walkerFrameVec hf hε q b a, walkerField_def, walkerChristoffelCLM_comm]
  rw [cov.curvatureTensor_apply p (contMDiff_walkerFrameVec U i) (contMDiff_walkerFrameVec U j)
    (contMDiff_walkerFrameVec U k), curvatureOperator_apply, mlieBracket_walkerFrameVec, map_zero,
    sub_zero, hinner k j, hinner k i, walkerFrameVec_def, walkerFrameVec_def, walkerField_def,
    walkerField_def, leviCivitaConnection_walkerField hf hε (hC_smooth k j) p (walkerBasis i),
    leviCivitaConnection_walkerField hf hε (hC_smooth k i) p (walkerBasis j), ← walkerCoordVec_sub]
  dsimp only [C]
  congr 1
  abel

private theorem partialCoord_walkerChristoffel {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (ε : ℝ) {p : E3} (hp : p ∈ (U : Set E3))
    (i k l : Fin 3) :
    (fderiv ℝ (fun z ↦ walkerChristoffelCLM f ε z (walkerBasis k) (walkerBasis l)) p
        (walkerBasis i)) =
      (partialCoord i (fun z ↦
          (walkerChristoffelCLM f ε z (walkerBasis k) (walkerBasis l)) 0) p) • walkerBasis 0 +
        (partialCoord i (fun z ↦
          (walkerChristoffelCLM f ε z (walkerBasis k) (walkerBasis l)) 1) p) • walkerBasis 1 +
        (partialCoord i (fun z ↦
          (walkerChristoffelCLM f ε z (walkerBasis k) (walkerBasis l)) 2) p) • walkerBasis 2 := by
  let Φ : E3 → E3 := fun z ↦ walkerChristoffelCLM f ε z (walkerBasis k) (walkerBasis l)
  have hΦ : DifferentiableAt ℝ Φ p := by
    have h0 : DifferentiableAt ℝ (fun z ↦ Φ z 0) p := by
      simp only [Φ, walkerChristoffelCLM_apply_zero]
      exact ((differentiableAt_const _).mul
          (differentiableAt_of_contDiffOn (contDiffOn_partialT hf) hp) |>.mul
          (differentiableAt_const _)).add
        ((differentiableAt_const _).mul
          (differentiableAt_of_contDiffOn (contDiffOn_partialX hf) hp) |>.mul
          (differentiableAt_const _)) |>.add
        ((differentiableAt_const _).mul
          (((differentiableAt_of_contDiffOn hf hp).mul
            (differentiableAt_of_contDiffOn (contDiffOn_partialT hf) hp)).add
            (differentiableAt_of_contDiffOn (contDiffOn_partialY hf) hp)) |>.mul
          (differentiableAt_const _))
    have h1 : DifferentiableAt ℝ (fun z ↦ Φ z 1) p := by
      simp only [Φ, walkerChristoffelCLM_apply_one]
      exact ((differentiableAt_const _).mul
        (differentiableAt_of_contDiffOn (contDiffOn_partialX hf) hp) |>.mul
        (differentiableAt_const _)).neg
    have h2 : DifferentiableAt ℝ (fun z ↦ Φ z 2) p := by
      simp only [Φ, walkerChristoffelCLM_apply_two]
      exact ((differentiableAt_const _).mul
        (differentiableAt_of_contDiffOn (contDiffOn_partialT hf) hp) |>.mul
        (differentiableAt_const _)).neg
    have hsum : Φ = fun z ↦
        (Φ z 0 • walkerBasis 0 + Φ z 1 • walkerBasis 1) + Φ z 2 • walkerBasis 2 := by
      funext z; exact (eq_sum_walkerBasis (Φ z)).trans (by abel)
    rw [hsum]
    exact ((h0.smul_const _).add (h1.smul_const _)).add (h2.smul_const _)
  have hcomp (m : Fin 3) :
      fderiv ℝ Φ p (walkerBasis i) m = partialCoord i (fun z ↦ Φ z m) p := by
    have hproj : (fun z ↦ Φ z m) = (projE3 m : E3 → ℝ) ∘ Φ := by
      funext z; simp [projE3_apply]
    rw [partialCoord_def, hproj, (projE3 m).hasFDerivAt.comp p hΦ.hasFDerivAt |>.fderiv]
    simp [projE3_apply]
  rw [eq_sum_walkerBasis (fderiv ℝ Φ p (walkerBasis i)), hcomp 0, hcomp 1, hcomp 2]

private theorem partialCoord_walkerChristoffel_coord {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) (ε : ℝ) {p : E3} (hp : p ∈ (U : Set E3))
    (i k l m : Fin 3) :
    fderiv ℝ (fun z ↦ walkerChristoffelCLM f ε z (walkerBasis k) (walkerBasis l)) p
        (walkerBasis i) m =
      partialCoord i (fun z ↦ walkerChristoffelCLM f ε z (walkerBasis k) (walkerBasis l) m) p := by
  rw [partialCoord_walkerChristoffel hf ε hp i k l]
  fin_cases m <;> simp

/-- `R(∂_t, ∂_x) w = 0` for all `w : TangentSpace I3 p`. -/
theorem curvatureTensor_dt_dx {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U)
    (w : TangentSpace I3 p) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
      (walkerFrameVec U 0 p) (walkerFrameVec U 1 p) w = 0 := by
  have hw : w = (walkerTangentEquiv p w 0) • walkerFrameVec U 0 p +
      (walkerTangentEquiv p w 1) • walkerFrameVec U 1 p +
      (walkerTangentEquiv p w 2) • walkerFrameVec U 2 p := by
    rw [← walkerCoordVec_walkerTangentEquiv p w]
    conv_lhs => rw [eq_sum_walkerBasis (walkerTangentEquiv p w)]
    simp [walkerFrameVec_def, walkerField_def]
  have hcomp (k : Fin 3) :
      (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
        (walkerFrameVec U 0 p) (walkerFrameVec U 1 p) (walkerFrameVec U k p) = 0 := by
    rw [curvatureTensor_walkerFrameVec_eq hf hε p 0 1 k, ← walkerCoordVec_zero p]
    apply congrArg (walkerCoordVec p)
    ext m
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.zero_apply]
    rw [partialCoord_walkerChristoffel_coord hf ε p.2,
      partialCoord_walkerChristoffel_coord hf ε p.2]
    fin_cases k <;> dsimp
    · simp [walkerChristoffelCLM_01, walkerChristoffelCLM_00]
    · simp [walkerChristoffelCLM_11, walkerChristoffelCLM_10]
    · simp only [walkerChristoffelCLM_21, walkerChristoffelCLM_20, map_smul, smul_apply,
        walkerChristoffelCLM_00, walkerChristoffelCLM_01, smul_zero, PiLp.zero_apply, add_zero,
        sub_zero, PiLp.smul_apply, smul_eq_mul]
      fin_cases m <;> dsimp
      · simp_rw [walkerBasis_apply]
        simp only [Fin.isValue, ↓reduceIte, mul_one]
        rw [partialCoord_const_mul (1 / 2 : ℝ)
            (differentiableAt_of_contDiffOn (contDiffOn_partialX hf) p.2) 0,
          partialCoord_const_mul (1 / 2 : ℝ)
            (differentiableAt_of_contDiffOn (contDiffOn_partialT hf) p.2) 1,
          partialT_eq, partialX_eq, partialCoord_comm hf p.2 0 1]
        ring
      · simp
      · simp
  rw [hw]
  simp only [map_add, map_smul, hcomp, smul_zero, add_zero]

private theorem curvatureTensor_coord_dy_coord {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) (i k : Fin 3)
    (hki : ∀ z, walkerChristoffelCLM f ε z (walkerBasis k) (walkerBasis i) = 0)
    (hk2 : ∀ z, walkerChristoffelCLM f ε z (walkerBasis k) (walkerBasis 2) =
      ((1 / 2 : ℝ) * partialCoord k f z) • walkerBasis 0)
    (h0i : walkerChristoffelCLM f ε p.1 (walkerBasis 0) (walkerBasis i) = 0) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
        (walkerFrameVec U i p) (walkerFrameVec U 2 p) (walkerFrameVec U k p) =
      ((1 / 2 : ℝ) * partialCoord i (partialCoord k f) p.1) • walkerFrameVec U 0 p := by
  have hdk : DifferentiableAt ℝ (partialCoord k f) p.1 :=
    differentiableAt_of_contDiffOn (contDiffOn_partialCoord hf k) p.2
  rw [curvatureTensor_walkerFrameVec_eq hf hε p i 2 k, walkerFrameVec_def, walkerField_def,
    ← walkerCoordVec_smul]
  apply congrArg (walkerCoordVec p)
  ext m
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [partialCoord_walkerChristoffel_coord hf ε p.2,
    partialCoord_walkerChristoffel_coord hf ε p.2]
  simp only [hk2, hki, map_smul, smul_apply, h0i, map_zero, zero_apply, smul_zero,
    PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, add_zero, partialCoord_const, sub_zero]
  fin_cases m <;> dsimp
  · simp only [walkerBasis_zero, mkWalkerPt_zero, mul_one]
    exact partialCoord_const_mul (1 / 2 : ℝ) hdk i
  · simp [walkerBasis_zero]
  · simp [walkerBasis_zero]

/-- `R(∂_t, ∂_y) ∂_t = (1/2) f_{tt} ∂_t`. -/
theorem curvatureTensor_dt_dy_dt {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
        (walkerFrameVec U 0 p) (walkerFrameVec U 2 p) (walkerFrameVec U 0 p) =
      ((1 / 2 : ℝ) * partialT (partialT f) p.1) • walkerFrameVec U 0 p := by
  rw [partialT_def, partialT_eq]
  exact curvatureTensor_coord_dy_coord hf hε p 0 0 (walkerChristoffelCLM_00 f ε)
    (fun z ↦ by rw [walkerChristoffelCLM_02, partialT_def])
    (walkerChristoffelCLM_00 f ε p.1)

/-- `R(∂_t, ∂_y) ∂_x = (1/2) f_{tx} ∂_t`. -/
theorem curvatureTensor_dt_dy_dx {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
        (walkerFrameVec U 0 p) (walkerFrameVec U 2 p) (walkerFrameVec U 1 p) =
      ((1 / 2 : ℝ) * partialT (partialX f) p.1) • walkerFrameVec U 0 p := by
  rw [partialT_def, partialX_eq]
  exact curvatureTensor_coord_dy_coord hf hε p 0 1 (walkerChristoffelCLM_10 f ε)
    (fun z ↦ by rw [walkerChristoffelCLM_12, partialX_def])
    (walkerChristoffelCLM_00 f ε p.1)

/-- `R(∂_x, ∂_y) ∂_t = (1/2) f_{tx} ∂_t`. -/
theorem curvatureTensor_dx_dy_dt {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
        (walkerFrameVec U 1 p) (walkerFrameVec U 2 p) (walkerFrameVec U 0 p) =
      ((1 / 2 : ℝ) * partialX (partialT f) p.1) • walkerFrameVec U 0 p := by
  rw [partialX_def, partialT_eq]
  exact curvatureTensor_coord_dy_coord hf hε p 1 0 (walkerChristoffelCLM_01 f ε)
    (fun z ↦ by rw [walkerChristoffelCLM_02, partialT_def])
    (walkerChristoffelCLM_01 f ε p.1)

/-- `R(∂_x, ∂_y) ∂_x = (1/2) f_{xx} ∂_t`. -/
theorem curvatureTensor_dx_dy_dx {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
        (walkerFrameVec U 1 p) (walkerFrameVec U 2 p) (walkerFrameVec U 1 p) =
      ((1 / 2 : ℝ) * partialX (partialX f) p.1) • walkerFrameVec U 0 p := by
  rw [partialX_def, partialX_eq]
  exact curvatureTensor_coord_dy_coord hf hε p 1 1 (walkerChristoffelCLM_11 f ε)
    (fun z ↦ by rw [walkerChristoffelCLM_12, partialX_def])
    (walkerChristoffelCLM_01 f ε p.1)

private theorem partialCoord_walkerChristoffel_dy_dy_zero {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {p : E3} (hp : p ∈ (U : Set E3)) (i : Fin 3) :
    partialCoord i (fun z ↦ (1 / 2 : ℝ) * (f z * partialT f z + partialY f z)) p =
      (1 / 2 : ℝ) * (partialCoord i f p * partialT f p + f p * partialCoord i (partialT f) p +
        partialCoord i (partialY f) p) := by
  have hf_d := differentiableAt_of_contDiffOn hf hp
  have hft_d := differentiableAt_of_contDiffOn (contDiffOn_partialT hf) hp
  have hfy_d := differentiableAt_of_contDiffOn (contDiffOn_partialY hf) hp
  rw [partialCoord_const_mul (1 / 2 : ℝ) ((hf_d.fun_mul hft_d).fun_add hfy_d) i,
    partialCoord_add (hf_d.fun_mul hft_d) hfy_d i, partialCoord_mul hf_d hft_d i]

/-- `R(∂_t, ∂_y) ∂_y = (1/2) f f_{tt} ∂_t - (1/(2ε)) f_{tx} ∂_x - (1/2) f_{tt} ∂_y`. -/
theorem curvatureTensor_dt_dy_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
        (walkerFrameVec U 0 p) (walkerFrameVec U 2 p) (walkerFrameVec U 2 p) =
      ((1 / 2 : ℝ) * f p.1 * partialT (partialT f) p.1) • walkerFrameVec U 0 p -
        ((1 / (2 * ε)) * partialT (partialX f) p.1) • walkerFrameVec U 1 p -
        ((1 / 2 : ℝ) * partialT (partialT f) p.1) • walkerFrameVec U 2 p := by
  rw [curvatureTensor_walkerFrameVec_eq hf hε p 0 2 2]
  simp only [walkerFrameVec_def, walkerField_def, ← walkerCoordVec_smul, ← walkerCoordVec_sub]
  apply congrArg (walkerCoordVec p)
  ext m
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [partialCoord_walkerChristoffel_coord hf ε p.2,
    partialCoord_walkerChristoffel_coord hf ε p.2]
  simp only [walkerChristoffelCLM_22, walkerChristoffelCLM_20, map_sub, map_smul, sub_apply,
    smul_apply, walkerChristoffelCLM_00, walkerChristoffelCLM_10, walkerChristoffelCLM_02,
    smul_zero, sub_zero, zero_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hft_d := differentiableAt_of_contDiffOn (contDiffOn_partialT hf) p.2
  have hfx_d := differentiableAt_of_contDiffOn (contDiffOn_partialX hf) p.2
  fin_cases m <;> dsimp
  · simp only [walkerBasis_zero, walkerBasis_one, walkerBasis_two, mkWalkerPt_zero, mul_one,
      mul_zero, sub_zero]
    rw [partialCoord_walkerChristoffel_dy_dy_zero hf p.2 0,
      partialCoord_const_mul (1 / 2 : ℝ) hft_d 2, partialT_eq, partialY_eq,
      partialCoord_comm hf p.2 0 2, partialT_def (partialCoord 0 f) p.1]
    ring
  · simp only [walkerBasis_zero, walkerBasis_one, walkerBasis_two, mkWalkerPt_one, mul_zero,
      mul_one, zero_sub, sub_zero, partialCoord_const]
    have heq : (fun z ↦ -((1 / (2 * ε)) * partialX f z)) =
        fun z ↦ -(1 / (2 * ε)) * partialX f z := by funext z; ring
    rw [heq, partialCoord_const_mul (-(1 / (2 * ε))) hfx_d 0, ← partialT_def]
    ring
  · simp only [walkerBasis_zero, walkerBasis_one, walkerBasis_two, mkWalkerPt_two, mul_zero,
      mul_one, zero_sub, sub_zero, partialCoord_const]
    have heq : (fun z ↦ -((1 / 2 : ℝ) * partialT f z)) =
        fun z ↦ -(1 / 2 : ℝ) * partialT f z := by funext z; ring
    rw [heq, partialCoord_const_mul (-(1 / 2 : ℝ)) hft_d 0, ← partialT_def]
    ring

/-- `R(∂_x, ∂_y) ∂_y = (1/2) f f_{tx} ∂_t - (1/(2ε)) f_{xx} ∂_x - (1/2) f_{tx} ∂_y`. -/
theorem curvatureTensor_dx_dy_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
        (walkerFrameVec U 1 p) (walkerFrameVec U 2 p) (walkerFrameVec U 2 p) =
      ((1 / 2 : ℝ) * f p.1 * partialX (partialT f) p.1) • walkerFrameVec U 0 p -
        ((1 / (2 * ε)) * partialX (partialX f) p.1) • walkerFrameVec U 1 p -
        ((1 / 2 : ℝ) * partialX (partialT f) p.1) • walkerFrameVec U 2 p := by
  rw [curvatureTensor_walkerFrameVec_eq hf hε p 1 2 2]
  simp only [walkerFrameVec_def, walkerField_def, ← walkerCoordVec_smul, ← walkerCoordVec_sub]
  apply congrArg (walkerCoordVec p)
  ext m
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [partialCoord_walkerChristoffel_coord hf ε p.2,
    partialCoord_walkerChristoffel_coord hf ε p.2]
  simp only [walkerChristoffelCLM_22, walkerChristoffelCLM_21, map_sub, map_smul, sub_apply,
    smul_apply, walkerChristoffelCLM_01, walkerChristoffelCLM_11, walkerChristoffelCLM_02,
    smul_zero, sub_zero, zero_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hft_d := differentiableAt_of_contDiffOn (contDiffOn_partialT hf) p.2
  have hfx_d := differentiableAt_of_contDiffOn (contDiffOn_partialX hf) p.2
  fin_cases m <;> dsimp
  · simp only [walkerBasis_zero, walkerBasis_one, walkerBasis_two, mkWalkerPt_zero, mul_one,
      mul_zero, sub_zero]
    rw [partialCoord_walkerChristoffel_dy_dy_zero hf p.2 1,
      partialCoord_const_mul (1 / 2 : ℝ) hfx_d 2, partialT_eq, partialX_eq, partialY_eq,
      partialCoord_comm hf p.2 1 2, partialX_def (partialCoord 0 f) p.1]
    ring
  · simp only [walkerBasis_zero, walkerBasis_one, walkerBasis_two, mkWalkerPt_one, mul_zero,
      mul_one, zero_sub, sub_zero, partialCoord_const]
    have heq : (fun z ↦ -((1 / (2 * ε)) * partialX f z)) =
        fun z ↦ -(1 / (2 * ε)) * partialX f z := by funext z; ring
    rw [heq, partialCoord_const_mul (-(1 / (2 * ε))) hfx_d 1, ← partialX_def]
    ring
  · simp only [walkerBasis_zero, walkerBasis_one, walkerBasis_two, mkWalkerPt_two, mul_zero,
      mul_one, zero_sub, sub_zero, partialCoord_const]
    have heq : (fun z ↦ -((1 / 2 : ℝ) * partialT f z)) =
        fun z ↦ -(1 / 2 : ℝ) * partialT f z := by funext z; ring
    rw [heq, partialCoord_const_mul (-(1 / 2 : ℝ)) hft_d 1, ← partialX_def]
    ring

private theorem walkerMetric_linearComb_eval {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U)
    (a b c : ℝ) (j : Fin 3) :
    walkerMetric U f hf ε hε p
        (a • walkerFrameVec U 0 p - b • walkerFrameVec U 1 p - c • walkerFrameVec U 2 p)
        (walkerFrameVec U j p) =
      a * walkerMatrix ε (f p.1) 0 j - b * walkerMatrix ε (f p.1) 1 j -
        c * walkerMatrix ε (f p.1) 2 j := by
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    walkerMetric_walkerFrameVec hf hε]

/-- The `(0,4)` curvature component `g_f(R(∂_t, ∂_y)∂_y, ∂_t) = -(1/2) f_{tt}`. -/
theorem curvature04_dt_dy_dy_dt {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    walkerMetric U f hf ε hε p
        ((walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec U 0 p) (walkerFrameVec U 2 p) (walkerFrameVec U 2 p))
        (walkerFrameVec U 0 p) =
      -((1 / 2 : ℝ) * partialT (partialT f) p.1) := by
  rw [curvatureTensor_dt_dy_dy hf hε p, walkerMetric_linearComb_eval]
  simp [walkerMatrix_def]

/-- The `(0,4)` curvature component `g_f(R(∂_t, ∂_y)∂_y, ∂_y) = 0`, illustrating skew-symmetry in
the last two arguments. -/
theorem curvature04_dt_dy_dy_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    walkerMetric U f hf ε hε p
        ((walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec U 0 p) (walkerFrameVec U 2 p) (walkerFrameVec U 2 p))
        (walkerFrameVec U 2 p) = 0 := by
  rw [curvatureTensor_dt_dy_dy hf hε p, walkerMetric_linearComb_eval]
  simp only [walkerMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- The `(0,4)` curvature component `g_f(R(∂_t, ∂_y)∂_t, ∂_y) = (1/2) f_{tt}`. -/
theorem curvature04_dt_dy_dt_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    walkerMetric U f hf ε hε p
        ((walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec U 0 p) (walkerFrameVec U 2 p) (walkerFrameVec U 0 p))
        (walkerFrameVec U 2 p) =
      (1 / 2 : ℝ) * partialT (partialT f) p.1 := by
  rw [curvatureTensor_dt_dy_dt hf hε p]
  simp [map_smul, walkerMetric_walkerFrameVec hf hε, walkerMatrix_def]

/-- The `(0,4)` curvature component `g_f(R(∂_t, ∂_y)∂_x, ∂_y) = (1/2) f_{tx}`. -/
theorem curvature04_dt_dy_dx_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    walkerMetric U f hf ε hε p
        ((walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec U 0 p) (walkerFrameVec U 2 p) (walkerFrameVec U 1 p))
        (walkerFrameVec U 2 p) =
      (1 / 2 : ℝ) * partialT (partialX f) p.1 := by
  rw [curvatureTensor_dt_dy_dx hf hε p]
  simp [map_smul, walkerMetric_walkerFrameVec hf hε, walkerMatrix_def]

/-- The `(0,4)` curvature component `g_f(R(∂_x, ∂_y)∂_t, ∂_y) = (1/2) f_{tx}`. -/
theorem curvature04_dx_dy_dt_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    walkerMetric U f hf ε hε p
        ((walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec U 1 p) (walkerFrameVec U 2 p) (walkerFrameVec U 0 p))
        (walkerFrameVec U 2 p) =
      (1 / 2 : ℝ) * partialX (partialT f) p.1 := by
  rw [curvatureTensor_dx_dy_dt hf hε p]
  simp [map_smul, walkerMetric_walkerFrameVec hf hε, walkerMatrix_def]

/-- The `(0,4)` curvature component `g_f(R(∂_x, ∂_y)∂_x, ∂_y) = (1/2) f_{xx}`. -/
theorem curvature04_dx_dy_dx_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    walkerMetric U f hf ε hε p
        ((walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec U 1 p) (walkerFrameVec U 2 p) (walkerFrameVec U 1 p))
        (walkerFrameVec U 2 p) =
      (1 / 2 : ℝ) * partialX (partialX f) p.1 := by
  rw [curvatureTensor_dx_dy_dx hf hε p]
  simp [map_smul, walkerMetric_walkerFrameVec hf hε, walkerMatrix_def]

/-- The `(0,4)` curvature component `g_f(R(∂_t, ∂_y)∂_y, ∂_x) = -(1/2) f_{tx}`. -/
theorem curvature04_dt_dy_dy_dx {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    walkerMetric U f hf ε hε p
        ((walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec U 0 p) (walkerFrameVec U 2 p) (walkerFrameVec U 2 p))
        (walkerFrameVec U 1 p) =
      -((1 / 2 : ℝ) * partialT (partialX f) p.1) := by
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  rw [curvatureTensor_dt_dy_dy hf hε p, walkerMetric_linearComb_eval]
  simp only [walkerMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hε0]
  ring

/-- The `(0,4)` curvature component `g_f(R(∂_x, ∂_y)∂_y, ∂_t) = -(1/2) f_{tx}`. -/
theorem curvature04_dx_dy_dy_dt {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    walkerMetric U f hf ε hε p
        ((walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec U 1 p) (walkerFrameVec U 2 p) (walkerFrameVec U 2 p))
        (walkerFrameVec U 0 p) =
      -((1 / 2 : ℝ) * partialX (partialT f) p.1) := by
  rw [curvatureTensor_dx_dy_dy hf hε p, walkerMetric_linearComb_eval]
  simp [walkerMatrix_def]

/-- The `(0,4)` curvature component `g_f(R(∂_x, ∂_y)∂_y, ∂_x) = -(1/2) f_{xx}`. -/
theorem curvature04_dx_dy_dy_dx {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    walkerMetric U f hf ε hε p
        ((walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec U 1 p) (walkerFrameVec U 2 p) (walkerFrameVec U 2 p))
        (walkerFrameVec U 1 p) =
      -((1 / 2 : ℝ) * partialX (partialX f) p.1) := by
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  rw [curvatureTensor_dx_dy_dy hf hε p, walkerMetric_linearComb_eval]
  simp only [walkerMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  field_simp [hε0]
  ring

/-- The `(0,4)` curvature component `g_f(R(∂_x, ∂_y)∂_y, ∂_y) = 0`. -/
theorem curvature04_dx_dy_dy_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    walkerMetric U f hf ε hε p
        ((walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec U 1 p) (walkerFrameVec U 2 p) (walkerFrameVec U 2 p))
        (walkerFrameVec U 2 p) = 0 := by
  rw [curvatureTensor_dx_dy_dy hf hε p, walkerMetric_linearComb_eval]
  simp only [walkerMatrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- A Walker metric is flat (`curvatureTensor = 0` everywhere on `U`) if and only if
`f_{tt} = f_{tx} = f_{xx} = 0` on `U`. -/
theorem curvatureTensor_eq_zero_iff {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) :
    (∀ p : U, (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p = 0) ↔
      ∀ p ∈ (U : Set E3), partialT (partialT f) p = 0 ∧ partialX (partialT f) p = 0 ∧
        partialX (partialX f) p = 0 := by
  constructor
  · intro h p hp
    let q : U := ⟨p, hp⟩
    have hq := h q
    have h00 := congrArg (fun T : TangentSpace I3 q →ₗ[ℝ] TangentSpace I3 q →ₗ[ℝ]
        TangentSpace I3 q →ₗ[ℝ] TangentSpace I3 q ↦
      (walkerTangentEquiv q (T (walkerFrameVec U 0 q) (walkerFrameVec U 2 q)
        (walkerFrameVec U 0 q))) 0) hq
    have h01 := congrArg (fun T : TangentSpace I3 q →ₗ[ℝ] TangentSpace I3 q →ₗ[ℝ]
        TangentSpace I3 q →ₗ[ℝ] TangentSpace I3 q ↦
      (walkerTangentEquiv q (T (walkerFrameVec U 1 q) (walkerFrameVec U 2 q)
        (walkerFrameVec U 0 q))) 0) hq
    have h11 := congrArg (fun T : TangentSpace I3 q →ₗ[ℝ] TangentSpace I3 q →ₗ[ℝ]
        TangentSpace I3 q →ₗ[ℝ] TangentSpace I3 q ↦
      (walkerTangentEquiv q (T (walkerFrameVec U 1 q) (walkerFrameVec U 2 q)
        (walkerFrameVec U 1 q))) 0) hq
    rw [curvatureTensor_dt_dy_dt hf hε q] at h00
    rw [curvatureTensor_dx_dy_dt hf hε q] at h01
    rw [curvatureTensor_dx_dy_dx hf hε q] at h11
    simp only [map_smul, walkerTangentEquiv_walkerFrameVec, LinearMap.zero_apply,
      map_zero, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, walkerBasis_apply,
      ↓reduceIte, mul_one] at h00 h01 h11
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro h p
    obtain ⟨htt, htx, hxx⟩ := h p.1 p.2
    have hxt : partialT (partialX f) p.1 = 0 := by
      rw [partialT_eq, partialX_eq] at htx ⊢
      rw [partialCoord_comm hf p.2 0 1]
      exact htx
    have hexp (u : TangentSpace I3 p) :
        u = (walkerTangentEquiv p u 0) • walkerFrameVec U 0 p +
          (walkerTangentEquiv p u 1) • walkerFrameVec U 1 p +
          (walkerTangentEquiv p u 2) • walkerFrameVec U 2 p := by
      rw [← walkerCoordVec_walkerTangentEquiv p u]
      conv_lhs => rw [eq_sum_walkerBasis (walkerTangentEquiv p u)]
      simp [walkerFrameVec_def, walkerField_def]
    have hbasis (i j k : Fin 3) :
        (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec U i p) (walkerFrameVec U j p) (walkerFrameVec U k p) = 0 := by
      fin_cases i <;> fin_cases j <;> dsimp
      · simp
      · exact curvatureTensor_dt_dx hf hε p _
      · fin_cases k <;> dsimp
        · rw [curvatureTensor_dt_dy_dt hf hε p, htt]; simp
        · rw [curvatureTensor_dt_dy_dx hf hε p, hxt]; simp
        · rw [curvatureTensor_dt_dy_dy hf hε p, htt, hxt]; simp
      · rw [CovariantDerivative.curvatureTensor_antisymm _ p, LinearMap.neg_apply,
          curvatureTensor_dt_dx hf hε p, neg_zero]
      · simp
      · fin_cases k <;> dsimp
        · rw [curvatureTensor_dx_dy_dt hf hε p, htx]; simp
        · rw [curvatureTensor_dx_dy_dx hf hε p, hxx]; simp
        · rw [curvatureTensor_dx_dy_dy hf hε p, htx, hxx]; simp
      · rw [CovariantDerivative.curvatureTensor_antisymm _ p, LinearMap.neg_apply]
        fin_cases k <;> dsimp
        · rw [curvatureTensor_dt_dy_dt hf hε p, htt]; simp
        · rw [curvatureTensor_dt_dy_dx hf hε p, hxt]; simp
        · rw [curvatureTensor_dt_dy_dy hf hε p, htt, hxt]; simp
      · rw [CovariantDerivative.curvatureTensor_antisymm _ p, LinearMap.neg_apply]
        fin_cases k <;> dsimp
        · rw [curvatureTensor_dx_dy_dt hf hε p, htx]; simp
        · rw [curvatureTensor_dx_dy_dx hf hε p, hxx]; simp
        · rw [curvatureTensor_dx_dy_dy hf hε p, htx, hxx]; simp
      · simp
    ext u v w
    rw [hexp u, hexp v, hexp w]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hbasis,
      smul_zero, add_zero, LinearMap.zero_apply]

/-- Smoothness helper for `f(t, x, y) = α y² + β y + γ`. -/
theorem contDiff_quadY (α β γ : ℝ) :
    ContDiff ℝ ∞ (fun q : E3 ↦ α * q 2 ^ 2 + β * q 2 + γ) := by
  have heq : (fun q : E3 ↦ α * q 2 ^ 2 + β * q 2 + γ) =
      fun q ↦ α * projE3 2 q ^ 2 + β * projE3 2 q + γ := by
    funext q; simp [projE3_apply]
  rw [heq]
  exact ((contDiff_const.mul ((projE3 2).contDiff.pow 2)).add
    (contDiff_const.mul (projE3 2).contDiff)).add contDiff_const

/-- When `f(t, x, y) = α y² + β y + γ` depends only on `y`, the Walker metric is flat. -/
theorem curvatureTensor_flat_eq_zero {U : Opens E3} (α β γ : ℝ) {ε : ℝ} (hε : ε ^ 2 = 1)
    (p : U) :
    (walkerMetric U (fun q : E3 ↦ α * q 2 ^ 2 + β * q 2 + γ)
      (contDiff_quadY α β γ).contDiffOn ε hε).leviCivitaConnection.curvatureTensor p = 0 := by
  let f : E3 → ℝ := fun q ↦ α * q 2 ^ 2 + β * q 2 + γ
  have hdiff : ContDiff ℝ ∞ f := contDiff_quadY α β γ
  have ht0 : partialT f = 0 := by
    funext q
    rw [← mkWalkerPt_eta q]
    have hd : HasDerivAt (fun s : ℝ ↦ f (mkWalkerPt s (q 1) (q 2))) 0 (q 0) := by
      dsimp [f]
      simp [hasDerivAt_const]
    exact partialT_eq_of_hasDerivAt
      (hdiff.differentiable (by simp) _).hasFDerivAt.differentiableAt hd
  have hx0 : partialX f = 0 := by
    funext q
    rw [← mkWalkerPt_eta q]
    have hd : HasDerivAt (fun s : ℝ ↦ f (mkWalkerPt (q 0) s (q 2))) 0 (q 1) := by
      dsimp [f]
      simp [hasDerivAt_const]
    exact partialX_eq_of_hasDerivAt
      (hdiff.differentiable (by simp) _).hasFDerivAt.differentiableAt hd
  refine (curvatureTensor_eq_zero_iff (contDiff_quadY α β γ).contDiffOn hε).2 ?_ p
  intro q _
  refine ⟨?_, ?_, ?_⟩
  · change partialT (partialT f) q = 0
    rw [ht0, partialT_eq]
    exact partialCoord_const 0 0 q
  · change partialX (partialT f) q = 0
    rw [ht0, partialX_eq]
    exact partialCoord_const 1 0 q
  · change partialX (partialX f) q = 0
    rw [hx0, partialX_eq]
    exact partialCoord_const 1 0 q

/-! ### 2. Ricci Tensor (`eq2.4`), Scalar Curvature, and Einstein Characterization -/

private theorem ricciTensor_walkerFrameVec_eq {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) (i j : Fin 3) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p
        (walkerFrameVec U i p) (walkerFrameVec U j p) =
      ∑ k : Fin 3, (walkerTangentEquiv p
        ((walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
          (walkerFrameVec U k p) (walkerFrameVec U i p) (walkerFrameVec U j p))) k := by
  let b : Module.Basis (Fin 3) ℝ (TangentSpace I3 p) :=
    walkerBasis.map (walkerTangentEquiv p).symm.toLinearEquiv
  rw [(walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor_eq_sum p b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbk : b k = walkerFrameVec U k p := by
    simp [b, walkerFrameVec_def, walkerField_def, walkerCoordVec_def]
  rw [hbk]
  simp [b, walkerBasis_def]

/-- Ricci tensor component `ρ(∂_t, ∂_t) = 0` (`eq2.4`). -/
theorem ricciTensor_dt_dt {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p
      (walkerFrameVec U 0 p) (walkerFrameVec U 0 p) = 0 := by
  rw [ricciTensor_walkerFrameVec_eq hf hε, Fin.sum_univ_three]
  have h1 : (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
      (walkerFrameVec U 1 p) (walkerFrameVec U 0 p) (walkerFrameVec U 0 p) = 0 := by
    rw [(walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor_antisymm p,
      LinearMap.neg_apply, curvatureTensor_dt_dx hf hε p, neg_zero]
  have h2 : (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
      (walkerFrameVec U 2 p) (walkerFrameVec U 0 p) (walkerFrameVec U 0 p) =
      -((1 / 2 : ℝ) * partialT (partialT f) p.1) • walkerFrameVec U 0 p := by
    rw [(walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor_antisymm p,
      LinearMap.neg_apply, curvatureTensor_dt_dy_dt hf hε p, neg_smul]
  simp [h1, h2]

/-- Ricci tensor component `ρ(∂_t, ∂_x) = 0` (`eq2.4`). -/
theorem ricciTensor_dt_dx {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p
      (walkerFrameVec U 0 p) (walkerFrameVec U 1 p) = 0 := by
  rw [ricciTensor_walkerFrameVec_eq hf hε, Fin.sum_univ_three]
  have h1 : (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
      (walkerFrameVec U 1 p) (walkerFrameVec U 0 p) (walkerFrameVec U 1 p) = 0 := by
    rw [(walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor_antisymm p,
      LinearMap.neg_apply, curvatureTensor_dt_dx hf hε p, neg_zero]
  have h2 : (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
      (walkerFrameVec U 2 p) (walkerFrameVec U 0 p) (walkerFrameVec U 1 p) =
      -((1 / 2 : ℝ) * partialT (partialX f) p.1) • walkerFrameVec U 0 p := by
    rw [(walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor_antisymm p,
      LinearMap.neg_apply, curvatureTensor_dt_dy_dx hf hε p, neg_smul]
  simp [h1, h2]

/-- Ricci tensor component `ρ(∂_x, ∂_t) = 0` (`eq2.4`). -/
theorem ricciTensor_dx_dt {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p
      (walkerFrameVec U 1 p) (walkerFrameVec U 0 p) = 0 := by
  rw [(walkerMetric U f hf ε hε).isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm,
    ricciTensor_dt_dx]

/-- Ricci tensor component `ρ(∂_x, ∂_x) = 0` (`eq2.4`). -/
theorem ricciTensor_dx_dx {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p
      (walkerFrameVec U 1 p) (walkerFrameVec U 1 p) = 0 := by
  rw [ricciTensor_walkerFrameVec_eq hf hε, Fin.sum_univ_three]
  have h0 : (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
      (walkerFrameVec U 0 p) (walkerFrameVec U 1 p) (walkerFrameVec U 1 p) = 0 :=
    curvatureTensor_dt_dx hf hε p (walkerFrameVec U 1 p)
  have h2 : (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
      (walkerFrameVec U 2 p) (walkerFrameVec U 1 p) (walkerFrameVec U 1 p) =
      -((1 / 2 : ℝ) * partialX (partialX f) p.1) • walkerFrameVec U 0 p := by
    rw [(walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor_antisymm p,
      LinearMap.neg_apply, curvatureTensor_dx_dy_dx hf hε p, neg_smul]
  simp [h0, h2]

/-- Ricci tensor component `ρ(∂_t, ∂_y) = (1/2) f_{tt}` (`eq2.4`). -/
theorem ricciTensor_dt_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p
        (walkerFrameVec U 0 p) (walkerFrameVec U 2 p) =
      (1 / 2 : ℝ) * partialT (partialT f) p.1 := by
  rw [ricciTensor_walkerFrameVec_eq hf hε, Fin.sum_univ_three]
  have h1 : (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
      (walkerFrameVec U 1 p) (walkerFrameVec U 0 p) (walkerFrameVec U 2 p) = 0 := by
    rw [(walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor_antisymm p,
      LinearMap.neg_apply, curvatureTensor_dt_dx hf hε p, neg_zero]
  have h2 : (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
      (walkerFrameVec U 2 p) (walkerFrameVec U 0 p) (walkerFrameVec U 2 p) =
      -(((1 / 2 : ℝ) * f p.1 * partialT (partialT f) p.1) • walkerFrameVec U 0 p -
        ((1 / (2 * ε)) * partialT (partialX f) p.1) • walkerFrameVec U 1 p -
        ((1 / 2 : ℝ) * partialT (partialT f) p.1) • walkerFrameVec U 2 p) := by
    rw [(walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor_antisymm p,
      LinearMap.neg_apply, curvatureTensor_dt_dy_dy hf hε p]
  simp [h1, h2]

/-- Ricci tensor component `ρ(∂_y, ∂_t) = (1/2) f_{tt}` (`eq2.4`). -/
theorem ricciTensor_dy_dt {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p
        (walkerFrameVec U 2 p) (walkerFrameVec U 0 p) =
      (1 / 2 : ℝ) * partialT (partialT f) p.1 := by
  rw [(walkerMetric U f hf ε hε).isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm]
  exact ricciTensor_dt_dy hf hε p

/-- Ricci tensor component `ρ(∂_x, ∂_y) = (1/2) f_{tx}` (`eq2.4`). -/
theorem ricciTensor_dx_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p
        (walkerFrameVec U 1 p) (walkerFrameVec U 2 p) =
      (1 / 2 : ℝ) * partialX (partialT f) p.1 := by
  rw [ricciTensor_walkerFrameVec_eq hf hε, Fin.sum_univ_three]
  have h0 := curvatureTensor_dt_dx hf hε p (walkerFrameVec U 2 p)
  have h2 : (walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor p
      (walkerFrameVec U 2 p) (walkerFrameVec U 1 p) (walkerFrameVec U 2 p) =
      -(((1 / 2 : ℝ) * f p.1 * partialX (partialT f) p.1) • walkerFrameVec U 0 p -
        ((1 / (2 * ε)) * partialX (partialX f) p.1) • walkerFrameVec U 1 p -
        ((1 / 2 : ℝ) * partialX (partialT f) p.1) • walkerFrameVec U 2 p) := by
    rw [(walkerMetric U f hf ε hε).leviCivitaConnection.curvatureTensor_antisymm p,
      LinearMap.neg_apply, curvatureTensor_dx_dy_dy hf hε p]
  simp [h0, h2]

/-- Ricci tensor component `ρ(∂_y, ∂_x) = (1/2) f_{tx}` (`eq2.4`). -/
theorem ricciTensor_dy_dx {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p
        (walkerFrameVec U 2 p) (walkerFrameVec U 1 p) =
      (1 / 2 : ℝ) * partialX (partialT f) p.1 := by
  rw [(walkerMetric U f hf ε hε).isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm]
  exact ricciTensor_dx_dy hf hε p

/-- Ricci tensor component `ρ(∂_y, ∂_y) = (1/(2ε))(ε f f_{tt} - f_{xx})` (`eq2.4`). -/
theorem ricciTensor_dy_dy {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p
        (walkerFrameVec U 2 p) (walkerFrameVec U 2 p) =
      (1 / (2 * ε)) * (ε * f p.1 * partialT (partialT f) p.1 - partialX (partialX f) p.1) := by
  rw [ricciTensor_walkerFrameVec_eq hf hε, Fin.sum_univ_three,
    curvatureTensor_dt_dy_dy hf hε p, curvatureTensor_dx_dy_dy hf hε p]
  simp only [CovariantDerivative.curvatureTensor_self, LinearMap.zero_apply, map_zero,
    PiLp.zero_apply, Fin.isValue, add_zero, map_sub, map_smul, walkerTangentEquiv_walkerFrameVec,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, walkerBasis_apply, ↓reduceIte, zero_ne_one,
    one_ne_zero, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
    mul_one, mul_zero, sub_zero, zero_sub]
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  field_simp [hε0]
  ring

/-- A 3D Walker metric is Ricci-flat on `U` if and only if `f_{tt} = f_{tx} = f_{xx} = 0` on `U`
(equivalently, flat on `U`). -/
theorem ricciTensor_eq_zero_iff {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) :
    (∀ p : U, (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p = 0) ↔
      ∀ p ∈ (U : Set E3), partialT (partialT f) p = 0 ∧ partialX (partialT f) p = 0 ∧
        partialX (partialX f) p = 0 := by
  let g := walkerMetric U f hf ε hε
  let cov := g.leviCivitaConnection
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  constructor
  · intro h p hp
    let q : U := ⟨p, hp⟩
    have hq := h q
    have hty := congrArg (fun B : TangentSpace I3 q →ₗ[ℝ] TangentSpace I3 q →ₗ[ℝ] ℝ ↦
      B (walkerFrameVec U 0 q) (walkerFrameVec U 2 q)) hq
    have hxy := congrArg (fun B : TangentSpace I3 q →ₗ[ℝ] TangentSpace I3 q →ₗ[ℝ] ℝ ↦
      B (walkerFrameVec U 1 q) (walkerFrameVec U 2 q)) hq
    have hyy := congrArg (fun B : TangentSpace I3 q →ₗ[ℝ] TangentSpace I3 q →ₗ[ℝ] ℝ ↦
      B (walkerFrameVec U 2 q) (walkerFrameVec U 2 q)) hq
    rw [ricciTensor_dt_dy hf hε q] at hty
    rw [ricciTensor_dx_dy hf hε q] at hxy
    rw [ricciTensor_dy_dy hf hε q] at hyy
    simp only [LinearMap.zero_apply] at hty hxy hyy
    have htt : partialT (partialT f) p = 0 := by linarith
    have htx : partialX (partialT f) p = 0 := by linarith
    rw [htt, mul_zero, zero_sub] at hyy
    have hxx : partialX (partialX f) p = 0 := by
      have hdiv : (1 / (2 * ε)) ≠ 0 := one_div_ne_zero (mul_ne_zero two_ne_zero hε0)
      have := (mul_eq_zero.mp hyy).resolve_left hdiv
      linarith
    exact ⟨htt, htx, hxx⟩
  · intro h p
    exact cov.ricciTensor_eq_zero_of_curvatureTensor_eq_zero p
      ((curvatureTensor_eq_zero_iff hf hε).2 h p)

/-- A 3D Walker metric is Einstein (`Ric = c g`, even with variable proportionality factor `c`) if
and only if it is Ricci-flat (`Ric = 0`). -/
theorem isEinstein_walkerMetric_iff {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) :
    (∃ c : U → ℝ, ∀ p : U,
        (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p =
          c p • (walkerMetric U f hf ε hε p).toBilinForm) ↔
      ∀ p : U, (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p = 0 := by
  have hε0 : ε ≠ 0 := fun h ↦ by simp [h] at hε
  constructor
  · rintro ⟨c, hc⟩ p
    have hxx := congrArg (fun B : TangentSpace I3 p →ₗ[ℝ] TangentSpace I3 p →ₗ[ℝ] ℝ ↦
      B (walkerFrameVec U 1 p) (walkerFrameVec U 1 p)) (hc p)
    simp only [ricciTensor_dx_dx, LinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.toBilinForm_apply, walkerMetric_walkerFrameVec hf hε,
      walkerMatrix_def, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at hxx
    have hcp : c p = 0 := (mul_eq_zero.mp hxx.symm).resolve_right hε0
    rw [hc p, hcp, zero_smul]
  · intro h
    exact ⟨fun _ ↦ 0, fun p ↦ by rw [h p, zero_smul]⟩

/-- A 3D Walker metric is Einstein with a constant scalar factor (`∃ c : ℝ, Ric = c g`) if and
only if it is Ricci-flat (`Ric = 0`). -/
theorem isEinstein_const_walkerMetric_iff {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) :
    (∃ c : ℝ, ∀ p : U,
        (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p =
          c • (walkerMetric U f hf ε hε p).toBilinForm) ↔
      ∀ p : U, (walkerMetric U f hf ε hε).leviCivitaConnection.ricciTensor p = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    exact (isEinstein_walkerMetric_iff hf hε).1 ⟨fun _ ↦ c, hc⟩
  · intro h
    exact ⟨0, fun p ↦ by rw [h p, zero_smul]⟩

/-- The scalar curvature of `walkerMetric U f hf ε hε` at `p` equals `f_{tt}(p)`. -/
theorem scalarCurvature_walkerMetric {U : Opens E3} {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (U : Set E3)) {ε : ℝ} (hε : ε ^ 2 = 1) (p : U) :
    (walkerMetric U f hf ε hε).scalarCurvature
        (walkerMetric U f hf ε hε).leviCivitaConnection p =
      partialT (partialT f) p.1 := by
  let g := walkerMetric U f hf ε hε
  let cov := g.leviCivitaConnection
  let b : Module.Basis (Fin 3) ℝ (TangentSpace I3 p) :=
    walkerBasis.map (walkerTangentEquiv p).symm.toLinearEquiv
  let d : Fin 3 → TangentSpace I3 p :=
    ![(-f p.1) • walkerFrameVec U 0 p + walkerFrameVec U 2 p,
      ε • walkerFrameVec U 1 p,
      walkerFrameVec U 0 p]
  have hb_eq (k : Fin 3) : b k = walkerFrameVec U k p := by
    simp [b, walkerFrameVec_def, walkerField_def, walkerCoordVec_def]
  have hd : ∀ i j : Fin 3, (g p).toBilinForm (b i) (d j) = if i = j then 1 else 0 := by
    intro i j
    rw [hb_eq i, ContinuousLinearMap.toBilinForm_apply]
    dsimp only [g]
    fin_cases i <;> fin_cases j <;>
      simp [d, map_add, map_smul, walkerMetric_walkerFrameVec hf hε, walkerMatrix_def]
    linear_combination hε
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm p) (g.nondegenerate p)
      (cov.ricciTensor p) b d hd,
    Fin.sum_univ_three, hb_eq 0, hb_eq 1, hb_eq 2]
  dsimp only [cov, g, d]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_smul,
    smul_eq_mul, ricciTensor_dt_dt, ricciTensor_dt_dy, ricciTensor_dx_dx, ricciTensor_dy_dt]
  ring

end Papers.arxiv_2508_10217

end
