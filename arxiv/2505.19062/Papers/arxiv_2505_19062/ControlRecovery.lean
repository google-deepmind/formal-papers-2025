module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Langer, Richard Löscher, Olaf
   Steinbach, Huidong Yang, "State-based nested iteration solution of optimal control problems
   with PDE constraints", arXiv:2505.19062v1, https://arxiv.org/abs/2505.19062. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.PetrovGalerkin
public import Papers.arxiv_2505_19062.Defs
public import Papers.arxiv_2505_19062.GalerkinError
public import Papers.arxiv_2505_19062.Regularization

/-!
# Petrov–Galerkin Control Recovery, Duality Estimates, and Cost Bounds

This module formalizes Section 2.3 of Langer, Löscher, Steinbach, and Yang (`arXiv:2505.19062`,
`LLSY2024MCRF.tex`, lines 1262–1675):

* **Control reconstruction** (Eq. (2.19), lines 1270–1348): `evalBilin`,
  `controlProjector` (via Riesz transport from `ContinuousLinearMap.petrovGalerkinProjector`),
  Babuška–Aziz and sharp Hilbert-space (Xu–Zikatanov) quasi-optimality bounds, `recoveredControl`
  (`ũ_{ρh}`), `exactControlProj` (`u_{ρh}`), perturbed Galerkin orthogonality, and
  `‖u_ρ - ũ_{ρh}‖_{X*} ≤ C ‖y_ρ‖_D`.
* **Lemma 3** (Eq. (2.22)–Eq. (2.23),
  lines 1350–1464): Aubin–Nitsche duality via `adjointInv` for `ỹ_ρ = B⁻¹ ũ_{ρh}`
  (`associatedState`), yielding `O(1)` stability on `H_Y` and `O(h^α)` error on `Y` for
  `ρ = h^(2α)`.
* **Theorem 2** (Eq. (2.24), lines 1473–1489): interpolation bound on
  `[H_Y, Y]_{|s}` for `s ∈ [0, 1]` via `norm_apply_sumSpaceEmbed_le_of_kMethod`.
* **Lemma 4** (lines 1497–1538): upper and
  repaired lower equivalence between `‖ũ_{ρh}‖_{X*}` and `‖y_{ρh}‖_D` (`c̃_S⁻¹`), plus a concrete
  Hilbert-space counterexample (`lemma_cost_bound_via_state_counterexample`) refuting the printed
  uninverted factor `c̃_S`.
* **Theorem 3** (lines 1541–1675): `O(h^α)` control error in `X*` for `u_ρ ∈ H_X` via the auxiliary
  Céa estimate Eq. (2.28), `Q_h`-stability, and the inverse inequality.

## Main declarations

* `Papers.arxiv_2505_19062.evalBilin`, `Papers.arxiv_2505_19062.controlProjector`,
  `Papers.arxiv_2505_19062.recoveredControl`, `Papers.arxiv_2505_19062.exactControlProj`.
* `Papers.arxiv_2505_19062.associatedState`,
  `Papers.arxiv_2505_19062.lemma_recoveredState_error` (Lemma 3).
* `Papers.arxiv_2505_19062.recoveredTargetErrorOp`,
  `Papers.arxiv_2505_19062.recoveredState_error_interpolation`,
  `Papers.arxiv_2505_19062.recoveredState_error_interpolation_Icc` (Theorem 2).
* `Papers.arxiv_2505_19062.lemma_cost_bound_via_state`,
  `Papers.arxiv_2505_19062.lemma_cost_bound_via_state_counterexample` (Lemma 4).
* `Papers.arxiv_2505_19062.galerkinError_energyNorm_of_regularity`,
  `Papers.arxiv_2505_19062.norm_recoveredControl_HX_le`,
  `Papers.arxiv_2505_19062.theorem_control_error_Xdual`,
  `Papers.arxiv_2505_19062.theorem_control_error_Xdual_optimal` (Theorem 3).

## Formalization Notes

1. Theorem 2 (line 1483): prints `ỹ_ρ = B ũ_{ρh}` instead of `ỹ_ρ = B⁻¹ ũ_{ρh}` (cf. lines
   1363, 1802).
2. Lemma 4 (lines 1512–1513): prints `‖y_{ρh}‖_D ≤ c̃_S ‖ũ_{ρh}‖_{X*}`, whereas lines 1531–1536
   prove `c̃_S ‖y_{ρh}‖_D ≤ ‖ũ_{ρh}‖_{X*}` (`‖y_{ρh}‖_D ≤ c̃_S⁻¹ ‖ũ_{ρh}‖_{X*}`); refuted by
   `lemma_cost_bound_via_state_counterexample` with `c̃_S = 1/2`.
3. Theorem 3 (lines 1559–1566, 1615–1671): conflates `‖·‖_X` with `‖·‖_D`, prints `h^(2α) ‖x‖_D`
   in Assumption (ii) while line 1625 uses `h^α ‖x‖_X`, uses `X`-stability of `Π_h` tacitly on
   line 1616, drops the square root at line 1652, and omits the constant factor at line 1671.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2505_19062

private lemma rpow_two_mul_eq_sq' {h α : ℝ} (hh : 0 < h) : h ^ (2 * α) = (h ^ α) ^ 2 := by
  rw [show (2 : ℝ) * α = α * (2 : ℕ) by norm_num; ring, Real.rpow_mul hh.le, Real.rpow_natCast]

private lemma sqrt_rpow_two_mul' {h α : ℝ} (hh : 0 < h) : Real.sqrt (h ^ (2 * α)) = h ^ α := by
  rw [rpow_two_mul_eq_sq' hh, Real.sqrt_sq (Real.rpow_nonneg hh.le α)]

section ControlReconstruction

/-- The canonical duality pairing `⟨u, x⟩_{X*, X}` as a continuous bilinear form
`StrongDual ℝ X →L[ℝ] X →L[ℝ] ℝ`. -/
@[expose]
def evalBilin (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    StrongDual ℝ X →L[ℝ] X →L[ℝ] ℝ :=
  ContinuousLinearMap.id ℝ (StrongDual ℝ X)

/-- Definitional unfolding of `evalBilin`. -/
theorem evalBilin_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    evalBilin X = ContinuousLinearMap.id ℝ (StrongDual ℝ X) := rfl

/-- Evaluation formula for `evalBilin`. -/
@[simp]
theorem evalBilin_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : StrongDual ℝ X) (x : X) : evalBilin X u x = u x := rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In finite dimensions with `finrank ℝ U_h = finrank ℝ X_h`, the discrete inf–sup condition
Eq. (2.21) implies adjoint-nondegeneracy on `X_h`. -/
theorem evalBilin_isAdjointNondegenerate_of_finrank_eq
    (U_h : Submodule ℝ (StrongDual ℝ X)) (X_h : Submodule ℝ X)
    [FiniteDimensional ℝ U_h] [FiniteDimensional ℝ X_h] {c_S : ℝ}
    (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S)
    (hdim : Module.finrank ℝ U_h = Module.finrank ℝ X_h) :
    ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate :=
  ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).isAdjointNondegenerate_of_finrank_eq
    hc_S hdim

/-- For any nontrivial subspace `U_h ≤ StrongDual ℝ X`, the discrete inf–sup constant satisfies
`c_S ≤ 1`. -/
theorem infSup_const_le_one_of_nontrivial (U_h : Submodule ℝ (StrongDual ℝ X))
    [Nontrivial U_h] (X_h : Submodule ℝ X) {c_S : ℝ}
    (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S) :
    c_S ≤ 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : U_h)
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hop : ‖((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL) u‖ ≤ ‖u‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun x_h ↦ u.1.le_opNorm x_h.1
  nlinarith [hc_S.mul_norm_le u]

end ControlReconstruction

section ControlProjector

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private def rieszSubmodule (U_h : Submodule ℝ (StrongDual ℝ X)) : Submodule ℝ X :=
  U_h.comap (InnerProductSpace.toDual ℝ X).toLinearMap

private lemma rieszSubmodule_complete (U_h : Submodule ℝ (StrongDual ℝ X)) [CompleteSpace U_h] :
    CompleteSpace (rieszSubmodule U_h) :=
  ((completeSpace_coe_iff_isComplete.mp inferInstance).isClosed.preimage
    (InnerProductSpace.toDual ℝ X).continuous).completeSpace_coe

private lemma rieszSubmodule_infSup (U_h : Submodule ℝ (StrongDual ℝ X)) (X_h : Submodule ℝ X)
    {c_S : ℝ}
    (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S) :
    ((innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).bilinearComp
      (rieszSubmodule U_h).subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hc_S.pos, fun w ↦ ?_⟩
  let u : U_h := ⟨InnerProductSpace.toDual ℝ X w.1, w.2⟩
  have hnorm : ‖u‖ = ‖w‖ := (InnerProductSpace.toDual ℝ X).norm_map w.1
  have hfun : ((innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).bilinearComp
        (rieszSubmodule U_h).subtypeL X_h.subtypeL) w =
      ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL) u := by
    ext x_h; exact (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ)).symm
  rw [hfun, ← hnorm]; exact hc_S.mul_norm_le u

private lemma rieszSubmodule_nd (U_h : Submodule ℝ (StrongDual ℝ X)) (X_h : Submodule ℝ X)
    (hnd_h : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate) :
    ((innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).bilinearComp
      (rieszSubmodule U_h).subtypeL X_h.subtypeL).IsAdjointNondegenerate := by
  rw [ContinuousLinearMap.isAdjointNondegenerate_iff] at hnd_h ⊢
  refine fun x_h hx_h ↦ hnd_h x_h fun u ↦ ?_
  have hw := hx_h ⟨(InnerProductSpace.toDual ℝ X).symm u.1, by
    change (InnerProductSpace.toDual ℝ X) ((InnerProductSpace.toDual ℝ X).symm u.1) ∈ U_h; simp⟩
  simpa [evalBilin_apply, InnerProductSpace.toDual_symm_apply] using hw

variable (U_h : Submodule ℝ (StrongDual ℝ X)) [CompleteSpace U_h]
  (X_h : Submodule ℝ X) [CompleteSpace X_h] {c_S : ℝ}
  (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S)
  (hnd_h : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate)

/-- The discrete Petrov–Galerkin control projector `StrongDual ℝ X →L[ℝ] StrongDual ℝ X`
associated with Eq. (2.19), built from
`ContinuousLinearMap.petrovGalerkinProjector` via `InnerProductSpace.toDual ℝ X`. -/
def controlProjector : StrongDual ℝ X →L[ℝ] StrongDual ℝ X :=
  have : CompleteSpace (rieszSubmodule U_h) := rieszSubmodule_complete U_h
  (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap.comp <|
    ((innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).petrovGalerkinProjector (rieszSubmodule U_h) X_h
      (rieszSubmodule_infSup U_h X_h hc_S) (rieszSubmodule_nd U_h X_h hnd_h)).comp
      (InnerProductSpace.toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Membership of `controlProjector` in the discrete control space `U_h`. -/
@[simp]
theorem controlProjector_mem (u : StrongDual ℝ X) :
    controlProjector U_h X_h hc_S hnd_h u ∈ U_h :=
  have : CompleteSpace (rieszSubmodule U_h) := rieszSubmodule_complete U_h
  (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).petrovGalerkinProjector_mem (rieszSubmodule U_h) X_h
    (rieszSubmodule_infSup U_h X_h hc_S) (rieszSubmodule_nd U_h X_h hnd_h) _

/-- Petrov–Galerkin variational identity satisfied by `controlProjector` on `X_h`. -/
@[simp]
theorem controlProjector_apply_eq (u : StrongDual ℝ X) {x_h : X} (hx_h : x_h ∈ X_h) :
    controlProjector U_h X_h hc_S hnd_h u x_h = u x_h := by
  have : CompleteSpace (rieszSubmodule U_h) := rieszSubmodule_complete U_h
  have h := (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).apply_petrovGalerkinProjector_eq (rieszSubmodule U_h)
    X_h (rieszSubmodule_infSup U_h X_h hc_S) (rieszSubmodule_nd U_h X_h hnd_h)
    ((InnerProductSpace.toDual ℝ X).symm u) hx_h
  change (InnerProductSpace.toDual ℝ X) _ x_h = u x_h
  rw [InnerProductSpace.toDual_apply_apply]
  calc
    ⟪((innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).petrovGalerkinProjector (rieszSubmodule U_h) X_h
        (rieszSubmodule_infSup U_h X_h hc_S) (rieszSubmodule_nd U_h X_h hnd_h))
        ((InnerProductSpace.toDual ℝ X).symm u), x_h⟫_ℝ =
      (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ) ((InnerProductSpace.toDual ℝ X).symm u) x_h := h
    _ = u x_h := by rw [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]

/-- Uniqueness of the Petrov–Galerkin control projection in `U_h`. -/
theorem eq_controlProjector {u u_h : StrongDual ℝ X} (hu_h : u_h ∈ U_h)
    (hvf : ∀ x_h ∈ X_h, u_h x_h = u x_h) :
    u_h = controlProjector U_h X_h hc_S hnd_h u := by
  have : CompleteSpace (rieszSubmodule U_h) := rieszSubmodule_complete U_h
  have hu_h_mem : (InnerProductSpace.toDual ℝ X).symm u_h ∈ rieszSubmodule U_h := by
    change (InnerProductSpace.toDual ℝ X) ((InnerProductSpace.toDual ℝ X).symm u_h) ∈ U_h
    simpa using hu_h
  have hvf' : ∀ x_h ∈ X_h,
      (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ) ((InnerProductSpace.toDual ℝ X).symm u_h) x_h =
        (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ) ((InnerProductSpace.toDual ℝ X).symm u) x_h := by
    intro x_h hx
    simpa only [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply] using hvf x_h hx
  have heq := (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).eq_petrovGalerkinProjector (rieszSubmodule U_h) X_h
    (rieszSubmodule_infSup U_h X_h hc_S) (rieszSubmodule_nd U_h X_h hnd_h) hu_h_mem hvf'
  exact ((InnerProductSpace.toDual ℝ X).apply_symm_apply u_h).symm.trans
    (congrArg (InnerProductSpace.toDual ℝ X) heq)

/-- Existence and uniqueness for the Petrov–Galerkin duality projection onto `U_h`. -/
theorem existsUnique_controlProjector
    (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S)
    (hnd_h : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate)
    (u : StrongDual ℝ X) :
    ∃! u_h : StrongDual ℝ X, u_h ∈ U_h ∧ ∀ x_h ∈ X_h, u_h x_h = u x_h :=
  ⟨controlProjector U_h X_h hc_S hnd_h u,
    ⟨controlProjector_mem U_h X_h hc_S hnd_h u,
      fun _ hx_h ↦ controlProjector_apply_eq U_h X_h hc_S hnd_h u hx_h⟩,
    fun _ ⟨hu_h, hvf⟩ ↦ eq_controlProjector U_h X_h hc_S hnd_h hu_h hvf⟩

/-- Idempotence of `controlProjector` on `U_h`. -/
@[simp]
theorem controlProjector_eq_self {w_h : StrongDual ℝ X} (hw_h : w_h ∈ U_h) :
    controlProjector U_h X_h hc_S hnd_h w_h = w_h :=
  (eq_controlProjector U_h X_h hc_S hnd_h hw_h fun _ _ ↦ rfl).symm

/-- Operator stability of `controlProjector`: `‖P_h u‖_{X*} ≤ (1 / c_S) * ‖u‖_{X*}`. -/
theorem norm_controlProjector_le (u : StrongDual ℝ X) :
    ‖controlProjector U_h X_h hc_S hnd_h u‖ ≤ (1 / c_S) * ‖u‖ := by
  have : CompleteSpace (rieszSubmodule U_h) := rieszSubmodule_complete U_h
  have h := (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).norm_petrovGalerkinProjector_le_of_bound
    (rieszSubmodule U_h) X_h zero_le_one
    (fun x y ↦ by rw [one_mul, innerSL_apply_apply]; exact abs_real_inner_le_norm x y)
    (rieszSubmodule_infSup U_h X_h hc_S) (rieszSubmodule_nd U_h X_h hnd_h)
    ((InnerProductSpace.toDual ℝ X).symm u)
  calc
    ‖controlProjector U_h X_h hc_S hnd_h u‖ = _ := (InnerProductSpace.toDual ℝ X).norm_map _
    _ ≤ (1 / c_S) * ‖(InnerProductSpace.toDual ℝ X).symm u‖ := h
    _ = (1 / c_S) * ‖u‖ := by rw [(InnerProductSpace.toDual ℝ X).symm.norm_map]

/-- Babuška–Aziz pointwise quasi-optimality bound:
`‖u - P_h u‖_{X*} ≤ (1 + 1 / c_S) * ‖u - w_h‖_{X*}` for every `w_h ∈ U_h`. -/
theorem norm_sub_controlProjector_le (u : StrongDual ℝ X) {w_h : StrongDual ℝ X}
    (hw_h : w_h ∈ U_h) :
    ‖u - controlProjector U_h X_h hc_S hnd_h u‖ ≤ (1 + 1 / c_S) * ‖u - w_h‖ := by
  have hdecomp : u - controlProjector U_h X_h hc_S hnd_h u =
      (u - w_h) - controlProjector U_h X_h hc_S hnd_h (u - w_h) := by
    rw [map_sub, controlProjector_eq_self U_h X_h hc_S hnd_h hw_h]; abel
  calc
    ‖u - controlProjector U_h X_h hc_S hnd_h u‖ =
        ‖(u - w_h) - controlProjector U_h X_h hc_S hnd_h (u - w_h)‖ := by rw [hdecomp]
    _ ≤ ‖u - w_h‖ + ‖controlProjector U_h X_h hc_S hnd_h (u - w_h)‖ := norm_sub_le _ _
    _ ≤ ‖u - w_h‖ + (1 / c_S) * ‖u - w_h‖ := by
        gcongr; exact norm_controlProjector_le U_h X_h hc_S hnd_h (u - w_h)
    _ = (1 + 1 / c_S) * ‖u - w_h‖ := by ring

/-- Babuška–Aziz best-approximation distance bound:
`‖u - P_h u‖_{X*} ≤ (1 + 1 / c_S) * infDist u U_h`. -/
theorem norm_sub_controlProjector_le_infDist (u : StrongDual ℝ X) :
    ‖u - controlProjector U_h X_h hc_S hnd_h u‖ ≤
      (1 + 1 / c_S) * Metric.infDist u (U_h : Set (StrongDual ℝ X)) := by
  have hC : 0 < 1 + 1 / c_S := by have := hc_S.pos; positivity
  rw [← div_le_iff₀' hC]
  refine (Metric.le_infDist ⟨0, U_h.zero_mem⟩).mpr fun w_h hw_h ↦ ?_
  rw [dist_eq_norm, div_le_iff₀' hC]
  exact norm_sub_controlProjector_le U_h X_h hc_S hnd_h u hw_h

private lemma norm_sub_idempotent_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →L[ℝ] H) (hP_idem : ∀ x, P (P x) = P x) {C : ℝ} (hC : 1 ≤ C)
    (hP_norm : ∀ x, ‖P x‖ ≤ C * ‖x‖) (x : H) : ‖x - P x‖ ≤ C * ‖x‖ := by
  set u := P x; set v := x - P x
  have hPu : P u = u := hP_idem x
  have hPv : P v = 0 := by simp [v, hP_idem]
  have huv : u + v = x := add_sub_cancel _ _
  by_cases hu0 : u = 0
  · rw [show v = x by simp [v, u, hu0]]; nlinarith [norm_nonneg x]
  · by_cases hv0 : v = 0
    · rw [hv0, norm_zero]; exact mul_nonneg (zero_le_one.trans hC) (norm_nonneg x)
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      set z : H := (‖v‖ / ‖u‖) • u + (‖u‖ / ‖v‖) • v
      have hPz_norm : ‖P z‖ = ‖v‖ := by
        rw [show P z = (‖v‖ / ‖u‖) • u by simp [z, map_add, map_smul, hPu, hPv], norm_smul,
          Real.norm_of_nonneg (div_nonneg hv_pos.le hu_pos.le), div_mul_cancel₀ _ hu_pos.ne']
      have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← huv, norm_add_sq_real, norm_add_sq_real]
        simp only [norm_smul, Real.norm_of_nonneg (div_nonneg hv_pos.le hu_pos.le),
          Real.norm_of_nonneg (div_nonneg hu_pos.le hv_pos.le), inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]
        field_simp [hu_pos.ne', hv_pos.ne']; ring
      have hz_norm : ‖z‖ = ‖x‖ := by nlinarith [norm_nonneg z, norm_nonneg x]
      calc ‖v‖ = ‖P z‖ := hPz_norm.symm
        _ ≤ C * ‖z‖ := hP_norm z
        _ = C * ‖x‖ := by rw [hz_norm]

/-- Sharp Hilbert-space (Xu–Zikatanov) quasi-optimality bound matching lines 1311–1314 of
`LLSY2024MCRF.tex`: for nontrivial `U_h`, `‖u - P_h u‖_{X*} ≤ (1 / c_S) * infDist u U_h`. -/
theorem norm_sub_controlProjector_le_inv_infDist [Nontrivial U_h] (u : StrongDual ℝ X) :
    ‖u - controlProjector U_h X_h hc_S hnd_h u‖ ≤
      (1 / c_S) * Metric.infDist u (U_h : Set (StrongDual ℝ X)) := by
  have : CompleteSpace (rieszSubmodule U_h) := rieszSubmodule_complete U_h
  have hC : 1 ≤ 1 / c_S :=
    (one_le_div hc_S.pos).mpr (infSup_const_le_one_of_nontrivial U_h X_h hc_S)
  have hC_pos : 0 < 1 / c_S := one_div_pos.mpr hc_S.pos
  let P_X := (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).petrovGalerkinProjector (rieszSubmodule U_h) X_h
    (rieszSubmodule_infSup U_h X_h hc_S) (rieszSubmodule_nd U_h X_h hnd_h)
  have hPX_idem : ∀ x : X, P_X (P_X x) = P_X x := fun x ↦
    (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).petrovGalerkinProjector_eq_self _ _ _ _
      ((innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).petrovGalerkinProjector_mem _ _ _ _ x)
  have hPX_norm : ∀ x : X, ‖P_X x‖ ≤ (1 / c_S) * ‖x‖ := fun x ↦
    (innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).norm_petrovGalerkinProjector_le_of_bound _ _ zero_le_one
      (fun a b ↦ by rw [one_mul, innerSL_apply_apply]; exact abs_real_inner_le_norm _ _) _ _ x
  rw [← div_le_iff₀' hC_pos]
  refine (Metric.le_infDist ⟨0, U_h.zero_mem⟩).mpr fun w_h hw_h ↦ ?_
  rw [dist_eq_norm, div_le_iff₀' hC_pos]
  have hdecomp : u - controlProjector U_h X_h hc_S hnd_h u =
      (u - w_h) - controlProjector U_h X_h hc_S hnd_h (u - w_h) := by
    rw [map_sub, controlProjector_eq_self U_h X_h hc_S hnd_h hw_h]; abel
  rw [hdecomp]
  have heq : (u - w_h) - controlProjector U_h X_h hc_S hnd_h (u - w_h) =
      (InnerProductSpace.toDual ℝ X) ((InnerProductSpace.toDual ℝ X).symm (u - w_h) -
        P_X ((InnerProductSpace.toDual ℝ X).symm (u - w_h))) := by
    conv_rhs => rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [heq, (InnerProductSpace.toDual ℝ X).norm_map]
  simpa only [(InnerProductSpace.toDual ℝ X).symm.norm_map] using
    norm_sub_idempotent_le P_X hPX_idem hC hPX_norm ((InnerProductSpace.toDual ℝ X).symm (u - w_h))

end ControlProjector

section RecoveredControl

variable {X H_Y Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y) (hD : IsCoercive D)
  (ρ : ℝ) (hρ : 0 < ρ) (B : Y →L[ℝ] StrongDual ℝ X)
  (U_h : Submodule ℝ (StrongDual ℝ X)) [CompleteSpace U_h]
  (X_h : Submodule ℝ X) [CompleteSpace X_h] {c_S : ℝ}
  (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S)
  (hnd_h : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate)

section DiscreteControl

variable (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]

/-- The reconstructed discrete control `ũ_{ρh} ∈ U_h ⊂ X*` solving
Eq. (2.19), as a continuous linear map `H_Y →L[ℝ] StrongDual ℝ X`. -/
@[expose]
def recoveredControl : H_Y →L[ℝ] StrongDual ℝ X :=
  (controlProjector U_h X_h hc_S hnd_h).comp
    (B.comp (Y_h.subtypeL.comp (galerkinStateSolution ι_Y D hD ρ hρ Y_h)))

/-- Definitional unfolding of `recoveredControl`. -/
theorem recoveredControl_def (yBar : H_Y) :
    recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar =
      controlProjector U_h X_h hc_S hnd_h
        (B (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)) := by
  rfl

/-- `recoveredControl` belongs to the discrete ansatz space `U_h`. -/
@[simp]
theorem recoveredControl_mem (yBar : H_Y) :
    recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar ∈ U_h :=
  controlProjector_mem U_h X_h hc_S hnd_h _

/-- Variational identity Eq. (2.19) satisfied by `recoveredControl`. -/
theorem recoveredControl_vf (yBar : H_Y) {x_h : X} (hx_h : x_h ∈ X_h) :
    recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar x_h =
      B (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) x_h :=
  controlProjector_apply_eq U_h X_h hc_S hnd_h _ hx_h

/-- Uniqueness of the solution to Eq. (2.19). -/
theorem eq_recoveredControl {yBar : H_Y} {u_h : StrongDual ℝ X} (hu_h : u_h ∈ U_h)
    (hvf : ∀ x_h ∈ X_h, u_h x_h = B (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) x_h) :
    u_h = recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar :=
  eq_controlProjector U_h X_h hc_S hnd_h hu_h hvf

/-- Existence and uniqueness for Eq. (2.19). -/
theorem existsUnique_recoveredControl
    (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S)
    (hnd_h : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate)
    (yBar : H_Y) :
    ∃! u_h : StrongDual ℝ X, u_h ∈ U_h ∧
      ∀ x_h ∈ X_h, u_h x_h = B (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) x_h :=
  existsUnique_controlProjector U_h X_h hc_S hnd_h _

end DiscreteControl

variable [CompleteSpace Y]

/-- The auxiliary Petrov–Galerkin projection `u_{ρh} ∈ U_h` of the exact regularized control
`u_ρ = B y_ρ` (lines 1295–1301 of `LLSY2024MCRF.tex`). -/
@[expose]
def exactControlProj : H_Y →L[ℝ] StrongDual ℝ X :=
  (controlProjector U_h X_h hc_S hnd_h).comp (B.comp (stateSolution ι_Y D hD ρ hρ))

/-- Definitional unfolding of `exactControlProj`. -/
theorem exactControlProj_def (yBar : H_Y) :
    exactControlProj ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h yBar =
      controlProjector U_h X_h hc_S hnd_h (B (stateSolution ι_Y D hD ρ hρ yBar)) := by
  rfl

/-- `exactControlProj` belongs to `U_h`. -/
@[simp]
theorem exactControlProj_mem (yBar : H_Y) :
    exactControlProj ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h yBar ∈ U_h :=
  controlProjector_mem U_h X_h hc_S hnd_h _

/-- Variational identity satisfied by `exactControlProj` on `X_h`. -/
theorem exactControlProj_vf (yBar : H_Y) {x_h : X} (hx_h : x_h ∈ X_h) :
    exactControlProj ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h yBar x_h =
      B (stateSolution ι_Y D hD ρ hρ yBar) x_h :=
  controlProjector_apply_eq U_h X_h hc_S hnd_h _ hx_h

/-- Perturbed Galerkin orthogonality (lines 1304–1307):
`⟨u_{ρh} - ũ_{ρh}, x_h⟩ = ⟨B (y_ρ - y_{ρh}), x_h⟩` for all `x_h ∈ X_h`. -/
theorem perturbed_galerkin_orthogonality (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    (yBar : H_Y) {x_h : X} (hx_h : x_h ∈ X_h) :
    (exactControlProj ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h yBar -
        recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar) x_h =
      B (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)) x_h := by
  simp only [sub_apply, map_sub]
  rw [exactControlProj_vf ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h yBar hx_h,
    recoveredControl_vf ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar hx_h]

/-- Discrete stability estimate (lines 1324–1332):
`‖u_{ρh} - ũ_{ρh}‖_{X*} ≤ (‖B‖ / c_S) * ‖y_ρ - y_{ρh}‖_Y`. -/
theorem norm_exactControlProj_sub_recoveredControl_le (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    (yBar : H_Y) :
    ‖exactControlProj ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h yBar -
        recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar‖ ≤
      (‖B‖ / c_S) * ‖stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)‖ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)
  set diff := exactControlProj ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h yBar -
    recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar
  have hmem : diff ∈ U_h := U_h.sub_mem (exactControlProj_mem ..) (recoveredControl_mem ..)
  have hbound : ‖((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL) ⟨diff, hmem⟩‖ ≤
      ‖B (y_ρ - y_h)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x_h ↦ by
      change ‖diff x_h.1‖ ≤ _
      rw [perturbed_galerkin_orthogonality ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar x_h.2]
      exact (B (y_ρ - y_h)).le_opNorm x_h.1
  have hmul : c_S * ‖diff‖ ≤ ‖B‖ * ‖y_ρ - y_h‖ :=
    (hc_S.mul_norm_le ⟨diff, hmem⟩).trans (hbound.trans (B.le_opNorm (y_ρ - y_h)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc_S.pos]; linarith

end RecoveredControl

section EnergyControlBound

variable {X H_Y Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Control reconstruction error in terms of the state energy norm for `ρ = h^(2α)` (lines
1331–1348): `‖u_ρ - ũ_{ρh}‖_{X*} ≤ ((1 + 1 / c_S) + √(c₁² + c₂²) / c_S) * (‖B‖ / c₁^D) * ‖y_ρ‖_D`.
-/
theorem norm_control_sub_recoveredControl_le_energyNorm (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] (B : Y →L[ℝ] StrongDual ℝ X)
    (U_h : Submodule ℝ (StrongDual ℝ X)) [CompleteSpace U_h]
    (X_h : Submodule ℝ X) [CompleteSpace X_h] {c_S c₁D h α c₁ c₂ : ℝ} (hh : 0 < h)
    (hc₁D : 0 < c₁D) (hD_coer : ∀ y : Y, c₁D * ‖y‖ ≤ energyNorm D y)
    (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S)
    (hnd_h : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H : ∀ y : Y, ‖ι_Y (y - P_h y)‖ ≤ c₁ * h ^ α * energyNorm D y)
    (hP_D : ∀ y : Y, energyNorm D (y - P_h y) ≤ c₂ * energyNorm D y) (yBar : H_Y) :
    let hρ := Real.rpow_pos_of_pos hh (2 * α)
    ‖B (stateSolution ι_Y D hD (h ^ (2 * α)) hρ yBar) -
        recoveredControl ι_Y D hD (h ^ (2 * α)) hρ B U_h X_h hc_S hnd_h Y_h yBar‖ ≤
      ((1 + 1 / c_S) + Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S) * (‖B‖ / c₁D) *
        energyNorm D (stateSolution ι_Y D hD (h ^ (2 * α)) hρ yBar) := by
  intro hρ
  set ρ := h ^ (2 * α); set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)
  set u_ρ := B y_ρ; set u_ρh := exactControlProj ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h yBar
  set u_tilde := recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar
  have h1 : ‖u_ρ - u_ρh‖ ≤ (1 + 1 / c_S) * (‖B‖ / c₁D) * energyNorm D y_ρ := by
    have hproj := norm_sub_controlProjector_le U_h X_h hc_S hnd_h u_ρ U_h.zero_mem
    rw [sub_zero] at hproj
    have hBu : ‖u_ρ‖ ≤ (‖B‖ / c₁D) * energyNorm D y_ρ := by
      have hy : ‖y_ρ‖ ≤ energyNorm D y_ρ / c₁D :=
        (le_div_iff₀ hc₁D).mpr (by linarith [hD_coer y_ρ])
      calc ‖B y_ρ‖ ≤ ‖B‖ * ‖y_ρ‖ := B.le_opNorm y_ρ
        _ ≤ ‖B‖ * (energyNorm D y_ρ / c₁D) := mul_le_mul_of_nonneg_left hy (norm_nonneg B)
        _ = (‖B‖ / c₁D) * energyNorm D y_ρ := by ring
    have hC_nn : 0 ≤ 1 + 1 / c_S := by have := hc_S.pos; positivity
    exact hproj.trans ((mul_le_mul_of_nonneg_left hBu hC_nn).trans_eq (by ring))
  have hcea := galerkinError_energy_le_state_optimal ι_Y hD hDsym Y_h hh hP_mem hP_H hP_D yBar
  have hD_err : energyNorm D (y_ρ - y_h) ≤ Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * energyNorm D y_ρ := by
    have hdiv := le_of_mul_le_mul_left
      (show ρ * energyNorm D (y_ρ - y_h) ^ 2 ≤ ρ * ((c₁ ^ 2 + c₂ ^ 2) * energyNorm D y_ρ ^ 2) by
        nlinarith [sq_nonneg ‖ι_Y (y_ρ - y_h)‖]) hρ
    have hsq : energyNorm D (y_ρ - y_h) ^ 2 ≤
        (Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * energyNorm D y_ρ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hdiv
    nlinarith [energyNorm_nonneg D (y_ρ - y_h),
      mul_nonneg (Real.sqrt_nonneg (c₁ ^ 2 + c₂ ^ 2)) (energyNorm_nonneg D y_ρ)]
  have h2 : ‖u_ρh - u_tilde‖ ≤
      (Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S) * (‖B‖ / c₁D) * energyNorm D y_ρ := by
    have hBc : 0 ≤ ‖B‖ / c_S := div_nonneg (norm_nonneg B) hc_S.pos.le
    have herr_Y : ‖y_ρ - y_h‖ ≤ energyNorm D (y_ρ - y_h) / c₁D :=
      (le_div_iff₀ hc₁D).mpr (by linarith [hD_coer (y_ρ - y_h)])
    calc
      ‖u_ρh - u_tilde‖ ≤ (‖B‖ / c_S) * ‖y_ρ - y_h‖ :=
        norm_exactControlProj_sub_recoveredControl_le ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar
      _ ≤ (‖B‖ / c_S) * (Real.sqrt (c₁ ^ 2 + c₂ ^ 2) * energyNorm D y_ρ / c₁D) :=
        mul_le_mul_of_nonneg_left (herr_Y.trans (div_le_div_of_nonneg_right hD_err hc₁D.le)) hBc
      _ = (Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S) * (‖B‖ / c₁D) * energyNorm D y_ρ := by ring
  linarith [norm_sub_le_norm_sub_add_norm_sub u_ρ u_ρh u_tilde]

end EnergyControlBound

section Lemma3AndTheorem2

variable {X H_Y Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y) (hD : IsCoercive D)
  (ρ : ℝ) (hρ : 0 < ρ) (B : Y →L[ℝ] StrongDual ℝ X) {β : ℝ} (hβ : B.SatisfiesInfSupWith β)
  (hnd : B.IsAdjointNondegenerate)
  (U_h : Submodule ℝ (StrongDual ℝ X)) [CompleteSpace U_h]
  (X_h : Submodule ℝ X) [CompleteSpace X_h] {c_S : ℝ}
  (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S)
  (hnd_h : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate)
  (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]

/-- The state `ỹ_ρ = B⁻¹ ũ_{ρh} ∈ Y` associated with the reconstructed discrete control
`ũ_{ρh}` (Lemma 3, line 1363 of `LLSY2024MCRF.tex`), as a continuous linear map `H_Y →L[ℝ] Y`. -/
@[expose]
def associatedState : H_Y →L[ℝ] Y :=
  (B.necasBabuskaEquiv hβ hnd).symm.toContinuousLinearMap.comp
    (recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h)

/-- Definitional unfolding of `associatedState`. -/
theorem associatedState_def (yBar : H_Y) :
    associatedState ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h yBar =
      (B.necasBabuskaEquiv hβ hnd).symm
        (recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar) := by
  rfl

/-- Applying `B` to `associatedState` recovers `recoveredControl`. -/
@[simp]
theorem apply_associatedState_eq (yBar : H_Y) :
    B (associatedState ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h yBar) =
      recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar := by
  ext x; rw [associatedState_def, B.apply_necasBabuskaEquiv_symm hβ hnd]

/-- The continuous linear recovered-state target-error operator `Ẽ : H_Y →L[ℝ] H_Y`,
`yBar ↦ ι_Y ỹ_ρ(yBar) - yBar`. -/
@[expose]
def recoveredTargetErrorOp : H_Y →L[ℝ] H_Y :=
  ι_Y.comp (associatedState ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h) -
    ContinuousLinearMap.id ℝ H_Y

/-- Definitional unfolding of `recoveredTargetErrorOp`. -/
theorem recoveredTargetErrorOp_def :
    recoveredTargetErrorOp ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h =
      ι_Y.comp (associatedState ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h) -
        ContinuousLinearMap.id ℝ H_Y := by
  rfl

/-- Evaluation formula for `recoveredTargetErrorOp`. -/
@[simp]
theorem recoveredTargetErrorOp_apply (yBar : H_Y) :
    recoveredTargetErrorOp ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h yBar =
      ι_Y (associatedState ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h yBar) - yBar := by
  rfl

/-- Aubin–Nitsche duality estimate (lines 1379–1444):
`‖ι_Y (ỹ_ρ - y_ρ)‖_{H_Y} ≤ ‖ι_Y (y_ρ - y_{ρh})‖_{H_Y} +`
`c_Pi * h^α * (‖u_ρ - ũ_{ρh}‖_{X*} + ‖B‖ * ‖y_ρ - y_{ρh}‖_Y)`. -/
theorem norm_associatedState_sub_stateSolution_le {h α c_Pi : ℝ} (hh : 0 < h) (hc_Pi : 0 ≤ c_Pi)
    (Pi_h : X → X) (hPi_mem : ∀ x : X, Pi_h x ∈ X_h)
    (hPi : ∀ ψ : H_Y,
      ‖adjointInv B hβ hnd (ι_Y.gelfandDual ψ) - Pi_h (adjointInv B hβ hnd (ι_Y.gelfandDual ψ))‖ ≤
        c_Pi * h ^ α * ‖ψ‖)
    (yBar : H_Y) :
    ‖ι_Y (associatedState ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h yBar -
        stateSolution ι_Y D hD ρ hρ yBar)‖ ≤
      ‖ι_Y (stateSolution ι_Y D hD ρ hρ yBar -
          (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y))‖ +
        c_Pi * h ^ α *
          (‖B (stateSolution ι_Y D hD ρ hρ yBar) -
              recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar‖ +
            ‖B‖ * ‖stateSolution ι_Y D hD ρ hρ yBar -
              (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)‖) := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)
  set y_tilde := associatedState ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h yBar
  set u_tilde := recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar
  set ψ : H_Y := ι_Y (y_tilde - y_ρ)
  set x_ψ : X := adjointInv B hβ hnd (ι_Y.gelfandDual ψ)
  have hnorm_sq : ‖ψ‖ ^ 2 =
      (u_tilde - B y_ρ) (x_ψ - Pi_h x_ψ) + B (y_h - y_ρ) (Pi_h x_ψ - x_ψ) +
        ⟪ψ, ι_Y (y_h - y_ρ)⟫_ℝ := by
    have h1 : ‖ψ‖ ^ 2 = B (y_tilde - y_ρ) x_ψ := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.gelfandDual_apply ι_Y ψ,
        apply_adjointInv B hβ hnd]
    have h2 : B (y_tilde - y_ρ) x_ψ =
        (u_tilde - B y_ρ) (x_ψ - Pi_h x_ψ) + (u_tilde - B y_ρ) (Pi_h x_ψ) := by
      rw [map_sub, apply_associatedState_eq, ← map_add, sub_add_cancel]
    have h3 : (u_tilde - B y_ρ) (Pi_h x_ψ) = B (y_h - y_ρ) (Pi_h x_ψ) := by
      simp only [sub_apply, map_sub]
      rw [recoveredControl_vf ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar (hPi_mem x_ψ)]
    have h4 : B (y_h - y_ρ) (Pi_h x_ψ) = B (y_h - y_ρ) (Pi_h x_ψ - x_ψ) + ⟪ψ, ι_Y (y_h - y_ρ)⟫_ℝ :=
      by rw [← ContinuousLinearMap.gelfandDual_apply, ← apply_adjointInv B hβ hnd, ← map_add,
        sub_add_cancel]
    linarith
  have ht1 : (u_tilde - B y_ρ) (x_ψ - Pi_h x_ψ) ≤ ‖B y_ρ - u_tilde‖ * (c_Pi * h ^ α * ‖ψ‖) :=
    (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
      ((u_tilde - B y_ρ).le_opNorm _).trans <| by
        rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hPi ψ) (norm_nonneg _)
  have ht2 : B (y_h - y_ρ) (Pi_h x_ψ - x_ψ) ≤ ‖B‖ * ‖y_ρ - y_h‖ * (c_Pi * h ^ α * ‖ψ‖) :=
    (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
      ((B (y_h - y_ρ)).le_opNorm _).trans <| by
        rw [norm_sub_rev (Pi_h x_ψ) x_ψ]
        exact (mul_le_mul (B.le_opNorm _) (hPi ψ) (norm_nonneg _) (by positivity)).trans_eq
          (by rw [norm_sub_rev y_h y_ρ])
  have ht3 : ⟪ψ, ι_Y (y_h - y_ρ)⟫_ℝ ≤ ‖ι_Y (y_ρ - y_h)‖ * ‖ψ‖ := by
    have hcs := real_inner_le_norm ψ (ι_Y (y_h - y_ρ))
    have hrev : ‖ι_Y (y_h - y_ρ)‖ = ‖ι_Y (y_ρ - y_h)‖ := by rw [map_sub, map_sub, norm_sub_rev]
    rw [hrev, mul_comm] at hcs; exact hcs
  by_cases hψ0 : ‖ψ‖ = 0
  · rw [hψ0]
    exact add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg hc_Pi (Real.rpow_nonneg hh.le α)) (by positivity))
  · have hψ_pos : 0 < ‖ψ‖ := lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm hψ0)
    nlinarith

end Lemma3AndTheorem2

section OptimalRecoveredError

variable {X H_Y Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (ι_Y : Y →L[ℝ] H_Y) {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D)
  (hDsym : ∀ u v : Y, D u v = D v u)
  (B : Y →L[ℝ] StrongDual ℝ X) {β : ℝ} (hβ : B.SatisfiesInfSupWith β)
  (hnd : B.IsAdjointNondegenerate)
  (U_h : Submodule ℝ (StrongDual ℝ X)) [CompleteSpace U_h]
  (X_h : Submodule ℝ X) [CompleteSpace X_h] {c_S : ℝ}
  (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S)
  (hnd_h : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate)
  (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
  {c₁D h α c₁ c₂ c_Pi : ℝ} (hh : 0 < h) (hc₁D : 0 < c₁D) (hc_Pi : 0 ≤ c_Pi)
  (hD_coer : ∀ y : Y, c₁D * ‖y‖ ≤ energyNorm D y)
  {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
  (hP_H : ∀ y : Y, ‖ι_Y (y - P_h y)‖ ≤ c₁ * h ^ α * energyNorm D y)
  (hP_D : ∀ y : Y, energyNorm D (y - P_h y) ≤ c₂ * energyNorm D y)
  (Pi_h : X → X) (hPi_mem : ∀ x : X, Pi_h x ∈ X_h)
  (hPi : ∀ ψ : H_Y,
    ‖adjointInv B hβ hnd (ι_Y.gelfandDual ψ) - Pi_h (adjointInv B hβ hnd (ι_Y.gelfandDual ψ))‖ ≤
      c_Pi * h ^ α * ‖ψ‖)

include hDsym hc₁D hc_Pi hD_coer hP_mem hP_H hP_D hPi_mem hPi

/-- Intermediate energy-norm duality bound (lines 1440–1444) for `ρ = h^(2α)`. -/
theorem norm_associatedState_sub_stateSolution_energy_le (yBar : H_Y) :
    let hρ := Real.rpow_pos_of_pos hh (2 * α)
    let C_u := (1 + 1 / c_S) + Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S
    ‖ι_Y (associatedState ι_Y D hD (h ^ (2 * α)) hρ B hβ hnd U_h X_h hc_S hnd_h Y_h yBar -
        stateSolution ι_Y D hD (h ^ (2 * α)) hρ yBar)‖ ≤
      ‖ι_Y (stateSolution ι_Y D hD (h ^ (2 * α)) hρ yBar -
          (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) hρ Y_h yBar : Y))‖ +
        c_Pi * (‖B‖ / c₁D) * h ^ α *
          (C_u * energyNorm D (stateSolution ι_Y D hD (h ^ (2 * α)) hρ yBar) +
            energyNorm D (stateSolution ι_Y D hD (h ^ (2 * α)) hρ yBar -
              (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) hρ Y_h yBar : Y))) := by
  intro hρ C_u
  set ρ := h ^ (2 * α); set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)
  have hdual := norm_associatedState_sub_stateSolution_le ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S
    hnd_h Y_h hh hc_Pi Pi_h hPi_mem hPi yBar
  have hctrl := norm_control_sub_recoveredControl_le_energyNorm ι_Y hD hDsym Y_h B U_h X_h
    hh hc₁D hD_coer hc_S hnd_h hP_mem hP_H hP_D yBar
  have herr_Y : ‖B‖ * ‖y_ρ - y_h‖ ≤ (‖B‖ / c₁D) * energyNorm D (y_ρ - y_h) := by
    have h1 : ‖y_ρ - y_h‖ ≤ energyNorm D (y_ρ - y_h) / c₁D :=
      (le_div_iff₀ hc₁D).mpr (by linarith [hD_coer (y_ρ - y_h)])
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg B)).trans_eq (by ring)
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hctrl herr_Y)
    (mul_nonneg hc_Pi (Real.rpow_nonneg hh.le α))
  linarith

/-- Lemma 3, Part 1 (Eq. (2.22)): for `ρ = h^(2α)` and `yBar ∈ H_Y`,
`‖ι_Y ỹ_ρ - yBar‖_{H_Y} ≤ C₁ * ‖yBar‖_{H_Y}`. -/
theorem recoveredState_error_HY (yBar : H_Y) :
    let hρ := Real.rpow_pos_of_pos hh (2 * α)
    ‖ι_Y (associatedState ι_Y D hD (h ^ (2 * α)) hρ B hβ hnd U_h X_h hc_S hnd_h Y_h yBar) -
        yBar‖ ≤
      (1 + Real.sqrt 2 + c_Pi * (‖B‖ / c₁D) *
        (((1 + 1 / c_S) + Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S) + Real.sqrt 2)) * ‖yBar‖ := by
  intro hρ
  set ρ := h ^ (2 * α); set C_u := (1 + 1 / c_S) + Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)
  have hen := norm_associatedState_sub_stateSolution_energy_le ι_Y hD hDsym B hβ hnd U_h X_h
    hc_S hnd_h Y_h hh hc₁D hc_Pi hD_coer hP_mem hP_H hP_D Pi_h hPi_mem hPi yBar
  have hgal := galerkinError_energy_le_two_mul_HY ι_Y hD hDsym hρ Y_h yBar
  have hgal_H : ‖ι_Y (y_ρ - y_h)‖ ≤ Real.sqrt 2 * ‖yBar‖ := by
    have hsq : ‖ι_Y (y_ρ - y_h)‖ ^ 2 ≤ (Real.sqrt 2 * ‖yBar‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg (energyNorm D (y_ρ - y_h))]
    nlinarith [norm_nonneg (ι_Y (y_ρ - y_h)), mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg yBar)]
  have hgal_D : h ^ α * energyNorm D (y_ρ - y_h) ≤ Real.sqrt 2 * ‖yBar‖ := by
    have hsq : (h ^ α * energyNorm D (y_ρ - y_h)) ^ 2 ≤ (Real.sqrt 2 * ‖yBar‖) ^ 2 := by
      rw [mul_pow, ← rpow_two_mul_eq_sq' hh, mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [sq_nonneg ‖ι_Y (y_ρ - y_h)‖]
    nlinarith [mul_nonneg (Real.rpow_nonneg hh.le α) (energyNorm_nonneg D (y_ρ - y_h)),
      mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg yBar)]
  have hy_D : h ^ α * energyNorm D y_ρ ≤ ‖yBar‖ := by
    have h1 := energyNorm_stateSolution_le_sqrt ι_Y hD hρ yBar
    rw [Real.sqrt_inv, sqrt_rpow_two_mul' hh] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hh.le α)
    rwa [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hh α).ne', one_mul] at hmul
  have hCu : 0 ≤ C_u := by have := hc_S.pos; positivity
  have hBc : 0 ≤ c_Pi * (‖B‖ / c₁D) := mul_nonneg hc_Pi (div_nonneg (norm_nonneg B) hc₁D.le)
  have hmid := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hy_D hCu) hgal_D) hBc
  have htri : ‖ι_Y (associatedState ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h yBar) - yBar‖ ≤
      ‖ι_Y (associatedState ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h yBar - y_ρ)‖ +
        ‖ι_Y y_ρ - yBar‖ := by rw [map_sub]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hreg := norm_stateSolution_sub_le ι_Y hD hρ yBar
  linarith

/-- Lemma 3, Part 2 (Eq. (2.23), energy-norm form): for `ρ = h^(2α)`
and `yBar = ι_Y yBar₀`, `‖ι_Y ỹ_ρ - ι_Y yBar₀‖_{H_Y} ≤ C₂ * h^α * ‖yBar₀‖_D`. -/
theorem recoveredState_error_Y (yBar₀ : Y) :
    let hρ := Real.rpow_pos_of_pos hh (2 * α)
    let K := Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2)
    ‖ι_Y (associatedState ι_Y D hD (h ^ (2 * α)) hρ B hβ hnd U_h X_h hc_S hnd_h Y_h
        (ι_Y yBar₀)) - ι_Y yBar₀‖ ≤
      (1 + K + c_Pi * (‖B‖ / c₁D) *
        (((1 + 1 / c_S) + Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S) + K)) *
        h ^ α * energyNorm D yBar₀ := by
  intro hρ K
  set ρ := h ^ (2 * α); set C_u := (1 + 1 / c_S) + Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S
  set y_ρ := stateSolution ι_Y D hD ρ hρ (ι_Y yBar₀)
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h (ι_Y yBar₀) : Y)
  have hen := norm_associatedState_sub_stateSolution_energy_le ι_Y hD hDsym B hβ hnd U_h X_h
    hc_S hnd_h Y_h hh hc₁D hc_Pi hD_coer hP_mem hP_H hP_D Pi_h hPi_mem hPi (ι_Y yBar₀)
  have hgal := galerkinError_optimal_Y ι_Y hD hDsym Y_h hh hP_mem hP_H hP_D yBar₀
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  have hgal_H : ‖ι_Y (y_ρ - y_h)‖ ≤ K * h ^ α * energyNorm D yBar₀ := by
    have hsq : ‖ι_Y (y_ρ - y_h)‖ ^ 2 ≤ (K * h ^ α * energyNorm D yBar₀) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← rpow_two_mul_eq_sq' hh]
      nlinarith [sq_nonneg (energyNorm D (y_ρ - y_h))]
    nlinarith [norm_nonneg (ι_Y (y_ρ - y_h)),
      mul_nonneg (mul_nonneg hK_nn (Real.rpow_nonneg hh.le α)) (energyNorm_nonneg D yBar₀)]
  have hgal_D : energyNorm D (y_ρ - y_h) ≤ K * energyNorm D yBar₀ := by
    have hdiv := le_of_mul_le_mul_left
      (show ρ * energyNorm D (y_ρ - y_h) ^ 2 ≤
        ρ * ((2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2) * energyNorm D yBar₀ ^ 2) by
        nlinarith [sq_nonneg ‖ι_Y (y_ρ - y_h)‖]) hρ
    have hsq : energyNorm D (y_ρ - y_h) ^ 2 ≤ (K * energyNorm D yBar₀) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hdiv
    nlinarith [energyNorm_nonneg D (y_ρ - y_h), mul_nonneg hK_nn (energyNorm_nonneg D yBar₀)]
  have hy_D := energyNorm_stateSolution_le_target ι_Y hD hDsym hρ yBar₀
  have hCu : 0 ≤ C_u := by have := hc_S.pos; positivity
  have hfac : 0 ≤ c_Pi * (‖B‖ / c₁D) * h ^ α :=
    mul_nonneg (mul_nonneg hc_Pi (div_nonneg (norm_nonneg B) hc₁D.le)) (Real.rpow_nonneg hh.le α)
  have hmid := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hy_D hCu) hgal_D) hfac
  have htri : ‖ι_Y (associatedState ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h (ι_Y yBar₀)) -
        ι_Y yBar₀‖ ≤
      ‖ι_Y (associatedState ι_Y D hD ρ hρ B hβ hnd U_h X_h hc_S hnd_h Y_h (ι_Y yBar₀) - y_ρ)‖ +
        ‖ι_Y y_ρ - ι_Y yBar₀‖ := by rw [map_sub]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hreg : ‖ι_Y y_ρ - ι_Y yBar₀‖ ≤ h ^ α * energyNorm D yBar₀ := by
    have h1 := norm_stateSolution_sub_le_sqrt_mul_energyNorm ι_Y hD hDsym hρ yBar₀
    rwa [sqrt_rpow_two_mul' hh] at h1
  linarith

/-- Lemma 3, Part 2 (Eq. (2.23), `Y`-norm form): for `ρ = h^(2α)`
and `yBar = ι_Y yBar₀`, `‖ι_Y ỹ_ρ - ι_Y yBar₀‖_{H_Y} ≤ C₂' * h^α * ‖yBar₀‖_Y`. -/
theorem recoveredState_error_Y_norm (yBar₀ : Y) :
    let hρ := Real.rpow_pos_of_pos hh (2 * α)
    let K := Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2)
    ‖ι_Y (associatedState ι_Y D hD (h ^ (2 * α)) hρ B hβ hnd U_h X_h hc_S hnd_h Y_h
        (ι_Y yBar₀)) - ι_Y yBar₀‖ ≤
      ((1 + K + c_Pi * (‖B‖ / c₁D) *
        (((1 + 1 / c_S) + Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S) + K)) * Real.sqrt ‖D‖) *
        h ^ α * ‖yBar₀‖ := by
  intro hρ K
  set C₂ := 1 + K + c_Pi * (‖B‖ / c₁D) *
    (((1 + 1 / c_S) + Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S) + K)
  have hC₂ : 0 ≤ C₂ := by
    have := hc_S.pos; have : 0 ≤ K := Real.sqrt_nonneg _
    have : 0 ≤ ‖B‖ / c₁D := div_nonneg (norm_nonneg B) hc₁D.le
    have : 0 ≤ (1 + 1 / c_S) + Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S := by positivity
    positivity
  calc
    _ ≤ C₂ * h ^ α * energyNorm D yBar₀ :=
      recoveredState_error_Y ι_Y hD hDsym B hβ hnd U_h X_h hc_S hnd_h Y_h hh hc₁D hc_Pi
        hD_coer hP_mem hP_H hP_D Pi_h hPi_mem hPi yBar₀
    _ ≤ C₂ * h ^ α * (Real.sqrt ‖D‖ * ‖yBar₀‖) :=
      mul_le_mul_of_nonneg_left (energyNorm_le_sqrt_opNorm_mul_norm D yBar₀)
        (mul_nonneg hC₂ (Real.rpow_nonneg hh.le α))
    _ = (C₂ * Real.sqrt ‖D‖) * h ^ α * ‖yBar₀‖ := by ring

/-- **Lemma 3** (Eq. (2.22) & Eq. (2.23),
lines 1350–1464): combined `H_Y`-stability and `O(h^α)` `Y`-error bounds for `ỹ_ρ = B⁻¹ ũ_{ρh}`
with `ρ = h^(2α)`. -/
theorem lemma_recoveredState_error :
    let hρ := Real.rpow_pos_of_pos hh (2 * α)
    let K := Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2)
    let C_u := (1 + 1 / c_S) + Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S
    let C₁ := 1 + Real.sqrt 2 + c_Pi * (‖B‖ / c₁D) * (C_u + Real.sqrt 2)
    let C₂ := (1 + K + c_Pi * (‖B‖ / c₁D) * (C_u + K)) * Real.sqrt ‖D‖
    (∀ yBar : H_Y,
      ‖ι_Y (associatedState ι_Y D hD (h ^ (2 * α)) hρ B hβ hnd U_h X_h hc_S hnd_h Y_h yBar) -
        yBar‖ ≤ C₁ * ‖yBar‖) ∧
    (∀ yBar₀ : Y,
      ‖ι_Y (associatedState ι_Y D hD (h ^ (2 * α)) hρ B hβ hnd U_h X_h hc_S hnd_h Y_h
        (ι_Y yBar₀)) - ι_Y yBar₀‖ ≤ C₂ * h ^ α * ‖yBar₀‖) :=
  ⟨recoveredState_error_HY ι_Y hD hDsym B hβ hnd U_h X_h hc_S hnd_h Y_h hh hc₁D hc_Pi
      hD_coer hP_mem hP_H hP_D Pi_h hPi_mem hPi,
    recoveredState_error_Y_norm ι_Y hD hDsym B hβ hnd U_h X_h hc_S hnd_h Y_h hh hc₁D hc_Pi
      hD_coer hP_mem hP_H hP_D Pi_h hPi_mem hPi⟩

/-- **Theorem 2** (Eq. (2.24), lines 1473–1489, interior `s ∈ (0, 1)`):
real interpolation error bound on `(gelfandCouple ι_Y hι).KMethodSpace s q` for `ỹ_ρ = B⁻¹ ũ_{ρh}`
with `ρ = h^(2α)`. -/
theorem recoveredState_error_interpolation (hι : Function.Injective ι_Y)
    {s : ℝ} {q : ENNReal} [Fact (1 ≤ q)] (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (u : (gelfandCouple ι_Y hι).KMethodSpace s q) :
    let hρ := Real.rpow_pos_of_pos hh (2 * α)
    let K := Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2)
    let C_u := (1 + 1 / c_S) + Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S
    let M₀ := 1 + Real.sqrt 2 + c_Pi * (‖B‖ / c₁D) * (C_u + Real.sqrt 2)
    let M₁ := (1 + K + c_Pi * (‖B‖ / c₁D) * (C_u + K)) * Real.sqrt ‖D‖
    let x := (gelfandCouple ι_Y hι).sumSpaceEmbed (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)
    ‖ι_Y (associatedState ι_Y D hD (h ^ (2 * α)) hρ B hβ hnd U_h X_h hc_S hnd_h Y_h x) - x‖ ≤
      (TauCeti.CompatibleCouple.kMethodConst s q).toReal⁻¹ *
        M₀ ^ (1 - s) * M₁ ^ s * h ^ (α * s) * ‖u‖ := by
  intro hρ K C_u M₀ M₁ x
  set E := recoveredTargetErrorOp ι_Y D hD (h ^ (2 * α)) hρ B hβ hnd U_h X_h hc_S hnd_h Y_h
  change ‖E x‖ ≤ _
  have hM₀_pos : 0 < M₀ := by
    have := hc_S.pos; have : 0 ≤ ‖B‖ / c₁D := div_nonneg (norm_nonneg B) hc₁D.le
    have : 0 ≤ C_u := by positivity
    have : 0 ≤ c_Pi * (‖B‖ / c₁D) * (C_u + Real.sqrt 2) := by positivity
    linarith [Real.sqrt_nonneg 2]
  have h₀ : ∀ y : H_Y, ‖E y‖ ≤ M₀ * ‖y‖ :=
    recoveredState_error_HY ι_Y hD hDsym B hβ hnd U_h X_h hc_S hnd_h Y_h hh hc₁D hc_Pi
      hD_coer hP_mem hP_H hP_D Pi_h hPi_mem hPi
  have h₁ : ∀ y : Y, ‖E (ι_Y y)‖ ≤ (M₁ * h ^ α) * ‖y‖ := fun y ↦ by
    rw [recoveredTargetErrorOp_apply]
    exact recoveredState_error_Y_norm ι_Y hD hDsym B hβ hnd U_h X_h hc_S hnd_h Y_h hh hc₁D hc_Pi
      hD_coer hP_mem hP_H hP_D Pi_h hPi_mem hPi y
  by_cases hD0 : ‖D‖ = 0
  · have hE_zero : ‖E x‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖E x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      set L := (TauCeti.CompatibleCouple.kMethodConst s q).toReal⁻¹ * M₀ ^ (1 - s) * ‖u‖
      have hbound : ∀ ε : ℝ, 0 < ε → ‖E x‖ ≤ L * ε ^ s := fun ε hε ↦ by
        have hkm := norm_apply_sumSpaceEmbed_le_of_kMethod hι hs E hM₀_pos hε h₀
          (fun y ↦ by have hy := h₁ y; simp only [M₁, hD0, Real.sqrt_zero, mul_zero, zero_mul] at hy
                      exact hy.trans (mul_nonneg hε.le (norm_nonneg y))) u
        linarith [show (TauCeti.CompatibleCouple.kMethodConst s q).toReal⁻¹ *
            M₀ ^ (1 - s) * ε ^ s * ‖u‖ = L * ε ^ s by ring]
      have hL_nn : 0 ≤ L := mul_nonneg (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (Real.rpow_nonneg hM₀_pos.le _)) (norm_nonneg u)
      by_cases hL0 : L = 0
      · have := hbound 1 one_pos; rw [hL0, zero_mul] at this; linarith
      · have hLpos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
        set δ : ℝ := (‖E x‖ / (2 * L)) ^ s⁻¹
        have hle := hbound δ (Real.rpow_pos_of_pos (div_pos hpos (by positivity)) _)
        rw [← Real.rpow_mul (div_nonneg hpos.le (by positivity)), inv_mul_cancel₀ hs.1.ne',
          Real.rpow_one] at hle
        have hcalc : L * (‖E x‖ / (2 * L)) = ‖E x‖ / 2 := by field_simp [hLpos.ne']
        linarith
    rw [hE_zero]; simp [M₁, hD0, Real.zero_rpow hs.1.ne']
  · have hDpos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg D) (Ne.symm hD0)
    have hM₁_pos : 0 < M₁ := by
      have := hc_S.pos; have : 0 ≤ K := Real.sqrt_nonneg _
      have : 0 ≤ ‖B‖ / c₁D := div_nonneg (norm_nonneg B) hc₁D.le
      have : 0 ≤ C_u := by positivity
      have hfac : 0 < 1 + K + c_Pi * (‖B‖ / c₁D) * (C_u + K) := by
        have : 0 ≤ c_Pi * (‖B‖ / c₁D) * (C_u + K) := by positivity
        linarith
      exact mul_pos hfac (Real.sqrt_pos.mpr hDpos)
    have hkm := norm_apply_sumSpaceEmbed_le_of_kMethod hι hs E hM₀_pos
      (mul_pos hM₁_pos (Real.rpow_pos_of_pos hh α)) h₀ h₁ u
    rw [Real.mul_rpow hM₁_pos.le (Real.rpow_nonneg hh.le α), ← Real.rpow_mul hh.le] at hkm
    simpa only [mul_assoc] using hkm

/-- **Theorem 2** (Eq. (2.24), lines 1473–1489, `s ∈ [0, 1]`):
endpoint `s = 0` (`H_Y`) and `s = 1` (`Y`) bounds together with the Hilbert real interpolation
bound on `(gelfandCouple ι_Y hι).KMethodSpace s 2` (`[H_Y, Y]_{|s}`) for `s ∈ (0, 1)`. -/
theorem recoveredState_error_interpolation_Icc (hι : Function.Injective ι_Y) :
    let hρ := Real.rpow_pos_of_pos hh (2 * α)
    let K := Real.sqrt (2 * c₁ ^ 2 + 4 + 2 * c₂ ^ 2)
    let C_u := (1 + 1 / c_S) + Real.sqrt (c₁ ^ 2 + c₂ ^ 2) / c_S
    let M₀ := 1 + Real.sqrt 2 + c_Pi * (‖B‖ / c₁D) * (C_u + Real.sqrt 2)
    let M₁ := (1 + K + c_Pi * (‖B‖ / c₁D) * (C_u + K)) * Real.sqrt ‖D‖
    (∀ yBar : H_Y,
      ‖ι_Y (associatedState ι_Y D hD (h ^ (2 * α)) hρ B hβ hnd U_h X_h hc_S hnd_h Y_h yBar) -
        yBar‖ ≤ M₀ * h ^ (α * (0 : ℝ)) * ‖yBar‖) ∧
    (∀ {s : ℝ} (_ : s ∈ Set.Ioo (0 : ℝ) 1) (u : (gelfandCouple ι_Y hι).KMethodSpace s 2),
      let x := (gelfandCouple ι_Y hι).sumSpaceEmbed
        (TauCeti.CompatibleCouple.KMethodSpace.toSumₗ u)
      ‖ι_Y (associatedState ι_Y D hD (h ^ (2 * α)) hρ B hβ hnd U_h X_h hc_S hnd_h Y_h x) - x‖ ≤
        (TauCeti.CompatibleCouple.kMethodConst s 2).toReal⁻¹ *
          M₀ ^ (1 - s) * M₁ ^ s * h ^ (α * s) * ‖u‖) ∧
    (∀ yBar₀ : Y,
      ‖ι_Y (associatedState ι_Y D hD (h ^ (2 * α)) hρ B hβ hnd U_h X_h hc_S hnd_h Y_h
        (ι_Y yBar₀)) - ι_Y yBar₀‖ ≤ M₁ * h ^ (α * (1 : ℝ)) * ‖yBar₀‖) := by
  refine ⟨fun yBar ↦ ?_,
    fun hs u ↦ recoveredState_error_interpolation ι_Y hD hDsym B hβ hnd U_h X_h hc_S hnd_h Y_h
      hh hc₁D hc_Pi hD_coer hP_mem hP_H hP_D Pi_h hPi_mem hPi hι hs u,
    fun yBar₀ ↦ ?_⟩
  · simpa only [mul_zero, Real.rpow_zero, mul_one] using
      recoveredState_error_HY ι_Y hD hDsym B hβ hnd U_h X_h hc_S hnd_h Y_h hh hc₁D hc_Pi
        hD_coer hP_mem hP_H hP_D Pi_h hPi_mem hPi yBar
  · simpa only [mul_one] using
      recoveredState_error_Y_norm ι_Y hD hDsym B hβ hnd U_h X_h hc_S hnd_h Y_h hh hc₁D hc_Pi
        hD_coer hP_mem hP_H hP_D Pi_h hPi_mem hPi yBar₀

end OptimalRecoveredError

section Lemma4

variable {X H_Y Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Lemma 4, Part 1 (line 1502): `‖ũ_{ρh}‖_{X*} ≤ (c₂ / c_S) * ‖y_{ρh}‖_D` whenever
`∀ y, ‖B y‖ ≤ c₂ * ‖y‖_D`. -/
theorem norm_recoveredControl_le_energyNorm (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (B : Y →L[ℝ] StrongDual ℝ X)
    (U_h : Submodule ℝ (StrongDual ℝ X)) [CompleteSpace U_h]
    (X_h : Submodule ℝ X) [CompleteSpace X_h] {c_S c₂ : ℝ}
    (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S)
    (hnd_h : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    (hB_D : ∀ y : Y, ‖B y‖ ≤ c₂ * energyNorm D y) (yBar : H_Y) :
    ‖recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar‖ ≤
      (c₂ / c_S) * energyNorm D (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) := by
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)
  set u_tilde := recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar
  have hmem : u_tilde ∈ U_h := recoveredControl_mem ..
  have hbound : ‖((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL) ⟨u_tilde, hmem⟩‖ ≤
      ‖B y_h‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x_h ↦ by
      change ‖u_tilde x_h.1‖ ≤ _
      rw [recoveredControl_vf ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar x_h.2]
      exact (B y_h).le_opNorm x_h.1
  have hmul : c_S * ‖u_tilde‖ ≤ c₂ * energyNorm D y_h :=
    (hc_S.mul_norm_le ⟨u_tilde, hmem⟩).trans (hbound.trans (hB_D y_h))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc_S.pos]
  linarith

/-- Lemma 4, Part 2 (lines 1505–1514 & 1531–1536, repaired): under discrete inf–sup stability
Eq. (2.25), `‖y_{ρh}‖_D ≤ c̃_S⁻¹ * ‖ũ_{ρh}‖_{X*}`. -/
theorem energyNorm_galerkinState_le_recoveredControl (ι_Y : Y →L[ℝ] H_Y)
    (D : Y →L[ℝ] StrongDual ℝ Y) (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ)
    (B : Y →L[ℝ] StrongDual ℝ X)
    (U_h : Submodule ℝ (StrongDual ℝ X)) [CompleteSpace U_h]
    (X_h : Submodule ℝ X) [CompleteSpace X_h] {c_S cTilde_S : ℝ}
    (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S)
    (hnd_h : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] (hcTilde : 0 < cTilde_S)
    (hinfY : ∀ y_h ∈ Y_h, cTilde_S * energyNorm D y_h ≤ ‖(B y_h).comp X_h.subtypeL‖)
    (yBar : H_Y) :
    energyNorm D (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) ≤
      cTilde_S⁻¹ * ‖recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar‖ := by
  set y_h := galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar
  set u_tilde := recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar
  have hle : ‖(B (y_h : Y)).comp X_h.subtypeL‖ ≤ ‖u_tilde‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x_h ↦ by
      change ‖B (y_h : Y) x_h.1‖ ≤ _
      rw [← recoveredControl_vf ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar x_h.2]
      exact u_tilde.le_opNorm x_h.1
  have hmul : cTilde_S * energyNorm D (y_h : Y) ≤ ‖u_tilde‖ :=
    (hinfY (y_h : Y) y_h.2).trans hle
  rw [inv_mul_eq_div, le_div_iff₀' hcTilde]
  exact hmul

/-- **Lemma 4** (lines 1497–1538, with
repaired constant `c̃_S⁻¹`): two-sided computable equivalence between `‖ũ_{ρh}‖_{X*}` and
`‖y_{ρh}‖_D`. -/
theorem lemma_cost_bound_via_state (ι_Y : Y →L[ℝ] H_Y) (D : Y →L[ℝ] StrongDual ℝ Y)
    (hD : IsCoercive D) (ρ : ℝ) (hρ : 0 < ρ) (B : Y →L[ℝ] StrongDual ℝ X)
    (U_h : Submodule ℝ (StrongDual ℝ X)) [CompleteSpace U_h]
    (X_h : Submodule ℝ X) [CompleteSpace X_h] {c_S c₂ cTilde_S : ℝ}
    (hc_S : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S)
    (hnd_h : ((evalBilin X).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    (hB_D : ∀ y : Y, ‖B y‖ ≤ c₂ * energyNorm D y) (hcTilde : 0 < cTilde_S)
    (hinfY : ∀ y_h ∈ Y_h, cTilde_S * energyNorm D y_h ≤ ‖(B y_h).comp X_h.subtypeL‖)
    (yBar : H_Y) :
    ‖recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar‖ ≤
        (c₂ / c_S) * energyNorm D (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) ∧
      energyNorm D (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) ≤
        cTilde_S⁻¹ * ‖recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar‖ :=
  ⟨norm_recoveredControl_le_energyNorm ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h hB_D yBar,
    energyNorm_galerkinState_le_recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h hcTilde
      hinfY yBar⟩

/-- **Erratum counterexample for Lemma 4 (lines 1512–1513):** on the real Hilbert space `ℝ` with
`D = innerSL ℝ`, `B = (1/2) • innerSL ℝ`, `X_h = Y_h = ⊤`, `U_h = ⊤`, `c_S = 1`, `c̃_S = 1/2`,
`ρ = 1`, and `yBar = 1`, all hypotheses of Lemma 4 hold, `y_{ρh} = 1/2 ≠ 0`, `‖y_{ρh}‖_D = 1/2`,
and `‖ũ_{ρh}‖_{X*} = 1/4`, so the repaired bound `‖y_{ρh}‖_D ≤ c̃_S⁻¹ * ‖ũ_{ρh}‖_{X*}` holds
tightly (`1/2 = 2 * 1/4`) while the printed inequality `‖y_{ρh}‖_D ≤ c̃_S * ‖ũ_{ρh}‖_{X*}` fails
(`1/2 > 1/8`). -/
theorem lemma_cost_bound_via_state_counterexample :
    ∃ (ι_Y : ℝ →L[ℝ] ℝ) (D : ℝ →L[ℝ] StrongDual ℝ ℝ) (hD : IsCoercive D)
      (B : ℝ →L[ℝ] StrongDual ℝ ℝ)
      (U_h : Submodule ℝ (StrongDual ℝ ℝ)) (_ : CompleteSpace U_h)
      (X_h : Submodule ℝ ℝ) (_ : CompleteSpace X_h)
      (Y_h : Submodule ℝ ℝ) (_ : CompleteSpace Y_h)
      (c_S cTilde_S ρ : ℝ) (hρ : 0 < ρ)
      (hc_S : ((evalBilin ℝ).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith c_S)
      (hnd_h : ((evalBilin ℝ).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate)
      (yBar : ℝ),
      0 < cTilde_S ∧
      (∀ y_h ∈ Y_h, cTilde_S * energyNorm D y_h ≤ ‖(B y_h).comp X_h.subtypeL‖) ∧
      (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : ℝ) ≠ 0 ∧
      ¬ (energyNorm D (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : ℝ) ≤
          cTilde_S * ‖recoveredControl ι_Y D hD ρ hρ B U_h X_h hc_S hnd_h Y_h yBar‖) := by
  let ι_Y : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let D : ℝ →L[ℝ] StrongDual ℝ ℝ := innerSL ℝ
  have hD : IsCoercive D := ⟨1, one_pos, fun y ↦ by
    change 1 * ‖y‖ * ‖y‖ ≤ ⟪y, y⟫_ℝ
    rw [real_inner_self_eq_norm_sq]; nlinarith⟩
  let B : ℝ →L[ℝ] StrongDual ℝ ℝ := (1 / 2 : ℝ) • (innerSL ℝ : ℝ →L[ℝ] StrongDual ℝ ℝ)
  let U_h : Submodule ℝ (StrongDual ℝ ℝ) := ⊤
  let X_h : Submodule ℝ ℝ := ⊤
  let Y_h : Submodule ℝ ℝ := ⊤
  have hU_cl : CompleteSpace U_h := (isClosed_univ (X := StrongDual ℝ ℝ)).completeSpace_coe
  have hX_cl : CompleteSpace X_h := (isClosed_univ (X := ℝ)).completeSpace_coe
  have hY_cl : CompleteSpace Y_h := (isClosed_univ (X := ℝ)).completeSpace_coe
  have hc_S : ((evalBilin ℝ).bilinearComp U_h.subtypeL X_h.subtypeL).SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨one_pos, fun u ↦ ?_⟩
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound u.1 (norm_nonneg _) fun x ↦ ?_
    have h := (((evalBilin ℝ).bilinearComp U_h.subtypeL X_h.subtypeL) u).le_opNorm
      (⟨x, Submodule.mem_top⟩ : X_h)
    simpa [evalBilin_apply] using h
  have hnd_h : ((evalBilin ℝ).bilinearComp U_h.subtypeL X_h.subtypeL).IsAdjointNondegenerate := by
    rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
    intro x hx
    have h1 := hx ⟨D x.1, Submodule.mem_top⟩
    change ⟪x.1, x.1⟫_ℝ = 0 at h1
    exact Subtype.ext (inner_self_eq_zero.mp h1)
  refine ⟨ι_Y, D, hD, B, U_h, hU_cl, X_h, hX_cl, Y_h, hY_cl, 1, 1 / 2, 1, one_pos, hc_S, hnd_h,
    1, by norm_num, ?_, ?_, ?_⟩
  · intro y_h _
    have hen : energyNorm D y_h = |y_h| := by
      rw [energyNorm_def]; change Real.sqrt ⟪y_h, y_h⟫_ℝ = |y_h|
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
    let oneX : X_h := ⟨1, Submodule.mem_top⟩
    have hle := ((B y_h).comp X_h.subtypeL).le_opNorm oneX
    have heval : ‖((B y_h).comp X_h.subtypeL) oneX‖ = (1 / 2) * |y_h| := by
      change ‖(1 / 2 : ℝ) * ⟪y_h, (1 : ℝ)⟫_ℝ‖ = (1 / 2) * |y_h|
      rw [RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num)]
    have h1norm : ‖oneX‖ = 1 := by
      change ‖(1 : ℝ)‖ = 1; simp
    have hle' : (1 / 2) * |y_h| ≤ ‖(B y_h).comp X_h.subtypeL‖ * 1 := by
      rw [← heval, ← h1norm]; exact hle
    rwa [mul_one, ← hen] at hle'
  · have hvf := galerkinStateSolution_vf ι_Y D hD 1 one_pos Y_h (1 : ℝ) (Submodule.mem_top (x := 1))
    set y_h : ℝ := (galerkinStateSolution ι_Y D hD 1 one_pos Y_h 1 : ℝ)
    change ⟪y_h, (1 : ℝ)⟫_ℝ + 1 * ⟪y_h, (1 : ℝ)⟫_ℝ = ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ at hvf
    simp only [RCLike.inner_apply, conj_trivial, one_mul] at hvf
    linarith
  · have hvf := galerkinStateSolution_vf ι_Y D hD 1 one_pos Y_h (1 : ℝ) (Submodule.mem_top (x := 1))
    set y_h : ℝ := (galerkinStateSolution ι_Y D hD 1 one_pos Y_h 1 : ℝ)
    change ⟪y_h, (1 : ℝ)⟫_ℝ + 1 * ⟪y_h, (1 : ℝ)⟫_ℝ = ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ at hvf
    simp only [RCLike.inner_apply, conj_trivial, one_mul] at hvf
    have hy_val : y_h = 1 / 2 := by linarith
    have hen : energyNorm D y_h = 1 / 2 := by
      rw [energyNorm_def]; change Real.sqrt ⟪y_h, y_h⟫_ℝ = 1 / 2
      rw [hy_val, RCLike.inner_apply, conj_trivial, ← sq, Real.sqrt_sq (by norm_num)]
    set u_tilde := recoveredControl ι_Y D hD 1 one_pos B U_h X_h hc_S hnd_h Y_h 1
    have hu_le : ‖u_tilde‖ ≤ 1 / 4 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      rw [recoveredControl_vf ι_Y D hD 1 one_pos B U_h X_h hc_S hnd_h Y_h 1 Submodule.mem_top]
      change ‖(1 / 2 : ℝ) * ⟪y_h, x⟫_ℝ‖ ≤ (1 / 4) * ‖x‖
      rw [hy_val, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, Real.norm_eq_abs]
      have habs : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
      calc
        |(1 / 2 : ℝ) * (x * (1 / 2))| = |(1 / 2 : ℝ)| * (|x| * |(1 / 2 : ℝ)|) := by
          rw [abs_mul, abs_mul]
        _ = (1 / 4) * |x| := by rw [habs]; ring
        _ ≤ (1 / 4) * |x| := le_rfl
    rw [hen]; linarith

end Lemma4

section Theorem3

variable {X H_X H_Y Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup H_X] [InnerProductSpace ℝ H_X]
  [NormedAddCommGroup H_Y] [InnerProductSpace ℝ H_Y]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [InnerProductSpace ℝ H_X] in
/-- Auxiliary Céa estimate Eq. (2.28) (lines 1589–1598): under
Assumption (iv) (`D y_ρ = ι_Y.gelfandDual w_ρ` with `‖w_ρ‖_{H_Y} ≤ c_reg ‖u_ρ_H‖_{H_X}`) and the
second-order approximation property of `P_h`,
`‖y_ρ - y_{ρh}‖_D ≤ c_reg * h^α * √(c₄² + c₃² * (h^(2α) / ρ)) * ‖u_ρ_H‖_{H_X}`. -/
theorem galerkinError_energyNorm_of_regularity (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    {ρ h α c₃ c₄ c_reg : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h]
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      ‖ι_Y (y - P_h y)‖ ≤ c₃ * h ^ (2 * α) * ‖w‖)
    (hP_D2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      energyNorm D (y - P_h y) ≤ c₄ * h ^ α * ‖w‖)
    {yBar : H_Y} {w_ρ : H_Y} {u_ρ_H : H_X}
    (hw_ρ : D (stateSolution ι_Y D hD ρ hρ yBar) = ι_Y.gelfandDual w_ρ)
    (hw_bound : ‖w_ρ‖ ≤ c_reg * ‖u_ρ_H‖) :
    energyNorm D (stateSolution ι_Y D hD ρ hρ yBar -
        (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)) ≤
      c_reg * h ^ α * Real.sqrt (c₄ ^ 2 + c₃ ^ 2 * (h ^ (2 * α) / ρ)) * ‖u_ρ_H‖ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)
  set S_ρ := Real.sqrt (c₄ ^ 2 + c₃ ^ 2 * (h ^ (2 * α) / ρ))
  have hcea := cea_energy_le ι_Y hD hDsym hρ Y_h yBar (hP_mem y_ρ)
  have hH_sq : ‖ι_Y (y_ρ - P_h y_ρ)‖ ^ 2 ≤ c₃ ^ 2 * (h ^ (2 * α)) ^ 2 * ‖w_ρ‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hP_H2 y_ρ w_ρ hw_ρ) 2
    rwa [mul_pow, mul_pow] at h1
  have hD_sq : energyNorm D (y_ρ - P_h y_ρ) ^ 2 ≤ c₄ ^ 2 * h ^ (2 * α) * ‖w_ρ‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (energyNorm_nonneg _ _) (hP_D2 y_ρ w_ρ hw_ρ) 2
    rwa [mul_pow, mul_pow, ← rpow_two_mul_eq_sq' hh] at h1
  have hS_nn : 0 ≤ c₄ ^ 2 + c₃ ^ 2 * (h ^ (2 * α) / ρ) :=
    add_nonneg (sq_nonneg c₄) (mul_nonneg (sq_nonneg c₃)
      (div_nonneg (Real.rpow_nonneg hh.le _) hρ.le))
  have hpen : ρ * energyNorm D (y_ρ - y_h) ^ 2 ≤ ρ * (h ^ α * S_ρ * ‖w_ρ‖) ^ 2 := by
    have hD_sc := mul_le_mul_of_nonneg_left hD_sq hρ.le
    have hrhs_eq : ρ * (h ^ α * S_ρ * ‖w_ρ‖) ^ 2 =
        c₃ ^ 2 * (h ^ (2 * α)) ^ 2 * ‖w_ρ‖ ^ 2 + ρ * (c₄ ^ 2 * h ^ (2 * α) * ‖w_ρ‖ ^ 2) := by
      rw [mul_pow, mul_pow, ← rpow_two_mul_eq_sq' hh, Real.sq_sqrt hS_nn]
      field_simp [hρ.ne']; ring
    rw [hrhs_eq]; nlinarith [sq_nonneg ‖ι_Y (y_ρ - y_h)‖]
  have hdiv := le_of_mul_le_mul_left hpen hρ
  have hle_w : energyNorm D (y_ρ - y_h) ≤ h ^ α * S_ρ * ‖w_ρ‖ := by
    have hrhs_nn : 0 ≤ h ^ α * S_ρ * ‖w_ρ‖ :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hh.le α) (Real.sqrt_nonneg _)) (norm_nonneg w_ρ)
    nlinarith [energyNorm_nonneg D (y_ρ - y_h)]
  calc
    energyNorm D (y_ρ - y_h) ≤ h ^ α * S_ρ * ‖w_ρ‖ := hle_w
    _ ≤ h ^ α * S_ρ * (c_reg * ‖u_ρ_H‖) :=
      mul_le_mul_of_nonneg_left hw_bound
        (mul_nonneg (Real.rpow_nonneg hh.le α) (Real.sqrt_nonneg _))
    _ = c_reg * h ^ α * S_ρ * ‖u_ρ_H‖ := by ring

/-- `H_X`-stability of the discrete control `ũ_{ρh}` (lines 1634–1674): under Assumptions (i),
(iii), and (iv), `‖ũ_{ρh}‖_{H_X} ≤ c_Q⁻¹ * ((‖B‖ / c₁^D) * c_I * c_reg * S_ρ + 1) * ‖u_ρ‖_{H_X}`,
where `S_ρ = √(c₄² + c₃² * (h^(2α) / ρ))`. -/
theorem norm_recoveredControl_HX_le (ι_X : X →L[ℝ] H_X) (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (B : Y →L[ℝ] StrongDual ℝ X)
    {ρ h α c₁D c₃ c₄ c_reg c_I c_Q : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (hc₁D : 0 < c₁D) (hc_reg : 0 ≤ c_reg) (hc_I : 0 ≤ c_I) (hc_Q : 0 < c_Q)
    (hD_coer : ∀ y : Y, c₁D * ‖y‖ ≤ energyNorm D y)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] (X_h : Submodule ℝ X) (U_H : Submodule ℝ H_X)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      ‖ι_Y (y - P_h y)‖ ≤ c₃ * h ^ (2 * α) * ‖w‖)
    (hP_D2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      energyNorm D (y - P_h y) ≤ c₄ * h ^ α * ‖w‖)
    (Q_h : H_X → X) (hQ_mem : ∀ u : H_X, Q_h u ∈ X_h)
    (hQ_orth : ∀ (u : H_X) (x_h : X), x_h ∈ X_h → ⟪ι_X (Q_h u), ι_X x_h⟫_ℝ = ⟪u, ι_X x_h⟫_ℝ)
    (hQ_coer : ∀ u_h ∈ U_H, c_Q * ‖u_h‖ ≤ ‖ι_X (Q_h u_h)‖)
    (hinv : ∀ x_h ∈ X_h, ‖x_h‖ ≤ c_I * h ^ (-α) * ‖ι_X x_h‖)
    {yBar w_ρ : H_Y} {u_ρ_H u_tilde_H : H_X}
    (hu_rep : B (stateSolution ι_Y D hD ρ hρ yBar) = ι_X.gelfandDual u_ρ_H)
    (hu_tilde_mem : u_tilde_H ∈ U_H)
    (hu_tilde_vf : ∀ x_h ∈ X_h,
      ⟪u_tilde_H, ι_X x_h⟫_ℝ = B (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) x_h)
    (hw_ρ : D (stateSolution ι_Y D hD ρ hρ yBar) = ι_Y.gelfandDual w_ρ)
    (hw_bound : ‖w_ρ‖ ≤ c_reg * ‖u_ρ_H‖) :
    ‖u_tilde_H‖ ≤
      c_Q⁻¹ * ((‖B‖ / c₁D) * c_I * c_reg *
        Real.sqrt (c₄ ^ 2 + c₃ ^ 2 * (h ^ (2 * α) / ρ)) + 1) * ‖u_ρ_H‖ := by
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)
  set S_ρ := Real.sqrt (c₄ ^ 2 + c₃ ^ 2 * (h ^ (2 * α) / ρ))
  set u_hat : X := Q_h u_tilde_H
  have hu_hat_mem : u_hat ∈ X_h := hQ_mem u_tilde_H
  have hnorm_sq : ‖ι_X u_hat‖ ^ 2 = B (y_h - y_ρ) u_hat + ⟪u_ρ_H, ι_X u_hat⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hQ_orth u_tilde_H u_hat hu_hat_mem,
      hu_tilde_vf u_hat hu_hat_mem, ← ContinuousLinearMap.gelfandDual_apply, ← hu_rep]
    simp only [map_sub, sub_apply]; ring
  have hcea := galerkinError_energyNorm_of_regularity ι_Y hD hDsym hρ hh Y_h
    hP_mem hP_H2 hP_D2 hw_ρ hw_bound
  have hcancel : h ^ α * h ^ (-α) = 1 := by
    rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero]
  have hB_term : B (y_h - y_ρ) u_hat ≤
      ((‖B‖ / c₁D) * c_I * c_reg * S_ρ * ‖u_ρ_H‖) * ‖ι_X u_hat‖ := by
    have herr_Y : ‖y_h - y_ρ‖ ≤ energyNorm D (y_ρ - y_h) / c₁D := by
      rw [norm_sub_rev]; exact (le_div_iff₀ hc₁D).mpr (by linarith [hD_coer (y_ρ - y_h)])
    have h1 : ‖B (y_h - y_ρ)‖ ≤ (‖B‖ / c₁D) * (c_reg * h ^ α * S_ρ * ‖u_ρ_H‖) :=
      (B.le_opNorm _).trans <|
        (mul_le_mul_of_nonneg_left (herr_Y.trans (div_le_div_of_nonneg_right hcea hc₁D.le))
          (norm_nonneg B)).trans_eq (by ring)
    have h2 : ‖u_hat‖ ≤ c_I * h ^ (-α) * ‖ι_X u_hat‖ := hinv u_hat hu_hat_mem
    have hprod := mul_le_mul h1 h2 (norm_nonneg u_hat)
      (mul_nonneg (div_nonneg (norm_nonneg B) hc₁D.le)
        (mul_nonneg (mul_nonneg (mul_nonneg hc_reg (Real.rpow_nonneg hh.le α))
          (Real.sqrt_nonneg _)) (norm_nonneg u_ρ_H)))
    have hrew : (‖B‖ / c₁D) * (c_reg * h ^ α * S_ρ * ‖u_ρ_H‖) * (c_I * h ^ (-α) * ‖ι_X u_hat‖) =
        ((‖B‖ / c₁D) * c_I * c_reg * S_ρ * ‖u_ρ_H‖) * ‖ι_X u_hat‖ := by
      calc
        _ = ((‖B‖ / c₁D) * c_I * c_reg * S_ρ * ‖u_ρ_H‖) * (h ^ α * h ^ (-α)) * ‖ι_X u_hat‖ := by
            ring
        _ = _ := by rw [hcancel, mul_one]
    exact (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.trans_le <|
      ((B (y_h - y_ρ)).le_opNorm u_hat).trans (hprod.trans_eq hrew)
  have hinner : ⟪u_ρ_H, ι_X u_hat⟫_ℝ ≤ ‖u_ρ_H‖ * ‖ι_X u_hat‖ := real_inner_le_norm _ _
  have hu_hat_le : ‖ι_X u_hat‖ ≤ ((‖B‖ / c₁D) * c_I * c_reg * S_ρ + 1) * ‖u_ρ_H‖ := by
    by_cases h0 : ‖ι_X u_hat‖ = 0
    · rw [h0]
      have : 0 ≤ (‖B‖ / c₁D) * c_I * c_reg * S_ρ :=
        mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (norm_nonneg B) hc₁D.le) hc_I) hc_reg)
          (Real.sqrt_nonneg _)
      exact mul_nonneg (by linarith) (norm_nonneg u_ρ_H)
    · have hpos : 0 < ‖ι_X u_hat‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  have hcoer := (hQ_coer u_tilde_H hu_tilde_mem).trans hu_hat_le
  rw [mul_assoc, inv_mul_eq_div, le_div_iff₀' hc_Q]
  exact hcoer

/-- **Theorem 3** (lines 1577–1675): for any fixed `ρ > 0` and regular control
`u_ρ = B y_ρ = ι_X.gelfandDual u_ρ_H ∈ H_X`, the discrete control `ũ_{ρh} ∈ U_H ⊂ H_X` satisfies
`‖u_ρ - ũ_{ρh}‖_{X*} ≤ C(ρ, h) * h^α * ‖u_ρ‖_{H_X}` with explicit dependence on
`S_ρ = √(c₄² + c₃² * (h^(2α) / ρ))`. -/
theorem theorem_control_error_Xdual (ι_X : X →L[ℝ] H_X) (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (B : Y →L[ℝ] StrongDual ℝ X)
    {ρ h α c₁D c₃ c₄ c_reg c_I c_Q c_Pi c_stab : ℝ} (hρ : 0 < ρ) (hh : 0 < h)
    (hc₁D : 0 < c₁D) (hc_reg : 0 ≤ c_reg) (hc_I : 0 ≤ c_I) (hc_Q : 0 < c_Q)
    (hc_Pi : 0 ≤ c_Pi) (hc_stab : 0 ≤ c_stab)
    (hD_coer : ∀ y : Y, c₁D * ‖y‖ ≤ energyNorm D y)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] (X_h : Submodule ℝ X) (U_H : Submodule ℝ H_X)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      ‖ι_Y (y - P_h y)‖ ≤ c₃ * h ^ (2 * α) * ‖w‖)
    (hP_D2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      energyNorm D (y - P_h y) ≤ c₄ * h ^ α * ‖w‖)
    (Q_h : H_X → X) (hQ_mem : ∀ u : H_X, Q_h u ∈ X_h)
    (hQ_orth : ∀ (u : H_X) (x_h : X), x_h ∈ X_h → ⟪ι_X (Q_h u), ι_X x_h⟫_ℝ = ⟪u, ι_X x_h⟫_ℝ)
    (hQ_coer : ∀ u_h ∈ U_H, c_Q * ‖u_h‖ ≤ ‖ι_X (Q_h u_h)‖)
    (Pi_h : X → X) (hPi_mem : ∀ x : X, Pi_h x ∈ X_h)
    (hPi_HX : ∀ x : X, ‖ι_X (x - Pi_h x)‖ ≤ c_Pi * h ^ α * ‖x‖)
    (hPi_stab : ∀ x : X, ‖Pi_h x‖ ≤ c_stab * ‖x‖)
    (hinv : ∀ x_h ∈ X_h, ‖x_h‖ ≤ c_I * h ^ (-α) * ‖ι_X x_h‖)
    {yBar w_ρ : H_Y} {u_ρ_H u_tilde_H : H_X}
    (hu_rep : B (stateSolution ι_Y D hD ρ hρ yBar) = ι_X.gelfandDual u_ρ_H)
    (hu_tilde_mem : u_tilde_H ∈ U_H)
    (hu_tilde_vf : ∀ x_h ∈ X_h,
      ⟪u_tilde_H, ι_X x_h⟫_ℝ = B (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y) x_h)
    (hw_ρ : D (stateSolution ι_Y D hD ρ hρ yBar) = ι_Y.gelfandDual w_ρ)
    (hw_bound : ‖w_ρ‖ ≤ c_reg * ‖u_ρ_H‖) :
    let S_ρ := Real.sqrt (c₄ ^ 2 + c₃ ^ 2 * (h ^ (2 * α) / ρ))
    ‖ι_X.gelfandDual u_ρ_H - ι_X.gelfandDual u_tilde_H‖ ≤
      (c_Pi * (1 + c_Q⁻¹ * ((‖B‖ / c₁D) * c_I * c_reg * S_ρ + 1)) +
        (‖B‖ / c₁D) * c_stab * c_reg * S_ρ) * h ^ α * ‖u_ρ_H‖ := by
  intro S_ρ
  set y_ρ := stateSolution ι_Y D hD ρ hρ yBar
  set y_h : Y := (galerkinStateSolution ι_Y D hD ρ hρ Y_h yBar : Y)
  have hcea := galerkinError_energyNorm_of_regularity ι_Y hD hDsym hρ hh Y_h
    hP_mem hP_H2 hP_D2 hw_ρ hw_bound
  have hstab := norm_recoveredControl_HX_le ι_X ι_Y hD hDsym B hρ hh hc₁D hc_reg hc_I hc_Q
    hD_coer Y_h X_h U_H hP_mem hP_H2 hP_D2 Q_h hQ_mem hQ_orth hQ_coer hinv
    hu_rep hu_tilde_mem hu_tilde_vf hw_ρ hw_bound
  have hC_nn : 0 ≤ (c_Pi * (1 + c_Q⁻¹ * ((‖B‖ / c₁D) * c_I * c_reg * S_ρ + 1)) +
      (‖B‖ / c₁D) * c_stab * c_reg * S_ρ) * h ^ α * ‖u_ρ_H‖ := by
    have : 0 ≤ ‖B‖ / c₁D := div_nonneg (norm_nonneg B) hc₁D.le
    have : 0 ≤ S_ρ := Real.sqrt_nonneg _
    have : 0 ≤ c_Q⁻¹ := inv_nonneg.mpr hc_Q.le
    have : 0 ≤ h ^ α := Real.rpow_nonneg hh.le α
    positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun x ↦ ?_
  have hsplit : (ι_X.gelfandDual u_ρ_H - ι_X.gelfandDual u_tilde_H) x =
      ⟪u_ρ_H - u_tilde_H, ι_X (x - Pi_h x)⟫_ℝ + B (y_ρ - y_h) (Pi_h x) := by
    have h1 : (ι_X.gelfandDual u_ρ_H - ι_X.gelfandDual u_tilde_H) x =
        (ι_X.gelfandDual u_ρ_H - ι_X.gelfandDual u_tilde_H) (x - Pi_h x) +
          (ι_X.gelfandDual u_ρ_H - ι_X.gelfandDual u_tilde_H) (Pi_h x) := by
      rw [← map_add, sub_add_cancel]
    have h2 : (ι_X.gelfandDual u_ρ_H - ι_X.gelfandDual u_tilde_H) (x - Pi_h x) =
        ⟪u_ρ_H - u_tilde_H, ι_X (x - Pi_h x)⟫_ℝ := by
      simp [inner_sub_left]
    have h3 : (ι_X.gelfandDual u_ρ_H - ι_X.gelfandDual u_tilde_H) (Pi_h x) =
        B (y_ρ - y_h) (Pi_h x) := by
      simp only [sub_apply, ContinuousLinearMap.gelfandDual_apply, map_sub]
      rw [← ContinuousLinearMap.gelfandDual_apply, ← hu_rep, hu_tilde_vf _ (hPi_mem x)]
    linarith
  have ht1 : ‖⟪u_ρ_H - u_tilde_H, ι_X (x - Pi_h x)⟫_ℝ‖ ≤
      c_Pi * (1 + c_Q⁻¹ * ((‖B‖ / c₁D) * c_I * c_reg * S_ρ + 1)) * h ^ α * ‖u_ρ_H‖ * ‖x‖ := by
    rw [Real.norm_eq_abs]
    have hdiff : ‖u_ρ_H - u_tilde_H‖ ≤
        (1 + c_Q⁻¹ * ((‖B‖ / c₁D) * c_I * c_reg * S_ρ + 1)) * ‖u_ρ_H‖ := by
      linarith [norm_sub_le u_ρ_H u_tilde_H]
    exact (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul hdiff (hPi_HX x) (norm_nonneg _)
        (mul_nonneg (by
          have : 0 ≤ ‖B‖ / c₁D := div_nonneg (norm_nonneg B) hc₁D.le
          have : 0 ≤ S_ρ := Real.sqrt_nonneg _
          have : 0 ≤ c_Q⁻¹ := inv_nonneg.mpr hc_Q.le
          positivity) (norm_nonneg u_ρ_H))).trans_eq (by ring)
  have ht2 : ‖B (y_ρ - y_h) (Pi_h x)‖ ≤
      (‖B‖ / c₁D) * c_stab * c_reg * S_ρ * h ^ α * ‖u_ρ_H‖ * ‖x‖ := by
    have herr_Y : ‖y_ρ - y_h‖ ≤ energyNorm D (y_ρ - y_h) / c₁D :=
      (le_div_iff₀ hc₁D).mpr (by linarith [hD_coer (y_ρ - y_h)])
    have hB_le : ‖B (y_ρ - y_h)‖ ≤ (‖B‖ / c₁D) * (c_reg * h ^ α * S_ρ * ‖u_ρ_H‖) :=
      (B.le_opNorm _).trans <|
        (mul_le_mul_of_nonneg_left (herr_Y.trans (div_le_div_of_nonneg_right hcea hc₁D.le))
          (norm_nonneg B)).trans_eq (by ring)
    exact ((B (y_ρ - y_h)).le_opNorm _).trans <|
      (mul_le_mul hB_le (hPi_stab x) (norm_nonneg _)
        (mul_nonneg (div_nonneg (norm_nonneg B) hc₁D.le)
          (mul_nonneg (mul_nonneg (mul_nonneg hc_reg (Real.rpow_nonneg hh.le α))
            (Real.sqrt_nonneg _)) (norm_nonneg u_ρ_H)))).trans_eq (by ring)
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

/-- **Theorem 3** (optimal parameter choice `ρ = h^(2α)`): mesh-uniform `O(h^α)` control error
bound `‖u_ρ - ũ_{ρh}‖_{X*} ≤ C * h^α * ‖u_ρ‖_{H_X}` with `S_ρ = √(c₄² + c₃²)`. -/
theorem theorem_control_error_Xdual_optimal (ι_X : X →L[ℝ] H_X) (ι_Y : Y →L[ℝ] H_Y)
    {D : Y →L[ℝ] StrongDual ℝ Y} (hD : IsCoercive D) (hDsym : ∀ u v : Y, D u v = D v u)
    (B : Y →L[ℝ] StrongDual ℝ X)
    {h α c₁D c₃ c₄ c_reg c_I c_Q c_Pi c_stab : ℝ} (hh : 0 < h)
    (hc₁D : 0 < c₁D) (hc_reg : 0 ≤ c_reg) (hc_I : 0 ≤ c_I) (hc_Q : 0 < c_Q)
    (hc_Pi : 0 ≤ c_Pi) (hc_stab : 0 ≤ c_stab)
    (hD_coer : ∀ y : Y, c₁D * ‖y‖ ≤ energyNorm D y)
    (Y_h : Submodule ℝ Y) [CompleteSpace Y_h] (X_h : Submodule ℝ X) (U_H : Submodule ℝ H_X)
    {P_h : Y → Y} (hP_mem : ∀ y : Y, P_h y ∈ Y_h)
    (hP_H2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      ‖ι_Y (y - P_h y)‖ ≤ c₃ * h ^ (2 * α) * ‖w‖)
    (hP_D2 : ∀ (y : Y) (w : H_Y), D y = ι_Y.gelfandDual w →
      energyNorm D (y - P_h y) ≤ c₄ * h ^ α * ‖w‖)
    (Q_h : H_X → X) (hQ_mem : ∀ u : H_X, Q_h u ∈ X_h)
    (hQ_orth : ∀ (u : H_X) (x_h : X), x_h ∈ X_h → ⟪ι_X (Q_h u), ι_X x_h⟫_ℝ = ⟪u, ι_X x_h⟫_ℝ)
    (hQ_coer : ∀ u_h ∈ U_H, c_Q * ‖u_h‖ ≤ ‖ι_X (Q_h u_h)‖)
    (Pi_h : X → X) (hPi_mem : ∀ x : X, Pi_h x ∈ X_h)
    (hPi_HX : ∀ x : X, ‖ι_X (x - Pi_h x)‖ ≤ c_Pi * h ^ α * ‖x‖)
    (hPi_stab : ∀ x : X, ‖Pi_h x‖ ≤ c_stab * ‖x‖)
    (hinv : ∀ x_h ∈ X_h, ‖x_h‖ ≤ c_I * h ^ (-α) * ‖ι_X x_h‖)
    {yBar w_ρ : H_Y} {u_ρ_H u_tilde_H : H_X}
    (hu_rep : B (stateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _) yBar) =
      ι_X.gelfandDual u_ρ_H)
    (hu_tilde_mem : u_tilde_H ∈ U_H)
    (hu_tilde_vf : ∀ x_h ∈ X_h,
      ⟪u_tilde_H, ι_X x_h⟫_ℝ =
        B (galerkinStateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _)
          Y_h yBar : Y) x_h)
    (hw_ρ : D (stateSolution ι_Y D hD (h ^ (2 * α)) (Real.rpow_pos_of_pos hh _) yBar) =
      ι_Y.gelfandDual w_ρ)
    (hw_bound : ‖w_ρ‖ ≤ c_reg * ‖u_ρ_H‖) :
    let S₀ := Real.sqrt (c₄ ^ 2 + c₃ ^ 2)
    ‖ι_X.gelfandDual u_ρ_H - ι_X.gelfandDual u_tilde_H‖ ≤
      (c_Pi * (1 + c_Q⁻¹ * ((‖B‖ / c₁D) * c_I * c_reg * S₀ + 1)) +
        (‖B‖ / c₁D) * c_stab * c_reg * S₀) * h ^ α * ‖u_ρ_H‖ := by
  have hρ := Real.rpow_pos_of_pos hh (2 * α)
  have hmain := theorem_control_error_Xdual ι_X ι_Y hD hDsym B hρ hh hc₁D hc_reg hc_I hc_Q
    hc_Pi hc_stab hD_coer Y_h X_h U_H hP_mem hP_H2 hP_D2 Q_h hQ_mem hQ_orth hQ_coer
    Pi_h hPi_mem hPi_HX hPi_stab hinv hu_rep hu_tilde_mem hu_tilde_vf hw_ρ hw_bound
  simpa only [div_self hρ.ne', mul_one] using hmain

end Theorem3

end Papers.arxiv_2505_19062
