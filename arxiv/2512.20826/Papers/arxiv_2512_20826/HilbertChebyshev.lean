module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Algorithms for
   Nonlinear Estimation with Convex Models", arXiv:2512.20826 (v1),
   https://arxiv.org/abs/2512.20826.
   Original paper copyright (c) 2025 Simon Foucart (retained under CC BY 4.0), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the legalcode). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.OptimalRecovery.ChebyshevRecovery
public import Papers.arxiv_2512_20826.HilbertAppr

import Papers.arxiv_2512_20826.Separation

/-!
# Chebyshev Recovery and Plug-In SOCP for Hilbert Approximability Models (`arxiv-2512.20826`)

Formalization of the Section 3.3 Remark of `arXiv:2512.20826v1`: the cross-Gramian characterization
of `Disjoint V (ker Λ)`, the linear Chebyshev center recovery map `Δ^{cheb}`, the affine optimal
full-recovery map `Δ^{opti}` for shifted approximability models `apprModel V g ε`, its Chebyshev
center property on both centered and shifted observation fibers, full-recovery optimality, the
sup-affine plug-in representation and its fixed-error SOCP value, together with an unconditional
non-degenerate joint-hypothesis witness on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `Papers.«arxiv-2512.20826».crossGramian`,
  `Papers.«arxiv-2512.20826».disjoint_ker_hilbertObs_iff_isUnit_gram`: cross-Gramian matrix and
  invertibility criterion.
* `Papers.«arxiv-2512.20826».chebyshevRecovery`, `Papers.«arxiv-2512.20826».apprOptRecovery`,
  `Papers.«arxiv-2512.20826».apprOptRecoveryAffine`,
  `Papers.«arxiv-2512.20826».hilbertObs_chebyshevRecovery`,
  `Papers.«arxiv-2512.20826».norm_starProjection_chebyshevRecovery_le`,
  `Papers.«arxiv-2512.20826».norm_starProjection_chebyshevRecovery_eq_iff`,
  `Papers.«arxiv-2512.20826».antipodal_mem_apprModel_zero`,
  `Papers.«arxiv-2512.20826».isChebyshevCenter_chebyshevRecovery`,
  `Papers.«arxiv-2512.20826».isChebyshevCenter_apprOptRecovery`,
  `Papers.«arxiv-2512.20826».isConsistent_apprOptRecovery`,
  `Papers.«arxiv-2512.20826».apprOptRecovery_eq_chebyshevCenter`,
  `Papers.«arxiv-2512.20826».chebyshevRecovery_eq_chebyshevCenter`,
  `Papers.«arxiv-2512.20826».optimal_apprOptRecovery`: Chebyshev center and affine full recovery.
* `Papers.«arxiv-2512.20826».plugIn_apprOptRecovery_eq_supAffineFun`,
  `Papers.«arxiv-2512.20826».worstCaseError_plugIn_apprOptRecovery_eq_sInf`: plug-in sup-affine
  representation and SOCP worst-case error formula.
* `Papers.«arxiv-2512.20826».hilbertAppr_nonvacuity_witness`: unconditional non-degenerate
  joint-hypothesis witness on `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

Read against `OR_NonlinearQ_v3.tex` (`arXiv:2512.20826v1`):

* Section 3.3 Remark (lines 1352--1387): `Papers.«arxiv-2512.20826».crossGramian`,
  `Papers.«arxiv-2512.20826».disjoint_ker_hilbertObs_iff_isUnit_gram`,
  `Papers.«arxiv-2512.20826».chebyshevRecovery`, `Papers.«arxiv-2512.20826».apprOptRecovery`,
  `Papers.«arxiv-2512.20826».isChebyshevCenter_chebyshevRecovery`,
  `Papers.«arxiv-2512.20826».isChebyshevCenter_apprOptRecovery`,
  `Papers.«arxiv-2512.20826».optimal_apprOptRecovery`,
  `Papers.«arxiv-2512.20826».plugIn_apprOptRecovery_eq_supAffineFun`,
  `Papers.«arxiv-2512.20826».worstCaseError_plugIn_apprOptRecovery_eq_sInf`. (Note: line 1385
  writes `\Delta^{\mathrm{opt}}` for the affine map `\Delta^{\mathrm{opti}}` introduced in line
  1367.)

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2512_20826

/-! ### 1. Chebyshev center, cross-Gramian linear map, affine full recovery, and plug-in form -/

section ChebyshevAndPlugIn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cross-Gramian matrix `C ∈ ℝ^{m × n}` with entries `C_{k, ℓ} = ⟪u k, v ℓ⟫_ℝ`. -/
def crossGramian {m n : ℕ} (u : Fin m → H) (v : Fin n → H) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun k ℓ ↦ ⟪u k, v ℓ⟫_ℝ

/-- Definitional expansion of `Papers.«arxiv-2512.20826».crossGramian`. -/
theorem crossGramian_def {m n : ℕ} (u : Fin m → H) (v : Fin n → H) :
    crossGramian u v = Matrix.of fun k ℓ ↦ ⟪u k, v ℓ⟫_ℝ := by rfl

@[simp, grind =]
theorem crossGramian_apply {m n : ℕ} (u : Fin m → H) (v : Fin n → H) (k : Fin m) (ℓ : Fin n) :
    crossGramian u v k ℓ = ⟪u k, v ℓ⟫_ℝ := by rfl

private lemma hilbertObs_sum_smul_eq_crossGramian_mulVec {m n : ℕ} (u : Fin m → H)
    (v : Fin n → H) (b : Fin n → ℝ) :
    hilbertObs u (∑ ℓ : Fin n, b ℓ • v ℓ) = crossGramian u v *ᵥ b := by
  ext k; simp [Matrix.mulVec, dotProduct, inner_sum, inner_smul_right, mul_comm]

private lemma transpose_mul_self_mulVec_eq_zero_iff {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin n → ℝ) : (Cᵀ * C) *ᵥ b = 0 ↔ C *ᵥ b = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
  have hdot : (C *ᵥ b) ⬝ᵥ (C *ᵥ b) = 0 := by
    calc (C *ᵥ b) ⬝ᵥ (C *ᵥ b) = ((C *ᵥ b) ᵥ* C) ⬝ᵥ b := Matrix.dotProduct_mulVec (C *ᵥ b) C b
      _ = (Cᵀ *ᵥ (C *ᵥ b)) ⬝ᵥ b := by rw [Matrix.mulVec_transpose]
      _ = b ⬝ᵥ ((Cᵀ * C) *ᵥ b) := by rw [dotProduct_comm, Matrix.mulVec_mulVec]
      _ = 0 := by rw [h, dotProduct_zero]
  rw [dotProduct] at hdot
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg ((C *ᵥ b) k)).mp hdot
  ext k; exact mul_self_eq_zero.mp (hall k (Finset.mem_univ k))

private lemma eq_sum_repr_basis {n : ℕ} {V : Submodule ℝ H} (v : Module.Basis (Fin n) ℝ V)
    {x : H} (hx : x ∈ V) : x = ∑ ℓ : Fin n, v.repr ⟨x, hx⟩ ℓ • (v ℓ : H) := by
  change V.subtype ⟨x, hx⟩ = _; rw [← v.sum_repr ⟨x, hx⟩, map_sum]; simp

/-- `Disjoint V (ker (hilbertObs u))` holds iff `Cᵀ * C` is invertible (`C = crossGramian u v`). -/
theorem disjoint_ker_hilbertObs_iff_isUnit_gram {m n : ℕ} {V : Submodule ℝ H}
    (u : Fin m → H) (v : Module.Basis (Fin n) ℝ V) :
    Disjoint V (LinearMap.ker (hilbertObs u)) ↔
      IsUnit ((crossGramian u (fun ℓ ↦ (v ℓ : H)))ᵀ * crossGramian u (fun ℓ ↦ (v ℓ : H))) := by
  let C := crossGramian u (fun ℓ ↦ (v ℓ : H))
  rw [Submodule.disjoint_def, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ne_eq,
    ← Matrix.exists_mulVec_eq_zero_iff]
  push Not; simp_rw [ne_eq, transpose_mul_self_mulVec_eq_zero_iff]
  refine ⟨fun h b hb_ne hb ↦ ?_, fun h x hx hker ↦ ?_⟩
  · have hmem : ∑ ℓ : Fin n, b ℓ • (v ℓ : H) ∈ V := V.sum_mem fun ℓ _ ↦ V.smul_mem (b ℓ) (v ℓ).2
    have hker : ∑ ℓ : Fin n, b ℓ • (v ℓ : H) ∈ LinearMap.ker (hilbertObs u) := by
      rw [LinearMap.mem_ker, hilbertObs_sum_smul_eq_crossGramian_mulVec]; exact hb
    have hsub : ∑ ℓ : Fin n, b ℓ • v ℓ = 0 := Subtype.ext (by simpa using h _ hmem hker)
    exact hb_ne (funext <| (Fintype.linearIndependent_iff.mp v.linearIndependent) b hsub)
  · rw [LinearMap.mem_ker] at hker
    let b : Fin n → ℝ := v.repr ⟨x, hx⟩
    have hx_eq : x = ∑ ℓ : Fin n, b ℓ • (v ℓ : H) := eq_sum_repr_basis v hx
    have hCb : C *ᵥ b = 0 := by rw [← hilbertObs_sum_smul_eq_crossGramian_mulVec, ← hx_eq, hker]
    have hb0 : b = 0 := by by_contra hne; exact h b hne hCb
    rw [hx_eq, hb0]; simp

/-- Linear Chebyshev recovery map `Δ^{cheb} : (Fin m → ℝ) →ₗ[ℝ] H` via `C = crossGramian u v`
and `M = (Cᵀ * C)⁻¹ * Cᵀ`. -/
noncomputable def chebyshevRecovery {m n : ℕ} (u : Fin m → H) (v : Fin n → H) :
    (Fin m → ℝ) →ₗ[ℝ] H where
  toFun y :=
    let C := crossGramian u v; let M := (Cᵀ * C)⁻¹ * Cᵀ
    ∑ k : Fin m, ((1 - C * M) *ᵥ y) k • u k + ∑ ℓ : Fin n, (M *ᵥ y) ℓ • v ℓ
  map_add' _ _ := by
    simp only [Matrix.mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel
  map_smul' _ _ := by simp [Matrix.mulVec_smul, mul_smul, Finset.smul_sum, smul_add]

/-- Definitional expansion of `Papers.«arxiv-2512.20826».chebyshevRecovery`. -/
theorem chebyshevRecovery_def {m n : ℕ} (u : Fin m → H) (v : Fin n → H) :
    ⇑(chebyshevRecovery u v) = fun y ↦
      let C := crossGramian u v; let M := (Cᵀ * C)⁻¹ * Cᵀ
      ∑ k : Fin m, ((1 - C * M) *ᵥ y) k • u k + ∑ ℓ : Fin n, (M *ᵥ y) ℓ • v ℓ := by rfl

theorem chebyshevRecovery_apply {m n : ℕ} (u : Fin m → H) (v : Fin n → H) (y : Fin m → ℝ) :
    chebyshevRecovery u v y =
      let C := crossGramian u v; let M := (Cᵀ * C)⁻¹ * Cᵀ
      ∑ k : Fin m, ((1 - C * M) *ᵥ y) k • u k + ∑ ℓ : Fin n, (M *ᵥ y) ℓ • v ℓ := by rfl

/-- Affine optimal full-recovery map `Δ^{opti}(y) = g + Δ^{cheb}(y - Λ g)` for
`apprModel V g ε`. -/
noncomputable def apprOptRecovery {m n : ℕ} (g : H) (u : Fin m → H) (v : Fin n → H)
    (y : Fin m → ℝ) : H := g + chebyshevRecovery u v (y - hilbertObs u g)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».apprOptRecovery`. -/
theorem apprOptRecovery_def {m n : ℕ} (g : H) (u : Fin m → H) (v : Fin n → H) :
    apprOptRecovery g u v = fun y ↦ g + chebyshevRecovery u v (y - hilbertObs u g) := by rfl

theorem apprOptRecovery_apply {m n : ℕ} (g : H) (u : Fin m → H) (v : Fin n → H) (y : Fin m → ℝ) :
    apprOptRecovery g u v y = g + chebyshevRecovery u v (y - hilbertObs u g) := by rfl

@[simp]
theorem apprOptRecovery_zero {m n : ℕ} (u : Fin m → H) (v : Fin n → H) (y : Fin m → ℝ) :
    apprOptRecovery (0 : H) u v y = chebyshevRecovery u v y := by simp [apprOptRecovery_apply]

/-- Bundled affine map `(Fin m → ℝ) →ᵃ[ℝ] H` with underlying function `apprOptRecovery g u v`. -/
noncomputable def apprOptRecoveryAffine {m n : ℕ} (g : H) (u : Fin m → H) (v : Fin n → H) :
    (Fin m → ℝ) →ᵃ[ℝ] H where
  toFun := apprOptRecovery g u v
  linear := chebyshevRecovery u v
  map_vadd' _ _ := by simp only [apprOptRecovery_apply, vadd_eq_add, add_sub_assoc, map_add]; abel

@[simp]
theorem coe_apprOptRecoveryAffine {m n : ℕ} (g : H) (u : Fin m → H) (v : Fin n → H) :
    ⇑(apprOptRecoveryAffine g u v) = apprOptRecovery g u v := by rfl

@[simp]
theorem apprOptRecoveryAffine_linear {m n : ℕ} (g : H) (u : Fin m → H) (v : Fin n → H) :
    (apprOptRecoveryAffine g u v).linear = chebyshevRecovery u v := by rfl

private lemma hilbertObs_sum_orthonormal {m : ℕ} {u : Fin m → H} (hu : Orthonormal ℝ u)
    (a : Fin m → ℝ) : hilbertObs u (∑ k : Fin m, a k • u k) = a := by
  ext j; simp [inner_sum, inner_smul_right, orthonormal_iff_ite.mp hu]

private lemma chebyshev_orth_part_mem_orthogonal {m n : ℕ} {V : Submodule ℝ H}
    (u : Fin m → H) (v : Module.Basis (Fin n) ℝ V)
    (hdisj : Disjoint V (LinearMap.ker (hilbertObs u))) (y : Fin m → ℝ) :
    let C := crossGramian u (fun ℓ ↦ (v ℓ : H)); let M := (Cᵀ * C)⁻¹ * Cᵀ
    ∑ k : Fin m, ((1 - C * M) *ᵥ y) k • u k ∈ Vᗮ := by
  intro C M
  have hdet : IsUnit (Cᵀ * C).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((disjoint_ker_hilbertObs_iff_isUnit_gram u v).mp hdisj)
  have hCM : Cᵀ * (1 - C * M) = 0 := by
    dsimp only [M]; rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]
  have hbasis_orth : ∀ ℓ : Fin n,
      ⟪(v ℓ : H), ∑ k : Fin m, ((1 - C * M) *ᵥ y) k • u k⟫_ℝ = 0 := by
    intro ℓ
    calc ⟪(v ℓ : H), ∑ k : Fin m, ((1 - C * M) *ᵥ y) k • u k⟫_ℝ
        = (Cᵀ *ᵥ ((1 - C * M) *ᵥ y)) ℓ := by
            simp [Matrix.mulVec, dotProduct, inner_sum, inner_smul_right, C,
              Matrix.transpose_apply, real_inner_comm, mul_comm]
      _ = 0 := by rw [Matrix.mulVec_mulVec, hCM, Matrix.zero_mulVec, Pi.zero_apply]
  rw [V.mem_orthogonal]; intro x hx; rw [eq_sum_repr_basis v hx, sum_inner]
  exact Finset.sum_eq_zero fun ℓ _ ↦ by rw [inner_smul_left, hbasis_orth ℓ, mul_zero]

private lemma starProjection_orthogonal_chebyshevRecovery {m n : ℕ} {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] (u : Fin m → H) (v : Module.Basis (Fin n) ℝ V)
    (hdisj : Disjoint V (LinearMap.ker (hilbertObs u))) (y : Fin m → ℝ) :
    let C := crossGramian u (fun ℓ ↦ (v ℓ : H)); let M := (Cᵀ * C)⁻¹ * Cᵀ
    Vᗮ.starProjection (chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y) =
      ∑ k : Fin m, ((1 - C * M) *ᵥ y) k • u k := by
  intro C M
  rw [chebyshevRecovery_apply, map_add,
    Submodule.starProjection_eq_self_iff.mpr (chebyshev_orth_part_mem_orthogonal u v hdisj y),
    Submodule.starProjection_orthogonal_apply_eq_zero
      (V.sum_mem fun ℓ _ ↦ V.smul_mem _ (v ℓ).2), add_zero]

/-- Data consistency: `hilbertObs u` is a left inverse to `chebyshevRecovery u v`. -/
theorem hilbertObs_chebyshevRecovery {m n : ℕ} {u : Fin m → H} (hu : Orthonormal ℝ u)
    (v : Fin n → H) (y : Fin m → ℝ) : hilbertObs u (chebyshevRecovery u v y) = y := by
  rw [chebyshevRecovery_apply, map_add, hilbertObs_sum_orthonormal hu,
    hilbertObs_sum_smul_eq_crossGramian_mulVec]
  let C := crossGramian u v; let M := (Cᵀ * C)⁻¹ * Cᵀ
  change (1 - C * M) *ᵥ y + C *ᵥ (M *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, ← Matrix.add_mulVec, sub_add_cancel, Matrix.one_mulVec]

private lemma inner_starProjection_chebyshevRecovery_sub_eq_zero {m n : ℕ} {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] {u : Fin m → H} (hu : Orthonormal ℝ u)
    (v : Module.Basis (Fin n) ℝ V) (hdisj : Disjoint V (LinearMap.ker (hilbertObs u)))
    {y : Fin m → ℝ} {f : H} (hf : hilbertObs u f = y) :
    ⟪Vᗮ.starProjection (chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y),
      Vᗮ.starProjection (f - chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y)⟫_ℝ = 0 := by
  let fStar := chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y
  have hker : hilbertObs u (f - fStar) = 0 := by
    rw [map_sub, hf, hilbertObs_chebyshevRecovery hu _ y, sub_self]
  rw [← Submodule.inner_starProjection_left_eq_right Vᗮ (Vᗮ.starProjection fStar) (f - fStar),
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem Vᗮ fStar),
    starProjection_orthogonal_chebyshevRecovery u v hdisj y, sum_inner]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have huk : ⟪u k, f - fStar⟫_ℝ = 0 := by simpa [hilbertObs_apply] using congrFun hker k
  rw [inner_smul_left, huk, mul_zero]

private lemma pythagorean_chebyshevRecovery {m n : ℕ} {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] {u : Fin m → H} (hu : Orthonormal ℝ u)
    (v : Module.Basis (Fin n) ℝ V) (hdisj : Disjoint V (LinearMap.ker (hilbertObs u)))
    {y : Fin m → ℝ} {f : H} (hf : hilbertObs u f = y) :
    ‖Vᗮ.starProjection f‖ ^ 2 =
      ‖Vᗮ.starProjection (chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y)‖ ^ 2 +
        ‖Vᗮ.starProjection (f - chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y)‖ ^ 2 := by
  let fStar := chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y
  have hsplit : Vᗮ.starProjection f = Vᗮ.starProjection fStar + Vᗮ.starProjection (f - fStar) := by
    rw [← map_add, add_sub_cancel]
  rw [hsplit, norm_add_sq_real, inner_starProjection_chebyshevRecovery_sub_eq_zero hu v hdisj hf]
  ring

/-- Among all `f : H` with `hilbertObs u f = y`, `chebyshevRecovery u v y` minimizes
`‖Vᗮ.starProjection f‖`. -/
theorem norm_starProjection_chebyshevRecovery_le {m n : ℕ} {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] {u : Fin m → H} (hu : Orthonormal ℝ u)
    (v : Module.Basis (Fin n) ℝ V) (hdisj : Disjoint V (LinearMap.ker (hilbertObs u)))
    {y : Fin m → ℝ} {f : H} (hf : hilbertObs u f = y) :
    ‖Vᗮ.starProjection (chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y)‖ ≤ ‖Vᗮ.starProjection f‖ := by
  have hpyth := pythagorean_chebyshevRecovery hu v hdisj hf
  have hnn := sq_nonneg ‖Vᗮ.starProjection (f - chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y)‖
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Exact uniqueness in the variational characterization of `chebyshevRecovery`. -/
theorem norm_starProjection_chebyshevRecovery_eq_iff {m n : ℕ} {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] {u : Fin m → H} (hu : Orthonormal ℝ u)
    (v : Module.Basis (Fin n) ℝ V) (hdisj : Disjoint V (LinearMap.ker (hilbertObs u)))
    {y : Fin m → ℝ} {f : H} (hf : hilbertObs u f = y) :
    ‖Vᗮ.starProjection f‖ = ‖Vᗮ.starProjection (chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y)‖ ↔
      f = chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  let fStar := chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y
  have hpyth := pythagorean_chebyshevRecovery hu v hdisj hf
  have hp0 : Vᗮ.starProjection (f - fStar) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    have heq2 : ‖Vᗮ.starProjection f‖ ^ 2 = ‖Vᗮ.starProjection fStar‖ ^ 2 := by rw [heq]
    linarith
  have hmemV : f - fStar ∈ V := by
    have hdecomp := V.starProjection_add_starProjection_orthogonal (f - fStar)
    rw [hp0, add_zero] at hdecomp; exact hdecomp ▸ Submodule.starProjection_apply_mem V (f - fStar)
  have hker : f - fStar ∈ LinearMap.ker (hilbertObs u) := by
    rw [LinearMap.mem_ker, map_sub, hf, hilbertObs_chebyshevRecovery hu _ y, sub_self]
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp hdisj _ hmemV hker)

/-- Fiberwise reflection symmetry around `chebyshevRecovery u v y` on `apprModel V 0 ε`. -/
theorem antipodal_mem_apprModel_zero {m n : ℕ} {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    {u : Fin m → H} (hu : Orthonormal ℝ u) (v : Module.Basis (Fin n) ℝ V)
    (hdisj : Disjoint V (LinearMap.ker (hilbertObs u))) {ε : ℝ} {y : Fin m → ℝ} {f : H}
    (hf_mem : f ∈ apprModel V 0 ε) (hf_obs : hilbertObs u f = y) :
    (2 : ℝ) • chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y - f ∈ apprModel V 0 ε ∧
      hilbertObs u ((2 : ℝ) • chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y - f) = y := by
  let fStar := chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y
  refine ⟨?_, by rw [map_sub, map_smul, hilbertObs_chebyshevRecovery hu _ y, hf_obs, two_smul,
    add_sub_cancel_right]⟩
  rw [mem_apprModel_iff, sub_zero] at hf_mem ⊢
  have horth := inner_starProjection_chebyshevRecovery_sub_eq_zero hu v hdisj hf_obs
  have h1 : (2 : ℝ) • fStar - f = fStar - (f - fStar) := by rw [two_smul]; abel
  have hnorm_sq : ‖Vᗮ.starProjection ((2 : ℝ) • fStar - f)‖ ^ 2 = ‖Vᗮ.starProjection f‖ ^ 2 := by
    rw [h1, map_sub, norm_sub_sq_real, horth, pythagorean_chebyshevRecovery hu v hdisj hf_obs]; ring
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq).le.trans hf_mem

/-- Chebyshev-center property of `chebyshevRecovery u v y` on each observation fiber of
`apprModel V 0 ε`. -/
theorem isChebyshevCenter_chebyshevRecovery {m n : ℕ} {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] {u : Fin m → H} (hu : Orthonormal ℝ u)
    (v : Module.Basis (Fin n) ℝ V) (hdisj : Disjoint V (LinearMap.ker (hilbertObs u)))
    {ε : ℝ} {y : Fin m → ℝ} {z : H} {r : ℝ}
    (hz : ∀ f ∈ apprModel V 0 ε, hilbertObs u f = y → dist f z ≤ r) :
    ∀ f ∈ apprModel V 0 ε, hilbertObs u f = y →
      dist f (chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y) ≤ r := by
  intro f hf_mem hf_obs
  let fStar := chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y
  obtain ⟨hrefl_mem, hrefl_obs⟩ := antipodal_mem_apprModel_zero hu v hdisj hf_mem hf_obs
  have h1 := hz f hf_mem hf_obs; have h2 := hz _ hrefl_mem hrefl_obs
  have hid : (2 : ℝ) • (f - fStar) = (f - z) - (((2 : ℝ) • fStar - f) - z) := by
    rw [two_smul, two_smul]; abel
  have h2dist : 2 * dist f fStar ≤ dist f z + dist ((2 : ℝ) • fStar - f) z := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    calc 2 * ‖f - fStar‖ = ‖(2 : ℝ) • (f - fStar)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ ‖f - z‖ + ‖((2 : ℝ) • fStar - f) - z‖ := hid ▸ norm_sub_le _ _
  linarith

/-- Chebyshev-center property of `apprOptRecovery g u v y` on each observation fiber of the
shifted model `apprModel V g ε`. -/
theorem isChebyshevCenter_apprOptRecovery {m n : ℕ} {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] (g : H) {u : Fin m → H} (hu : Orthonormal ℝ u)
    (v : Module.Basis (Fin n) ℝ V) (hdisj : Disjoint V (LinearMap.ker (hilbertObs u)))
    {ε : ℝ} {y : Fin m → ℝ} {z : H} {r : ℝ}
    (hz : ∀ f ∈ apprModel V g ε, hilbertObs u f = y → dist f z ≤ r) :
    ∀ f ∈ apprModel V g ε, hilbertObs u f = y →
      dist f (apprOptRecovery g u (fun ℓ ↦ (v ℓ : H)) y) ≤ r := by
  intro f hf_mem hf_obs
  have hz₀ : ∀ f₀ ∈ apprModel V 0 ε, hilbertObs u f₀ = y - hilbertObs u g → dist f₀ (z - g) ≤ r :=
    fun f₀ hf₀_mem hf₀_obs ↦ by
      have hg_mem : g + f₀ ∈ apprModel V g ε := by
        rw [mem_apprModel_iff, add_sub_cancel_left]
        simpa [mem_apprModel_iff] using hf₀_mem
      have hg_obs : hilbertObs u (g + f₀) = y := by rw [map_add, hf₀_obs, add_sub_cancel]
      have hdist : dist f₀ (z - g) = dist (g + f₀) z := by
        rw [dist_eq_norm, dist_eq_norm, show f₀ - (z - g) = g + f₀ - z by abel]
      exact hdist ▸ hz (g + f₀) hg_mem hg_obs
  have hf₀_mem : f - g ∈ apprModel V 0 ε := by
    rw [mem_apprModel_iff, sub_zero]; exact mem_apprModel_iff.mp hf_mem
  have hf₀_obs : hilbertObs u (f - g) = y - hilbertObs u g := by rw [map_sub, hf_obs]
  have hcheb := isChebyshevCenter_chebyshevRecovery hu v hdisj hz₀ (f - g) hf₀_mem hf₀_obs
  rw [apprOptRecovery_apply]
  rw [dist_eq_norm] at hcheb ⊢
  rwa [show f - (g + chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) (y - hilbertObs u g)) =
    f - g - chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) (y - hilbertObs u g) by abel]

/-- Data- and model-consistency of `apprOptRecovery` on `(apprModel V g ε, hilbertObs u)`. -/
theorem isConsistent_apprOptRecovery {m n : ℕ} {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    (g : H) {u : Fin m → H} (hu : Orthonormal ℝ u) (v : Module.Basis (Fin n) ℝ V)
    (hdisj : Disjoint V (LinearMap.ker (hilbertObs u))) (ε : ℝ) :
    IsConsistent (apprModel V g ε) (hilbertObs u) (apprOptRecovery g u (fun ℓ ↦ (v ℓ : H))) := by
  rw [isConsistent_iff]; intro f hf; rw [mem_apprModel_iff] at hf
  refine ⟨by rw [apprOptRecovery_apply, map_add, ← map_sub, hilbertObs_chebyshevRecovery hu _,
    ← map_add, add_sub_cancel], ?_⟩
  rw [mem_apprModel_iff, apprOptRecovery_apply, add_sub_cancel_left, ← map_sub]
  exact (norm_starProjection_chebyshevRecovery_le hu v hdisj rfl).trans hf

private lemma norm_le_const_mul_starProjection_of_mem_ker {m n : ℕ} {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] (u : Fin m → H) (v : Module.Basis (Fin n) ℝ V)
    (hdisj : Disjoint V (LinearMap.ker (hilbertObs u))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ h : H, hilbertObs u h = 0 → ‖h‖ ≤ L * ‖Vᗮ.starProjection h‖ := by
  let C := crossGramian u (fun ℓ ↦ (v ℓ : H)); let M := (Cᵀ * C)⁻¹ * Cᵀ
  have hdet : IsUnit (Cᵀ * C).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((disjoint_ker_hilbertObs_iff_isUnit_gram u v).mp hdisj)
  have hMC : M * C = 1 := by dsimp only [M]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]
  let L : ℝ := 1 + ∑ ℓ : Fin n, (∑ k : Fin m, |M ℓ k| * ‖u k‖) * ‖(v ℓ : H)‖
  have hL_nn : 0 ≤ L := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (norm_nonneg _))
  refine ⟨L, hL_nn, fun h hker ↦ ?_⟩
  let hV : H := V.starProjection h; let hO : H := Vᗮ.starProjection h
  let b : Fin n → ℝ := v.repr ⟨hV, Submodule.starProjection_apply_mem V h⟩
  have hhV_eq : hV = ∑ ℓ : Fin n, b ℓ • (v ℓ : H) :=
    eq_sum_repr_basis v (Submodule.starProjection_apply_mem V h)
  have hsplit : h = hV + hO := (V.starProjection_add_starProjection_orthogonal h).symm
  have hsum_obs : C *ᵥ b = -hilbertObs u hO := by
    rw [← hilbertObs_sum_smul_eq_crossGramian_mulVec, ← hhV_eq]
    exact eq_neg_of_add_eq_zero_left (by rw [← map_add, ← hsplit, hker])
  have hb_eq : b = -(M *ᵥ hilbertObs u hO) := by
    calc b = (M * C) *ᵥ b := by rw [hMC, Matrix.one_mulVec]
      _ = -(M *ᵥ hilbertObs u hO) := by rw [← Matrix.mulVec_mulVec, hsum_obs, Matrix.mulVec_neg]
  have hb_bound : ∀ ℓ : Fin n, |b ℓ| ≤ (∑ k : Fin m, |M ℓ k| * ‖u k‖) * ‖hO‖ := fun ℓ ↦ by
    have hval : b ℓ = -∑ k : Fin m, M ℓ k * ⟪u k, hO⟫_ℝ := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hb_eq ℓ
    rw [hval, abs_neg, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (u k) hO) (abs_nonneg _)
  have hhV_norm : ‖hV‖ ≤ (∑ ℓ : Fin n, (∑ k : Fin m, |M ℓ k| * ‖u k‖) * ‖(v ℓ : H)‖) * ‖hO‖ := by
    rw [hhV_eq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hb_bound ℓ) (norm_nonneg _)
  calc ‖h‖ = ‖hV + hO‖ := by rw [← hsplit]
    _ ≤ ‖hV‖ + ‖hO‖ := norm_add_le _ _
    _ ≤ (∑ ℓ : Fin n, (∑ k : Fin m, |M ℓ k| * ‖u k‖) * ‖(v ℓ : H)‖) * ‖hO‖ + ‖hO‖ :=
        add_le_add hhV_norm le_rfl
    _ = L * ‖hO‖ := by dsimp only [L]; ring

/-- In a Hilbert space (`[CompleteSpace H]`), `apprOptRecovery g u v y` coincides with
`InnerProductSpace.chebyshevCenter` of any nonempty observation fiber
`{f ∈ apprModel V g ε | hilbertObs u f = y}`. -/
theorem apprOptRecovery_eq_chebyshevCenter [CompleteSpace H] {m n : ℕ} {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] (g : H) {u : Fin m → H} (hu : Orthonormal ℝ u)
    (v : Module.Basis (Fin n) ℝ V) (hdisj : Disjoint V (LinearMap.ker (hilbertObs u)))
    {ε : ℝ} {y : Fin m → ℝ} (hy : y ∈ (hilbertObs u) '' apprModel V g ε) :
    InnerProductSpace.chebyshevCenter {f ∈ apprModel V g ε | hilbertObs u f = y} =
      apprOptRecovery g u (fun ℓ ↦ (v ℓ : H)) y := by
  let S : Set H := {f ∈ apprModel V g ε | hilbertObs u f = y}
  obtain ⟨f₀, hf₀_mem, hf₀_obs⟩ := hy
  have hS_ne : S.Nonempty := ⟨f₀, hf₀_mem, hf₀_obs⟩
  obtain ⟨L, hL_nn, hker⟩ := norm_le_const_mul_starProjection_of_mem_ker u v hdisj
  have hsub : S ⊆ Metric.closedBall f₀ (L * (2 * ε)) := fun f ⟨hf_mem, hf_obs⟩ ↦ by
    have hkerf : hilbertObs u (f - f₀) = 0 := by rw [map_sub, hf_obs, hf₀_obs, sub_self]
    have hproj : ‖Vᗮ.starProjection (f - f₀)‖ ≤ 2 * ε := by
      rw [show f - f₀ = (f - g) - (f₀ - g) by abel, map_sub]
      linarith [mem_apprModel_iff.mp hf_mem, mem_apprModel_iff.mp hf₀_mem,
        norm_sub_le (Vᗮ.starProjection (f - g)) (Vᗮ.starProjection (f₀ - g))]
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hker _ hkerf).trans (mul_le_mul_of_nonneg_left hproj hL_nn)
  have hS_bdd : Bornology.IsBounded S := Metric.isBounded_closedBall.subset hsub
  refine InnerProductSpace.chebyshevCenter_eq_of_symmetric hS_ne hS_bdd fun f ⟨hf_mem, hf_obs⟩ ↦ ?_
  have hf_zero : f - g ∈ apprModel V 0 ε := by
    rw [mem_apprModel_iff, sub_zero]; exact mem_apprModel_iff.mp hf_mem
  have hobs_zero : hilbertObs u (f - g) = y - hilbertObs u g := by rw [map_sub, hf_obs]
  obtain ⟨hmem', hobs'⟩ := antipodal_mem_apprModel_zero hu v hdisj hf_zero hobs_zero
  have hid : (2 : ℝ) • apprOptRecovery g u (fun ℓ ↦ (v ℓ : H)) y - f =
      g + ((2 : ℝ) • chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) (y - hilbertObs u g) - (f - g)) := by
    rw [apprOptRecovery_apply, smul_add, two_smul ℝ g]; abel
  rw [hid]
  refine ⟨?_, by rw [map_add, hobs', add_sub_cancel]⟩
  rw [mem_apprModel_iff, add_sub_cancel_left]
  rw [mem_apprModel_iff, sub_zero] at hmem'
  exact hmem'

/-- In a Hilbert space (`[CompleteSpace H]`), `chebyshevRecovery u v y` coincides with
`InnerProductSpace.chebyshevCenter` of any nonempty observation fiber
`{f ∈ apprModel V 0 ε | hilbertObs u f = y}`. -/
theorem chebyshevRecovery_eq_chebyshevCenter [CompleteSpace H] {m n : ℕ} {V : Submodule ℝ H}
    [V.HasOrthogonalProjection] {u : Fin m → H} (hu : Orthonormal ℝ u)
    (v : Module.Basis (Fin n) ℝ V) (hdisj : Disjoint V (LinearMap.ker (hilbertObs u)))
    {ε : ℝ} {y : Fin m → ℝ} (hy : y ∈ (hilbertObs u) '' apprModel V 0 ε) :
    InnerProductSpace.chebyshevCenter {f ∈ apprModel V 0 ε | hilbertObs u f = y} =
      chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) y := by
  rw [← apprOptRecovery_zero]
  exact apprOptRecovery_eq_chebyshevCenter 0 hu v hdisj hy

/-- Genuine full-recovery optimality of `apprOptRecovery g u v` for estimating `id : H → H` over
`apprModel V g ε` (including unconditional boundedness above on infinite-dimensional `H`). -/
theorem optimal_apprOptRecovery {m n : ℕ} {V : Submodule ℝ H} [V.HasOrthogonalProjection]
    (g : H) {ε : ℝ} (hε : 0 ≤ ε) {u : Fin m → H} (hu : Orthonormal ℝ u)
    (v : Module.Basis (Fin n) ℝ V) (hdisj : Disjoint V (LinearMap.ker (hilbertObs u))) :
    BddAbove ((fun f ↦ dist f
        (apprOptRecovery g u (fun ℓ ↦ (v ℓ : H)) (hilbertObs u f))) '' apprModel V g ε) ∧
      worstCaseError (apprModel V g ε) (hilbertObs u) id
        (apprOptRecovery g u (fun ℓ ↦ (v ℓ : H))) =
        intrinsicError (apprModel V g ε) (hilbertObs u) id := by
  let Δ := apprOptRecovery g u (fun ℓ ↦ (v ℓ : H))
  have hcons := isConsistent_apprOptRecovery g hu v hdisj ε
  obtain ⟨L, hL_nn, hker_bound⟩ := norm_le_const_mul_starProjection_of_mem_ker u v hdisj
  have hbdd : BddAbove ((fun f ↦ dist f (Δ (hilbertObs u f))) '' apprModel V g ε) := by
    refine ⟨L * (2 * ε), ?_⟩; rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hΛ, hΔ_mem⟩ := isConsistent_iff.mp hcons f hf
    have hker : hilbertObs u (f - Δ (hilbertObs u f)) = 0 := by rw [map_sub, hΛ, sub_self]
    have hproj_le : ‖Vᗮ.starProjection (f - Δ (hilbertObs u f))‖ ≤ 2 * ε := by
      rw [show f - Δ (hilbertObs u f) = (f - g) - (Δ (hilbertObs u f) - g) by abel, map_sub]
      linarith [mem_apprModel_iff.mp hf, mem_apprModel_iff.mp hΔ_mem,
        norm_sub_le (Vᗮ.starProjection (f - g)) (Vᗮ.starProjection (Δ (hilbertObs u f) - g))]
    dsimp only; rw [dist_eq_norm]
    exact (hker_bound _ hker).trans (mul_le_mul_of_nonneg_left hproj_le hL_nn)
  have hbdd_eb := bddAbove_intrinsicError_of_bddAbove_worstCaseError (Γ := id) Δ hbdd
  refine ⟨hbdd, le_antisymm ?_ (intrinsicError_le_worstCaseError Δ hbdd)⟩
  refine (worstCaseError_le_iff_of_bddAbove (apprModel_nonempty V g hε) hbdd).mpr fun f hf ↦ ?_
  let f₀ : H := f - g
  have hf₀_mem : f₀ ∈ apprModel V 0 ε := by
    rw [mem_apprModel_iff, sub_zero]; exact mem_apprModel_iff.mp hf
  obtain ⟨hrefl_mem, hrefl_obs⟩ :=
    antipodal_mem_apprModel_zero hu v hdisj hf₀_mem (rfl : hilbertObs u f₀ = hilbertObs u f₀)
  let f' : H := g + ((2 : ℝ) • chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) (hilbertObs u f₀) - f₀)
  have hf'_mem : f' ∈ apprModel V g ε := by
    rw [mem_apprModel_iff, add_sub_cancel_left]; simpa [mem_apprModel_iff] using hrefl_mem
  have hf'_obs : hilbertObs u f = hilbertObs u f' := by
    dsimp only [f']; rw [map_add, hrefl_obs, ← map_add, add_sub_cancel]
  have hdist_eq : dist f f' / 2 = dist f (Δ (hilbertObs u f)) := by
    have hdiff : f - f' = (2 : ℝ) • (f - Δ (hilbertObs u f)) := by
      simp only [Δ, apprOptRecovery_apply, f₀, f', map_sub]; rw [two_smul, two_smul]; abel
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  exact hdist_eq ▸ dist_div_two_le_intrinsicError (Γ := id) hbdd_eb hf hf'_mem hf'_obs

/-- Sup-affine form of the plug-in estimator `y ↦ ⨆ i, ⟪w i, apprOptRecovery g u v y⟫_ℝ`. -/
theorem plugIn_apprOptRecovery_eq_supAffineFun {I : Type*} {m n : ℕ} (g : H)
    (u : Fin m → H) (v : Fin n → H) (w : I → H) (y : Fin m → ℝ) :
    (⨆ i : I, ⟪w i, apprOptRecovery g u v y⟫_ℝ) =
      supAffineFun (fun i ↦ ⟪w i, g - chebyshevRecovery u v (hilbertObs u g)⟫_ℝ)
        (fun i k ↦ ⟪chebyshevRecovery u v (Pi.single k 1), w i⟫_ℝ) y := by
  rw [supAffineFun_def]; refine iSup_congr fun i ↦ ?_
  have hy : y = ∑ k : Fin m, y k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
  have hlin : chebyshevRecovery u v y =
      ∑ k : Fin m, y k • chebyshevRecovery u v (Pi.single k (1 : ℝ)) := by
    conv_lhs => rw [hy]
    simp [map_sum, map_smul]
  rw [show apprOptRecovery g u v y =
      (g - chebyshevRecovery u v (hilbertObs u g)) + chebyshevRecovery u v y by
        rw [apprOptRecovery_apply, map_sub]; abel, inner_add_right, hlin, inner_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
    rw [inner_smul_right, real_inner_comm, mul_comm])

private lemma iSup_inner_sub_le {I : Type*} [Finite I] [Nonempty I] (w : I → H) (f₁ f₂ : H) :
    (⨆ i : I, ⟪w i, f₁⟫_ℝ) - (⨆ i : I, ⟪w i, f₂⟫_ℝ) ≤ (⨆ i : I, ‖w i‖) * ‖f₁ - f₂‖ := by
  have hW_nn : 0 ≤ ⨆ i : I, ‖w i‖ := (norm_nonneg (w (Classical.arbitrary I))).trans
    (le_ciSup (f := fun i : I ↦ ‖w i‖) (Set.Finite.bddAbove (Set.finite_range _)) _)
  have hle : ∀ i : I, ⟪w i, f₁⟫_ℝ ≤ (⨆ j : I, ‖w j‖) * ‖f₁ - f₂‖ + ⨆ j : I, ⟪w j, f₂⟫_ℝ :=
    fun i ↦ by
      have h1 : ⟪w i, f₁⟫_ℝ - ⟪w i, f₂⟫_ℝ ≤ (⨆ j : I, ‖w j‖) * ‖f₁ - f₂‖ := by
        rw [← inner_sub_right]
        exact (real_inner_le_norm _ _).trans (mul_le_mul
          (le_ciSup (f := fun j : I ↦ ‖w j‖) (Set.Finite.bddAbove (Set.finite_range _)) i)
          le_rfl (norm_nonneg _) hW_nn)
      have h2 := le_ciSup (f := fun j : I ↦ ⟪w j, f₂⟫_ℝ)
        (Set.Finite.bddAbove (Set.finite_range _)) i
      linarith
  linarith [ciSup_le hle]

/-- Worst-case error of the plug-in estimator `δ^{plug}` over `apprModel V g ε` equals the SOCP
infimum value, with boundedness above established automatically from `optimal_apprOptRecovery`. -/
theorem worstCaseError_plugIn_apprOptRecovery_eq_sInf {I : Type*} [Fintype I] [Nonempty I]
    {m n : ℕ} {V : Submodule ℝ H} [V.HasOrthogonalProjection] (g : H) {ε : ℝ} (hε : 0 ≤ ε)
    {u : Fin m → H} (hu : Orthonormal ℝ u) (v : Module.Basis (Fin n) ℝ V)
    (hdisj : Disjoint V (LinearMap.ker (hilbertObs u))) (w : I → H) {γ : H → ℝ}
    (hγ : IsSupLinear γ (fun i ↦ (innerSL ℝ (w i) : H →ₗ[ℝ] ℝ))) :
    worstCaseError (apprModel V g ε) (hilbertObs u) γ
        (fun y ↦ ⨆ i : I, ⟪w i, apprOptRecovery g u (fun ℓ ↦ (v ℓ : H)) y⟫_ℝ) =
      sInf {e : ℝ | ∃ σ τ, IsApprFixedSOCPFeasible V g ε u w
        (fun i ↦ ⟪w i, g - chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) (hilbertObs u g)⟫_ℝ)
        (fun i k ↦ ⟪chebyshevRecovery u (fun ℓ ↦ (v ℓ : H)) (Pi.single k 1), w i⟫_ℝ) e σ τ} := by
  let vH : Fin n → H := fun ℓ ↦ (v ℓ : H)
  let b : I → ℝ := fun i ↦ ⟪w i, g - chebyshevRecovery u vH (hilbertObs u g)⟫_ℝ
  let z : I → Fin m → ℝ := fun i k ↦ ⟪chebyshevRecovery u vH (Pi.single k 1), w i⟫_ℝ
  have hplug : (fun y ↦ ⨆ i : I, ⟪w i, apprOptRecovery g u vH y⟫_ℝ) = supAffineFun b z :=
    funext fun y ↦ plugIn_apprOptRecovery_eq_supAffineFun g u vH w y
  obtain ⟨⟨R, hR⟩, _⟩ := optimal_apprOptRecovery g hε hu v hdisj
  have hW_nn : 0 ≤ ⨆ i : I, ‖w i‖ := (norm_nonneg (w (Classical.arbitrary I))).trans
    (le_ciSup (f := fun i : I ↦ ‖w i‖) (Set.Finite.bddAbove (Set.finite_range _)) _)
  have hbdd : BddAbove ((fun f ↦ dist (γ f) (supAffineFun b z (hilbertObs u f))) ''
      apprModel V g ε) := by
    refine ⟨(⨆ i : I, ‖w i‖) * max R 0, ?_⟩; rintro _ ⟨f, hf, rfl⟩
    dsimp only; rw [← hplug, Real.dist_eq, isSupLinear_iff.mp hγ f]
    change |(⨆ i : I, ⟪w i, f⟫_ℝ) - ⨆ i : I, ⟪w i, apprOptRecovery g u vH (hilbertObs u f)⟫_ℝ| ≤ _
    have hR_le : ‖f - apprOptRecovery g u vH (hilbertObs u f)‖ ≤ max R 0 := by
      have hr : dist f (apprOptRecovery g u vH (hilbertObs u f)) ≤ R := hR ⟨f, hf, rfl⟩
      rw [dist_eq_norm] at hr; exact hr.trans (le_max_left R 0)
    have hbound := mul_le_mul_of_nonneg_left hR_le hW_nn
    rw [abs_sub_le_iff]
    exact ⟨(iSup_inner_sub_le w f _).trans hbound,
      (iSup_inner_sub_le w _ f).trans (by rwa [norm_sub_rev])⟩
  rw [hplug]
  exact worstCaseError_apprModel_supAffineFun_eq_sInf V g hε u w hγ b z hbdd

end ChebyshevAndPlugIn

/-! ### 2. Unconditional non-degenerate joint-hypothesis witness -/

section NonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis witness for Section 3.3 on
`EuclideanSpace ℝ (Fin 3)` with `V = span {e₀}` (`n = 1`), `g = (1/2) • e₁ ∉ V`, `ε = 1`
(`0 < infDist g V < ε`, `0 ∈ apprModel V g ε`), `m = 2`, `I = Fin 2`, and `0 < intrinsicError`,
instantiating `exists_optimal_apprOptSOCP_of_infDist_lt`,
`optimal_supAffine_of_isLeast_apprOptSOCP`, `worstCaseError_apprModel_supAffineFun_eq_sInf`,
`isChebyshevCenter_apprOptRecovery`, `optimal_apprOptRecovery`, and
`worstCaseError_plugIn_apprOptRecovery_eq_sInf`. -/
theorem hilbertAppr_nonvacuity_witness :
    let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ {e 0}
    let g : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • e 1
    let ε : ℝ := 1
    let u : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun k ↦ e k.castSucc
    let w : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![e 1, e 2]
    let γ : EuclideanSpace ℝ (Fin 3) → ℝ := fun f ↦ ⨆ i : Fin 2, ⟪w i, f⟫_ℝ
    g ∉ V ∧
      0 < Metric.infDist g (V : Set (EuclideanSpace ℝ (Fin 3))) ∧
      Metric.infDist g (V : Set (EuclideanSpace ℝ (Fin 3))) < ε ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ apprModel V g ε ∧
      Orthonormal ℝ u ∧
      Disjoint V (LinearMap.ker (hilbertObs u)) ∧
      IsSupLinear γ (fun i ↦ (innerSL ℝ (w i) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) ∧
      0 < intrinsicError (apprModel V g ε) (hilbertObs u) γ ∧
      (∃ (eHat : ℝ) (eHat' eHat'' : Fin 2 → ℝ) (cHat : Fin 2 → Fin 2 → ℝ)
          (σHat : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)),
        IsApprOptSOCPFeasible V g ε u w eHat eHat' eHat'' cHat σHat ∧
        IsLeast {e : ℝ | ∃ e' e'' c σ, IsApprOptSOCPFeasible V g ε u w e e' e'' c σ} eHat ∧
        eHat = intrinsicError (apprModel V g ε) (hilbertObs u) γ ∧
        worstCaseError (apprModel V g ε) (hilbertObs u) γ
            (supAffineFun (fun i ↦ eHat - eHat'' i) cHat) =
          intrinsicError (apprModel V g ε) (hilbertObs u) γ ∧
        worstCaseError (apprModel V g ε) (hilbertObs u) γ
            (supAffineFun (fun i ↦ eHat - eHat'' i) cHat) =
          sInf {e : ℝ | ∃ σ τ,
            IsApprFixedSOCPFeasible V g ε u w (fun i ↦ eHat - eHat'' i) cHat e σ τ}) ∧
      (∃ v : Module.Basis (Fin 1) ℝ V,
        InnerProductSpace.chebyshevCenter
            {f ∈ apprModel V g ε | hilbertObs u f = hilbertObs u g} =
          apprOptRecovery g u (fun ℓ ↦ (v ℓ : EuclideanSpace ℝ (Fin 3))) (hilbertObs u g) ∧
        (∀ f ∈ apprModel V g ε, hilbertObs u f = hilbertObs u g →
          dist f (apprOptRecovery g u (fun ℓ ↦ (v ℓ : EuclideanSpace ℝ (Fin 3)))
            (hilbertObs u g)) ≤ 1) ∧
        BddAbove ((fun f ↦ dist f
          (apprOptRecovery g u (fun ℓ ↦ (v ℓ : EuclideanSpace ℝ (Fin 3)))
            (hilbertObs u f))) '' apprModel V g ε) ∧
        worstCaseError (apprModel V g ε) (hilbertObs u) id
            (apprOptRecovery g u (fun ℓ ↦ (v ℓ : EuclideanSpace ℝ (Fin 3)))) =
          intrinsicError (apprModel V g ε) (hilbertObs u) id ∧
        worstCaseError (apprModel V g ε) (hilbertObs u) γ
            (fun y ↦ ⨆ i : Fin 2, ⟪w i,
              apprOptRecovery g u (fun ℓ ↦ (v ℓ : EuclideanSpace ℝ (Fin 3))) y⟫_ℝ) =
          sInf {e : ℝ | ∃ σ τ, IsApprFixedSOCPFeasible V g ε u w
            (fun i ↦ ⟪w i, g - chebyshevRecovery u
              (fun ℓ ↦ (v ℓ : EuclideanSpace ℝ (Fin 3))) (hilbertObs u g)⟫_ℝ)
            (fun i k ↦ ⟪chebyshevRecovery u
              (fun ℓ ↦ (v ℓ : EuclideanSpace ℝ (Fin 3))) (Pi.single k 1), w i⟫_ℝ) e σ τ}) := by
  intro e V g ε u w γ
  have he_orth : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  have he_inner : ∀ (i j : Fin 3), ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp he_orth
  have he_norm : ∀ i : Fin 3, ‖e i‖ = 1 := he_orth.1
  have he_mem_orth : ∀ i : Fin 3, i ≠ 0 → e i ∈ Vᗮ := fun i hi ↦ by
    rw [V.mem_orthogonal]
    intro x hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨t, rfl⟩ := hx
    rw [inner_smul_left, he_inner 0 i, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi, mul_zero]
  have he1_orth : e 1 ∈ Vᗮ := he_mem_orth 1 (by decide)
  have he2_orth : e 2 ∈ Vᗮ := he_mem_orth 2 (by decide)
  have hg_orth : g ∈ Vᗮ := Vᗮ.smul_mem (1 / 2 : ℝ) he1_orth
  have hg_not_mem : g ∉ V := fun hgV ↦ by
    have h0 : ⟪g, g⟫_ℝ = 0 := (V.mem_orthogonal g).mp hg_orth g hgV
    have hg_norm : ‖g‖ = 1 / 2 := by
      simp [g, norm_smul, he_norm 1]
    rw [real_inner_self_eq_norm_sq, hg_norm] at h0
    norm_num at h0
  have hinfDist_eq : Metric.infDist g (V : Set (EuclideanSpace ℝ (Fin 3))) = 1 / 2 := by
    rw [← V.dist_starProjection_eq_infDist g, dist_eq_norm,
      ← Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr hg_orth]
    simp [g, norm_smul, he_norm 1]
  have hdist_pos : 0 < Metric.infDist g (V : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hinfDist_eq]; norm_num
  have hdist_lt : Metric.infDist g (V : Set (EuclideanSpace ℝ (Fin 3))) < ε := by
    rw [hinfDist_eq]; norm_num [ε]
  have hε : 0 ≤ ε := by norm_num [ε]
  have hu : Orthonormal ℝ u := he_orth.comp Fin.castSucc (Fin.castSucc_injective 2)
  have hdisj : Disjoint V (LinearMap.ker (hilbertObs u)) := by
    rw [Submodule.disjoint_def]
    intro x hx hker
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨t, rfl⟩ := hx
    rw [LinearMap.mem_ker] at hker
    have h0 : hilbertObs u (t • e 0) 0 = 0 := congrFun hker 0
    rw [hilbertObs_apply] at h0
    change ⟪e 0, t • e 0⟫_ℝ = 0 at h0
    rw [inner_smul_right, real_inner_self_eq_norm_sq, he_norm 0, one_pow, mul_one] at h0
    rw [h0, zero_smul]
  have hγ : IsSupLinear γ (fun i ↦ (innerSL ℝ (w i) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) :=
    isSupLinear_iff.mpr fun _ ↦ rfl
  have hw0 : w 0 = e 1 := rfl
  have hw1 : w 1 = e 2 := rfl
  have hwi_orth : ∀ i : Fin 2, w i ∈ Vᗮ := fun i ↦ by
    fin_cases i
    · exact he1_orth
    · exact he2_orth
  have hwi_norm : ∀ i : Fin 2, ‖w i‖ = 1 := fun i ↦ by
    fin_cases i
    · exact he_norm 1
    · exact he_norm 2
  have hγ_abs : ∀ f ∈ apprModel V g ε, |γ f| ≤ 3 / 2 := fun f hf ↦ by
    have hf_proj : ‖Vᗮ.starProjection (f - g)‖ ≤ 1 := mem_apprModel_iff.mp hf
    have hinner_bound : ∀ i : Fin 2, |⟪w i, f⟫_ℝ| ≤ 3 / 2 := fun i ↦ by
      have hdecomp : ⟪w i, f - g⟫_ℝ = ⟪w i, Vᗮ.starProjection (f - g)⟫_ℝ := by
        rw [← Submodule.inner_starProjection_left_eq_right Vᗮ (w i) (f - g),
          Submodule.starProjection_eq_self_iff.mpr (hwi_orth i)]
      have hsub_le : |⟪w i, f - g⟫_ℝ| ≤ 1 := by
        rw [hdecomp]
        calc |⟪w i, Vᗮ.starProjection (f - g)⟫_ℝ|
            ≤ ‖w i‖ * ‖Vᗮ.starProjection (f - g)‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * 1 := mul_le_mul (hwi_norm i).le hf_proj (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hwg_le : |⟪w i, g⟫_ℝ| ≤ 1 / 2 := by
        calc |⟪w i, g⟫_ℝ| ≤ ‖w i‖ * ‖g‖ := abs_real_inner_le_norm _ _
          _ = 1 * (1 / 2) := by rw [hwi_norm i]; simp [g, norm_smul, he_norm 1]
          _ = 1 / 2 := one_mul _
      have hsplit : ⟪w i, f⟫_ℝ = ⟪w i, f - g⟫_ℝ + ⟪w i, g⟫_ℝ := by
        rw [inner_sub_right]; ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (by linarith)
    have hbdd_f : BddAbove (Set.range fun i : Fin 2 ↦ ⟪w i, f⟫_ℝ) :=
      Set.Finite.bddAbove (Set.finite_range _)
    exact abs_le.mpr ⟨(abs_le.mp (hinner_bound 0)).1.trans (le_ciSup hbdd_f 0),
      ciSup_le fun i ↦ (abs_le.mp (hinner_bound i)).2⟩
  have hbdd_eb : BddAbove ((fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      dist (γ p.1) (γ p.2) / 2) '' sameObsPairs (apprModel V g ε) (hilbertObs u)) := by
    refine ⟨3 / 2, ?_⟩
    rintro _ ⟨⟨f', f''⟩, hp, rfl⟩
    obtain ⟨hf', hf'', _⟩ := mem_sameObsPairs_iff.mp hp
    dsimp only; rw [Real.dist_eq]
    linarith [abs_sub (γ f') (γ f''), hγ_abs f' hf', hγ_abs f'' hf'']
  let fPos : EuclideanSpace ℝ (Fin 3) := g + e 2
  let fNeg : EuclideanSpace ℝ (Fin 3) := g - e 2
  have hfPos : fPos ∈ apprModel V g ε := by
    rw [mem_apprModel_iff, show fPos - g = e 2 by simp [fPos],
      Submodule.starProjection_eq_self_iff.mpr he2_orth, he_norm 2]
  have hfNeg : fNeg ∈ apprModel V g ε := by
    rw [mem_apprModel_iff, show fNeg - g = -e 2 by simp [fNeg],
      Submodule.starProjection_eq_self_iff.mpr (Vᗮ.neg_mem he2_orth), norm_neg, he_norm 2]
  have he11 : ⟪e 1, e 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm 1, one_pow]
  have he22 : ⟪e 2, e 2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm 2, one_pow]
  have he12 : ⟪e 1, e 2⟫_ℝ = 0 := he_orth.2 (by decide)
  have he21 : ⟪e 2, e 1⟫_ℝ = 0 := he_orth.2 (by decide)
  have hobs_eq : hilbertObs u fPos = hilbertObs u fNeg := by
    ext k
    rw [hilbertObs_apply, hilbertObs_apply]
    fin_cases k
    · change ⟪e 0, g + e 2⟫_ℝ = ⟪e 0, g - e 2⟫_ℝ
      rw [inner_add_right, inner_sub_right, he_orth.2 (by decide : (0 : Fin 3) ≠ 2), add_zero,
        sub_zero]
    · change ⟪e 1, g + e 2⟫_ℝ = ⟪e 1, g - e 2⟫_ℝ
      rw [inner_add_right, inner_sub_right, he12, add_zero, sub_zero]
  have hbdd_pos : BddAbove (Set.range fun i : Fin 2 ↦ ⟪w i, fPos⟫_ℝ) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hbdd_neg : BddAbove (Set.range fun i : Fin 2 ↦ ⟪w i, fNeg⟫_ℝ) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hwp0 : ⟪w 0, fPos⟫_ℝ = 1 / 2 := by
    rw [hw0, show fPos = (1 / 2 : ℝ) • e 1 + e 2 from rfl, inner_add_right, inner_smul_right,
      he11, he12]; ring
  have hwp1 : ⟪w 1, fPos⟫_ℝ = 1 := by
    rw [hw1, show fPos = (1 / 2 : ℝ) • e 1 + e 2 from rfl, inner_add_right, inner_smul_right,
      he21, he22]; ring
  have hwn0 : ⟪w 0, fNeg⟫_ℝ = 1 / 2 := by
    rw [hw0, show fNeg = (1 / 2 : ℝ) • e 1 - e 2 from rfl, inner_sub_right, inner_smul_right,
      he11, he12]; ring
  have hwn1 : ⟪w 1, fNeg⟫_ℝ = -1 := by
    rw [hw1, show fNeg = (1 / 2 : ℝ) • e 1 - e 2 from rfl, inner_sub_right, inner_smul_right,
      he21, he22]; ring
  have hγPos : γ fPos = 1 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · fin_cases i
      · change ⟪w 0, fPos⟫_ℝ ≤ 1; linarith
      · change ⟪w 1, fPos⟫_ℝ ≤ 1; linarith
    · exact hwp1 ▸ le_ciSup hbdd_pos 1
  have hγNeg : γ fNeg = 1 / 2 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) ?_
    · fin_cases i
      · change ⟪w 0, fNeg⟫_ℝ ≤ 1 / 2; linarith
      · change ⟪w 1, fNeg⟫_ℝ ≤ 1 / 2; linarith
    · exact hwn0 ▸ le_ciSup hbdd_neg 0
  have heb_pos : 0 < intrinsicError (apprModel V g ε) (hilbertObs u) γ := by
    have hle := dist_div_two_le_intrinsicError hbdd_eb hfPos hfNeg hobs_eq
    rw [Real.dist_eq, hγPos, hγNeg] at hle
    norm_num at hle
    linarith
  obtain ⟨h0_mem, ⟨eHat', eHat'', cHat, σHat, hfeas⟩, hmin⟩ :=
    exists_optimal_apprOptSOCP_of_infDist_lt V hdist_lt u w hγ hbdd_eb
  obtain ⟨heq, hbdd_wc, hwc_eq⟩ :=
    optimal_supAffine_of_isLeast_apprOptSOCP V g hε hγ hbdd_eb hfeas hmin
  have hfixed_eq := worstCaseError_apprModel_supAffineFun_eq_sInf V g hε u w hγ
    (fun i ↦ intrinsicError (apprModel V g ε) (hilbertObs u) γ - eHat'' i) cHat hbdd_wc
  have he0_ne : e 0 ≠ 0 := by
    intro h0
    have := he_norm 0
    rw [h0, norm_zero] at this
    norm_num at this
  have hlin : LinearIndependent ℝ (fun _ : Fin 1 ↦ e 0) :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      fin_cases i
      rw [Fin.sum_univ_one, smul_eq_zero] at hc
      exact hc.resolve_right he0_ne
  have hspan_eq : Submodule.span ℝ (Set.range fun _ : Fin 1 ↦ e 0) = V := by
    simp [V, Set.range_const]
  let v : Module.Basis (Fin 1) ℝ V := (Module.Basis.span hlin).map (LinearEquiv.ofEq _ _ hspan_eq)
  have hg_fiber : ∀ f ∈ apprModel V g ε, hilbertObs u f = hilbertObs u g → dist f g ≤ 1 := by
    intro f hf hobs
    have hf_proj : ‖Vᗮ.starProjection (f - g)‖ ≤ 1 := mem_apprModel_iff.mp hf
    have hobs0 : ⟪e 0, f - g⟫_ℝ = 0 := by
      have h0 : hilbertObs u f 0 = hilbertObs u g 0 := congrFun hobs 0
      rw [hilbertObs_apply, hilbertObs_apply] at h0
      change ⟪e 0, f⟫_ℝ = ⟪e 0, g⟫_ℝ at h0
      rw [inner_sub_right, h0, sub_self]
    have hfg_orth : f - g ∈ Vᗮ := by
      rw [V.mem_orthogonal]
      intro x hx
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨t, rfl⟩ := hx
      rw [inner_smul_left, hobs0, mul_zero]
    rw [dist_eq_norm, ← Submodule.starProjection_eq_self_iff.mpr hfg_orth]
    exact hf_proj
  have hcheb_center := apprOptRecovery_eq_chebyshevCenter g hu v hdisj
    ⟨g, self_mem_apprModel V g hε, rfl⟩
  have hcheb_g := isChebyshevCenter_apprOptRecovery g hu v hdisj hg_fiber
  obtain ⟨hbdd_id, hopt_id⟩ := optimal_apprOptRecovery g hε hu v hdisj
  have hplug_eq := worstCaseError_plugIn_apprOptRecovery_eq_sInf g hε hu v hdisj w hγ
  exact ⟨hg_not_mem, hdist_pos, hdist_lt, h0_mem, hu, hdisj, hγ, heb_pos,
    ⟨intrinsicError (apprModel V g ε) (hilbertObs u) γ, eHat', eHat'', cHat, σHat,
      hfeas, hmin, heq, hwc_eq, hfixed_eq⟩,
    ⟨v, hcheb_center, hcheb_g, hbdd_id, hopt_id, hplug_eq⟩⟩

end NonVacuityWitness

end Papers.arxiv_2512_20826

end
