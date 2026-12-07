module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Magueresse, Santiago Badia, "A
   convergence framework for energy minimisation of linear self-adjoint elliptic PDEs in
   nonlinear approximation spaces", arXiv:2508.17687 (v2), https://arxiv.org/abs/2508.17687v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17687.SettingAndAlgorithm

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Degenerate Intended-Domain Joint Model (`arXiv:2508.17687v2`)

Concrete non-degenerate intended-domain model (`nL = 2`, `nNL = 1`, `dim U = 3`) jointly
satisfying all standing and framework assumptions of `arXiv:2508.17687v2` (symmetry and
coercivity of `a`, strict properness `approxSpace ϕ X ≠ Set.univ`, exact solution
`u★ = (1, 0, 1)`, and Assumptions 1, 2, 3, 4b, 4a, and 5): `joint_model_satisfies_assumptions`.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_17687

open Filter Matrix Optimization Set VariationalAnalysis
open scoped InnerProductSpace Topology

/-! ### Private Euclidean and calculus helpers -/
section PrivateHelpers

private lemma norm_sq_eucl1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
private lemma norm_eucl1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eucl1, Real.sqrt_sq_eq_abs]
private lemma norm_sq_eucl3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
private lemma inner_eucl2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]; ring
private lemma inner_eucl3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]; ring
private lemma dual_eucl1_apply_eq (L : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)))
    (v : EuclideanSpace ℝ (Fin 1)) : L v = v 0 * L (EuclideanSpace.single 0 1) := by
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 1) 1 := by ext i; fin_cases i; simp
  conv_lhs => rw [hv, map_smul, smul_eq_mul]
private lemma norm_dual_eucl1 (L : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) :
    ‖L‖ = |L (EuclideanSpace.single 0 1)| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound L (abs_nonneg _) fun v ↦ ?_) ?_
  · rw [dual_eucl1_apply_eq L v, Real.norm_eq_abs, abs_mul, norm_eucl1, mul_comm]
  · calc |L (EuclideanSpace.single 0 1)| = ‖L (EuclideanSpace.single (0 : Fin 1) 1)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖L‖ * ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ := L.le_opNorm _
      _ = ‖L‖ := by rw [norm_eucl1]; simp
private lemma hasFDerivAt_proj_comp {f : ℝ → ℝ} {f' : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : HasDerivAt f f' (x 0)) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0))
      (f' • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
  refine (hf.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    ).congr_fderiv ?_; ext v; simp
private lemma norm_fderiv_proj_comp_sub {f f' : ℝ → ℝ}
    (hf : ∀ x : EuclideanSpace ℝ (Fin 1), HasDerivAt f (f' (x 0)) (x 0))
    (x y : EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0)) x -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0)) y‖ = |f' (x 0) - f' (y 0)| := by
  rw [(hasFDerivAt_proj_comp (hf x)).fderiv, (hasFDerivAt_proj_comp (hf y)).fderiv,
    norm_dual_eucl1]; simp
private lemma isCompact_Icc_eucl1 (a b : ℝ) :
    IsCompact {ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc a b} := by
  have himg : {ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc a b} =
      (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) '' Set.Icc a b := by
    ext ξ; refine ⟨fun hξ ↦ ⟨ξ 0, hξ, by ext i; fin_cases i; simp⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩; simpa using ht
  rw [himg]; exact isCompact_Icc.image (continuous_id.smul continuous_const)
private lemma convex_Icc_eucl1 (a b : ℝ) :
    Convex ℝ {ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc a b} :=
  (convex_Icc a b).linear_preimage (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1))
private lemma nonempty_Icc_eucl1 {a b : ℝ} (hab : a ≤ b) :
    ({ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc a b}).Nonempty :=
  ⟨EuclideanSpace.single 0 a, by simp [hab]⟩
private lemma bestNonlinearSet_eq_zero {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ℓ : StrongDual ℝ U) {nL : ℕ}
    (ϕ : EuclideanSpace ℝ (Fin 1) → Fin nL → U) {X : Set (EuclideanSpace ℝ (Fin 1))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X) (hω : ∀ ξ ∈ X, 0 < gramMinEig ϕ ξ)
    (hmin : ∀ ξ : EuclideanSpace ℝ (Fin 1), reducedEnergy a ℓ ϕ 0 ≤ reducedEnergy a ℓ ϕ ξ)
    (huniq : ∀ ξ ∈ X, reducedEnergy a ℓ ϕ ξ = reducedEnergy a ℓ ϕ 0 → ξ = 0) :
    bestNonlinearSet a ℓ ϕ X = {(0 : EuclideanSpace ℝ (Fin 1))} := by
  have hinf : discreteEnergyInf a ℓ ϕ X = reducedEnergy a ℓ ϕ 0 := by
    rw [discreteEnergyInf_eq_sInf_reducedEnergy ha_symm hα ha_coer ℓ ϕ hω]
    exact le_antisymm (csInf_le ⟨_, by rintro _ ⟨ξ, _, rfl⟩; exact hmin ξ⟩ ⟨0, h0, rfl⟩)
      (le_csInf (Set.Nonempty.image _ ⟨0, h0⟩) (by rintro _ ⟨ξ, _, rfl⟩; exact hmin ξ))
  ext ξ; rw [mem_bestNonlinearSet_iff, mem_singleton_iff, hinf]
  exact ⟨fun ⟨hξ, heq⟩ ↦ huniq ξ hξ heq, by rintro rfl; exact ⟨h0, rfl⟩⟩
private lemma convexOn_Icc_eucl1_of_deriv2_nonneg {a b : ℝ} {f f' f'' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ f'' t) :
    ConvexOn ℝ {ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc a b} (fun ξ ↦ f (ξ 0)) := by
  have hderiv : deriv f = f' := funext fun t ↦ (hf t).deriv
  refine (convexOn_of_deriv2_nonneg' (convex_Icc a b)
    (fun t _ ↦ (hf t).differentiableAt.differentiableWithinAt)
    (by rw [hderiv]; exact fun t _ ↦ (hf' t).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by change 0 ≤ deriv (deriv f) t; rw [hderiv, (hf' t).deriv]; exact hnn t ht
    ).comp_linearMap (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1))
private lemma cos_sin_lip_sq (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 ≤ 2 * (a - b) ^ 2 := by
  have hc : |Real.cos a - Real.cos b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul a b
  have hs : |Real.sin a - Real.sin b| ≤ |a - b| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul a b
  have h1 : (Real.cos a - Real.cos b) ^ 2 ≤ (a - b) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h2 : (Real.sin a - Real.sin b) ^ 2 ≤ (a - b) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2
  linarith

end PrivateHelpers

/-! ### Non-degenerate intended-domain joint model (`nL = 2`, `nNL = 1`, `dim U = 3`) -/
section JointModel

/-- Anisotropic SPD bilinear form `a(u, v) = u 0 * v 0 + 2 * u 1 * v 1 + 3 * u 2 * v 2`. -/
def jointModelBilin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) +
    (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1) +
    (3 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 2)
/-- Definitional unfolding of `jointModelBilin`. -/
theorem jointModelBilin_def :
    jointModelBilin = (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) +
      (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 1) +
      (3 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 2) := by
  rfl
/-- Pointwise evaluation `jointModelBilin u v = u 0 * v 0 + 2 * u 1 * v 1 + 3 * u 2 * v 2`. -/
@[simp, grind =] theorem jointModelBilin_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    jointModelBilin u v = u 0 * v 0 + 2 * u 1 * v 1 + 3 * u 2 * v 2 := by
  rw [jointModelBilin_def]; simp; ring
/-- Nonzero load functional `ℓ(v) = v 0 + 3 * v 2` on `EuclideanSpace ℝ (Fin 3)`. -/
def jointModelLoad : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
  EuclideanSpace.proj (𝕜 := ℝ) 0 + (3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 2
/-- Definitional unfolding of `jointModelLoad`. -/
theorem jointModelLoad_def :
    jointModelLoad = EuclideanSpace.proj (𝕜 := ℝ) 0 + (3 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 2 := by
  rfl
/-- Pointwise evaluation `jointModelLoad v = v 0 + 3 * v 2`. -/
@[simp, grind =] theorem jointModelLoad_apply (v : EuclideanSpace ℝ (Fin 3)) :
    jointModelLoad v = v 0 + 3 * v 2 := by rw [jointModelLoad_def]; simp
/-- Nonlinear parameter domain `X = {ξ ∈ ℝ^1 : ξ 0 ∈ [-1/4, 1/4]}` for the joint model. -/
def jointModelParamSet : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)}
/-- Definitional unfolding of `jointModelParamSet`. -/
theorem jointModelParamSet_def :
    jointModelParamSet = {ξ : EuclideanSpace ℝ (Fin 1) | ξ 0 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)} := by
  rfl
/-- Membership characterization for `jointModelParamSet`. -/
@[simp, grind =] theorem mem_jointModelParamSet_iff {ξ : EuclideanSpace ℝ (Fin 1)} :
    ξ ∈ jointModelParamSet ↔ ξ 0 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by rfl
/-- Curved orthonormal basis `ϕ(ξ) = ((cos (ξ 0), sin (ξ 0), 0), (0, 0, 1))`. -/
def jointModelBasis (ξ : EuclideanSpace ℝ (Fin 1)) : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![Real.cos (ξ 0), Real.sin (ξ 0), 0], WithLp.toLp 2 ![0, 0, 1]]
/-- Definitional unfolding of `jointModelBasis`. -/
theorem jointModelBasis_def (ξ : EuclideanSpace ℝ (Fin 1)) : jointModelBasis ξ =
    ![WithLp.toLp 2 ![Real.cos (ξ 0), Real.sin (ξ 0), 0], WithLp.toLp 2 ![0, 0, 1]] := by rfl
/-- Evaluation of the curved zeroth basis vector `jointModelBasis ξ 0`. -/
@[simp, grind =] theorem jointModelBasis_apply_zero (ξ : EuclideanSpace ℝ (Fin 1)) :
    jointModelBasis ξ 0 = WithLp.toLp 2 ![Real.cos (ξ 0), Real.sin (ξ 0), 0] := by rfl
/-- Evaluation of the constant first basis vector `jointModelBasis ξ 1`. -/
@[simp, grind =] theorem jointModelBasis_apply_one (ξ : EuclideanSpace ℝ (Fin 1)) :
    jointModelBasis ξ 1 = WithLp.toLp 2 ![0, 0, 1] := by rfl
/-- Symmetry of `jointModelBilin`. -/
theorem jointModelBilin_symm (u v : EuclideanSpace ℝ (Fin 3)) :
    jointModelBilin u v = jointModelBilin v u := by simp only [jointModelBilin_apply]; ring
/-- Coercivity (`α = 1`) of `jointModelBilin`. -/
theorem jointModelBilin_coercive (u : EuclideanSpace ℝ (Fin 3)) :
    (1 : ℝ) * ‖u‖ ^ 2 ≤ jointModelBilin u u := by
  rw [norm_sq_eucl3, jointModelBilin_apply]; nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma jointModel_gramMinEig_ge_one (ξ : EuclideanSpace ℝ (Fin 1)) :
    (1 : ℝ) ≤ gramMinEig jointModelBasis ξ := by
  have hgram : gramMatrix jointModelBasis ξ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> (rw [gramMatrix_apply, inner_eucl3]; simp)
    linarith [Real.cos_sq_add_sin_sq (ξ 0)]
  rw [gramMinEig_def]; refine (Matrix.isSymm_gramMass LinearMap.id (jointModelBasis ξ)
    ).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
  rw [← gramMatrix_def, hgram, one_mulVec, one_mul]
private lemma hasFDerivAt_jointModelBasis_zero (ξ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun η ↦ jointModelBasis η 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        ((-Real.sin (ξ 0)) • EuclideanSpace.single (0 : Fin 3) 1 +
          Real.cos (ξ 0) • EuclideanSpace.single (1 : Fin 3) 1)) ξ := by
  rw [show (fun η ↦ jointModelBasis η 0) = fun η ↦ Real.cos (η 0) • EuclideanSpace.single
      (0 : Fin 3) 1 + Real.sin (η 0) • EuclideanSpace.single (1 : Fin 3) 1 from
    funext fun η ↦ by ext i; fin_cases i <;> simp]
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := ξ)
  refine (((Real.hasDerivAt_cos (ξ 0)).comp_hasFDerivAt ξ hp).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) |>.add
    (((Real.hasDerivAt_sin (ξ 0)).comp_hasFDerivAt ξ hp).smul_const
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).congr_fderiv ?_
  ext dξ i; fin_cases i <;> simp [mul_comm]
private lemma discreteEnergy_jointModel_eq (w : EuclideanSpace ℝ (Fin 2))
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    discreteEnergy jointModelBilin jointModelLoad jointModelBasis w ξ = (1 / 2 : ℝ) * w 0 ^ 2 *
      (1 + Real.sin (ξ 0) ^ 2) + (3 / 2 : ℝ) * w 1 ^ 2 - w 0 * Real.cos (ξ 0) - 3 * w 1 := by
  have hr : realisation jointModelBasis w ξ =
      WithLp.toLp 2 ![w 0 * Real.cos (ξ 0), w 0 * Real.sin (ξ 0), w 1] := by
    ext i; rw [realisation_def, Fin.sum_univ_two]; fin_cases i <;> simp
  rw [discreteEnergy_def, ContinuousLinearMap.dirichletEnergy_def, hr, jointModelBilin_apply,
    jointModelLoad_apply]; simp
  linear_combination (1 / 2 : ℝ) * w 0 ^ 2 * Real.cos_sq_add_sin_sq (ξ 0)
private lemma reducedEnergy_jointModel_eq (ξ : EuclideanSpace ℝ (Fin 1)) :
    reducedEnergy jointModelBilin jointModelLoad jointModelBasis ξ =
      -1 - (1 + Real.sin (ξ 0) ^ 2)⁻¹ := by
  have hω_pos := lt_of_lt_of_le zero_lt_one (jointModel_gramMinEig_ge_one ξ)
  let w₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![Real.cos (ξ 0) / (1 + Real.sin (ξ 0) ^ 2), 1]
  have hden : 1 + Real.sin (ξ 0) ^ 2 ≠ 0 := by positivity
  have hsol : stiffnessCLM jointModelBilin jointModelBasis ξ w₀ =
      loadVec jointModelLoad jointModelBasis ξ := by
    ext i; rw [stiffnessCLM_apply_coord, loadVec_apply, realisation_def, Fin.sum_univ_two]
    fin_cases i <;> dsimp only [w₀]
    · simp; field_simp [hden]; linear_combination Real.cos (ξ 0) * Real.cos_sq_add_sin_sq (ξ 0)
    · simp
  rw [reducedEnergy_eq_neg_half_inner jointModelBilin_symm zero_lt_one jointModelBilin_coercive
    hω_pos, ← eq_bestLinearParams_of_stiffnessCLM_eq_loadVec jointModelBilin_symm zero_lt_one
    jointModelBilin_coercive hω_pos hsol, inner_eucl2]; dsimp only [w₀]; simp
  have hsq := Real.cos_sq_add_sin_sq (ξ 0); field_simp [hden]; linarith
private lemma jointModel_bestNonlinearSet_eq :
    bestNonlinearSet jointModelBilin jointModelLoad jointModelBasis jointModelParamSet =
      {(0 : EuclideanSpace ℝ (Fin 1))} := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ jointModelParamSet := by simp; norm_num
  refine bestNonlinearSet_eq_zero jointModelBilin_symm zero_lt_one jointModelBilin_coercive
    jointModelLoad jointModelBasis h0_mem (fun ξ _ ↦ lt_of_lt_of_le zero_lt_one
      (jointModel_gramMinEig_ge_one ξ)) (fun ξ ↦ ?_) (fun ξ hξ heq ↦ ?_)
  · rw [reducedEnergy_jointModel_eq, reducedEnergy_jointModel_eq]; simp
    linarith [inv_le_one_of_one_le₀ (by linarith [sq_nonneg (Real.sin (ξ 0))] :
      1 ≤ 1 + Real.sin (ξ 0) ^ 2)]
  · have hsin : Real.sin (ξ 0) = 0 := by
      rw [reducedEnergy_jointModel_eq, reducedEnergy_jointModel_eq] at heq; simpa using heq
    have hpi := Real.two_le_pi
    have hξ0 := Real.strictMonoOn_sin.injOn
      (show ξ 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
      (show (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, by linarith⟩)
      (by simp [hsin])
    ext i; fin_cases i; exact hξ0

/-- Non-degenerate intended-domain joint model (`nL = 2`, `nNL = 1`, `dim U = 3`) verifying
symmetry and coercivity (`α = 1`) of `a`, strict properness `approxSpace ϕ X ≠ Set.univ`, exact
solution `u★ = (1, 0, 1)`, and all of Assumptions 1, 2, 3, 4b, 4a, and 5 (with directional
convexity of `K^red` on `bregmanBasin ... (1 / 32) = X`). -/
theorem joint_model_satisfies_assumptions :
    let a := jointModelBilin
    let ℓ := jointModelLoad
    let X := jointModelParamSet
    let ϕ := jointModelBasis
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    (∀ u v : EuclideanSpace ℝ (Fin 3), a u v = a v u) ∧
    (∀ u : EuclideanSpace ℝ (Fin 3), (1 : ℝ) * ‖u‖ ^ 2 ≤ a u u) ∧
    exactSolution zero_lt_one jointModelBilin_coercive ℓ = WithLp.toLp 2 ![1, 0, 1] ∧
    approxSpace ϕ X ≠ Set.univ ∧ (∀ ξ ∈ X, (1 : ℝ) ≤ gramMinEig ϕ ξ) ∧
    (IsCompact X ∧ Convex ℝ X ∧ X.Nonempty) ∧
    ((∀ ξ ∈ X, basisNorm (ϕ ξ) ≤ Real.sqrt 2) ∧
      ∀ ξ ∈ X, ∀ η ∈ X, basisNorm (fun k ↦ ϕ ξ k - ϕ η k) ≤ Real.sqrt 2 * ‖ξ - η‖) ∧
    ((∀ ξ ∈ X, ∀ k : Fin 2, DifferentiableAt ℝ (fun η ↦ ϕ η k) ξ) ∧
      (∀ ξ ∈ X, basisMatrixNorm (basisPartial ϕ ξ) ≤ 1) ∧ ∀ ξ ∈ X, ∀ η ∈ X,
        basisMatrixNorm (fun i k ↦ basisPartial ϕ ξ i k - basisPartial ϕ η i k) ≤
          Real.sqrt 2 * ‖ξ - η‖) ∧
    (∀ w : EuclideanSpace ℝ (Fin 2),
      (∀ ξ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ξ) ∧
      ∃ L > (0 : ℝ), ∀ ξ ∈ X, ∀ η ∈ X,
        ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ - fderiv ℝ (discreteEnergy a ℓ ϕ w) η‖ ≤
          L * ‖ξ - η‖) ∧ StrongConvexOn X 1 ψ ∧
    ((0 : EuclideanSpace ℝ (Fin 1)) ∈ bestNonlinearSet a ℓ ϕ X ∧
      IsDirectionallyConvexOn a ℓ ϕ X ψ (bregmanBasin a ℓ ϕ X ψ (1 / 32)) ∧
      bregmanBasin a ℓ ϕ X ψ (1 / 32) = X) := by
  dsimp only
  have huStar : exactSolution zero_lt_one jointModelBilin_coercive jointModelLoad =
      WithLp.toLp 2 ![1, 0, 1] :=
    (eq_exactSolution zero_lt_one jointModelBilin_coercive fun v ↦ by simp).symm
  have hproper : approxSpace jointModelBasis jointModelParamSet ≠ Set.univ := by
    intro huniv
    have hmem : WithLp.toLp 2 ![0, 1, 0] ∈ approxSpace jointModelBasis jointModelParamSet :=
      huniv.symm ▸ mem_univ _
    rw [mem_approxSpace_iff] at hmem; rcases hmem with ⟨w, ξ, hξ, hw⟩
    have h0 : w 0 * Real.cos (ξ 0) = 0 := by
      simpa [realisation_def, Fin.sum_univ_two] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hw
    have h1 : w 0 * Real.sin (ξ 0) = 1 := by
      simpa [realisation_def, Fin.sum_univ_two] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hw
    have hpi := Real.two_le_pi
    have hcos := Real.cos_pos_of_mem_Ioo (x := ξ 0) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    rw [(mul_eq_zero.mp h0).resolve_right hcos.ne', zero_mul] at h1
    exact one_ne_zero h1.symm
  have hX_conv := convex_Icc_eucl1 (-1 / 4 : ℝ) (1 / 4)
  have hA3_lip : ∀ ξ ∈ jointModelParamSet, ∀ η ∈ jointModelParamSet,
      basisNorm (fun k ↦ jointModelBasis ξ k - jointModelBasis η k) ≤ Real.sqrt 2 * ‖ξ - η‖ :=
    fun ξ _ η _ ↦ by
      have hsub0 : ‖jointModelBasis ξ 0 - jointModelBasis η 0‖ ^ 2 =
          (Real.cos (ξ 0) - Real.cos (η 0)) ^ 2 + (Real.sin (ξ 0) - Real.sin (η 0)) ^ 2 := by
        rw [norm_sq_eucl3]; simp
      rw [basisNorm_def, Fin.sum_univ_two, show jointModelBasis ξ 1 - jointModelBasis η 1 = 0 from
          sub_self _, norm_zero, zero_pow two_ne_zero, add_zero, hsub0,
        ← Real.sqrt_sq (norm_nonneg (ξ - η)), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt <| by rw [norm_sq_eucl1]; exact cos_sin_lip_sq (ξ 0) (η 0)
  have hbp0 : ∀ ξ : EuclideanSpace ℝ (Fin 1), basisPartial jointModelBasis ξ 0 0 =
      (-Real.sin (ξ 0)) • EuclideanSpace.single (0 : Fin 3) 1 +
        Real.cos (ξ 0) • EuclideanSpace.single (1 : Fin 3) 1 := fun ξ ↦ by
    rw [basisPartial_def, (hasFDerivAt_jointModelBasis_zero ξ).fderiv]; simp
  have hbp1 : ∀ ξ : EuclideanSpace ℝ (Fin 1), basisPartial jointModelBasis ξ 0 1 = 0 := fun ξ ↦ by
    rw [basisPartial_def, show (fun η ↦ jointModelBasis η 1) =
      fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from
      funext fun η ↦ by ext i; fin_cases i <;> simp]; simp
  have hA4b_lip : ∀ ξ ∈ jointModelParamSet, ∀ η ∈ jointModelParamSet,
      basisMatrixNorm (fun i k ↦ basisPartial jointModelBasis ξ i k -
        basisPartial jointModelBasis η i k) ≤ Real.sqrt 2 * ‖ξ - η‖ := fun ξ _ η _ ↦ by
    have hsub0 : ‖basisPartial jointModelBasis ξ 0 0 - basisPartial jointModelBasis η 0 0‖ ^ 2 =
        (-Real.sin (ξ 0) - -Real.sin (η 0)) ^ 2 + (Real.cos (ξ 0) - Real.cos (η 0)) ^ 2 := by
      rw [hbp0, hbp0, norm_sq_eucl3]; simp
    rw [basisMatrixNorm_def, Fin.sum_univ_one, Fin.sum_univ_two, hbp1, hbp1, sub_self, norm_zero,
      zero_pow two_ne_zero, add_zero, hsub0, ← Real.sqrt_sq (norm_nonneg (ξ - η)),
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt <| by
      rw [norm_sq_eucl1, PiLp.sub_apply]; linarith [cos_sin_lip_sq (ξ 0) (η 0)]
  have hA4a : ∀ w : EuclideanSpace ℝ (Fin 2),
      (∀ ξ ∈ jointModelParamSet, DifferentiableAt ℝ
        (discreteEnergy jointModelBilin jointModelLoad jointModelBasis w) ξ) ∧
      ∃ L > (0 : ℝ), ∀ ξ ∈ jointModelParamSet, ∀ η ∈ jointModelParamSet,
        ‖fderiv ℝ (discreteEnergy jointModelBilin jointModelLoad jointModelBasis w) ξ -
          fderiv ℝ (discreteEnergy jointModelBilin jointModelLoad jointModelBasis w) η‖ ≤
            L * ‖ξ - η‖ := fun w ↦ by
    let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * w 0 ^ 2 * (1 + Real.sin t ^ 2) +
      (3 / 2 : ℝ) * w 1 ^ 2 - w 0 * Real.cos t - 3 * w 1
    let g' : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * w 0 ^ 2 * Real.sin (2 * t) + w 0 * Real.sin t
    have hK_eq : discreteEnergy jointModelBilin jointModelLoad jointModelBasis w =
        fun η ↦ g (η 0) := funext (discreteEnergy_jointModel_eq w)
    have hg : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      have hs2 : HasDerivAt (fun s ↦ 1 + Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t := by
        simpa using ((Real.hasDerivAt_sin t).pow 2).const_add 1
      refine ((((hs2.const_mul ((1 / 2 : ℝ) * w 0 ^ 2)).add_const
          ((3 / 2 : ℝ) * w 1 ^ 2)).fun_sub ((Real.hasDerivAt_cos t).const_mul (w 0))).sub_const
          (3 * w 1)).congr_deriv (by dsimp only [g']; rw [Real.sin_two_mul]; ring)
    refine ⟨fun ξ _ ↦ hK_eq ▸ (hasFDerivAt_proj_comp (hg (ξ 0))).differentiableAt,
      w 0 ^ 2 + |w 0| + 1, by positivity, fun ξ _ η _ ↦ ?_⟩
    rw [hK_eq, norm_fderiv_proj_comp_sub (fun z ↦ hg (z 0)) ξ η, norm_eucl1, PiLp.sub_apply]
    have hs1 : |Real.sin (2 * ξ 0) - Real.sin (2 * η 0)| ≤ 2 * |ξ 0 - η 0| := by
      simpa [Real.dist_eq, show 2 * ξ 0 - 2 * η 0 = 2 * (ξ 0 - η 0) by ring, abs_mul] using
        Real.lipschitzWith_sin.dist_le_mul (2 * ξ 0) (2 * η 0)
    have hs2 : |Real.sin (ξ 0) - Real.sin (η 0)| ≤ |ξ 0 - η 0| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (ξ 0) (η 0)
    calc |g' (ξ 0) - g' (η 0)|
        = |(1 / 2 : ℝ) * w 0 ^ 2 * (Real.sin (2 * ξ 0) - Real.sin (2 * η 0)) +
            w 0 * (Real.sin (ξ 0) - Real.sin (η 0))| := by congr 1; dsimp only [g']; ring
      _ ≤ (1 / 2 : ℝ) * w 0 ^ 2 * |Real.sin (2 * ξ 0) - Real.sin (2 * η 0)| +
            |w 0| * |Real.sin (ξ 0) - Real.sin (η 0)| := (abs_add_le _ _).trans_eq <| by
          rw [abs_mul ((1 / 2 : ℝ) * w 0 ^ 2), abs_mul (w 0),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * w 0 ^ 2)]
      _ ≤ (1 / 2 : ℝ) * w 0 ^ 2 * (2 * |ξ 0 - η 0|) + |w 0| * |ξ 0 - η 0| := by gcongr
      _ ≤ (w 0 ^ 2 + |w 0| + 1) * |ξ 0 - η 0| := by nlinarith [abs_nonneg (ξ 0 - η 0)]
  have hbest_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈
      bestNonlinearSet jointModelBilin jointModelLoad jointModelBasis jointModelParamSet := by
    rw [jointModel_bestNonlinearSet_eq]; rfl
  have hbasin : bregmanBasin jointModelBilin jointModelLoad jointModelBasis jointModelParamSet
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (1 / 32) =
      jointModelParamSet := by
    ext ξ; rw [mem_bregmanBasin_iff, bregmanDistBest_def, jointModel_bestNonlinearSet_eq,
      Set.image_singleton, csInf_singleton, bregmanDivergence_half_norm_sq, zero_sub, norm_neg,
      norm_sq_eucl1]
    exact ⟨fun h ↦ h.1, fun hξ ↦ ⟨hξ, by nlinarith [hξ.1, hξ.2]⟩⟩
  have hconv_red : ConvexOn ℝ jointModelParamSet
      (reducedEnergy jointModelBilin jointModelLoad jointModelBasis) := by
    let f : ℝ → ℝ := fun t ↦ -1 - (1 + Real.sin t ^ 2)⁻¹
    let f' : ℝ → ℝ := fun t ↦ Real.sin (2 * t) * ((1 + Real.sin t ^ 2) ^ 2)⁻¹
    let f'' : ℝ → ℝ := fun t ↦ (2 * Real.cos (2 * t) * (1 + Real.sin t ^ 2) -
      2 * Real.sin (2 * t) ^ 2) * ((1 + Real.sin t ^ 2) ^ 3)⁻¹
    have hf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
      have hden_ne : 1 + Real.sin t ^ 2 ≠ 0 := by positivity
      refine ((((by simpa using ((Real.hasDerivAt_sin t).pow 2).const_add 1 :
          HasDerivAt (fun s ↦ 1 + Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t).inv
          hden_ne).const_sub (-1 : ℝ))).congr_deriv
        (by dsimp only [f']; rw [Real.sin_two_mul]; field_simp [hden_ne])
    have hf' : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t ↦ by
      have hden1 : 1 + Real.sin t ^ 2 ≠ 0 := by positivity
      have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have hnum : HasDerivAt (fun s ↦ Real.sin (2 * s)) (2 * Real.cos (2 * t)) t :=
        ((Real.hasDerivAt_sin (2 * t)).comp t h2s).congr_deriv (by ring)
      have hbase : HasDerivAt (fun s ↦ 1 + Real.sin s ^ 2) (Real.sin (2 * t)) t := by
        simpa [Real.sin_two_mul, mul_assoc] using ((Real.hasDerivAt_sin t).pow 2).const_add 1
      refine (hnum.div (hbase.fun_pow 2) (pow_ne_zero 2 hden1)).congr_deriv
        (by dsimp only [f'']; field_simp [hden1]; ring)
    rw [show reducedEnergy jointModelBilin jointModelLoad jointModelBasis = fun ξ ↦ f (ξ 0) from
      funext reducedEnergy_jointModel_eq]
    refine convexOn_Icc_eucl1_of_deriv2_nonneg hf hf' fun t ht ↦ mul_nonneg ?_
      (inv_nonneg.mpr (pow_nonneg (by positivity) 3))
    have ha : |Real.sin t| ≤ 1 / 4 :=
      (Real.abs_sin_le_abs).trans (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    have hs_le : Real.sin t ^ 2 ≤ 1 / 16 := by
      nlinarith [sq_abs (Real.sin t), abs_nonneg (Real.sin t)]
    have hcos2 : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith [Real.cos_sq_add_sin_sq t]
    rw [Real.cos_two_mul, Real.sin_two_mul, show (2 * Real.sin t * Real.cos t) ^ 2 =
      4 * Real.sin t ^ 2 * Real.cos t ^ 2 by ring, hcos2]; nlinarith [sq_nonneg (Real.sin t)]
  refine ⟨jointModelBilin_symm, jointModelBilin_coercive, huStar, hproper,
    fun ξ _ ↦ jointModel_gramMinEig_ge_one ξ,
    ⟨isCompact_Icc_eucl1 (-1 / 4 : ℝ) (1 / 4), hX_conv, nonempty_Icc_eucl1 (by norm_num)⟩,
    ⟨fun ξ _ ↦ by
        rw [basisNorm_def, Fin.sum_univ_two, norm_sq_eucl3, norm_sq_eucl3]; simp; norm_num,
      hA3_lip⟩,
    ⟨fun ξ _ k ↦ by
        fin_cases k
        · exact (hasFDerivAt_jointModelBasis_zero ξ).differentiableAt
        · exact (hasFDerivAt_const (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ξ
            ).differentiableAt,
      fun ξ _ ↦ by
        rw [basisMatrixNorm_def, Fin.sum_univ_one, Fin.sum_univ_two, hbp0, hbp1, norm_zero,
          zero_pow two_ne_zero, add_zero, norm_sq_eucl3]; simp [Real.sin_sq_add_cos_sq],
      hA4b_lip⟩, hA4a, Optimization.strongConvexOn_half_norm_sq hX_conv, hbest_mem, ?_, hbasin⟩
  rw [isDirectionallyConvexOn_iff, hbasin]; intro ξ hξ
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ jointModelParamSet := by simp; norm_num
  refine ⟨0, mem_bregmanProjBest_iff.mpr ⟨hbest_mem, by
    rw [bregmanDistBest_def, jointModel_bestNonlinearSet_eq, Set.image_singleton, csInf_singleton]⟩,
    hconv_red.subset (hX_conv.segment_subset hξ h0_mem) (convex_segment ξ 0)⟩

end JointModel

end Papers.arxiv_2508_17687
