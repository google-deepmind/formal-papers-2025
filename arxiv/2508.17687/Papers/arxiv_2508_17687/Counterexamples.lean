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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2508_17687.SettingAndAlgorithm

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Literal-Statement Counterexamples for Notes 1–3 (`arXiv:2508.17687v2`)

Explicit counterexamples for the literal-statement adjustments in Notes 1, 2, and 3 of
`Papers/arxiv_2508_17687/README.md`:
`counterexample_literal_local_convergence` and
`counterexample_literal_local_convergence_weighted_mean` (Note 1),
`counterexample_literal_surrogate` and `counterexample_literal_surrogate_small_modulus` (Note 2),
and `counterexample_literal_global_convergence` (Note 3).
-/

public section
noncomputable section
namespace Papers.arxiv_2508_17687

open Filter Matrix Optimization Set VariationalAnalysis
open scoped InnerProductSpace Topology

/-! ### Private Euclidean and `Fin 1` matrix helpers -/
section PrivateHelpers

private lemma norm_sq_eucl1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
private lemma norm_eucl1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_sq_eucl1, Real.sqrt_sq_eq_abs]
private lemma norm_sq_eucl2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private lemma innerSL_symm_eucl1 (u v : EuclideanSpace ℝ (Fin 1)) :
    (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) u v =
      (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) v u :=
  real_inner_comm v u
private lemma innerSL_coercive_eucl1 (u : EuclideanSpace ℝ (Fin 1)) : (1 : ℝ) * ‖u‖ ^ 2 ≤
    (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) u u := by
  change (1 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, u⟫_ℝ; rw [real_inner_self_eq_norm_sq, one_mul]
private lemma innerSL_symm_eucl2 (u v : EuclideanSpace ℝ (Fin 2)) :
    (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) u v =
      (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v u :=
  real_inner_comm v u
private lemma innerSL_coercive_eucl2 (u : EuclideanSpace ℝ (Fin 2)) : (1 : ℝ) * ‖u‖ ^ 2 ≤
    (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) u u := by
  change (1 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, u⟫_ℝ; rw [real_inner_self_eq_norm_sq, one_mul]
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
private lemma toDual_symm_proj0 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) = EuclideanSpace.single (0 : Fin 1) 1 := by
  rw [LinearIsometryEquiv.symm_apply_eq]; ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.proj_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]; simp
private lemma hasFDerivAt_proj_comp {f : ℝ → ℝ} {f' : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hf : HasDerivAt f f' (x 0)) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0))
      (f' • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
  refine (hf.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    ).congr_fderiv ?_; ext v; simp
private lemma quad_proj0_hasFDerivAt (a b c : ℝ) (ζ : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * z 0 ^ 2 + b * z 0 + c)
      ((2 * a * ζ 0 + b) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ζ :=
  hasFDerivAt_proj_comp ((((((hasDerivAt_id (ζ 0)).pow 2).const_mul a).fun_add
    ((hasDerivAt_id (ζ 0)).const_mul b)).add_const c).congr_deriv (by dsimp only [id]; ring))
private lemma quad_proj0_lip (a b c : ℝ) (ζ₁ ζ₂ : EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * z 0 ^ 2 + b * z 0 + c) ζ₁ -
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ a * z 0 ^ 2 + b * z 0 + c) ζ₂‖ =
      |2 * a| * ‖ζ₁ - ζ₂‖ := by
  rw [(quad_proj0_hasFDerivAt a b c ζ₁).fderiv, (quad_proj0_hasFDerivAt a b c ζ₂).fderiv,
    ← sub_smul, norm_smul, Real.norm_eq_abs, norm_dual_eucl1]
  simp [norm_eucl1, show 2 * a * ζ₁ 0 + b - (2 * a * ζ₂ 0 + b) = 2 * a * (ζ₁ 0 - ζ₂ 0) by ring,
    abs_mul]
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
private lemma gramMinEig_fin1 {U XAmb : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ϕ : XAmb → Fin 1 → U) (ξ : XAmb) : gramMinEig ϕ ξ = ‖ϕ ξ 0‖ ^ 2 := by
  have hM := Matrix.isSymm_gramMass LinearMap.id (ϕ ξ)
  have hray : ∀ c : Fin 1 → ℝ, dotProduct c (gramMatrix ϕ ξ *ᵥ c) =
      (gramMatrix ϕ ξ) 0 0 * dotProduct c c := fun c ↦ by simp [dotProduct, mulVec]; ring
  rw [gramMinEig_def, le_antisymm (hM.minEigenvalue_le_maxEigenvalue.trans <|
      hM.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by rw [← gramMatrix_def, hray])
    (hM.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by rw [← gramMatrix_def, hray]),
    gramMatrix_apply, real_inner_self_eq_norm_sq]
private lemma stiffnessMaxEig_fin1 {U XAmb : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U →L[ℝ] U →L[ℝ] ℝ} (ha_symm : ∀ x y : U, a x y = a y x)
    (ϕ : XAmb → Fin 1 → U) (ξ : XAmb) : stiffnessMaxEig a ϕ ξ = a (ϕ ξ 0) (ϕ ξ 0) := by
  have hM := isSymm_stiffnessMatrix ha_symm ϕ ξ
  have hray : ∀ c : Fin 1 → ℝ, dotProduct c (stiffnessMatrix a ϕ ξ *ᵥ c) =
      (stiffnessMatrix a ϕ ξ) 0 0 * dotProduct c c := fun c ↦ by simp [dotProduct, mulVec]; ring
  rw [stiffnessMaxEig_eq ha_symm, le_antisymm (hM.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦
      by rw [hray]) ((hM.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by rw [hray]).trans
      hM.minEigenvalue_le_maxEigenvalue), stiffnessMatrix_apply]
private lemma stiffnessMaxEig_innerSL_fin1
    (ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2))
    (ξ : EuclideanSpace ℝ (Fin 1)) : stiffnessMaxEig (innerSL ℝ) ϕ ξ = ‖ϕ ξ 0‖ ^ 2 := by
  rw [stiffnessMaxEig_fin1 innerSL_symm_eucl2]; change ⟪ϕ ξ 0, ϕ ξ 0⟫_ℝ = _
  exact real_inner_self_eq_norm_sq _
private lemma bestLinearParams_fin1 {U XAmb : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (ℓ : StrongDual ℝ U) {ϕ : XAmb → Fin 1 → U}
    {ξ : XAmb} (hω : 0 < gramMinEig ϕ ξ) :
    bestLinearParams a ℓ ϕ ξ = WithLp.toLp 2 ![ℓ (ϕ ξ 0) / a (ϕ ξ 0) (ϕ ξ 0)] := by
  have ha_pos := lt_of_lt_of_le (mul_pos hα (gramMinEig_fin1 ϕ ξ ▸ hω)) (ha_coer (ϕ ξ 0))
  refine (eq_bestLinearParams_of_stiffnessCLM_eq_loadVec ha_symm hα ha_coer hω ?_).symm
  ext i; fin_cases i; simp only [stiffnessCLM_apply_coord, loadVec_apply, realisation_def,
    Fin.sum_univ_one, Matrix.cons_val_zero, map_smul, smul_apply, smul_eq_mul]
  exact div_mul_cancel₀ _ ha_pos.ne'
private lemma bestLinearParams_innerSL_fin1 (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
    {ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2)}
    {ξ : EuclideanSpace ℝ (Fin 1)} (hω : 0 < gramMinEig ϕ ξ) :
    bestLinearParams (innerSL ℝ) ℓ ϕ ξ = WithLp.toLp 2 ![ℓ (ϕ ξ 0) / ‖ϕ ξ 0‖ ^ 2] := by
  rw [bestLinearParams_fin1 innerSL_symm_eucl2 zero_lt_one innerSL_coercive_eucl2 ℓ hω]
  change WithLp.toLp 2 ![ℓ (ϕ ξ 0) / ⟪ϕ ξ 0, ϕ ξ 0⟫_ℝ] = _; rw [real_inner_self_eq_norm_sq]
private lemma norm_fderiv_discreteEnergy_innerSL_fin1 (ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
    (ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2)) (w₀ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ (fun v ↦ discreteEnergy (innerSL ℝ) ℓ ϕ v ξ) (WithLp.toLp 2 ![w₀])‖ =
      |ℓ (ϕ ξ 0) - w₀ * ‖ϕ ξ 0‖ ^ 2| := by
  rw [norm_fderiv_discreteEnergy_linear innerSL_symm_eucl2, linearResidual_def, norm_eucl1,
    PiLp.sub_apply, loadVec_apply, stiffnessCLM_apply_coord, realisation_def, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, map_smul, smul_apply, smul_eq_mul]
  change |ℓ (ϕ ξ 0) - w₀ * ⟪ϕ ξ 0, ϕ ξ 0⟫_ℝ| = _; rw [real_inner_self_eq_norm_sq]
private lemma basisNorm_fin1 {U : Type*} [SeminormedAddCommGroup U] (φ : Fin 1 → U) :
    basisNorm φ = ‖φ 0‖ := by rw [basisNorm_def, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
private lemma basisMatrixNorm_fin1 {U : Type*} [SeminormedAddCommGroup U] (M : Fin 1 → Fin 1 → U) :
    basisMatrixNorm M = ‖M 0 0‖ := by
  rw [basisMatrixNorm_def, Fin.sum_univ_one, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
private lemma discreteEnergy_innerSL_fin1 {U XAmb : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin 1 → U) (w₀ : ℝ) (ξ : XAmb) :
    discreteEnergy (innerSL ℝ : U →L[ℝ] U →L[ℝ] ℝ) ℓ ϕ (WithLp.toLp 2 ![w₀]) ξ =
      (1 / 2 : ℝ) * w₀ ^ 2 * ‖ϕ ξ 0‖ ^ 2 - w₀ * ℓ (ϕ ξ 0) := by
  rw [discreteEnergy_def, ContinuousLinearMap.dirichletEnergy_def, realisation_def,
    Fin.sum_univ_one]; simp only [Matrix.cons_val_zero]
  change (1 / 2 : ℝ) * ⟪w₀ • ϕ ξ 0, w₀ • ϕ ξ 0⟫_ℝ - ℓ (w₀ • ϕ ξ 0) = _
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, map_smul,
    smul_eq_mul]; ring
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
private lemma abs_sub_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} {a b L : ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (hbound : ∀ t ∈ Set.Icc a b, |f' t| ≤ L)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : |f x - f y| ≤ L * |x - y| := by
  by_cases hxy : x = y
  · subst hxy; simp
  · wlog hlt : x < y generalizing x y
    · rw [abs_sub_comm (f x), abs_sub_comm x y]
      exact this hy hx (Ne.symm hxy) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hxy))
    have hsub := Icc_subset_Icc hx.1 hy.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t ht ↦ (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hf t (hsub (Ioo_subset_Icc_self ht)))
    rw [abs_sub_comm (f x), abs_sub_comm x y,
      show f y - f x = f' c * (y - x) by rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')],
      abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound c (hsub (Ioo_subset_Icc_self hc))) (abs_nonneg _)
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

end PrivateHelpers

/-! ### Note 1: Literal Lemma 3 inequalities (`4.convergence.tex` lines 176, 180–182) -/
section Note1

/-- Note 1 counterexample (`4.convergence.tex` lines 176, 181): when `β` is evaluated at `ξ`
instead of `ξ_+`, the literal Lemma 3 one-step inequality fails (`-25 / 26 > -37 / 32`) even
under Assumptions 1–4b, `w = w^best(ξ)`, and `γ ∈ (0, 2 μ / L(w))`. -/
theorem counterexample_literal_local_convergence :
    let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (0 : ℝ) 2}
    let ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
      fun ξ _ ↦ WithLp.toLp 2 ![1, ξ 0]
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let ξ : EuclideanSpace ℝ (Fin 1) := 0
    let w := bestLinearParams a ℓ ϕ ξ
    let γ : ℝ := 3 / 2
    let ξNext := mirrorDescentStep ψ X a ℓ ϕ w ξ γ
    let wNext := fullLinearUpdate a ℓ ϕ w ξNext
    (∀ u v : EuclideanSpace ℝ (Fin 2), a u v = a v u) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2), (1 : ℝ) * ‖u‖ ^ 2 ≤ a u u) ∧
    (IsCompact X ∧ Convex ℝ X ∧ X.Nonempty ∧ ξ ∈ X ∧ ξNext ∈ X) ∧
    (∀ ζ ∈ X, (1 : ℝ) ≤ gramMinEig ϕ ζ) ∧
    ((∀ ζ ∈ X, basisNorm (ϕ ζ) ≤ Real.sqrt 5) ∧
      ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, basisNorm (fun k ↦ ϕ ζ₁ k - ϕ ζ₂ k) ≤ 1 * ‖ζ₁ - ζ₂‖) ∧
    ((∀ ζ ∈ X, ∀ k : Fin 1, DifferentiableAt ℝ (fun η ↦ ϕ η k) ζ) ∧
      (∀ ζ ∈ X, basisMatrixNorm (basisPartial ϕ ζ) ≤ 1) ∧ ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
        basisMatrixNorm (fun i k ↦ basisPartial ϕ ζ₁ i k - basisPartial ϕ ζ₂ i k) ≤
          0 * ‖ζ₁ - ζ₂‖) ∧
    (StrongConvexOn X 1 ψ ∧ ∀ ζ ∈ X, DifferentiableAt ℝ ψ ζ) ∧ (0 < γ ∧ γ < 2 * 1 / 1) ∧
    ((∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ) ∧ ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
      ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₁ - fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₂‖ ≤
        1 * ‖ζ₁ - ζ₂‖) ∧
    discreteEnergy a ℓ ϕ w ξ - (1 / 2 : ℝ) * γ * (2 * 1 - γ * holderLipScale 1 0 1) *
        ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 -
      (1 / 2 : ℝ) * (stiffnessMaxEig a ϕ ξ)⁻¹ *
        ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξNext) w‖ ^ 2 <
      discreteEnergy a ℓ ϕ wNext ξNext := by
  dsimp only
  set ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.proj (𝕜 := ℝ) 0 + EuclideanSpace.proj (𝕜 := ℝ) 1
  set X : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (0 : ℝ) 2}
  set ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun ξ _ ↦ WithLp.toLp 2 ![1, ξ 0]
  set w := bestLinearParams (innerSL ℝ) ℓ ϕ 0
  set ξNext := mirrorDescentStep (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) X (innerSL ℝ) ℓ ϕ w 0 (3 / 2)
  set wNext := fullLinearUpdate (innerSL ℝ) ℓ ϕ w ξNext
  have hℓ_apply : ∀ v : EuclideanSpace ℝ (Fin 2), ℓ v = v 0 + v 1 := fun v ↦ by simp [ℓ]
  have hX_conv : Convex ℝ X := convex_Icc_eucl1 0 2
  have hA1 : ∀ ζ : EuclideanSpace ℝ (Fin 1), (1 : ℝ) ≤ gramMinEig ϕ ζ := fun ζ ↦ by
    rw [gramMinEig_fin1, norm_sq_eucl2]; simp [ϕ]; linarith [sq_nonneg (ζ 0)]
  have hw_eq : w = WithLp.toLp 2 ![1] := by
    dsimp only [w]; rw [bestLinearParams_innerSL_fin1 ℓ (lt_of_lt_of_le zero_lt_one (hA1 0)),
      norm_sq_eucl2]; ext i; fin_cases i; simp [hℓ_apply, ϕ]
  have hK_w_eq : discreteEnergy (innerSL ℝ) ℓ ϕ w =
      fun ζ ↦ (1 / 2 : ℝ) * ζ 0 ^ 2 + (-1) * ζ 0 + (-1 / 2) := by
    ext ζ; rw [hw_eq, discreteEnergy_innerSL_fin1, norm_sq_eucl2]; simp [ϕ, hℓ_apply]; ring
  have hξNext_uncon : (0 : EuclideanSpace ℝ (Fin 1)) -
      (3 / 2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
        (fderiv ℝ (discreteEnergy (innerSL ℝ) ℓ ϕ w) 0) = WithLp.toLp 2 ![3 / 2] := by
    rw [hK_w_eq, (quad_proj0_hasFDerivAt (1 / 2) (-1) (-1 / 2) 0).fderiv, PiLp.zero_apply, zero_sub,
      map_smul, toDual_symm_proj0]; ext i; fin_cases i; simp
  have hξNext_mem : (WithLp.toLp 2 ![3 / 2] : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]; norm_num
  have hξNext_eq : ξNext = WithLp.toLp 2 ![3 / 2] := by
    dsimp only [ξNext]; rw [mirrorDescentStep_half_norm_sq_eq_of_mem _ _ _ _ hX_conv 0 (3 / 2)
      (hξNext_uncon ▸ hξNext_mem), hξNext_uncon]
  have hwNext_eq : wNext = WithLp.toLp 2 ![10 / 13] := by
    dsimp only [wNext]; rw [fullLinearUpdate_def, hξNext_eq, bestLinearParams_innerSL_fin1 ℓ
      (lt_of_lt_of_le zero_lt_one (hA1 _)), norm_sq_eucl2]
    ext i; fin_cases i; simp [hℓ_apply, ϕ]; norm_num
  have hϕ_fderiv : ∀ ζ : EuclideanSpace ℝ (Fin 1), HasFDerivAt (fun η ↦ ϕ η 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).smulRight
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) ζ := fun ζ ↦ by
    rw [show (fun η ↦ ϕ η 0) = fun η ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        η 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) by ext η i; fin_cases i <;> simp [ϕ]]
    refine ((hasFDerivAt_const _ _).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.smul_const _)).congr_fderiv ?_
    ext dξ; simp
  refine ⟨innerSL_symm_eucl2, innerSL_coercive_eucl2,
    ⟨isCompact_Icc_eucl1 0 2, hX_conv, nonempty_Icc_eucl1 (by norm_num), by simp [X],
      hξNext_eq ▸ hξNext_mem⟩, fun ζ _ ↦ hA1 ζ,
    ⟨fun ζ hζ ↦ by
        rw [basisNorm_fin1, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eucl2]
        simp; nlinarith [hζ.1, hζ.2],
      fun ζ₁ _ ζ₂ _ ↦ by
        rw [basisNorm_fin1, ← Real.sqrt_sq (norm_nonneg _), norm_sq_eucl2, one_mul, norm_eucl1]
        simp [Real.sqrt_sq_eq_abs]⟩,
    ⟨fun ζ _ k ↦ by fin_cases k; exact (hϕ_fderiv ζ).differentiableAt,
      fun ζ _ ↦ by rw [basisMatrixNorm_fin1, basisPartial_def, (hϕ_fderiv ζ).fderiv]; simp,
      fun ζ₁ _ ζ₂ _ ↦ by
        rw [basisMatrixNorm_fin1, basisPartial_def, basisPartial_def, (hϕ_fderiv ζ₁).fderiv,
          (hϕ_fderiv ζ₂).fderiv]; simp⟩,
    ⟨Optimization.strongConvexOn_half_norm_sq hX_conv,
      fun ζ _ ↦ (hasFDerivAt_half_norm_sq ζ).differentiableAt⟩, ⟨by norm_num, by norm_num⟩,
    ⟨fun ζ _ ↦ hK_w_eq ▸ (quad_proj0_hasFDerivAt (1 / 2) (-1) (-1 / 2) ζ).differentiableAt,
      fun ζ₁ _ ζ₂ _ ↦ by rw [hK_w_eq, quad_proj0_lip]; norm_num⟩, ?_⟩
  have hK0 : discreteEnergy (innerSL ℝ) ℓ ϕ w 0 = -1 / 2 := by rw [hK_w_eq]; simp
  have hK1 : discreteEnergy (innerSL ℝ) ℓ ϕ wNext ξNext = -25 / 26 := by
    rw [hwNext_eq, hξNext_eq, discreteEnergy_innerSL_fin1, norm_sq_eucl2]
    simp [ϕ, hℓ_apply]; norm_num
  have hgrad : ‖gradientMap (mirrorDescentStep (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) X
      (innerSL ℝ) ℓ ϕ) w 0 (3 / 2)‖ = 1 := by
    rw [gradientMap_eq_fderiv_of_mem _ _ _ _ hX_conv 0 (by norm_num) (hξNext_uncon ▸ hξNext_mem),
      hK_w_eq, (quad_proj0_hasFDerivAt (1 / 2) (-1) (-1 / 2) 0).fderiv, norm_dual_eucl1]; simp
  have hlin : ‖fderiv ℝ (fun v ↦ discreteEnergy (innerSL ℝ) ℓ ϕ v ξNext) w‖ = 3 / 4 := by
    rw [hw_eq, hξNext_eq, norm_fderiv_discreteEnergy_innerSL_fin1, norm_sq_eucl2]
    simp [hℓ_apply, ϕ]; norm_num
  have hb0 : stiffnessMaxEig (innerSL ℝ) ϕ (0 : EuclideanSpace ℝ (Fin 1)) = 1 := by
    rw [stiffnessMaxEig_innerSL_fin1, norm_sq_eucl2]; simp [ϕ]
  rw [hK0, hgrad, hb0, hlin, hK1, holderLipScale_one]; norm_num

/-- Note 1 secondary counterexample (`4.convergence.tex` lines 180–182, `7.proofs.tex` line 75):
when one step size violates `γ_k L_{ν,ε}(w_k) ≤ 2 μ` (`γ_0 = 4/25`, `L(w_0) = 25`, `μ = 1`), the
weighted sum `S_2 = 17/25 > 0` remains positive under `fullLinearUpdate` and `β(ξNext)`, yet the
multi-step inequality fails (`25/34 < 89/4` at `k = 0` and `25/34 < 9/10` at `k = 1`). -/
theorem counterexample_literal_local_convergence_weighted_mean :
    let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (-1 : ℝ) 1}
    let ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
      fun ξ _ ↦ WithLp.toLp 2 ![1, 10 * ξ 0]
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let updateLin := fullLinearUpdate a ℓ ϕ
    let β : EuclideanSpace ℝ (Fin 1) → ℝ := stiffnessMaxEig a ϕ
    let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 10]
    let γ : ℕ → ℝ := fun k ↦ if k = 0 then 4 / 25 else 1
    let L : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ 100 * w 0 ^ 2
    let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
    let Sn := ∑ k ∈ Finset.range 2,
      min (γ k * (2 * 1 - γ k * holderLipScale 1 0 (L (traj k).1))) (β (traj (k + 1)).2)⁻¹
    (∀ u v : EuclideanSpace ℝ (Fin 2), a u v = a v u) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2), (1 : ℝ) * ‖u‖ ^ 2 ≤ a u u) ∧
    (IsCompact X ∧ Convex ℝ X ∧ X.Nonempty ∧ ξ₀ ∈ X) ∧
    (StrongConvexOn X 1 ψ ∧ ∀ ζ ∈ X, DifferentiableAt ℝ ψ ζ) ∧
    (∀ ζ ∈ X, (1 : ℝ) ≤ gramMinEig ϕ ζ) ∧
    (∀ w, (∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ) ∧
      ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
        ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₁ - fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₂‖ ≤
          L w * ‖ζ₁ - ζ₂‖ ^ (1 : ℝ)) ∧
    (∀ w, ∀ ζ ∈ X, 0 < β ζ ∧
      discreteEnergy a ℓ ϕ (updateLin w ζ) ζ ≤ discreteEnergy a ℓ ϕ w ζ -
        (1 / 2 : ℝ) * (β ζ)⁻¹ * ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ζ) w‖ ^ 2) ∧
    (∀ k < 2, 0 < γ k) ∧ 0 < Sn ∧
    ∀ k < 2,
      2 * (discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergyInf a ℓ ϕ X + 2 * 0) / Sn <
        ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) (traj k).1 (traj k).2 (γ k)‖ ^ 2 +
          ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v (traj (k + 1)).2) (traj k).1‖ ^ 2 := by
  dsimp only
  set ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  set X : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (-1 : ℝ) 1}
  set ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun ξ _ ↦ WithLp.toLp 2 ![1, 10 * ξ 0]
  set ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  set w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  set ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 10]
  set γ : ℕ → ℝ := fun k ↦ if k = 0 then 4 / 25 else 1
  set L : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ 100 * w 0 ^ 2
  set traj := alternatingTrajectory (fullLinearUpdate (innerSL ℝ) ℓ ϕ)
    (mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ) γ w₀ ξ₀
  have hℓ_apply : ∀ v : EuclideanSpace ℝ (Fin 2), ℓ v = v 0 := fun _ ↦ rfl
  have hX_conv : Convex ℝ X := convex_Icc_eucl1 (-1) 1
  have hA1 : ∀ ζ : EuclideanSpace ℝ (Fin 1), (1 : ℝ) ≤ gramMinEig ϕ ζ := fun ζ ↦ by
    rw [gramMinEig_fin1, norm_sq_eucl2]; simp [ϕ]; linarith [sq_nonneg (10 * ζ 0)]
  have hK_eq : ∀ w : EuclideanSpace ℝ (Fin 1), discreteEnergy (innerSL ℝ) ℓ ϕ w =
      fun ζ ↦ (1 / 2 : ℝ) * (100 * w 0 ^ 2) * ζ 0 ^ 2 + 0 * ζ 0 +
        ((1 / 2 : ℝ) * w 0 ^ 2 - w 0) := fun w ↦ by
    ext ζ
    rw [show w = WithLp.toLp 2 ![w 0] by ext i; fin_cases i; rfl,
      discreteEnergy_innerSL_fin1, norm_sq_eucl2]
    simp [ϕ, hℓ_apply]; ring
  have htraj0 : traj 0 = (w₀, ξ₀) := alternatingTrajectory_zero _ _ _ _ _
  have hξ₁_uncon : ξ₀ - (4 / 25 : ℝ) •
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
        (fderiv ℝ (discreteEnergy (innerSL ℝ) ℓ ϕ w₀) ξ₀) = WithLp.toLp 2 ![-3 / 10] := by
    rw [hK_eq w₀, (quad_proj0_hasFDerivAt _ 0 _ ξ₀).fderiv]
    simp only [w₀, ξ₀, Matrix.cons_val_fin_one, add_zero, map_smul, toDual_symm_proj0]
    ext i; fin_cases i; simp; norm_num
  have hξ₁_mem : (WithLp.toLp 2 ![-3 / 10] : EuclideanSpace ℝ (Fin 1)) ∈ X := by
    simp [X]; norm_num
  have htraj1 : traj 1 = (WithLp.toLp 2 ![1 / 10], WithLp.toLp 2 ![-3 / 10]) := by
    dsimp only [traj]; rw [alternatingTrajectory_succ, alternatingTrajectory_zero]; dsimp only
    have hsnd :
        mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ w₀ ξ₀ (γ 0) = WithLp.toLp 2 ![-3 / 10] := by
      rw [show γ 0 = 4 / 25 from rfl,
        mirrorDescentStep_half_norm_sq_eq_of_mem _ _ _ _ hX_conv ξ₀ (4 / 25)
          (hξ₁_uncon ▸ hξ₁_mem), hξ₁_uncon]
    rw [hsnd, fullLinearUpdate_def, bestLinearParams_innerSL_fin1 ℓ
      (lt_of_lt_of_le zero_lt_one (hA1 _)), norm_sq_eucl2]
    congr 1; ext i; fin_cases i; simp [hℓ_apply, ϕ]; norm_num
  have htraj1_fst : (traj 1).1 = WithLp.toLp 2 ![1 / 10] := by rw [htraj1]
  have htraj1_snd : (traj 1).2 = WithLp.toLp 2 ![-3 / 10] := by rw [htraj1]
  have hξ₂_uncon : (traj 1).2 - (1 : ℝ) •
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm
        (fderiv ℝ (discreteEnergy (innerSL ℝ) ℓ ϕ (traj 1).1) (traj 1).2) = 0 := by
    rw [htraj1_snd, hK_eq (traj 1).1, (quad_proj0_hasFDerivAt _ 0 _ _).fderiv, htraj1_fst]
    simp only [Matrix.cons_val_fin_one, add_zero, map_smul, toDual_symm_proj0]
    ext i; fin_cases i; simp; norm_num
  have hξ₂_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]
  have htraj2_snd : (traj 2).2 = 0 := by
    dsimp only [traj]; rw [alternatingTrajectory_succ]; dsimp only
    change mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ (traj 1).1 (traj 1).2 (γ 1) = 0
    rw [show γ 1 = 1 from rfl,
      mirrorDescentStep_half_norm_sq_eq_of_mem _ _ _ _ hX_conv (traj 1).2 1
        (hξ₂_uncon ▸ hξ₂_mem), hξ₂_uncon]
  have hSn_eq : (∑ k ∈ Finset.range 2,
      min (γ k * (2 * 1 - γ k * holderLipScale 1 0 (L (traj k).1)))
        (stiffnessMaxEig (innerSL ℝ) ϕ (traj (k + 1)).2)⁻¹) = 17 / 25 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hL0 : holderLipScale 1 0 (L (traj 0).1) = 25 := by
      rw [holderLipScale_one, htraj0]; simp [L, w₀]; norm_num
    have hL1 : holderLipScale 1 0 (L (traj 1).1) = 1 := by
      rw [holderLipScale_one, htraj1_fst]; simp [L]; norm_num
    have hb1 : stiffnessMaxEig (innerSL ℝ) ϕ (traj 1).2 = 10 := by
      rw [htraj1_snd, stiffnessMaxEig_innerSL_fin1, norm_sq_eucl2]; simp [ϕ]; norm_num
    have hb2 : stiffnessMaxEig (innerSL ℝ) ϕ (traj 2).2 = 1 := by
      rw [htraj2_snd, stiffnessMaxEig_innerSL_fin1, norm_sq_eucl2]; simp [ϕ]
    rw [hL0, hL1, hb1, hb2]
    simp only [γ, ↓reduceIte, one_ne_zero]
    norm_num
  have hred_eq : ∀ ζ : EuclideanSpace ℝ (Fin 1),
      reducedEnergy (innerSL ℝ) ℓ ϕ ζ = -(1 / 2 : ℝ) / (1 + (10 * ζ 0) ^ 2) := fun ζ ↦ by
    rw [reducedEnergy_eq_neg_half_inner innerSL_symm_eucl2 zero_lt_one innerSL_coercive_eucl2
        (lt_of_lt_of_le zero_lt_one (hA1 ζ)),
      bestLinearParams_innerSL_fin1 ℓ (lt_of_lt_of_le zero_lt_one (hA1 ζ)), norm_sq_eucl2,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
    simp [loadVec_apply, hℓ_apply, ϕ]; ring
  have hinf_eq : discreteEnergyInf (innerSL ℝ) ℓ ϕ X = -1 / 2 := by
    rw [discreteEnergyInf_eq_sInf_reducedEnergy innerSL_symm_eucl2 zero_lt_one
      innerSL_coercive_eucl2 ℓ ϕ (fun ζ _ ↦ lt_of_lt_of_le zero_lt_one (hA1 ζ))]
    refine le_antisymm
      (csInf_le ⟨-1 / 2, by
        rintro _ ⟨ζ, _, rfl⟩; rw [hred_eq]
        have h1 : 1 ≤ 1 + (10 * ζ 0) ^ 2 := by linarith [sq_nonneg (10 * ζ 0)]
        have hinv := inv_le_one_of_one_le₀ h1
        linarith [show -(1 / 2 : ℝ) / (1 + (10 * ζ 0) ^ 2) =
          -(1 / 2 : ℝ) * (1 + (10 * ζ 0) ^ 2)⁻¹ by ring]⟩
        ⟨0, hξ₂_mem, by rw [hred_eq]; simp; norm_num⟩)
      (le_csInf ⟨_, 0, hξ₂_mem, rfl⟩ fun _ ⟨ζ, _, hζ⟩ ↦ by
        rw [← hζ, hred_eq]
        have h1 : 1 ≤ 1 + (10 * ζ 0) ^ 2 := by linarith [sq_nonneg (10 * ζ 0)]
        have hinv := inv_le_one_of_one_le₀ h1
        linarith [show -(1 / 2 : ℝ) / (1 + (10 * ζ 0) ^ 2) =
          -(1 / 2 : ℝ) * (1 + (10 * ζ 0) ^ 2)⁻¹ by ring])
  refine ⟨innerSL_symm_eucl2, innerSL_coercive_eucl2,
    ⟨isCompact_Icc_eucl1 (-1) 1, hX_conv, nonempty_Icc_eucl1 (a := -1) (b := 1) (by norm_num),
      by simp [X, ξ₀]; norm_num⟩,
    ⟨Optimization.strongConvexOn_half_norm_sq hX_conv,
      fun ζ _ ↦ (hasFDerivAt_half_norm_sq ζ).differentiableAt⟩,
    fun ζ _ ↦ hA1 ζ,
    fun w ↦ ⟨fun ζ _ ↦ hK_eq w ▸ (quad_proj0_hasFDerivAt _ 0 _ ζ).differentiableAt,
      fun ζ₁ _ ζ₂ _ ↦ by
        rw [hK_eq w, quad_proj0_lip, Real.rpow_one,
          show 2 * ((1 / 2 : ℝ) * (100 * w 0 ^ 2)) = L w by dsimp [L]; ring,
          abs_of_nonneg (by dsimp [L]; positivity)]⟩,
    fun w ζ _ ↦ ⟨stiffnessMaxEig_pos innerSL_symm_eucl2 zero_lt_one innerSL_coercive_eucl2
        (lt_of_lt_of_le zero_lt_one (hA1 ζ)),
      discreteEnergy_fullLinearUpdate_le innerSL_symm_eucl2 zero_lt_one innerSL_coercive_eucl2
        (lt_of_lt_of_le zero_lt_one (hA1 ζ)) ℓ w⟩,
    fun k hk ↦ by rcases k with _ | _ | k <;> [norm_num; norm_num; omega],
    by rw [hSn_eq]; norm_num, fun k hk ↦ ?_⟩
  have hK0 : discreteEnergy (innerSL ℝ) ℓ ϕ w₀ ξ₀ = -1 / 4 := by
    rw [hK_eq w₀]; simp [w₀, ξ₀]; norm_num
  rw [hSn_eq, hK0, hinf_eq]
  rcases k with _ | _ | k
  · have hG0 : ‖gradientMap (mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ)
        (traj 0).1 (traj 0).2 (γ 0)‖ = 5 / 2 := by
      rw [htraj0, show γ 0 = 4 / 25 from rfl,
        gradientMap_eq_fderiv_of_mem _ _ _ _ hX_conv ξ₀ (by norm_num) (hξ₁_uncon ▸ hξ₁_mem),
        hK_eq w₀, (quad_proj0_hasFDerivAt _ 0 _ ξ₀).fderiv, norm_dual_eucl1]
      simp [w₀, ξ₀]; norm_num
    have hW0 :
        ‖fderiv ℝ (fun v ↦ discreteEnergy (innerSL ℝ) ℓ ϕ v (traj 1).2) (traj 0).1‖ = 4 := by
      rw [htraj0, htraj1_snd, show w₀ = WithLp.toLp 2 ![1 / 2] from rfl,
        norm_fderiv_discreteEnergy_innerSL_fin1, norm_sq_eucl2]
      simp [hℓ_apply, ϕ]; norm_num
    rw [hG0, hW0]; norm_num
  · have hG1 : ‖gradientMap (mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ)
        (traj 1).1 (traj 1).2 (γ 1)‖ = 3 / 10 := by
      rw [show γ 1 = 1 from rfl,
        gradientMap_eq_fderiv_of_mem _ _ _ _ hX_conv (traj 1).2 (by norm_num)
          (hξ₂_uncon ▸ hξ₂_mem),
        htraj1_fst, hK_eq (WithLp.toLp 2 ![1 / 10]),
        (quad_proj0_hasFDerivAt _ 0 _ (traj 1).2).fderiv, htraj1_snd, norm_dual_eucl1]
      simp; norm_num
    have hW1 : ‖fderiv ℝ (fun v ↦ discreteEnergy (innerSL ℝ) ℓ ϕ v (traj 2).2) (traj 1).1‖ =
        9 / 10 := by
      rw [htraj1_fst, htraj2_snd, norm_fderiv_discreteEnergy_innerSL_fin1, norm_sq_eucl2]
      simp [hℓ_apply, ϕ]; norm_num
    rw [hG1, hW1]; norm_num
  · omega

end Note1

/-! ### Note 2: Literal Lemma 4 surrogate radius (`4.convergence.tex` lines 210–227) -/
section Note2

/-- Note 2 counterexample (`4.convergence.tex` line 212): for `ψ(z) = (1/2) z_0^2 + 6 z_0^3`
(exact strong convexity modulus `μ = 1` on `[0, 1]`), `(w, ξ_+)` fails to be
`(L (γ c)^ν + μ c)`-quasi-stationary because `dist(-∇_X K(w, ξ_+), N_X(ξ_+)) = 39 / 2 > 5 / 2`. -/
theorem counterexample_literal_surrogate :
    let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
      (-35 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 + (20 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (0 : ℝ) 1}
    let ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
      fun ξ _ ↦ WithLp.toLp 2 ![1, ξ 0]
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * z 0 ^ 2 + 6 * z 0 ^ 3
    let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let ξ : EuclideanSpace ℝ (Fin 1) := 0
    let γ : ℝ := 1 / 4
    let ξNext := mirrorDescentStep ψ X a ℓ ϕ w ξ γ
    let c := Real.sqrt (‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 +
      ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξNext) w‖ ^ 2)
    (IsCompact X ∧ Convex ℝ X ∧ X.Nonempty ∧ ξ ∈ X) ∧
    (StrongConvexOn X 1 ψ ∧ ContDiff ℝ (⊤ : ℕ∞) ψ) ∧ (∀ ζ ∈ X, (1 : ℝ) ≤ gramMinEig ϕ ζ) ∧
    ((∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ) ∧ ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
      ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₁ - fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₂‖ ≤
        1 * ‖ζ₁ - ζ₂‖) ∧ ξNext = WithLp.toLp 2 ![1 / 2] ∧ c = 2 ∧
    ¬ IsQuasiStationaryPoint a ℓ ϕ X (1 * (γ * c) ^ (1 : ℝ) + 1 * c) w ξNext := by
  dsimp only
  set ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (-35 / 4 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 + (20 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1
  set X : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (0 : ℝ) 1}
  set ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun ξ _ ↦ WithLp.toLp 2 ![1, ξ 0]
  set ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * z 0 ^ 2 + 6 * z 0 ^ 3
  set ξNext := mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ (WithLp.toLp 2 ![1]) 0 (1 / 4)
  set c := Real.sqrt (‖gradientMap (mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ) (WithLp.toLp 2 ![1]) 0
    (1 / 4)‖ ^ 2 +
    ‖fderiv ℝ (fun v ↦ discreteEnergy (innerSL ℝ) ℓ ϕ v ξNext) (WithLp.toLp 2 ![1])‖ ^ 2)
  have hℓ_apply : ∀ v : EuclideanSpace ℝ (Fin 2), ℓ v = (-35 / 4 : ℝ) * v 0 + 20 * v 1 :=
    fun v ↦ by simp [ℓ]
  have hX_conv : Convex ℝ X := convex_Icc_eucl1 0 1
  have hψ_sc : StrongConvexOn X 1 ψ := by
    rw [strongConvexOn_iff_convex, show (fun z : EuclideanSpace ℝ (Fin 1) ↦
        ψ z - 1 / 2 * ‖z‖ ^ 2) = fun z ↦ 6 * z 0 ^ 3 by
      ext z; dsimp only [ψ]; rw [norm_sq_eucl1]; ring]
    exact convexOn_Icc_eucl1_of_deriv2_nonneg (f := fun t ↦ 6 * t ^ 3)
      (f' := fun t ↦ 18 * t ^ 2) (f'' := fun t ↦ 36 * t)
      (fun t ↦ (((hasDerivAt_id t).pow 3).const_mul 6).congr_deriv (by dsimp only [id]; ring))
      (fun t ↦ (((hasDerivAt_id t).pow 2).const_mul 18).congr_deriv (by dsimp only [id]; ring))
      (fun t ht ↦ by linarith [ht.1])
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    have hp : ContDiff ℝ (⊤ : ℕ∞) (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    exact (contDiff_const.mul (hp.pow 2)).add (contDiff_const.mul (hp.pow 3))
  have hψ_deriv0 : HasFDerivAt ψ (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + 6 * t ^ 3) 0 0 :=
      ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (1 / 2 : ℝ)).fun_add
        (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (6 : ℝ))).congr_deriv
        (by dsimp only [id]; norm_num)
    simpa [ψ, zero_smul] using hasFDerivAt_proj_comp (x := (0 : EuclideanSpace ℝ (Fin 1))) hd
  have hK_eq : discreteEnergy (innerSL ℝ) ℓ ϕ (WithLp.toLp 2 ![1]) =
      fun ζ ↦ (1 / 2 : ℝ) * ζ 0 ^ 2 + (-20) * ζ 0 + 37 / 4 := by
    ext ζ; rw [discreteEnergy_innerSL_fin1, norm_sq_eucl2]; simp [ϕ, hℓ_apply]; ring
  have hξNext_mem : (WithLp.toLp 2 ![1 / 2] : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]; norm_num
  have hξNext_eq : ξNext = WithLp.toLp 2 ![1 / 2] := by
    dsimp only [ξNext]; rw [mirrorDescentStep_def]
    refine Optimization.bregmanProx_eq_of_isMinOn hψ_sc zero_lt_one zero_lt_one hξNext_mem
      fun η hη ↦ ?_
    have hnn : 0 ≤ (η 0 - 1 / 2) ^ 2 * (6 * η 0 + 13 / 2) :=
      mul_nonneg (sq_nonneg _) (by linarith [hη.1])
    change bregmanProxObj ψ ((1 / 4 : ℝ) • fderiv ℝ (discreteEnergy (innerSL ℝ) ℓ ϕ
        (WithLp.toLp 2 ![1])) 0) 1 0 (WithLp.toLp 2 ![1 / 2]) ≤
      bregmanProxObj ψ ((1 / 4 : ℝ) • fderiv ℝ (discreteEnergy (innerSL ℝ) ℓ ϕ
        (WithLp.toLp 2 ![1])) 0) 1 0 η
    rw [hK_eq, (quad_proj0_hasFDerivAt (1 / 2) (-20) (37 / 4) 0).fderiv, bregmanProxObj_def,
      bregmanProxObj_def, bregmanDivergence_def, bregmanDivergence_def, hψ_deriv0.fderiv]
    simp only [ψ, one_div, Fin.isValue, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      mul_inv_cancel₀, PiLp.zero_apply, mul_zero, zero_add, neg_smul, smul_neg, neg_apply,
      smul_apply, PiLp.proj_apply, Matrix.cons_val_fin_one, smul_eq_mul, sub_zero, zero_apply,
      one_mul]; linarith
  have hc_eq : c = 2 := by
    have hG : ‖gradientMap (mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ) (WithLp.toLp 2 ![1]) 0
        (1 / 4)‖ = 2 := by
      rw [norm_gradientMap, show mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ (WithLp.toLp 2 ![1]) 0
        (1 / 4) = ξNext from rfl, hξNext_eq, zero_sub, norm_neg, norm_eucl1]; simp; norm_num
    have hW : ‖fderiv ℝ (fun v ↦ discreteEnergy (innerSL ℝ) ℓ ϕ v ξNext)
        (WithLp.toLp 2 ![1])‖ = 0 := by
      rw [hξNext_eq, norm_fderiv_discreteEnergy_innerSL_fin1, norm_sq_eucl2]
      simp [hℓ_apply, ϕ]; norm_num
    dsimp only [c]; rw [hG, hW, show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  refine ⟨⟨isCompact_Icc_eucl1 0 1, hX_conv, nonempty_Icc_eucl1 (by norm_num), by simp [X]⟩,
    ⟨hψ_sc, hψ_smooth⟩, fun ζ _ ↦ by
      rw [gramMinEig_fin1, norm_sq_eucl2]; simp [ϕ]; linarith [sq_nonneg (ζ 0)],
    ⟨fun ζ _ ↦ hK_eq ▸ (quad_proj0_hasFDerivAt (1 / 2) (-20) (37 / 4) ζ).differentiableAt,
      fun ζ₁ _ ζ₂ _ ↦ by rw [hK_eq, quad_proj0_lip]; norm_num⟩, hξNext_eq, hc_eq, ?_⟩
  rw [hc_eq, hξNext_eq, isQuasiStationaryPoint_iff]; rintro ⟨_, _, v, hv_nc, hv_le⟩
  have hv_conv :=
    (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hX_conv hξNext_mem).mp hv_nc
  have hv0 := hv_conv 0 (by simp [X]); have hv1 := hv_conv (EuclideanSpace.single 0 1) (by simp [X])
  rw [dual_eucl1_apply_eq v] at hv0 hv1; simp at hv0 hv1
  have hv_zero : v = 0 := by
    ext z
    rw [dual_eucl1_apply_eq v z, show v (EuclideanSpace.single (0 : Fin 1) 1) = 0 by linarith]
    simp
  rw [hv_zero, sub_zero, norm_neg, hK_eq, (quad_proj0_hasFDerivAt (1 / 2) (-20) (37 / 4) _).fderiv,
    norm_dual_eucl1] at hv_le; simp at hv_le; norm_num at hv_le

/-- Note 2 secondary counterexample (`4.convergence.tex` lines 206, 212, 225): when
`0 < μ = L_ψ < 1` (e.g. `ψ(z) = (1 / 4) ‖z‖^2` with `μ = L_ψ = 1 / 2` and `L = 0`), `(w, ξ_+)` can
fail to be `(L (γ c)^ν + μ c)`-quasi-stationary because `‖∇_W K(w, ξ_+)‖ = 1` exceeds
`L (γ c)^ν + μ c = 1 / 2` (requiring `max c ...` or `max 1 L_ψ` when `L_ψ < 1`). -/
theorem counterexample_literal_surrogate_small_modulus :
    let a : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (0 : ℝ) 1}
    let ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 1
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2
    let w : EuclideanSpace ℝ (Fin 1) := 0
    let ξ : EuclideanSpace ℝ (Fin 1) := 0
    let γ : ℝ := 1
    let ξNext := mirrorDescentStep ψ X a ℓ ϕ w ξ γ
    let c := Real.sqrt (‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 +
      ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξNext) w‖ ^ 2)
    (IsCompact X ∧ Convex ℝ X ∧ X.Nonempty ∧ ξ ∈ X) ∧
    (StrongConvexOn X (1 / 2) ψ ∧ ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
      ‖fderiv ℝ ψ ζ₁ - fderiv ℝ ψ ζ₂‖ ≤ (1 / 2 : ℝ) * ‖ζ₁ - ζ₂‖) ∧
    (∀ ζ ∈ X, (1 : ℝ) ≤ gramMinEig ϕ ζ) ∧
    ((∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ) ∧ ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
      ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₁ - fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₂‖ ≤
        0 * ‖ζ₁ - ζ₂‖ ^ (1 : ℝ)) ∧
    ξNext = 0 ∧ c = 1 ∧
    ¬ IsQuasiStationaryPoint a ℓ ϕ X (0 * (γ * c) ^ (1 : ℝ) + (1 / 2 : ℝ) * c) w ξNext := by
  dsimp only
  set ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  set X : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (0 : ℝ) 1}
  set ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ EuclideanSpace.single 0 1
  set ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2
  set ξNext := mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ 0 0 1
  set c := Real.sqrt (‖gradientMap (mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ) 0 0 1‖ ^ 2 +
    ‖fderiv ℝ (fun v ↦ discreteEnergy (innerSL ℝ) ℓ ϕ v ξNext) 0‖ ^ 2)
  have hX_conv : Convex ℝ X := convex_Icc_eucl1 0 1
  have hψ_sc : StrongConvexOn X (1 / 2) ψ := by
    rw [strongConvexOn_iff_convex, show (fun z : EuclideanSpace ℝ (Fin 1) ↦
        ψ z - (1 / 2 : ℝ) / 2 * ‖z‖ ^ 2) = fun _ ↦ 0 by
      ext z; dsimp only [ψ]; ring]
    exact convexOn_const 0 hX_conv
  have hψ_fderiv : ∀ ζ : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt ψ ((1 / 2 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ζ) ζ := fun ζ ↦ by
    rw [show ψ = fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) by
      ext z; dsimp only [ψ]; ring]
    exact (hasFDerivAt_half_norm_sq ζ).const_mul (1 / 2 : ℝ)
  have hψ_lip : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
      ‖fderiv ℝ ψ ζ₁ - fderiv ℝ ψ ζ₂‖ ≤ (1 / 2 : ℝ) * ‖ζ₁ - ζ₂‖ := fun ζ₁ _ ζ₂ _ ↦ by
    rw [(hψ_fderiv ζ₁).fderiv, (hψ_fderiv ζ₂).fderiv, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    refine mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_) (by norm_num)
    rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left, Real.norm_eq_abs]
    exact abs_real_inner_le_norm (ζ₁ - ζ₂) v
  have hK0_fn : discreteEnergy (innerSL ℝ) ℓ ϕ 0 = fun _ ↦ 0 := by
    ext ζ; simp
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]
  have hξNext_eq : ξNext = 0 := by
    dsimp only [ξNext]; rw [mirrorDescentStep_def]
    refine Optimization.bregmanProx_eq_of_isMinOn hψ_sc (by norm_num) zero_lt_one h0_mem
      fun η _ ↦ ?_
    change bregmanProxObj ψ (1 • fderiv ℝ (discreteEnergy (innerSL ℝ) ℓ ϕ 0) 0) 1 0 0 ≤
      bregmanProxObj ψ (1 • fderiv ℝ (discreteEnergy (innerSL ℝ) ℓ ϕ 0) 0) 1 0 η
    rw [hK0_fn, show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) 0 = 0 from
        fderiv_const_apply 0,
      smul_zero, bregmanProxObj_zero_left, bregmanProxObj_zero_left, bregmanDivergence_def,
      bregmanDivergence_def, (hψ_fderiv 0).fderiv]
    simp only [ψ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      map_zero, smul_zero, zero_apply, sub_zero, one_mul, sub_self]
    positivity
  have hW_norm : ‖fderiv ℝ (fun v ↦ discreteEnergy (innerSL ℝ) ℓ ϕ v ξNext) 0‖ = 1 := by
    rw [fderiv_discreteEnergy_linear innerSL_symm_eucl1, map_zero, zero_sub,
      LinearIsometryEquiv.norm_map, norm_neg, norm_eucl1]
    simp [ℓ, ϕ]
  have hc_eq : c = 1 := by
    have hG : ‖gradientMap (mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ) 0 0 1‖ = 0 := by
      rw [norm_gradientMap, show mirrorDescentStep ψ X (innerSL ℝ) ℓ ϕ 0 0 1 = ξNext from rfl,
        hξNext_eq, sub_zero, norm_zero, mul_zero]
    dsimp only [c]; rw [hG, hW_norm]; norm_num
  refine ⟨⟨isCompact_Icc_eucl1 0 1, hX_conv, nonempty_Icc_eucl1 (by norm_num), h0_mem⟩,
    ⟨hψ_sc, hψ_lip⟩, fun ζ _ ↦ by
      rw [gramMinEig_fin1, norm_eucl1]; simp [ϕ],
    ⟨fun ζ _ ↦ hK0_fn ▸ differentiableAt_const 0, fun ζ₁ _ ζ₂ _ ↦ by
      rw [hK0_fn]; simp⟩,
    hξNext_eq, hc_eq, ?_⟩
  rw [hc_eq, isQuasiStationaryPoint_iff]; rintro ⟨_, hW_le, _⟩
  rw [hW_norm] at hW_le; norm_num at hW_le

end Note2

/-! ### Note 3: Lipschitz `K^red` vs. Lipschitz `∇K^red` (`4.convergence.tex` line 271) -/
section Note3

/-- Note 3 counterexample (`4.convergence.tex` line 271): when only `K^red` (not `∇K^red`) is
`L^red`-Lipschitz on `X` with `L^red = 16 / 25`, taking `γ_0 = μ / L^red = 25 / 16` from
`ξ_0 = 1 / 8 ∈ X` produces `ξ_1 = -1 / 4`, strictly increasing `δ_ψ★` from `1 / 128` to
`1 / 32`. -/
theorem counterexample_literal_global_convergence :
    let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)}
    let ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
      fun ξ _ ↦ WithLp.toLp 2 ![1, 2 * ξ 0]
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let ξ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 8]
    let γ : ℕ → ℝ := fun _ ↦ 25 / 16
    let ξ₁ := exactNonlinearTrajectory ψ X a ℓ ϕ γ ξ₀ 1
    (IsCompact X ∧ Convex ℝ X ∧ X.Nonempty ∧ ξ₀ ∈ X) ∧ StrongConvexOn X 1 ψ ∧
    (∀ ζ ∈ X, (1 : ℝ) ≤ gramMinEig ϕ ζ) ∧ bestNonlinearSet a ℓ ϕ X = {0} ∧
    IsDirectionallyConvexOn a ℓ ϕ X ψ X ∧
    (∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
      |reducedEnergy a ℓ ϕ ζ₁ - reducedEnergy a ℓ ϕ ζ₂| ≤ (16 / 25 : ℝ) * ‖ζ₁ - ζ₂‖) ∧
    ξ₁ = WithLp.toLp 2 ![-1 / 4] ∧
    bregmanDistBest a ℓ ϕ X ψ ξ₀ < bregmanDistBest a ℓ ϕ X ψ ξ₁ := by
  dsimp only
  set ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  set X : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)}
  set ϕ : EuclideanSpace ℝ (Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun ξ _ ↦ WithLp.toLp 2 ![1, 2 * ξ 0]
  set ξ₁ := exactNonlinearTrajectory (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) X (innerSL ℝ) ℓ ϕ
    (fun _ ↦ 25 / 16) (WithLp.toLp 2 ![1 / 8]) 1
  have hℓ_apply : ∀ v : EuclideanSpace ℝ (Fin 2), ℓ v = v 0 := fun v ↦ by simp [ℓ]
  have hX_conv : Convex ℝ X := convex_Icc_eucl1 (-1 / 4) (1 / 4)
  have hA1 : ∀ ζ : EuclideanSpace ℝ (Fin 1), (1 : ℝ) ≤ gramMinEig ϕ ζ := fun ζ ↦ by
    rw [gramMinEig_fin1, norm_sq_eucl2]; simp [ϕ]; linarith [sq_nonneg (2 * ζ 0)]
  have hred_eq : ∀ ξ : EuclideanSpace ℝ (Fin 1),
      reducedEnergy (innerSL ℝ) ℓ ϕ ξ = -(1 / 2 : ℝ) / (1 + 4 * ξ 0 ^ 2) := fun ξ ↦ by
    rw [reducedEnergy_eq_neg_half_inner innerSL_symm_eucl2 zero_lt_one innerSL_coercive_eucl2
        (lt_of_lt_of_le zero_lt_one (hA1 ξ)),
      bestLinearParams_innerSL_fin1 ℓ (lt_of_lt_of_le zero_lt_one (hA1 ξ)), norm_sq_eucl2,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
    simp [loadVec_apply, hℓ_apply, ϕ]; ring
  have hbest_eq : bestNonlinearSet (innerSL ℝ) ℓ ϕ X = {(0 : EuclideanSpace ℝ (Fin 1))} := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]; norm_num
    refine bestNonlinearSet_eq_zero innerSL_symm_eucl2 zero_lt_one innerSL_coercive_eucl2 ℓ ϕ
      h0_mem (fun ξ _ ↦ lt_of_lt_of_le zero_lt_one (hA1 ξ)) (fun ξ ↦ ?_) (fun ξ _ heq ↦ ?_)
    · rw [hred_eq, hred_eq]; simp
      linarith [inv_le_one_of_one_le₀ (by linarith [sq_nonneg (ξ 0)] : 1 ≤ 1 + 4 * ξ 0 ^ 2),
        show -(1 / 2 : ℝ) / (1 + 4 * ξ 0 ^ 2) = -(1 / 2 : ℝ) * (1 + 4 * ξ 0 ^ 2)⁻¹ by ring]
    · have hden : 1 + 4 * ξ 0 ^ 2 ≠ 0 := by positivity
      have heq' : -(1 / 2 : ℝ) / (1 + 4 * ξ 0 ^ 2) = -(1 / 2 : ℝ) := by
        rw [hred_eq, hred_eq] at heq; simpa using heq
      have hm := congrArg (· * (1 + 4 * ξ 0 ^ 2)) heq'; rw [div_mul_cancel₀ _ hden] at hm
      have hξ0 : ξ 0 = 0 := sq_eq_zero_iff.mp (by linarith)
      ext i; fin_cases i; exact hξ0
  let r : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) / (1 + 4 * t ^ 2)
  let r' : ℝ → ℝ := fun t ↦ 4 * t / (1 + 4 * t ^ 2) ^ 2
  let r'' : ℝ → ℝ := fun t ↦ 4 * (1 - 12 * t ^ 2) / (1 + 4 * t ^ 2) ^ 3
  have hr_deriv : ∀ t : ℝ, HasDerivAt r (r' t) t := fun t ↦ by
    have hden : 1 + 4 * t ^ 2 ≠ 0 := by positivity
    have hd : HasDerivAt (fun s : ℝ ↦ 1 + 4 * s ^ 2) (8 * t) t :=
      ((((hasDerivAt_id t).pow 2).const_mul 4).const_add 1).congr_deriv (by dsimp only [id]; ring)
    refine ((hasDerivAt_const t (-(1 / 2 : ℝ))).div hd hden).congr_deriv
      (by dsimp only [r']; field_simp [hden]; ring)
  have hr'_deriv : ∀ t : ℝ, HasDerivAt r' (r'' t) t := fun t ↦ by
    have hden1 : 1 + 4 * t ^ 2 ≠ 0 := by positivity
    have hnum : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
    have hbase : HasDerivAt (fun s ↦ 1 + 4 * s ^ 2) (8 * t) t :=
      ((((hasDerivAt_id t).pow 2).const_mul 4).const_add 1).congr_deriv (by dsimp only [id]; ring)
    refine (hnum.div (hbase.fun_pow 2) (pow_ne_zero 2 hden1)).congr_deriv
      (by dsimp only [r'']; field_simp [hden1]; ring)
  have hconv_red : ConvexOn ℝ X (reducedEnergy (innerSL ℝ) ℓ ϕ) := by
    rw [show reducedEnergy (innerSL ℝ) ℓ ϕ = fun ξ ↦ r (ξ 0) from funext hred_eq]
    refine convexOn_Icc_eucl1_of_deriv2_nonneg hr_deriv hr'_deriv fun t ht ↦
      div_nonneg (by nlinarith [ht.1, ht.2]) (pow_nonneg (by positivity) 3)
  have hDC : IsDirectionallyConvexOn (innerSL ℝ) ℓ ϕ X (fun z : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * ‖z‖ ^ 2) X := by
    rw [isDirectionallyConvexOn_iff]; intro ξ hξ
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ X := by simp [X]; norm_num
    refine ⟨0, mem_bregmanProjBest_iff.mpr ⟨hbest_eq ▸ rfl, by
      rw [bregmanDistBest_def, hbest_eq, Set.image_singleton, csInf_singleton]⟩,
      hconv_red.subset (hX_conv.segment_subset hξ h0_mem) (convex_segment ξ 0)⟩
  have hLip : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
      |reducedEnergy (innerSL ℝ) ℓ ϕ ζ₁ - reducedEnergy (innerSL ℝ) ℓ ϕ ζ₂| ≤
        (16 / 25 : ℝ) * ‖ζ₁ - ζ₂‖ := fun ζ₁ hζ₁ ζ₂ hζ₂ ↦ by
    rw [hred_eq, hred_eq, norm_eucl1]
    refine abs_sub_le_of_hasDerivAt_bound (fun t _ ↦ hr_deriv t) (fun t ht ↦ ?_) hζ₁ hζ₂
    have hden_pos : (0 : ℝ) < (1 + 4 * t ^ 2) ^ 2 := by positivity
    dsimp only [r']; rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    set u : ℝ := 2 * |t|
    have hu_nn : 0 ≤ u := by positivity
    have hu_le : u ≤ 1 / 2 := by
      have := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩; dsimp [u]; linarith
    have husq : u ^ 2 = 4 * t ^ 2 := by dsimp [u]; rw [mul_pow, sq_abs]; ring
    have hprod_nn : 0 ≤ (1 - 2 * u) * (16 - 18 * u - 4 * u ^ 2 - 8 * u ^ 3) := by
      have h1 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have h2 : u ^ 3 ≤ 1 / 8 := by nlinarith
      exact mul_nonneg (by linarith) (by linarith)
    have hmain : 50 * u ≤ 16 * (1 + u ^ 2) ^ 2 := by nlinarith
    dsimp only [u] at hmain; rw [husq] at hmain; linarith
  have hξ₁_eq : ξ₁ = WithLp.toLp 2 ![-1 / 4] := by
    dsimp only [ξ₁]
    rw [exactNonlinearTrajectory_succ, exactNonlinearTrajectory_zero, mirrorDescentStep_def]
    refine Optimization.bregmanProx_eq_of_isMinOn (Optimization.strongConvexOn_half_norm_sq hX_conv)
      zero_lt_one (by norm_num) (by simp [X]; norm_num) ?_
    have hw0 : bestLinearParams (innerSL ℝ) ℓ ϕ (WithLp.toLp 2 ![1 / 8]) =
        WithLp.toLp 2 ![16 / 17] := by
      rw [bestLinearParams_innerSL_fin1 ℓ (lt_of_lt_of_le zero_lt_one (hA1 _)), norm_sq_eucl2]
      ext i; fin_cases i; simp [hℓ_apply, ϕ]; norm_num
    have hK_w0 : discreteEnergy (innerSL ℝ) ℓ ϕ
        (bestLinearParams (innerSL ℝ) ℓ ϕ (WithLp.toLp 2 ![1 / 8])) =
        fun ζ ↦ (1 / 2 : ℝ) * (32 / 17 : ℝ) ^ 2 * ζ 0 ^ 2 + 0 * ζ 0 +
          ((1 / 2 : ℝ) * (16 / 17 : ℝ) ^ 2 - 16 / 17) := by
      ext ζ; rw [hw0, discreteEnergy_innerSL_fin1, norm_sq_eucl2]; simp [ϕ, hℓ_apply]; ring
    have hfderiv0 : fderiv ℝ (discreteEnergy (innerSL ℝ) ℓ ϕ
        (bestLinearParams (innerSL ℝ) ℓ ϕ (WithLp.toLp 2 ![1 / 8]))) (WithLp.toLp 2 ![1 / 8]) =
        (128 / 289 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
      rw [hK_w0, (quad_proj0_hasFDerivAt _ 0 _ _).fderiv]; simp; norm_num
    have hproj_eq : ((25 / 16 : ℝ) • ((128 / 289 : ℝ) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) =
        innerSL ℝ (WithLp.toLp 2 ![200 / 289] : EuclideanSpace ℝ (Fin 1)) := by
      ext z; change _ = ⟪WithLp.toLp 2 ![200 / 289], z⟫_ℝ
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
      simp; ring
    rw [hfderiv0, hproj_eq, Optimization.isMinOn_bregmanProxObj_half_norm_sq_iff zero_lt_one]
    intro η hη
    change ‖WithLp.toLp 2 ![-1 / 4] - (WithLp.toLp 2 ![1 / 8] - (1 : ℝ)⁻¹ •
        WithLp.toLp 2 ![200 / 289])‖ ^ 2 ≤
      ‖η - (WithLp.toLp 2 ![1 / 8] - (1 : ℝ)⁻¹ • WithLp.toLp 2 ![200 / 289])‖ ^ 2
    rw [norm_sq_eucl1, norm_sq_eucl1]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inv_one, one_mul, Matrix.cons_val_zero]
    have h1 : (0 : ℝ) ≤ (-1 / 4 : ℝ) - (1 / 8 - 200 / 289) := by norm_num
    have h2 : (-1 / 4 : ℝ) - (1 / 8 - 200 / 289) ≤ η 0 - (1 / 8 - 200 / 289) := by linarith [hη.1]
    nlinarith
  refine ⟨⟨isCompact_Icc_eucl1 (-1 / 4) (1 / 4), hX_conv, nonempty_Icc_eucl1 (by norm_num),
      by simp [X]; norm_num⟩, Optimization.strongConvexOn_half_norm_sq hX_conv, fun ζ _ ↦ hA1 ζ,
    hbest_eq, hDC, hLip, hξ₁_eq, ?_⟩
  rw [hξ₁_eq, bregmanDistBest_def, bregmanDistBest_def, hbest_eq, Set.image_singleton,
    Set.image_singleton, csInf_singleton, csInf_singleton, bregmanDivergence_half_norm_sq,
    bregmanDivergence_half_norm_sq]
  simp only [zero_sub, norm_neg, norm_sq_eucl1]; simp; norm_num

end Note3

end Papers.arxiv_2508_17687
