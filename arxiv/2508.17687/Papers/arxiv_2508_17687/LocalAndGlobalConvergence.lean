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

/-!
# Local and Global Convergence, Quasi-Stationarity, and Nonlinear Céa's Lemma

Formalization of `arXiv:2508.17687v2` (§4.1.2–§4.3, Appendix B): Hölder–Nesterov quadratic
upper bounds (`7.proofs.tex`:40–51), Lemma 3, Lemma 4, Lemma 5, and Corollary 1. Formalization
notes: `β(·)` in Lemma 3 is evaluated at `ξNext` /
`(traj (k + 1)).2`, Lemma 4 uses the gradient Lipschitz constant `Lψ` of `ψ` (`Lψ = 1` for
Euclidean `ψ(z) = (1 / 2) * ‖z‖ ^ 2`), and Lemma 5 assumes `Lred`-Lipschitz `∇K^red` on `X`.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_17687

open Filter Matrix Optimization Set VariationalAnalysis
open scoped InnerProductSpace Topology

/-! ### Hölder–Nesterov quadratic upper bound (`7.proofs.tex` lines 40–51) -/
section HolderQuadratic
variable {U XAmb : Type*} {nL : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup XAmb] [InnerProductSpace ℝ XAmb] [CompleteSpace XAmb]
  {a : U →L[ℝ] U →L[ℝ] ℝ} {ℓ : StrongDual ℝ U} {ϕ : XAmb → Fin nL → U}
  {w : EuclideanSpace ℝ (Fin nL)} {X : Set XAmb} {ν L : ℝ}

private lemma discreteEnergy_hasHolderGradOn (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) (hL : 0 ≤ L)
    (hK_diff : ∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ)
    (hK_hol : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
      ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₁ - fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₂‖ ≤
        L * ‖ζ₁ - ζ₂‖ ^ ν) :
    HasHolderGradOn ν L (discreteEnergy a ℓ ϕ w)
      (fun ζ ↦ (InnerProductSpace.toDual ℝ XAmb).symm (fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ))
      X := by
  refine ⟨hν₀.le, hν₁, hL, fun ζ hζ ↦ ?_, fun ζ₁ hζ₁ ζ₂ hζ₂ ↦ ?_⟩
  · have h_eq : innerSL ℝ ((InnerProductSpace.toDual ℝ XAmb).symm
        (fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ)) = fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ := by
      ext z; simp only [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply]
    rw [h_eq]; exact (hK_diff ζ hζ).hasFDerivAt
  · rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hK_hol ζ₂ hζ₂ ζ₁ hζ₁

/-- Hölder–Taylor upper bound on `discreteEnergy` over a convex domain `X` (`7.proofs.tex`:42). -/
theorem discreteEnergy_le_holder_taylor (hX_conv : Convex ℝ X) (hν₀ : 0 < ν) (hν₁ : ν ≤ 1)
    (hL : 0 ≤ L) (hK_diff : ∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ)
    (hK_hol : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
      ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₁ - fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₂‖ ≤
        L * ‖ζ₁ - ζ₂‖ ^ ν) {ξ η : XAmb} (hξ : ξ ∈ X) (hη : η ∈ X) :
    discreteEnergy a ℓ ϕ w η ≤ discreteEnergy a ℓ ϕ w ξ +
      fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ (η - ξ) + (L / (1 + ν)) * ‖η - ξ‖ ^ (1 + ν) := by
  simpa only [InnerProductSpace.toDual_symm_apply, norm_sub_rev ξ η] using
    ((discreteEnergy_hasHolderGradOn hν₀ hν₁ hL hK_diff hK_hol).hasHolderCurvatureOn
      hX_conv).apply_le hξ hη

/-- Nesterov inexact quadratic upper bound on `discreteEnergy` (`7.proofs.tex`:48–51). -/
theorem discreteEnergy_le_holder_quadratic (hX_conv : Convex ℝ X) (hν₀ : 0 < ν) (hν₁ : ν ≤ 1)
    (hL : 0 ≤ L) (hK_diff : ∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ)
    (hK_hol : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
      ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₁ - fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₂‖ ≤
        L * ‖ζ₁ - ζ₂‖ ^ ν) {ξ η : XAmb} (hξ : ξ ∈ X) (hη : η ∈ X)
    {ε : ℝ} (hε : 0 < ε ∨ (ν = 1 ∧ ε = 0)) :
    discreteEnergy a ℓ ϕ w η ≤ discreteEnergy a ℓ ϕ w ξ +
      fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ (η - ξ) +
      (1 / 2 : ℝ) * holderLipScale ν ε L * ‖η - ξ‖ ^ 2 + ε := by
  rcases hε with hε_pos | ⟨rfl, rfl⟩
  · have hle := (discreteEnergy_hasHolderGradOn hν₀ hν₁ hL hK_diff hK_hol
      ).apply_le_add_inner_add_div_norm_sq hX_conv (by linarith : 0 < 2 * ε)
      (holderLipScale_def ν ε L).symm.le hξ hη
    simp only [InnerProductSpace.toDual_symm_apply] at hle; linarith
  · have ht := discreteEnergy_le_holder_taylor hX_conv hν₀ hν₁ hL hK_diff hK_hol hξ hη
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at ht; rw [holderLipScale_one]; linarith
end HolderQuadratic

private lemma holderLipScale_pos_of_pos {ν ε L : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) (hL : 0 < L)
    (hε : 0 < ε ∨ (ν = 1 ∧ ε = 0)) : 0 < holderLipScale ν ε L := by
  rcases hε with hε_pos | ⟨rfl, _⟩
  · rw [holderLipScale_def]; exact Optimization.holderQuadraticScale_pos hν₀.le hν₁ hL (by linarith)
  · rw [holderLipScale_one]; exact hL

private lemma holderLipScale_mono_of_le {ν ε L₁ L₂ : ℝ} (hν₀ : 0 < ν) (hν₁ : ν ≤ 1)
    (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) (hε : 0 < ε ∨ (ν = 1 ∧ ε = 0)) :
    holderLipScale ν ε L₁ ≤ holderLipScale ν ε L₂ := by
  rcases hε with hε_pos | ⟨rfl, _⟩
  · rw [holderLipScale_def, holderLipScale_def]
    exact Optimization.holderQuadraticScale_mono_const hν₀.le hν₁ (by linarith) hL₁ hL
  · rw [holderLipScale_one, holderLipScale_one]; exact hL

private lemma alternatingTrajectory_snd_mem {U XAmb : Type*} {nL : ℕ} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb]
    (a : U →L[ℝ] U →L[ℝ] ℝ) (ℓ : StrongDual ℝ U) (ϕ : XAmb → Fin nL → U) {ψ : XAmb → ℝ}
    {X : Set XAmb} (hX_comp : IsCompact X) (hψ_diff : ∀ ζ ∈ X, DifferentiableAt ℝ ψ ζ)
    (updateLin : EuclideanSpace ℝ (Fin nL) → XAmb → EuclideanSpace ℝ (Fin nL))
    (γ : ℕ → ℝ) (w₀ : EuclideanSpace ℝ (Fin nL)) {ξ₀ : XAmb} (hξ₀ : ξ₀ ∈ X) (k : ℕ) :
    (alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀ k).2 ∈ X := by
  induction k with
  | zero => rw [alternatingTrajectory_zero]; exact hξ₀
  | succ k ih =>
    rw [alternatingTrajectory_succ]; exact mirrorDescentStep_mem a ℓ ϕ _ hX_comp hψ_diff ih (γ k)

/-! ### Local convergence of alternating mirror descent (Lemma 3)
-/
section LocalConvergence
variable {U XAmb : Type*} {nL : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup XAmb] [InnerProductSpace ℝ XAmb] [CompleteSpace XAmb]
  {a : U →L[ℝ] U →L[ℝ] ℝ} {ℓ : StrongDual ℝ U} {ϕ : XAmb → Fin nL → U} {ψ : XAmb → ℝ}
  {X : Set XAmb} {μ ν ε : ℝ}

section OneStepLocal
variable {L : ℝ} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hμ : 0 < μ)
  (hψ_sc : StrongConvexOn X μ ψ) (hψ_diff : ∀ ζ ∈ X, DifferentiableAt ℝ ψ ζ)
  (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) (hL : 0 ≤ L) {w : EuclideanSpace ℝ (Fin nL)}
  (hK_diff : ∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ)
  (hK_hol : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₁ -
    fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₂‖ ≤ L * ‖ζ₁ - ζ₂‖ ^ ν)
  {ξ : XAmb} (hξ : ξ ∈ X) {γ : ℝ} (hγ : 0 < γ) (hε : 0 < ε ∨ (ν = 1 ∧ ε = 0))
include hX_comp hX_conv hμ hψ_sc hψ_diff hν₀ hν₁ hL hK_diff hK_hol hξ hγ hε

/-- One-step nonlinear mirror-descent energy decrease (`4.convergence.tex`:198). -/
theorem discreteEnergy_mirrorDescentStep_le :
    let ξNext := mirrorDescentStep ψ X a ℓ ϕ w ξ γ
    discreteEnergy a ℓ ϕ w ξNext ≤ discreteEnergy a ℓ ϕ w ξ -
      (1 / 2 : ℝ) * γ * (2 * μ - γ * holderLipScale ν ε L) *
        ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 + ε := by
  intro ξNext; have hξNext := mirrorDescentStep_mem a ℓ ϕ w hX_comp hψ_diff hξ γ
  have hquad : discreteEnergy a ℓ ϕ w ξNext ≤ discreteEnergy a ℓ ϕ w ξ +
      fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ (ξNext - ξ) +
      (1 / 2 : ℝ) * holderLipScale ν ε L * ‖ξNext - ξ‖ ^ 2 + ε :=
    discreteEnergy_le_holder_quadratic hX_conv hν₀ hν₁ hL hK_diff hK_hol hξ hξNext hε
  have hvi : -(γ * fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ (ξ - ξNext)) -
      fderiv ℝ ψ ξNext (ξ - ξNext) + fderiv ℝ ψ ξ (ξ - ξNext) ≤ 0 := by
    simpa only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul] using
      (mem_frechetNormalCone_iff_of_convex hX_conv hξNext).mp
        (mirrorDescentStep_mem_frechetNormalCone a ℓ ϕ w hX_comp hμ hψ_sc hψ_diff hξ γ) ξ hξ
  have hmono := (strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt hX_conv
    (fun z hz ↦ (hψ_diff z hz).hasFDerivAt.hasFDerivWithinAt)).mp hψ_sc ξNext hξNext ξ hξ
  rw [show ξ - ξNext = -(ξNext - ξ) by abel, map_neg, map_neg, map_neg] at hvi
  rw [sub_apply] at hmono
  have hdiv : fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ (ξNext - ξ) ≤ -(μ / γ) * ‖ξNext - ξ‖ ^ 2 :=
    le_of_mul_le_mul_left
      ((by linarith : γ * _ ≤ -(μ * ‖ξNext - ξ‖ ^ 2)).trans_eq (by field_simp [hγ.ne'])) hγ
  have hcomb : -(μ / γ) * ‖ξNext - ξ‖ ^ 2 + (1 / 2 : ℝ) * holderLipScale ν ε L * ‖ξNext - ξ‖ ^ 2 =
      -(1 / 2 : ℝ) * γ * (2 * μ - γ * holderLipScale ν ε L) *
        ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 := by
    rw [show ‖ξNext - ξ‖ ^ 2 = γ ^ 2 * ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 by
      rw [show ‖ξNext - ξ‖ = γ * ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ by
        rw [norm_gradientMap, abs_of_pos hγ, norm_sub_rev ξ ξNext]; field_simp [hγ.ne']]; ring]
    field_simp [hγ.ne']; ring
  linarith

/-- One-step alternating local convergence inequality (`4.convergence.tex`:176, Note 1). -/
theorem discreteEnergy_step_le_local_convergence
    {updateLin : EuclideanSpace ℝ (Fin nL) → XAmb → EuclideanSpace ℝ (Fin nL)} {β : ℝ}
    (_hβ : 0 < β)
    (hlin : discreteEnergy a ℓ ϕ (updateLin w (mirrorDescentStep ψ X a ℓ ϕ w ξ γ))
        (mirrorDescentStep ψ X a ℓ ϕ w ξ γ) ≤
      discreteEnergy a ℓ ϕ w (mirrorDescentStep ψ X a ℓ ϕ w ξ γ) - (1 / 2 : ℝ) * β⁻¹ *
        ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v (mirrorDescentStep ψ X a ℓ ϕ w ξ γ)) w‖ ^ 2) :
    let ξNext := mirrorDescentStep ψ X a ℓ ϕ w ξ γ
    discreteEnergy a ℓ ϕ (updateLin w ξNext) ξNext ≤ discreteEnergy a ℓ ϕ w ξ -
      (1 / 2 : ℝ) * γ * (2 * μ - γ * holderLipScale ν ε L) *
        ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 -
      (1 / 2 : ℝ) * β⁻¹ * ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξNext) w‖ ^ 2 + ε := by
  have hmd := discreteEnergy_mirrorDescentStep_le hX_comp hX_conv hμ hψ_sc hψ_diff hν₀ hν₁ hL
    hK_diff hK_hol hξ hγ hε; dsimp only at hmd ⊢; linarith

/-- Specialization of `discreteEnergy_step_le_local_convergence` to `fullLinearUpdate`. -/
theorem discreteEnergy_step_le_fullLinearUpdate {α : ℝ} (ha_symm : ∀ x y : U, a x y = a y x)
    (hα : 0 < α) (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (hω : ∀ ζ ∈ X, 0 < gramMinEig ϕ ζ) :
    let ξNext := mirrorDescentStep ψ X a ℓ ϕ w ξ γ
    discreteEnergy a ℓ ϕ (fullLinearUpdate a ℓ ϕ w ξNext) ξNext ≤ discreteEnergy a ℓ ϕ w ξ -
      (1 / 2 : ℝ) * γ * (2 * μ - γ * holderLipScale ν ε L) *
        ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 -
      (1 / 2 : ℝ) * (stiffnessMaxEig a ϕ ξNext)⁻¹ *
        ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξNext) w‖ ^ 2 + ε := by
  intro ξNext; have hωN := hω ξNext (mirrorDescentStep_mem a ℓ ϕ w hX_comp hψ_diff hξ γ)
  exact discreteEnergy_step_le_local_convergence hX_comp hX_conv hμ hψ_sc hψ_diff hν₀ hν₁ hL
    hK_diff hK_hol hξ hγ hε (stiffnessMaxEig_pos ha_symm hα ha_coer hωN)
    (discreteEnergy_fullLinearUpdate_le ha_symm hα ha_coer hωN ℓ w)

/-- Specialization of `discreteEnergy_step_le_local_convergence` to `steepestDescentUpdate`. -/
theorem discreteEnergy_step_le_steepestDescentUpdate {α : ℝ} (ha_symm : ∀ x y : U, a x y = a y x)
    (hα : 0 < α) (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) (hω : ∀ ζ ∈ X, 0 < gramMinEig ϕ ζ) :
    let ξNext := mirrorDescentStep ψ X a ℓ ϕ w ξ γ
    discreteEnergy a ℓ ϕ (steepestDescentUpdate a ℓ ϕ w ξNext) ξNext ≤ discreteEnergy a ℓ ϕ w ξ -
      (1 / 2 : ℝ) * γ * (2 * μ - γ * holderLipScale ν ε L) *
        ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 -
      (1 / 2 : ℝ) * (stiffnessMaxEig a ϕ ξNext)⁻¹ *
        ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξNext) w‖ ^ 2 + ε := by
  intro ξNext; have hωN := hω ξNext (mirrorDescentStep_mem a ℓ ϕ w hX_comp hψ_diff hξ γ)
  exact discreteEnergy_step_le_local_convergence hX_comp hX_conv hμ hψ_sc hψ_diff hν₀ hν₁ hL
    hK_diff hK_hol hξ hγ hε (stiffnessMaxEig_pos ha_symm hα ha_coer hωN)
    (discreteEnergy_steepestDescentUpdate_le ha_symm hα ha_coer hωN ℓ w)
end OneStepLocal

section MultiStepLocal
variable {α : ℝ} (hα : 0 < α) (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u)
  (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hμ : 0 < μ) (hψ_sc : StrongConvexOn X μ ψ)
  (hψ_diff : ∀ ζ ∈ X, DifferentiableAt ℝ ψ ζ) (hν₀ : 0 < ν) (hν₁ : ν ≤ 1)
  (hε : 0 < ε ∨ (ν = 1 ∧ ε = 0)) {L : EuclideanSpace ℝ (Fin nL) → ℝ} (hL_nn : ∀ w, 0 ≤ L w)
  (hK_diff : ∀ w, ∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ)
  (hK_hol : ∀ w, ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₁ -
    fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₂‖ ≤ L w * ‖ζ₁ - ζ₂‖ ^ ν)
  {updateLin : EuclideanSpace ℝ (Fin nL) → XAmb → EuclideanSpace ℝ (Fin nL)} {β : XAmb → ℝ}
  (hlin : ∀ w, ∀ ζ ∈ X, discreteEnergy a ℓ ϕ (updateLin w ζ) ζ ≤ discreteEnergy a ℓ ϕ w ζ -
    (1 / 2 : ℝ) * (β ζ)⁻¹ * ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ζ) w‖ ^ 2)
  {γ : ℕ → ℝ} {w₀ : EuclideanSpace ℝ (Fin nL)} {ξ₀ : XAmb} {n : ℕ} (hn : 0 < n) (hξ₀ : ξ₀ ∈ X)
include hα ha_coer hX_comp hX_conv hμ hψ_sc hψ_diff hν₀ hν₁ hε hL_nn hK_diff hK_hol hlin hn hξ₀

/-- `Finset.inf'` formulation of Lemma 3 (`4.convergence.tex`:180, Formalization Note 1). -/
theorem min_grad_sq_inf'_le_local_convergence (hγ : ∀ k < n, 0 < γ k)
    (hβ_pos : ∀ k < n,
      0 < β (alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀ (k + 1)).2)
    (hstep : ∀ k < n,
      let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
      γ k * holderLipScale ν ε (L (traj k).1) ≤ 2 * μ)
    (hSn : 0 < ∑ k ∈ Finset.range n,
      let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
      min (γ k * (2 * μ - γ k * holderLipScale ν ε (L (traj k).1))) (β (traj (k + 1)).2)⁻¹) :
    let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
    let Sn := ∑ k ∈ Finset.range n,
      min (γ k * (2 * μ - γ k * holderLipScale ν ε (L (traj k).1))) (β (traj (k + 1)).2)⁻¹
    (Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn.ne')
      (fun k ↦ ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) (traj k).1 (traj k).2 (γ k)‖ ^ 2 +
        ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v (traj (k + 1)).2) (traj k).1‖ ^ 2) ≤
      2 * (discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergyInf a ℓ ϕ X + n * ε) / Sn := by
  intro traj Sn
  let g : ℕ → ℝ := fun k ↦
    ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) (traj k).1 (traj k).2 (γ k)‖ ^ 2 +
      ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v (traj (k + 1)).2) (traj k).1‖ ^ 2
  let c : ℕ → ℝ := fun k ↦
    min (γ k * (2 * μ - γ k * holderLipScale ν ε (L (traj k).1))) (β (traj (k + 1)).2)⁻¹
  have hmem := alternatingTrajectory_snd_mem a ℓ ϕ hX_comp hψ_diff updateLin γ w₀ hξ₀
  have hterm : ∀ k < n, c k * g k ≤ 2 * (discreteEnergy a ℓ ϕ (traj k).1 (traj k).2 -
      discreteEnergy a ℓ ϕ (traj (k + 1)).1 (traj (k + 1)).2 + ε) := fun k hk ↦ by
    have hs2 : (traj (k + 1)).2 = mirrorDescentStep ψ X a ℓ ϕ (traj k).1 (traj k).2 (γ k) := by
      simp [traj, alternatingTrajectory_succ]
    have hs1 : (traj (k + 1)).1 = updateLin (traj k).1 (traj (k + 1)).2 := by
      simp [traj, alternatingTrajectory_succ]
    have hβk := hβ_pos k hk; have hlink := hlin (traj k).1 (traj (k + 1)).2 (hmem (k + 1))
    rw [hs2] at hβk hlink
    have hst := discreteEnergy_step_le_local_convergence hX_comp hX_conv hμ hψ_sc hψ_diff hν₀ hν₁
      (hL_nn (traj k).1) (hK_diff (traj k).1) (hK_hol (traj k).1) (hmem k) (hγ k hk) hε hβk
      hlink; dsimp only at hst; rw [← hs2, ← hs1] at hst
    have h1 := mul_le_mul_of_nonneg_right (show c k ≤ _ from min_le_left _ _)
      (sq_nonneg ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) (traj k).1 (traj k).2 (γ k)‖)
    have h2 := mul_le_mul_of_nonneg_right (show c k ≤ _ from min_le_right _ _)
      (sq_nonneg ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v (traj (k + 1)).2) (traj k).1‖)
    dsimp only [g]; linarith
  have htele : ∑ k ∈ Finset.range n, (discreteEnergy a ℓ ϕ (traj k).1 (traj k).2 -
      discreteEnergy a ℓ ϕ (traj (k + 1)).1 (traj (k + 1)).2) =
      discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergy a ℓ ϕ (traj n).1 (traj n).2 := by
    simpa [traj] using
      Finset.sum_range_sub' (fun k ↦ discreteEnergy a ℓ ϕ (traj k).1 (traj k).2) n
  refine (le_div_iff₀' hSn).mpr ?_
  calc Sn * (Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn.ne') g
      = ∑ k ∈ Finset.range n,
          c k * (Finset.range n).inf' (Finset.nonempty_range_iff.mpr hn.ne') g :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ k ∈ Finset.range n, c k * g k := Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le g hk)
          (le_min (mul_nonneg (hγ k (Finset.mem_range.mp hk)).le
            (by linarith [hstep k (Finset.mem_range.mp hk)]))
            (inv_nonneg.mpr (hβ_pos k (Finset.mem_range.mp hk)).le))
    _ ≤ ∑ k ∈ Finset.range n,
          2 * (discreteEnergy a ℓ ϕ (traj k).1 (traj k).2 -
            discreteEnergy a ℓ ϕ (traj (k + 1)).1 (traj (k + 1)).2 + ε) :=
        Finset.sum_le_sum fun k hk ↦ hterm k (Finset.mem_range.mp hk)
    _ = 2 * (discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergy a ℓ ϕ (traj n).1 (traj n).2 +
          n * ε) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, htele, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 * (discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergyInf a ℓ ϕ X + n * ε) := by
        linarith [discreteEnergyInf_le_discreteEnergy hα ha_coer ℓ ϕ (traj n).1 (hmem n)]

/-- Existential formulation of Lemma 3 (`4.convergence.tex`:180, Formalization Note 1). -/
theorem min_grad_sq_le_local_convergence (hγ : ∀ k < n, 0 < γ k)
    (hβ_pos : ∀ k < n,
      0 < β (alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀ (k + 1)).2)
    (hstep : ∀ k < n,
      let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
      γ k * holderLipScale ν ε (L (traj k).1) ≤ 2 * μ)
    (hSn : 0 < ∑ k ∈ Finset.range n,
      let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
      min (γ k * (2 * μ - γ k * holderLipScale ν ε (L (traj k).1))) (β (traj (k + 1)).2)⁻¹) :
    let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
    let Sn := ∑ k ∈ Finset.range n,
      min (γ k * (2 * μ - γ k * holderLipScale ν ε (L (traj k).1))) (β (traj (k + 1)).2)⁻¹
    ∃ k < n,
      ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) (traj k).1 (traj k).2 (γ k)‖ ^ 2 +
        ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v (traj (k + 1)).2) (traj k).1‖ ^ 2 ≤
        2 * (discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergyInf a ℓ ϕ X + n * ε) / Sn := by
  intro traj Sn; obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_iff.mpr hn.ne')
    (fun k ↦ ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) (traj k).1 (traj k).2 (γ k)‖ ^ 2 +
      ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v (traj (k + 1)).2) (traj k).1‖ ^ 2)
  exact ⟨k, Finset.mem_range.mp hk_mem, hk_eq ▸ min_grad_sq_inf'_le_local_convergence hα ha_coer
    hX_comp hX_conv hμ hψ_sc hψ_diff hν₀ hν₁ hε hL_nn hK_diff hK_hol hlin hn hξ₀ hγ hβ_pos
    hstep hSn⟩

/-- Uniform-stepsize bound from Lemma 3 (`4.convergence.tex`:188–190). -/
theorem min_grad_sq_le_uniform_stepsize {ζ Lmax βmax : ℝ} (hζ₀ : 0 < ζ) (hζ₂ : ζ < 2)
    (hLmax : 0 < Lmax) (hβmax : 0 < βmax)
    (hγ_eq : ∀ k < n,
      let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
      γ k = ζ * μ / holderLipScale ν ε (L (traj k).1))
    (hL_bound : ∀ k < n,
      let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
      0 < L (traj k).1 ∧ L (traj k).1 ≤ Lmax)
    (hβ_bound : ∀ k < n,
      let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
      0 < β (traj (k + 1)).2 ∧ β (traj (k + 1)).2 ≤ βmax) :
    let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
    ∃ k < n,
      ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) (traj k).1 (traj k).2 (γ k)‖ ^ 2 +
        ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v (traj (k + 1)).2) (traj k).1‖ ^ 2 ≤
        2 * (discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergyInf a ℓ ϕ X + n * ε) /
          (n * min (μ ^ 2 * ζ * (2 - ζ) * (holderLipScale ν ε Lmax)⁻¹) βmax⁻¹) := by
  intro traj; set Ltilde := holderLipScale ν ε Lmax
  have hLtilde_pos : 0 < Ltilde := holderLipScale_pos_of_pos hν₀ hν₁ hLmax hε
  have hm_pos : 0 < min (μ ^ 2 * ζ * (2 - ζ) * Ltilde⁻¹) βmax⁻¹ := lt_min (mul_pos (mul_pos
    (mul_pos (sq_pos_of_pos hμ) hζ₀) (sub_pos.mpr hζ₂)) (inv_pos.mpr hLtilde_pos))
    (inv_pos.mpr hβmax)
  have hγ_pos : ∀ k < n, 0 < γ k := fun k hk ↦ (hγ_eq k hk).symm ▸ div_pos (mul_pos hζ₀ hμ)
    (holderLipScale_pos_of_pos hν₀ hν₁ (hL_bound k hk).1 hε)
  have hstep : ∀ k < n, γ k * holderLipScale ν ε (L (traj k).1) ≤ 2 * μ := fun k hk ↦ by
    have hLk := holderLipScale_pos_of_pos hν₀ hν₁ (hL_bound k hk).1 hε
    rw [hγ_eq k hk, div_mul_cancel₀ _ hLk.ne']; nlinarith
  set m := min (μ ^ 2 * ζ * (2 - ζ) * Ltilde⁻¹) βmax⁻¹
  have hconst : (n : ℝ) * m = ∑ _k ∈ Finset.range n, m := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hSn_ge : (n : ℝ) * m ≤ ∑ k ∈ Finset.range n,
      min (γ k * (2 * μ - γ k * holderLipScale ν ε (L (traj k).1))) (β (traj (k + 1)).2)⁻¹ :=
    hconst.trans_le <| Finset.sum_le_sum fun k hk ↦ by
      have hk' := Finset.mem_range.mp hk; set Lk := holderLipScale ν ε (L (traj k).1)
      have hLk_pos : 0 < Lk := holderLipScale_pos_of_pos hν₀ hν₁ (hL_bound k hk').1 hε
      have hA_eq : γ k * (2 * μ - γ k * Lk) = μ ^ 2 * ζ * (2 - ζ) * Lk⁻¹ := by
        rw [show γ k = ζ * μ / Lk from hγ_eq k hk']; field_simp [hLk_pos.ne']
      exact min_le_min (hA_eq ▸ mul_le_mul_of_nonneg_left ((inv_le_inv₀ hLtilde_pos hLk_pos).mpr
        (holderLipScale_mono_of_le hν₀ hν₁ (hL_bound k hk').1.le (hL_bound k hk').2 hε))
        (mul_nonneg (mul_nonneg (sq_nonneg _) hζ₀.le) (sub_pos.mpr hζ₂).le))
        ((inv_le_inv₀ hβmax (hβ_bound k hk').1).mpr (hβ_bound k hk').2)
  obtain ⟨k, hk, hle⟩ := min_grad_sq_le_local_convergence hα ha_coer hX_comp hX_conv hμ hψ_sc
    hψ_diff hν₀ hν₁ hε hL_nn hK_diff hK_hol hlin hn hξ₀ hγ_pos (fun k hk ↦ (hβ_bound k hk).1)
    hstep (lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) hm_pos) hSn_ge)
  have hε_nn : 0 ≤ ε := by rcases hε with h | ⟨_, rfl⟩; exacts [h.le, le_rfl]
  have hnum_nn : 0 ≤ 2 * (discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergyInf a ℓ ϕ X + n * ε) := by
    linarith [discreteEnergyInf_le_discreteEnergy hα ha_coer ℓ ϕ w₀ hξ₀,
      mul_nonneg (Nat.cast_nonneg n) hε_nn]
  exact ⟨k, hk, hle.trans (div_le_div_of_nonneg_left hnum_nn
    (mul_pos (Nat.cast_pos.mpr hn) hm_pos) hSn_ge)⟩
end MultiStepLocal
end LocalConvergence

/-! ### Quasi-stationarity surrogate and iteration complexity (Lemma 4) -/
section QuasiStationarity
variable {U XAmb : Type*} {nL : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup XAmb] [InnerProductSpace ℝ XAmb] [CompleteSpace XAmb]
  {a : U →L[ℝ] U →L[ℝ] ℝ} {ℓ : StrongDual ℝ U} {ϕ : XAmb → Fin nL → U} {ψ : XAmb → ℝ}
  {X : Set XAmb}

section SurrogatePoint
variable {μ Lψ ν L : ℝ} (hX_comp : IsCompact X) (hμ : 0 < μ) (hψ_sc : StrongConvexOn X μ ψ)
  (hψ_diff : ∀ ζ ∈ X, DifferentiableAt ℝ ψ ζ)
  (hψ_lip : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, ‖fderiv ℝ ψ ζ₁ - fderiv ℝ ψ ζ₂‖ ≤ Lψ * ‖ζ₁ - ζ₂‖)
  (hν₀ : 0 < ν) (hL : 0 ≤ L) {w : EuclideanSpace ℝ (Fin nL)}
  (hK_hol : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₁ -
    fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₂‖ ≤ L * ‖ζ₁ - ζ₂‖ ^ ν)
  {ξ : XAmb} (hξ : ξ ∈ X) {γ : ℝ} (hγ : 0 < γ)
include hX_comp hμ hψ_sc hψ_diff hψ_lip hν₀ hL hK_hol hξ hγ

/-- Normal-cone distance bound for a mirror-descent step (`7.proofs.tex`:84–93, Note 2). -/
theorem surrogate_normalCone_bound (_hX_conv : Convex ℝ X) (_hν₁ : ν ≤ 1)
    (_hK_diff : ∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ) (hLψ : 0 ≤ Lψ) :
    let ξNext := mirrorDescentStep ψ X a ℓ ϕ w ξ γ
    let c := Real.sqrt (‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 +
      ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξNext) w‖ ^ 2)
    ξNext ∈ X ∧ ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξNext) w‖ ≤ c ∧
      ∃ v ∈ VariationalAnalysis.frechetNormalCone X ξNext,
        ‖-fderiv ℝ (discreteEnergy a ℓ ϕ w) ξNext - v‖ ≤ L * (γ * c) ^ ν + Lψ * c := by
  intro ξNext c; have hξNext := mirrorDescentStep_mem a ℓ ϕ w hX_comp hψ_diff hξ γ
  have hW_le : ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξNext) w‖ ≤ c :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
  have hG_le : ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ≤ c :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  have hdisp : ‖ξNext - ξ‖ ≤ γ * c := by
    rw [show ‖ξNext - ξ‖ = γ * ‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ by
      rw [norm_gradientMap, abs_of_pos hγ, norm_sub_rev ξ ξNext]; field_simp [hγ.ne']]
    exact mul_le_mul_of_nonneg_left hG_le hγ.le
  let v : StrongDual ℝ XAmb := γ⁻¹ •
    (-(γ • fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ) - fderiv ℝ ψ ξNext + fderiv ℝ ψ ξ)
  have hv_eq : -fderiv ℝ (discreteEnergy a ℓ ϕ w) ξNext - v =
      (fderiv ℝ (discreteEnergy a ℓ ϕ w) ξ - fderiv ℝ (discreteEnergy a ℓ ϕ w) ξNext) +
        γ⁻¹ • (fderiv ℝ ψ ξNext - fderiv ℝ ψ ξ) := by
    ext z; simp only [v, sub_apply, add_apply, neg_apply, smul_apply, smul_eq_mul]
    field_simp [hγ.ne']; ring
  refine ⟨hξNext, hW_le, v, VariationalAnalysis.smul_mem_frechetNormalCone (inv_nonneg.mpr hγ.le)
    (mirrorDescentStep_mem_frechetNormalCone a ℓ ϕ w hX_comp hμ hψ_sc hψ_diff hξ γ), ?_⟩
  rw [hv_eq]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_sub_rev ξ ξNext ▸ hK_hol ξ hξ ξNext hξNext).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdisp hν₀.le) hL)
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hγ.le)]
    exact (mul_le_mul_of_nonneg_left ((hψ_lip ξNext hξNext ξ hξ).trans
      (mul_le_mul_of_nonneg_left hdisp hLψ)) (inv_nonneg.mpr hγ.le)).trans_eq
      (by field_simp [hγ.ne'])

/-- Unconditional quasi-stationarity with radius `max c (L * (γ * c) ^ ν + Lψ * c)`. -/
theorem isQuasiStationaryPoint_mirrorDescentStep_max (_hX_conv : Convex ℝ X) (_hν₁ : ν ≤ 1)
    (_hK_diff : ∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ) (hLψ : 0 ≤ Lψ) :
    let ξNext := mirrorDescentStep ψ X a ℓ ϕ w ξ γ
    let c := Real.sqrt (‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 +
      ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξNext) w‖ ^ 2)
    IsQuasiStationaryPoint a ℓ ϕ X (max c (L * (γ * c) ^ ν + Lψ * c)) w ξNext := by
  obtain ⟨hmem, hW, v, hv_mem, hv_norm⟩ := surrogate_normalCone_bound hX_comp hμ hψ_sc hψ_diff
    hψ_lip hν₀ hL hK_hol hξ hγ _hX_conv _hν₁ _hK_diff hLψ
  exact isQuasiStationaryPoint_iff.mpr
    ⟨hmem, hW.trans (le_max_left _ _), v, hv_mem, hv_norm.trans (le_max_right _ _)⟩

/-- Quasi-stationarity surrogate for `1 ≤ Lψ` (Lemma 4, Note 2). -/
theorem isQuasiStationaryPoint_mirrorDescentStep (_hX_conv : Convex ℝ X) (_hν₁ : ν ≤ 1)
    (_hK_diff : ∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ) (hLψ : 1 ≤ Lψ) :
    let ξNext := mirrorDescentStep ψ X a ℓ ϕ w ξ γ
    let c := Real.sqrt (‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 +
      ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξNext) w‖ ^ 2)
    IsQuasiStationaryPoint a ℓ ϕ X (L * (γ * c) ^ ν + Lψ * c) w ξNext := by
  intro ξNext c
  obtain ⟨hmem, hW, v, hv_mem, hv_norm⟩ := surrogate_normalCone_bound hX_comp hμ hψ_sc hψ_diff
    hψ_lip hν₀ hL hK_hol hξ hγ _hX_conv _hν₁ _hK_diff (zero_le_one.trans hLψ)
  have hc : 0 ≤ c := Real.sqrt_nonneg _; have h1 : c ≤ Lψ * c := by nlinarith
  exact isQuasiStationaryPoint_iff.mpr ⟨hmem, hW.trans (by
    linarith [mul_nonneg hL (Real.rpow_nonneg (mul_nonneg hγ.le hc) ν)]), v, hv_mem, hv_norm⟩
end SurrogatePoint

/-- Euclidean specialization (`ψ(z) = (1 / 2) * ‖z‖ ^ 2`, `μ = Lψ = 1`). -/
theorem isQuasiStationaryPoint_mirrorDescentStep_half_norm_sq {ν L : ℝ} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) (hL : 0 ≤ L) {w : EuclideanSpace ℝ (Fin nL)}
    (hK_diff : ∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ)
    (hK_hol : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₁ -
      fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₂‖ ≤ L * ‖ζ₁ - ζ₂‖ ^ ν)
    {ξ : XAmb} (hξ : ξ ∈ X) {γ : ℝ} (hγ : 0 < γ) :
    let ψ := fun z : XAmb ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let ξNext := mirrorDescentStep ψ X a ℓ ϕ w ξ γ
    let c := Real.sqrt (‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) w ξ γ‖ ^ 2 +
      ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ξNext) w‖ ^ 2)
    IsQuasiStationaryPoint a ℓ ϕ X (L * (γ * c) ^ ν + c) w ξNext := by
  have hψ_lip : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X,
      ‖fderiv ℝ (fun z : XAmb ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) ζ₁ -
        fderiv ℝ (fun z : XAmb ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) ζ₂‖ ≤ 1 * ‖ζ₁ - ζ₂‖ := fun ζ₁ _ ζ₂ _ ↦ by
    rw [(hasFDerivAt_half_norm_sq ζ₁).fderiv, (hasFDerivAt_half_norm_sq ζ₂).fderiv, one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply, ← inner_sub_left, Real.norm_eq_abs]
    exact abs_real_inner_le_norm (ζ₁ - ζ₂) v
  simpa only [one_mul] using isQuasiStationaryPoint_mirrorDescentStep hX_comp zero_lt_one
    (strongConvexOn_half_norm_sq hX_conv) (fun ζ _ ↦ (hasFDerivAt_half_norm_sq ζ).differentiableAt)
    hψ_lip hν₀ hL hK_hol hξ hγ hX_conv hν₁ hK_diff le_rfl

section Complexity
variable {α μ ζ Lmax βmax τ : ℝ} (hα : 0 < α) (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u)
  (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hμ : 0 < μ) (hψ_sc : StrongConvexOn X μ ψ)
  (hψ_diff : ∀ ζ' ∈ X, DifferentiableAt ℝ ψ ζ') (hζ₀ : 0 < ζ) (hζ₂ : ζ < 2) (hLmax : 0 < Lmax)
  (hβmax : 0 < βmax) (hτ : 0 < τ) {L : EuclideanSpace ℝ (Fin nL) → ℝ} (hL_nn : ∀ w, 0 ≤ L w)
  (hL_le : ∀ w, L w ≤ Lmax)
  (hK_diff : ∀ w, ∀ ζ' ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ')
  (hK_hol : ∀ w, ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, ‖fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₁ -
    fderiv ℝ (discreteEnergy a ℓ ϕ w) ζ₂‖ ≤ L w * ‖ζ₁ - ζ₂‖ ^ (1 : ℝ))
  {updateLin : EuclideanSpace ℝ (Fin nL) → XAmb → EuclideanSpace ℝ (Fin nL)} {β : XAmb → ℝ}
  (hβ_pos : ∀ ζ' ∈ X, 0 < β ζ') (hβ_le : ∀ ζ' ∈ X, β ζ' ≤ βmax)
  (hlin : ∀ w, ∀ ζ' ∈ X, discreteEnergy a ℓ ϕ (updateLin w ζ') ζ' ≤ discreteEnergy a ℓ ϕ w ζ' -
    (1 / 2 : ℝ) * (β ζ')⁻¹ * ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v ζ') w‖ ^ 2)
  {w₀ : EuclideanSpace ℝ (Fin nL)} {ξ₀ : XAmb} (hξ₀ : ξ₀ ∈ X) {n : ℕ} (hn : 0 < n)
include hα ha_coer hX_comp hX_conv hμ hψ_sc hψ_diff hζ₀ hζ₂ hLmax hβmax hτ hL_nn hL_le hK_diff
  hK_hol hβ_pos hβ_le hlin hξ₀ hn

/-- General iteration complexity bound (`0 ≤ Lψ`) for a `τ`-quasi-stationary point (`ν = 1`,
`4.convergence.tex`:225, Note 2), using `max 1 Lψ` to cover `0 < μ ≤ Lψ < 1`. -/
theorem exists_isQuasiStationaryPoint_of_iteration_complexity_max {Lψ : ℝ} (hLψ : 0 ≤ Lψ)
    (hψ_lip : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, ‖fderiv ℝ ψ ζ₁ - fderiv ℝ ψ ζ₂‖ ≤ Lψ * ‖ζ₁ - ζ₂‖)
    (hn_bound : 2 * (max 1 Lψ + ζ * μ) ^ 2 *
        (discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergyInf a ℓ ϕ X) /
        (τ ^ 2 * min (μ ^ 2 * ζ * (2 - ζ) * Lmax⁻¹) βmax⁻¹) ≤ n) :
    let γ : ℕ → ℝ := fun _ ↦ ζ * μ / Lmax
    let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
    ∃ k < n, IsQuasiStationaryPoint a ℓ ϕ X τ (traj k).1 (traj (k + 1)).2 := by
  intro γ traj
  have hγ_pos : ∀ k < n, 0 < γ k := fun _ _ ↦ div_pos (mul_pos hζ₀ hμ) hLmax
  have hmem := alternatingTrajectory_snd_mem a ℓ ϕ hX_comp hψ_diff updateLin γ w₀ hξ₀
  have hstep : ∀ k < n, γ k * holderLipScale 1 0 (L (traj k).1) ≤ 2 * μ := fun k _ ↦ by
    rw [holderLipScale_one]
    have hm := mul_le_mul_of_nonneg_left (hL_le (traj k).1) (div_pos (mul_pos hζ₀ hμ) hLmax).le
    rw [show γ k * Lmax = ζ * μ by dsimp only [γ]; field_simp [hLmax.ne']] at hm; nlinarith
  set mmin := min (μ ^ 2 * ζ * (2 - ζ) * Lmax⁻¹) βmax⁻¹
  have hm_pos : 0 < mmin := lt_min (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hμ) hζ₀)
    (sub_pos.mpr hζ₂)) (inv_pos.mpr hLmax)) (inv_pos.mpr hβmax)
  have hSn_ge : (n : ℝ) * mmin ≤ ∑ k ∈ Finset.range n,
      min (γ k * (2 * μ - γ k * holderLipScale 1 0 (L (traj k).1))) (β (traj (k + 1)).2)⁻¹ :=
    (by simp : (n : ℝ) * mmin = ∑ _k ∈ Finset.range n, mmin).trans_le <|
      Finset.sum_le_sum fun k hk ↦ by
        rw [holderLipScale_one]
        have h1 := mul_le_mul_of_nonneg_left (hL_le (traj k).1)
          (hγ_pos k (Finset.mem_range.mp hk)).le
        have heq : (ζ * μ / Lmax) * (2 * μ - (ζ * μ / Lmax) * Lmax) =
            μ ^ 2 * ζ * (2 - ζ) * Lmax⁻¹ := by field_simp [hLmax.ne']
        exact min_le_min (heq.symm.trans_le (mul_le_mul_of_nonneg_left (by linarith)
          (div_pos (mul_pos hζ₀ hμ) hLmax).le))
          ((inv_le_inv₀ hβmax (hβ_pos _ (hmem (k + 1)))).mpr (hβ_le _ (hmem (k + 1))))
  obtain ⟨k, hk, hgrad_sq⟩ := min_grad_sq_le_local_convergence hα ha_coer hX_comp hX_conv hμ
    hψ_sc hψ_diff zero_lt_one le_rfl (Or.inr ⟨rfl, rfl⟩) hL_nn hK_diff hK_hol hlin hn hξ₀
    hγ_pos (fun k _ ↦ hβ_pos _ (hmem (k + 1))) hstep
    (lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) hm_pos) hSn_ge)
  simp only [mul_zero, add_zero] at hgrad_sq
  have hk_succ : (traj (k + 1)).2 = mirrorDescentStep ψ X a ℓ ϕ (traj k).1 (traj k).2 (γ k) := by
    simp [traj, alternatingTrajectory_succ]
  set c := Real.sqrt (‖gradientMap (mirrorDescentStep ψ X a ℓ ϕ) (traj k).1 (traj k).2 (γ k)‖ ^ 2 +
    ‖fderiv ℝ (fun v ↦ discreteEnergy a ℓ ϕ v (traj (k + 1)).2) (traj k).1‖ ^ 2)
  have hc_bound : (max 1 Lψ + ζ * μ) * c ≤ τ := by
    have hc_sq : c ^ 2 ≤
        2 * (discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergyInf a ℓ ϕ X) / ((n : ℝ) * mmin) := by
      rw [Real.sq_sqrt (by positivity)]; exact hgrad_sq.trans (div_le_div_of_nonneg_left
        (by linarith [discreteEnergyInf_le_discreteEnergy hα ha_coer ℓ ϕ w₀ hξ₀])
        (mul_pos (Nat.cast_pos.mpr hn) hm_pos) hSn_ge)
    have hcross := (div_le_iff₀ (mul_pos (sq_pos_of_pos hτ) hm_pos)).mp hn_bound
    have h2 : (max 1 Lψ + ζ * μ) ^ 2 * (2 * (discreteEnergy a ℓ ϕ w₀ ξ₀ -
        discreteEnergyInf a ℓ ϕ X) / ((n : ℝ) * mmin)) ≤ τ ^ 2 := by
      rw [mul_div_assoc', div_le_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hm_pos)]; nlinarith
    rw [← Real.sqrt_sq (mul_nonneg (by positivity) (Real.sqrt_nonneg _)), ← Real.sqrt_sq hτ.le]
    exact Real.sqrt_le_sqrt
      (by rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hc_sq (sq_nonneg _)).trans h2)
  have hqs := isQuasiStationaryPoint_mirrorDescentStep_max hX_comp hμ hψ_sc hψ_diff hψ_lip
    zero_lt_one (hL_nn (traj k).1) (hK_hol (traj k).1) (hmem k) (hγ_pos k hk)
    hX_conv le_rfl (hK_diff (traj k).1) hLψ
  dsimp only at hqs; rw [← hk_succ] at hqs
  have hrad : max c (L (traj k).1 * (γ k * c) ^ (1 : ℝ) + Lψ * c) ≤ τ := by
    rw [Real.rpow_one]
    have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
    have hLk := mul_le_mul_of_nonneg_right (hL_le (traj k).1) (mul_nonneg (hγ_pos k hk).le hc_nn)
    have hγc : Lmax * (γ k * c) = ζ * μ * c := by dsimp only [γ]; field_simp [hLmax.ne']
    have h1 : c ≤ (max 1 Lψ + ζ * μ) * c := by
      nlinarith [le_max_left 1 Lψ, mul_nonneg (mul_nonneg hζ₀.le hμ.le) hc_nn]
    have h2 : L (traj k).1 * (γ k * c) + Lψ * c ≤ (max 1 Lψ + ζ * μ) * c := by
      nlinarith [le_max_right 1 Lψ]
    exact max_le (h1.trans hc_bound) (h2.trans hc_bound)
  rcases isQuasiStationaryPoint_iff.mp hqs with ⟨hm, hW, v, hv_mem, hv_norm⟩
  exact ⟨k, hk, isQuasiStationaryPoint_iff.mpr ⟨hm, hW.trans hrad, v, hv_mem, hv_norm.trans hrad⟩⟩

/-- Iteration complexity bound for a `τ`-quasi-stationary point (`ν = 1`, `4.convergence.tex`:225)
when `1 ≤ Lψ`. -/
theorem exists_isQuasiStationaryPoint_of_iteration_complexity {Lψ : ℝ} (hLψ : 1 ≤ Lψ)
    (hψ_lip : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, ‖fderiv ℝ ψ ζ₁ - fderiv ℝ ψ ζ₂‖ ≤ Lψ * ‖ζ₁ - ζ₂‖)
    (hn_bound : 2 * (Lψ + ζ * μ) ^ 2 * (discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergyInf a ℓ ϕ X) /
        (τ ^ 2 * min (μ ^ 2 * ζ * (2 - ζ) * Lmax⁻¹) βmax⁻¹) ≤ n) :
    let γ : ℕ → ℝ := fun _ ↦ ζ * μ / Lmax
    let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
    ∃ k < n, IsQuasiStationaryPoint a ℓ ϕ X τ (traj k).1 (traj (k + 1)).2 :=
  exists_isQuasiStationaryPoint_of_iteration_complexity_max hα ha_coer hX_comp hX_conv hμ hψ_sc
    hψ_diff hζ₀ hζ₂ hLmax hβmax hτ hL_nn hL_le hK_diff hK_hol hβ_pos hβ_le hlin hξ₀ hn
    (zero_le_one.trans hLψ) hψ_lip (by rwa [max_eq_right hLψ])

/-- Matching/Euclidean specialization (`Lψ = μ`, `1 ≤ μ`) recovering exact `E(τ)`
(`4.convergence.tex`:226). -/
theorem exists_isQuasiStationaryPoint_of_iteration_complexity_matching (hμ1 : 1 ≤ μ)
    (hψ_lip : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, ‖fderiv ℝ ψ ζ₁ - fderiv ℝ ψ ζ₂‖ ≤ μ * ‖ζ₁ - ζ₂‖)
    (hn_bound : 2 * μ ^ 2 * (1 + ζ) ^ 2 * (discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergyInf a ℓ ϕ X) /
        (τ ^ 2 * min (μ ^ 2 * ζ * (2 - ζ) * Lmax⁻¹) βmax⁻¹) ≤ n) :
    let γ : ℕ → ℝ := fun _ ↦ ζ * μ / Lmax
    let traj := alternatingTrajectory updateLin (mirrorDescentStep ψ X a ℓ ϕ) γ w₀ ξ₀
    ∃ k < n, IsQuasiStationaryPoint a ℓ ϕ X τ (traj k).1 (traj (k + 1)).2 := by
  have hbound' : 2 * (μ + ζ * μ) ^ 2 * (discreteEnergy a ℓ ϕ w₀ ξ₀ - discreteEnergyInf a ℓ ϕ X) /
      (τ ^ 2 * min (μ ^ 2 * ζ * (2 - ζ) * Lmax⁻¹) βmax⁻¹) ≤ n := by
    rwa [show 2 * (μ + ζ * μ) ^ 2 = 2 * μ ^ 2 * (1 + ζ) ^ 2 by ring]
  exact exists_isQuasiStationaryPoint_of_iteration_complexity hα ha_coer hX_comp hX_conv hμ hψ_sc
    hψ_diff hζ₀ hζ₂ hLmax hβmax hτ hL_nn hL_le hK_diff hK_hol hβ_pos hβ_le hlin hξ₀ hn hμ1
    hψ_lip hbound'
end Complexity

/-- Optimal step-size multiplier `ζ★` minimizing `(1 + ζ) ^ 2 / min (ζ * (2 - ζ) / r) 1` on
`(0, 2)` (`4.convergence.tex`:228–231). -/
theorem optimal_zeta_minimizes_complexity_prefactor {r : ℝ} (hr : 0 < r) :
    let ζStar := if r ≤ 3 / 4 then 1 - Real.sqrt (1 - r) else 1 / 2
    (0 < ζStar ∧ ζStar < 2) ∧ ∀ ζ ∈ Set.Ioo (0 : ℝ) 2,
      (1 + ζStar) ^ 2 / min (ζStar * (2 - ζStar) / r) 1 ≤
        (1 + ζ) ^ 2 / min (ζ * (2 - ζ) / r) 1 := by
  intro ζStar
  have hg1_ge_three : ∀ ζ ∈ Set.Ioo (0 : ℝ) 2, 3 * r ≤ r * (1 + ζ) ^ 2 / (ζ * (2 - ζ)) :=
    fun ζ hζ ↦ (le_div_iff₀ (mul_pos hζ.1 (sub_pos.mpr hζ.2))).mpr
      (by linarith [mul_nonneg hr.le (sq_nonneg (2 * ζ - 1))])
  have hf_ge_g1 : ∀ ζ ∈ Set.Ioo (0 : ℝ) 2,
      r * (1 + ζ) ^ 2 / (ζ * (2 - ζ)) ≤ (1 + ζ) ^ 2 / min (ζ * (2 - ζ) / r) 1 := fun ζ hζ ↦ by
    rw [div_le_div_iff₀ (mul_pos hζ.1 (sub_pos.mpr hζ.2))
      (lt_min (div_pos (mul_pos hζ.1 (sub_pos.mpr hζ.2)) hr) zero_lt_one)]
    have h2 := mul_le_mul_of_nonneg_left (min_le_left (ζ * (2 - ζ) / r) 1) hr.le
    rw [mul_div_cancel₀ _ hr.ne'] at h2; nlinarith [sq_nonneg (1 + ζ)]
  have hf_ge_g2 : ∀ ζ ∈ Set.Ioo (0 : ℝ) 2,
      (1 + ζ) ^ 2 ≤ (1 + ζ) ^ 2 / min (ζ * (2 - ζ) / r) 1 := fun ζ hζ ↦
    (le_div_iff₀ (lt_min (div_pos (mul_pos hζ.1 (sub_pos.mpr hζ.2)) hr) zero_lt_one)).mpr
      (mul_le_of_le_one_right (sq_nonneg _) (min_le_right _ _))
  by_cases hr34 : r ≤ 3 / 4
  · have hζStar_eq : ζStar = 1 - Real.sqrt (1 - r) := ite_eq_left_iff.mpr fun h ↦ absurd hr34 h
    have hsqrt_pos : 1 / 2 ≤ Real.sqrt (1 - r) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    have hsqrt_lt : Real.sqrt (1 - r) < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
    have hprod_eq : ζStar * (2 - ζStar) = r := by
      rw [hζStar_eq]; nlinarith [Real.sq_sqrt (show 0 ≤ 1 - r by linarith)]
    have hfStar : (1 + ζStar) ^ 2 / min (ζStar * (2 - ζStar) / r) 1 = (1 + ζStar) ^ 2 := by
      rw [hprod_eq, div_self hr.ne', min_self, div_one]
    refine ⟨⟨by rw [hζStar_eq]; linarith, by rw [hζStar_eq]; linarith⟩, fun ζ hζ ↦ ?_⟩; rw [hfStar]
    by_cases hcmp : ζStar ≤ ζ
    · exact (show (1 + ζStar) ^ 2 ≤ (1 + ζ) ^ 2 by rw [hζStar_eq] at hcmp ⊢; nlinarith).trans
        (hf_ge_g2 ζ hζ)
    · refine ((le_div_iff₀ (mul_pos hζ.1 (sub_pos.mpr hζ.2))).mpr ?_).trans (hf_ge_g1 ζ hζ)
      have hfac : r * (1 + ζ) ^ 2 - (1 + ζStar) ^ 2 * (ζ * (2 - ζ)) =
          (ζStar - ζ) * (2 - ζ - ζStar - 4 * ζ * ζStar) := by rw [← hprod_eq]; ring
      have hζStar_le : ζStar ≤ 1 / 2 := by rw [hζStar_eq]; linarith
      linarith [mul_pos (sub_pos.mpr (lt_of_not_ge hcmp))
        (show 0 < 2 - ζ - ζStar - 4 * ζ * ζStar by nlinarith [hζ.1])]
  · have hζStar_eq : ζStar = 1 / 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hr34
    have hfStar : (1 + ζStar) ^ 2 / min (ζStar * (2 - ζStar) / r) 1 = 3 * r := by
      rw [hζStar_eq, min_eq_left (by rw [div_le_one hr]; linarith [lt_of_not_ge hr34])]
      field_simp [hr.ne']; ring
    refine ⟨⟨by rw [hζStar_eq]; norm_num, by rw [hζStar_eq]; norm_num⟩, fun ζ hζ ↦ ?_⟩
    rw [hfStar]; exact (hg1_ge_three ζ hζ).trans (hf_ge_g1 ζ hζ)
end QuasiStationarity

/-! ### Global convergence in directional-convexity basins (Lemma 5) and Nonlinear Céa's lemma -/
private lemma hasFDerivWithinAt_reducedEnergy_of_mem {U XAmb : Type*} {nL : ℕ}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb]
    {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α)
    (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) {ℓ : StrongDual ℝ U} {ϕ : XAmb → Fin nL → U}
    {X S : Set XAmb} (hω : ∀ ζ ∈ X, 0 < gramMinEig ϕ ζ)
    (hK_diff : ∀ w, ∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ)
    (hS : S ⊆ X) {z : XAmb} (hz : z ∈ S) :
    HasFDerivWithinAt (reducedEnergy a ℓ ϕ) (fderiv ℝ (reducedEnergy a ℓ ϕ) z) S z := by
  rw [fderiv_reducedEnergy_eq ha_symm hα ha_coer (hω z (hS hz)) (fun w ↦ hK_diff w z (hS hz))]
  exact (hasFDerivAt_reducedEnergy ha_symm hα ha_coer (hω z (hS hz))
    (fun w ↦ hK_diff w z (hS hz))).hasFDerivWithinAt

private lemma bregmanDistBest_bounds {U XAmb : Type*} {nL : ℕ} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb]
    {a : U →L[ℝ] U →L[ℝ] ℝ} {ℓ : StrongDual ℝ U} {ϕ : XAmb → Fin nL → U} {ψ : XAmb → ℝ}
    {X : Set XAmb} {μ : ℝ} (hμ : 0 < μ) (hψ_sc : StrongConvexOn X μ ψ)
    (hψ_diff : ∀ ζ ∈ X, DifferentiableAt ℝ ψ ζ) {ηStar : XAmb}
    (hηStar : ηStar ∈ bestNonlinearSet a ℓ ϕ X) {ζ : XAmb} (hζ : ζ ∈ X) :
    0 ≤ bregmanDistBest a ℓ ϕ X ψ ζ ∧
      bregmanDistBest a ℓ ϕ X ψ ζ ≤ bregmanDivergence ψ ηStar ζ := by
  have hnn : ∀ η ∈ bestNonlinearSet a ℓ ϕ X, 0 ≤ bregmanDivergence ψ η ζ := fun η hη ↦
    (by positivity : 0 ≤ μ / 2 * ‖η - ζ‖ ^ 2).trans
      (Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ_sc
        ((mem_bestNonlinearSet_iff (a := a)).mp hη).1 hζ (hψ_diff ζ hζ))
  rw [bregmanDistBest_def]
  exact ⟨le_csInf ⟨_, ηStar, hηStar, rfl⟩ (by rintro _ ⟨η, hη, rfl⟩; exact hnn η hη),
    csInf_le ⟨0, by rintro _ ⟨η, hη, rfl⟩; exact hnn η hη⟩ ⟨ηStar, hηStar, rfl⟩⟩

section GlobalAndCea
variable {U XAmb : Type*} {nL : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup XAmb] [NormedSpace ℝ XAmb]
  {a : U →L[ℝ] U →L[ℝ] ℝ} {α : ℝ} (ha_symm : ∀ x y : U, a x y = a y x) (hα : 0 < α)
  (ha_coer : ∀ u : U, α * ‖u‖ ^ 2 ≤ a u u) {ℓ : StrongDual ℝ U} {ϕ : XAmb → Fin nL → U}
  {ψ : XAmb → ℝ} {X : Set XAmb} {μ Lred : ℝ} (hX_comp : IsCompact X) (hX_conv : Convex ℝ X)
  (hμ : 0 < μ) (hψ_sc : StrongConvexOn X μ ψ) (hψ_diff : ∀ ζ ∈ X, DifferentiableAt ℝ ψ ζ)
  (hω : ∀ ζ ∈ X, 0 < gramMinEig ϕ ζ)
  (hK_diff : ∀ w, ∀ ζ ∈ X, DifferentiableAt ℝ (discreteEnergy a ℓ ϕ w) ζ)
  (hKred_lip : ∀ ζ₁ ∈ X, ∀ ζ₂ ∈ X, ‖fderiv ℝ (reducedEnergy a ℓ ϕ) ζ₁ -
    fderiv ℝ (reducedEnergy a ℓ ϕ) ζ₂‖ ≤ Lred * ‖ζ₁ - ζ₂‖)
include ha_symm hα ha_coer hX_comp hX_conv hμ hψ_sc hψ_diff hω hK_diff hKred_lip

/-- One-step global descent inequality (`7.proofs.tex`:118, `eq:global-descent`, Note 3). -/
theorem reducedEnergy_step_le_global_descent {ξ : XAmb} (hξ : ξ ∈ X)
    (hdir : ∃ ξStar ∈ bregmanProjBest a ℓ ϕ X ψ ξ,
      ConvexOn ℝ (segment ℝ ξ ξStar) (reducedEnergy a ℓ ϕ))
    {γ : ℝ} (hγ : 0 < γ) :
    let ξNext := mirrorDescentStep ψ X a ℓ ϕ (bestLinearParams a ℓ ϕ ξ) ξ γ
    reducedEnergy a ℓ ϕ ξNext ≤ discreteEnergyInf a ℓ ϕ X -
      (1 / 2 : ℝ) * (μ / γ - Lred) * ‖ξNext - ξ‖ ^ 2 +
      γ⁻¹ * (bregmanDistBest a ℓ ϕ X ψ ξ - bregmanDistBest a ℓ ϕ X ψ ξNext) := by
  intro ξNext; have hξNext := mirrorDescentStep_mem a ℓ ϕ (bestLinearParams a ℓ ϕ ξ) hX_comp
    hψ_diff hξ γ
  obtain ⟨ξStar, hξStar_proj, hseg_conv⟩ := hdir
  obtain ⟨hξStar_best, hbreg_eq⟩ := mem_bregmanProjBest_iff.mp hξStar_proj
  obtain ⟨hξStar_X, hKred_star⟩ := mem_bestNonlinearSet_iff.mp hξStar_best
  have htan := ((convexOn_iff_tangent_le_of_hasFDerivWithinAt (convex_segment ξ ξStar)
    (fun z hz ↦ hasFDerivWithinAt_reducedEnergy_of_mem ha_symm hα ha_coer hω hK_diff
      (hX_conv.segment_subset hξ hξStar_X) hz)).mp hseg_conv)
    ξStar (right_mem_segment ℝ ξ ξStar) ξ (left_mem_segment ℝ ξ ξStar)
  rw [hKred_star] at htan
  have hlip := le_add_fderiv_add_div_two hX_conv (fun z hz ↦ hasFDerivWithinAt_reducedEnergy_of_mem
    ha_symm hα ha_coer hω hK_diff Subset.rfl hz) hKred_lip hξNext hξ
  have hvi := (mem_frechetNormalCone_iff_of_convex hX_conv hξNext).mp
    (mirrorDescentStep_mem_frechetNormalCone a ℓ ϕ (bestLinearParams a ℓ ϕ ξ)
      hX_comp hμ hψ_sc hψ_diff hξ γ) ξStar hξStar_X
  rw [← fderiv_reducedEnergy_eq ha_symm hα ha_coer (hω ξ hξ) (fun w ↦ hK_diff w ξ hξ)] at hvi
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul] at hvi
  have h3pt := bregmanDivergence_three_point ψ ξStar ξNext ξ; rw [sub_apply] at h3pt
  have hdiv : γ⁻¹ * (γ * (-fderiv ℝ (reducedEnergy a ℓ ϕ) ξ (ξStar - ξNext))) ≤
      γ⁻¹ * (bregmanDivergence ψ ξStar ξ - bregmanDivergence ψ ξStar ξNext -
        bregmanDivergence ψ ξNext ξ) :=
    mul_le_mul_of_nonneg_left (by rw [mul_neg]; linarith) (inv_nonneg.mpr hγ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul, hbreg_eq] at hdiv; simp only [mul_sub] at hdiv
  have hlin_comb : fderiv ℝ (reducedEnergy a ℓ ϕ) ξ (ξNext - ξ) - fderiv ℝ (reducedEnergy a ℓ ϕ) ξ
      (ξStar - ξ) = -fderiv ℝ (reducedEnergy a ℓ ϕ) ξ (ξStar - ξNext) := by
    rw [← map_sub, ← map_neg]; congr 1; abel
  have hsc_mul := mul_le_mul_of_nonneg_left (Optimization.bregmanDivergence_ge_half_mul_norm_sq
    hψ_sc hξNext hξ (hψ_diff ξ hξ)) (inv_nonneg.mpr hγ.le)
  have hdist_mul := mul_le_mul_of_nonneg_left
    (bregmanDistBest_bounds hμ hψ_sc hψ_diff hξStar_best hξNext).2 (inv_nonneg.mpr hγ.le)
  have halg : Lred / 2 * ‖ξNext - ξ‖ ^ 2 - γ⁻¹ * (μ / 2 * ‖ξNext - ξ‖ ^ 2) =
      -((1 / 2 : ℝ) * (μ / γ - Lred) * ‖ξNext - ξ‖ ^ 2) := by rw [div_eq_mul_inv]; ring
  rw [mul_sub]; linarith

private lemma reducedEnergy_mirrorDescentStep_le (hLred : 0 < Lred) {ξ : XAmb} (hξ : ξ ∈ X)
    {γ : ℝ} (hγ : 0 < γ) (hγ_le : γ ≤ μ / Lred) :
    reducedEnergy a ℓ ϕ (mirrorDescentStep ψ X a ℓ ϕ (bestLinearParams a ℓ ϕ ξ) ξ γ) ≤
      reducedEnergy a ℓ ϕ ξ := by
  set ξNext := mirrorDescentStep ψ X a ℓ ϕ (bestLinearParams a ℓ ϕ ξ) ξ γ
  have hξNext := mirrorDescentStep_mem a ℓ ϕ (bestLinearParams a ℓ ϕ ξ) hX_comp hψ_diff hξ γ
  have hlip : reducedEnergy a ℓ ϕ ξNext ≤ reducedEnergy a ℓ ϕ ξ +
      fderiv ℝ (reducedEnergy a ℓ ϕ) ξ (ξNext - ξ) + Lred / 2 * ‖ξNext - ξ‖ ^ 2 :=
    le_add_fderiv_add_div_two hX_conv (fun z hz ↦ hasFDerivWithinAt_reducedEnergy_of_mem
      ha_symm hα ha_coer hω hK_diff Subset.rfl hz) hKred_lip hξNext hξ
  have hvi : -(γ * fderiv ℝ (reducedEnergy a ℓ ϕ) ξ (ξ - ξNext)) -
      fderiv ℝ ψ ξNext (ξ - ξNext) + fderiv ℝ ψ ξ (ξ - ξNext) ≤ 0 := by
    simpa only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
      ← fderiv_reducedEnergy_eq ha_symm hα ha_coer (hω ξ hξ) (fun w ↦ hK_diff w ξ hξ)] using
      (mem_frechetNormalCone_iff_of_convex hX_conv hξNext).mp
        (mirrorDescentStep_mem_frechetNormalCone a ℓ ϕ (bestLinearParams a ℓ ϕ ξ)
          hX_comp hμ hψ_sc hψ_diff hξ γ) ξ hξ
  have hmono := (strongConvexOn_iff_fderiv_mono_of_hasFDerivWithinAt hX_conv
    (fun z hz ↦ (hψ_diff z hz).hasFDerivAt.hasFDerivWithinAt)).mp hψ_sc ξNext hξNext ξ hξ
  rw [show ξ - ξNext = -(ξNext - ξ) by abel, map_neg, map_neg, map_neg] at hvi
  rw [sub_apply] at hmono
  have hγL : γ * Lred ≤ μ := (le_div_iff₀ hLred).mp hγ_le
  have hmul_lip := mul_le_mul_of_nonneg_left hlip hγ.le; simp only [mul_add] at hmul_lip
  have hrem : γ * (Lred / 2 * ‖ξNext - ξ‖ ^ 2) ≤ μ * ‖ξNext - ξ‖ ^ 2 := by
    nlinarith [sq_nonneg ‖ξNext - ξ‖, hγ.le]
  exact le_of_mul_le_mul_left (by linarith) hγ

/-- General sublevel-closed basin convergence (Remark at `4.convergence.tex`:286). -/
theorem global_convergence_of_sublevel_closed (hLred : 0 < Lred) {S : Set XAmb} (hS_sub : S ⊆ X)
    (hS_closed : ∀ ξ ∈ S, ∀ η ∈ X, bregmanDistBest a ℓ ϕ X ψ η ≤ bregmanDistBest a ℓ ϕ X ψ ξ →
      η ∈ S) (hS_dc : IsDirectionallyConvexOn a ℓ ϕ X ψ S) {γ : ℕ → ℝ} {ξ₀ : XAmb}
    (hξ₀ : ξ₀ ∈ S) (hγ_pos : ∀ k, 0 < γ k) (hγ_le : ∀ k, γ k ≤ μ / Lred) :
    let ξ := exactNonlinearTrajectory ψ X a ℓ ϕ γ ξ₀
    (∀ k, ξ k ∈ S) ∧
    (∀ k, bregmanDistBest a ℓ ϕ X ψ (ξ (k + 1)) ≤ bregmanDistBest a ℓ ϕ X ψ (ξ k)) ∧
    (∀ k, ξ k ∈ bregmanBasin a ℓ ϕ X ψ (bregmanDistBest a ℓ ϕ X ψ ξ₀)) ∧
    (∀ k, reducedEnergy a ℓ ϕ (ξ (k + 1)) ≤ reducedEnergy a ℓ ϕ (ξ k)) ∧
    (∀ n, 0 < n → reducedEnergy a ℓ ϕ (ξ n) ≤
      discreteEnergyInf a ℓ ϕ X + bregmanDistBest a ℓ ϕ X ψ ξ₀ / (∑ k ∈ Finset.range n, γ k)) := by
  intro ξ
  have hgap_step : ∀ k, ξ k ∈ S →
      γ k * (reducedEnergy a ℓ ϕ (ξ (k + 1)) - discreteEnergyInf a ℓ ϕ X) ≤
        bregmanDistBest a ℓ ϕ X ψ (ξ k) - bregmanDistBest a ℓ ϕ X ψ (ξ (k + 1)) := fun k hξk ↦ by
    have hdesc := reducedEnergy_step_le_global_descent ha_symm hα ha_coer hX_comp hX_conv hμ hψ_sc
      hψ_diff hω hK_diff hKred_lip (hS_sub hξk) ((isDirectionallyConvexOn_iff.mp hS_dc) (ξ k) hξk)
      (hγ_pos k); dsimp only at hdesc; rw [← exactNonlinearTrajectory_succ] at hdesc
    have hquad : 0 ≤ (1 / 2 : ℝ) * (μ / γ k - Lred) * ‖ξ (k + 1) - ξ k‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ((le_div_iff₀ (hγ_pos k)).mpr
        (by rw [mul_comm]; exact (le_div_iff₀ hLred).mp (hγ_le k))))) (sq_nonneg _)
    have hm := mul_le_mul_of_nonneg_left (show reducedEnergy a ℓ ϕ (ξ (k + 1)) -
      discreteEnergyInf a ℓ ϕ X ≤ (γ k)⁻¹ * (bregmanDistBest a ℓ ϕ X ψ (ξ k) -
        bregmanDistBest a ℓ ϕ X ψ (ξ (k + 1))) by linarith) (hγ_pos k).le
    rwa [← mul_assoc, mul_inv_cancel₀ (hγ_pos k).ne', one_mul] at hm
  have hmemS : ∀ k, ξ k ∈ S := fun k ↦ by
    induction k with
    | zero => simpa [ξ, exactNonlinearTrajectory_zero] using hξ₀
    | succ k ih =>
      have hs : ξ (k + 1) =
          mirrorDescentStep ψ X a ℓ ϕ (bestLinearParams a ℓ ϕ (ξ k)) (ξ k) (γ k) :=
        exactNonlinearTrajectory_succ ψ X a ℓ ϕ γ ξ₀ k
      have hξk1_X : ξ (k + 1) ∈ X :=
        hs ▸ mirrorDescentStep_mem a ℓ ϕ _ hX_comp hψ_diff (hS_sub ih) (γ k)
      have hpos := mul_nonneg (hγ_pos k).le
        (sub_nonneg.mpr (discreteEnergyInf_le_reducedEnergy hα ha_coer ℓ ϕ hξk1_X))
      exact hS_closed (ξ k) ih (ξ (k + 1)) hξk1_X (by linarith [hgap_step k ih])
  have hdist_mono : ∀ k, bregmanDistBest a ℓ ϕ X ψ (ξ (k + 1)) ≤
      bregmanDistBest a ℓ ϕ X ψ (ξ k) := fun k ↦ by
    have hpos := mul_nonneg (hγ_pos k).le (sub_nonneg.mpr
      (discreteEnergyInf_le_reducedEnergy hα ha_coer ℓ ϕ (hS_sub (hmemS (k + 1)))))
    linarith [hgap_step k (hmemS k)]
  have hbasin : ∀ k, ξ k ∈ bregmanBasin a ℓ ϕ X ψ (bregmanDistBest a ℓ ϕ X ψ ξ₀) := fun k ↦
    mem_bregmanBasin_iff.mpr ⟨hS_sub (hmemS k), by
      have h0 : bregmanDistBest a ℓ ϕ X ψ (ξ k) ≤ bregmanDistBest a ℓ ϕ X ψ (ξ 0) :=
        antitone_nat_of_succ_le (f := fun j ↦ bregmanDistBest a ℓ ϕ X ψ (ξ j))
          hdist_mono (Nat.zero_le k)
      rwa [show ξ 0 = ξ₀ from exactNonlinearTrajectory_zero ψ X a ℓ ϕ γ ξ₀] at h0⟩
  have henergy_mono : ∀ k, reducedEnergy a ℓ ϕ (ξ (k + 1)) ≤ reducedEnergy a ℓ ϕ (ξ k) :=
    fun k ↦ by
      rw [show ξ (k + 1) = mirrorDescentStep ψ X a ℓ ϕ (bestLinearParams a ℓ ϕ (ξ k)) (ξ k)
        (γ k) from exactNonlinearTrajectory_succ ψ X a ℓ ϕ γ ξ₀ k]
      exact reducedEnergy_mirrorDescentStep_le ha_symm hα ha_coer hX_comp hX_conv hμ hψ_sc
        hψ_diff hω hK_diff hKred_lip hLred (hS_sub (hmemS k)) (hγ_pos k) (hγ_le k)
  refine ⟨hmemS, hdist_mono, hbasin, henergy_mono, fun n hn ↦ ?_⟩
  obtain ⟨ξStar, hξStar_proj, _⟩ := (isDirectionallyConvexOn_iff.mp hS_dc) (ξ n) (hmemS n)
  have hdist_n_nn := (bregmanDistBest_bounds hμ hψ_sc hψ_diff
    (mem_bregmanProjBest_iff.mp hξStar_proj).1 (hS_sub (hmemS n))).1
  have hsum_pos := Finset.sum_pos (fun k _ ↦ hγ_pos k) (Finset.nonempty_range_iff.mpr hn.ne')
  linarith [(le_div_iff₀' hsum_pos).mpr <| by
    calc (∑ k ∈ Finset.range n, γ k) * (reducedEnergy a ℓ ϕ (ξ n) - discreteEnergyInf a ℓ ϕ X)
        = ∑ k ∈ Finset.range n, γ k * (reducedEnergy a ℓ ϕ (ξ n) - discreteEnergyInf a ℓ ϕ X) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ Finset.range n, (bregmanDistBest a ℓ ϕ X ψ (ξ k) -
            bregmanDistBest a ℓ ϕ X ψ (ξ (k + 1))) := Finset.sum_le_sum fun k hk ↦ by
          have hmon : reducedEnergy a ℓ ϕ (ξ n) ≤ reducedEnergy a ℓ ϕ (ξ (k + 1)) :=
            antitone_nat_of_succ_le (f := fun j ↦ reducedEnergy a ℓ ϕ (ξ j)) henergy_mono
              (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
          exact (mul_le_mul_of_nonneg_left (by linarith) (hγ_pos k).le).trans
            (hgap_step k (hmemS k))
      _ = bregmanDistBest a ℓ ϕ X ψ ξ₀ - bregmanDistBest a ℓ ϕ X ψ (ξ n) := by
          simpa [ξ] using Finset.sum_range_sub' (fun k ↦ bregmanDistBest a ℓ ϕ X ψ (ξ k)) n
      _ ≤ bregmanDistBest a ℓ ϕ X ψ ξ₀ := by linarith]

/-- Global convergence in directional-convexity basins (Lemma 5, Formalization Note 3). -/
theorem global_convergence (hLred : 0 < Lred) {ρ : ℝ} (_hρ : 0 < ρ)
    (hDC : IsDirectionallyConvexOn a ℓ ϕ X ψ (bregmanBasin a ℓ ϕ X ψ ρ))
    {γ : ℕ → ℝ} {ξ₀ : XAmb} (hξ₀ : ξ₀ ∈ bregmanBasin a ℓ ϕ X ψ ρ) (hγ_pos : ∀ k, 0 < γ k)
    (hγ_le : ∀ k, γ k ≤ μ / Lred) :
    let ξ := exactNonlinearTrajectory ψ X a ℓ ϕ γ ξ₀
    (∀ k, ξ k ∈ bregmanBasin a ℓ ϕ X ψ ρ) ∧
    (∀ k, bregmanDistBest a ℓ ϕ X ψ (ξ (k + 1)) ≤ bregmanDistBest a ℓ ϕ X ψ (ξ k)) ∧
    (∀ k, ξ k ∈ bregmanBasin a ℓ ϕ X ψ (bregmanDistBest a ℓ ϕ X ψ ξ₀)) ∧
    (∀ k, reducedEnergy a ℓ ϕ (ξ (k + 1)) ≤ reducedEnergy a ℓ ϕ (ξ k)) ∧
    (∀ n, 0 < n → reducedEnergy a ℓ ϕ (ξ n) ≤
      discreteEnergyInf a ℓ ϕ X + bregmanDistBest a ℓ ϕ X ψ ξ₀ / (∑ k ∈ Finset.range n, γ k)) :=
  global_convergence_of_sublevel_closed ha_symm hα ha_coer hX_comp hX_conv hμ hψ_sc hψ_diff hω
    hK_diff hKred_lip hLred (fun _ h ↦ (mem_bregmanBasin_iff.mp h).1)
    (fun _ hξ _ hη hle ↦ mem_bregmanBasin_iff.mpr ⟨hη, hle.trans (mem_bregmanBasin_iff.mp hξ).2⟩)
    hDC hξ₀ hγ_pos hγ_le

/-- Nonlinear Céa's lemma (Corollary 1, `4.convergence.tex`:301–305).
-/
theorem nonlinear_cea [CompleteSpace U] (hLred : 0 < Lred) {ρ ζ : ℝ} (hρ : 0 < ρ)
    (hDC : IsDirectionallyConvexOn a ℓ ϕ X ψ (bregmanBasin a ℓ ϕ X ψ ρ))
    {ξ₀ : XAmb} (hξ₀ : ξ₀ ∈ bregmanBasin a ℓ ϕ X ψ ρ) (hζ₀ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    let γ : ℕ → ℝ := fun _ ↦ ζ * μ / Lred
    energyNorm a (reducedRealisation a ℓ ϕ (exactNonlinearTrajectory ψ X a ℓ ϕ γ ξ₀ n) -
      exactSolution hα ha_coer ℓ) ^ 2 ≤
      sInf ((fun v ↦ energyNorm a (v - exactSolution hα ha_coer ℓ) ^ 2) '' approxSpace ϕ X) +
        2 * Lred * bregmanDistBest a ℓ ϕ X ψ ξ₀ / (ζ * μ * n) := by
  intro γ
  obtain ⟨_, _, _, _, hrate⟩ := global_convergence ha_symm hα ha_coer hX_comp hX_conv hμ hψ_sc
    hψ_diff hω hK_diff hKred_lip hLred hρ hDC hξ₀ (fun _ ↦ div_pos (mul_pos hζ₀ hμ) hLred)
    (fun _ ↦ div_le_div_of_nonneg_right (mul_le_of_le_one_left hμ.le hζ₁) hLred.le)
  have hKred_n := hrate n hn; set uStar := exactSolution hα ha_coer ℓ
  set ξn := exactNonlinearTrajectory ψ X a ℓ ϕ γ ξ₀ n
  have hgap_n := reducedRealisation_eq_exact_add_half_energyNorm_sq ha_symm hα ha_coer ℓ ϕ ξn
  have hinf_le : 2 * (discreteEnergyInf a ℓ ϕ X - a.dirichletEnergy ℓ uStar) ≤
      sInf ((fun v ↦ energyNorm a (v - uStar) ^ 2) '' approxSpace ϕ X) := by
    refine le_csInf ⟨_, realisation ϕ 0 ξ₀, mem_approxSpace_iff.mpr ⟨0, ξ₀,
      (mem_bregmanBasin_iff.mp hξ₀).1, rfl⟩, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩; obtain ⟨w, η, hη, rfl⟩ := mem_approxSpace_iff.mp hv
    have hgap := dirichletEnergy_sub_exactSolution_eq ha_symm hα ha_coer ℓ (realisation ϕ w η)
    have hK := discreteEnergyInf_le_discreteEnergy hα ha_coer ℓ ϕ w hη
    rw [discreteEnergy_def] at hK; linarith
  rw [mul_sub] at hinf_le
  have hdiv_eq : bregmanDistBest a ℓ ϕ X ψ ξ₀ / (∑ _k ∈ Finset.range n, γ _k) =
      Lred * bregmanDistBest a ℓ ϕ X ψ ξ₀ / (ζ * μ * n) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [γ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hLred.ne', hζ₀.ne', hμ.ne', hn_pos.ne']
  rw [hdiv_eq] at hKred_n
  have hhalf : (1 / 2 : ℝ) * energyNorm a (reducedRealisation a ℓ ϕ ξn - uStar) ^ 2 ≤
      (1 / 2 : ℝ) * sInf ((fun v ↦ energyNorm a (v - uStar) ^ 2) '' approxSpace ϕ X) +
        Lred * bregmanDistBest a ℓ ϕ X ψ ξ₀ / (ζ * μ * n) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 2)
  rw [mul_add, ← mul_assoc, ← mul_assoc] at hmul; norm_num at hmul
  linarith [show 2 * (Lred * bregmanDistBest a ℓ ϕ X ψ ξ₀ / (ζ * μ * n)) =
    2 * Lred * bregmanDistBest a ℓ ϕ X ψ ξ₀ / (ζ * μ * n) by ring]
end GlobalAndCea

end Papers.arxiv_2508_17687
