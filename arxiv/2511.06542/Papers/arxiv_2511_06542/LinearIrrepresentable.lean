module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaegeun Song, Zhong Zheng, Bing Li,
   Lingzhou Xue, "Collapsing Categories for Regression with Mixed Predictors", arXiv:2511.06542
   (v1), https://arxiv.org/abs/2511.06542. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06542.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear PVF-LASSO Uniqueness, Reduced Calculus, and Irrepresentable Condition

Strict convexity and global minimizer uniqueness of the full and reduced linear PVF-LASSO
objectives, Fréchet differentiability on distinct parameters, reduced normal equations,
between-group subgradient perturbation bounds, and sufficiency of the contrast-norm irrepresentable
condition for membership in `(1 - η) • sameGroupSubdiffSum sizes`.

## Main declarations

- **Strict convexity, uniqueness, and reduced estimator**:
  `injective_blockDesignOp`, `strictConvexOn_pvfSmoothLoss_one_of_injective`,
  `strictConvexOn_unweightedPvfObj_of_injective`, `existsUnique_isMinOn_unweightedPvfObj`,
  `pvfLinearEst`, `pvfLinearEst_isMinOn`, `eq_pvfLinearEst_of_isMinOn`,
  `injective_collapseOp_of_pos`, `existsUnique_isMinOn_reducedPvfObj`,
  `reducedPvfEst`, `reducedPvfEst_isMinOn`, `eq_reducedPvfEst_of_isMinOn`.
- **Differentiability on distinct parameters, normal equations, and perturbation bounds**:
  `hasGradientAt_pairPenalty_collapseOp`, `hasFDerivAt_pairPenalty_collapseOp`,
  `differentiableAt_pairPenalty_collapseOp`, `reducedPvfEst_normal_eq`,
  `norm_inv_smul_sub_inv_smul_le`, `norm_betweenSubgrad_sub_le`.
- **Irrepresentable condition**:
  `reducedGramOp`, `bijective_reducedGramOp`, `irrepProj`, `irrepVector`, `irrepContrast`,
  `adjoint_collapseOp_irrepVector`, `adjoint_blockContrastOp_irrepVector`,
  `irrepVector_mem_smul_sameGroupSubdiffSum`,
  `irrepVector_mem_smul_sameGroupSubdiffSum_of_le_one_sub`,
  `irrepVector_mem_smul_sameGroupSubdiffSum_of_size_two`.

## Source correspondence

Formalizes Sections 2.2 and 2.3 of `arXiv:2511.06542`
(`Collapsing_Categories_for_Regression_with_Mixed_Predictors.tex`):
- Assumption 1 (Section 2.3): `reducedGramOp`, `irrepProj`, `irrepVector`, `irrepContrast`,
  `irrepVector_mem_smul_sameGroupSubdiffSum`.
-/

public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2511_06542

/-! ### 0. Linear-algebra helpers -/

section Helpers

private lemma piLp_sum_apply {ι κ : Type*} {E : κ → Type*} [∀ k, NormedAddCommGroup (E k)]
    (s : Finset ι) (f : ι → PiLp 2 E) (k : κ) : (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a t hat ih => simp [Finset.sum_insert hat, ih]

private lemma exists_pos_mul_norm_le_of_injective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →ₗ[ℝ] F} (hT : Function.Injective T) :
    ∃ c > 0, ∀ x : E, c * ‖x‖ ≤ ‖T x‖ := by
  obtain ⟨K, hK_pos, hK⟩ := (LinearMap.injective_iff_antilipschitz T).1 hT
  have hK_real : (0 : ℝ) < K := by exact_mod_cast hK_pos
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 hK_real, fun x ↦ ?_⟩
  have hdist := hK.le_mul_dist x 0; simp only [dist_zero_right, map_zero] at hdist
  exact (inv_mul_le_iff₀ hK_real).2 hdist

private lemma unique_isMinOn_of_strictConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : StrictConvexOn ℝ Set.univ f) {x₁ x₂ : E}
    (h₁ : IsMinOn f Set.univ x₁) (h₂ : IsMinOn f Set.univ x₂) : x₁ = x₂ := by
  by_contra hne
  have hlt := hf.2 (Set.mem_univ x₁) (Set.mem_univ x₂) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmin : f x₁ ≤ f ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := h₁ (Set.mem_univ _)
  have heq : f x₁ = f x₂ := le_antisymm (h₁ (Set.mem_univ x₂)) (h₂ (Set.mem_univ x₁))
  simp only [smul_eq_mul] at hlt; linarith

private lemma existsUnique_isMinOn_norm_sq_add_pen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →ₗ[ℝ] F} (hT : Function.Injective T) (Y : F)
    {pen : E → ℝ} (hpen_cont : Continuous pen) (hpen_nonneg : ∀ x, 0 ≤ pen x)
    (hstrict : StrictConvexOn ℝ Set.univ (fun x : E ↦ ‖Y - T x‖ ^ 2 + pen x)) :
    ∃! xHat : E, IsMinOn (fun x : E ↦ ‖Y - T x‖ ^ 2 + pen x) Set.univ xHat := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_of_injective hT
  let f : E → ℝ := fun x ↦ ‖Y - T x‖ ^ 2 + pen x
  have hcont : Continuous f :=
    ((continuous_const.sub T.continuous_of_finiteDimensional).norm.pow 2).add hpen_cont
  let R : ℝ := (‖Y‖ + √(max (f 0) 0) + 1) / c
  have h0_mem : (0 : E) ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_self]; positivity
  obtain ⟨xHat, _, hxHat_min⟩ :=
    (isCompact_closedBall (0 : E) R).exists_isMinOn ⟨0, h0_mem⟩ hcont.continuousOn
  have hmin : IsMinOn f Set.univ xHat := by
    intro x _; by_cases hx : ‖x‖ ≤ R
    · exact hxHat_min (by simpa [Metric.mem_closedBall] using hx)
    · push Not at hx
      have h1 : √(max (f 0) 0) + 1 < c * ‖x‖ - ‖Y‖ := by
        have := (div_lt_iff₀ hc_pos).1 hx; linarith
      have h2 : c * ‖x‖ - ‖Y‖ ≤ ‖Y - T x‖ :=
        (sub_le_sub_right (hc x) ‖Y‖).trans ((norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _))
      have hsq : (√(max (f 0) 0) + 1) ^ 2 < ‖Y - T x‖ ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
      have hsqrt_nonneg : 0 ≤ √(max (f 0) 0) := Real.sqrt_nonneg _
      have hmax : f 0 ≤ (√(max (f 0) 0)) ^ 2 := by
        rw [Real.sq_sqrt (le_max_right _ _)]; exact le_max_left _ _
      exact (hxHat_min h0_mem).trans (by dsimp only [f]; nlinarith [hpen_nonneg x])
  exact ⟨xHat, hmin, fun x' hmin' ↦ unique_isMinOn_of_strictConvexOn hstrict hmin' hmin⟩

private lemma eq_zero_of_isMinOn_of_hasGradientAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xHat g : E} (hmin : IsMinOn f Set.univ xHat) (hd : HasGradientAt f g xHat) :
    g = 0 := (InnerProductSpace.toDual ℝ E).injective
    (((hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hd.hasFDerivAt).trans (map_zero _).symm)

/-- Total inverse of an `ℝ`-linear endomorphism `M : E →ₗ[ℝ] E`, equal to the inverse linear
equivalence when `M` is bijective and `0` otherwise. -/
noncomputable def linMapInv {E : Type*} [AddCommGroup E] [Module ℝ E] (M : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  @dite _ (Function.Bijective M) (Classical.propDecidable _)
    (fun h ↦ (LinearEquiv.ofBijective M h).symm.toLinearMap) (fun _ ↦ 0)
theorem linMapInv_def {E : Type*} [AddCommGroup E] [Module ℝ E] (M : E →ₗ[ℝ] E) :
    linMapInv M = @dite _ (Function.Bijective M) (Classical.propDecidable _)
      (fun h ↦ (LinearEquiv.ofBijective M h).symm.toLinearMap) (fun _ ↦ 0) := by rfl
theorem linMapInv_eq_symm {E : Type*} [AddCommGroup E] [Module ℝ E] {M : E →ₗ[ℝ] E}
    (h : Function.Bijective M) : linMapInv M = (LinearEquiv.ofBijective M h).symm.toLinearMap := by
  rw [linMapInv_def, dite_eq_left h]
theorem apply_linMapInv_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {M : E →ₗ[ℝ] E}
    (h : Function.Bijective M) (y : E) : M (linMapInv M y) = y := by
  rw [linMapInv_eq_symm h]; exact (LinearEquiv.ofBijective M h).apply_symm_apply y
theorem linMapInv_apply_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {M : E →ₗ[ℝ] E}
    (h : Function.Bijective M) (x : E) : linMapInv M (M x) = x := by
  rw [linMapInv_eq_symm h]; exact (LinearEquiv.ofBijective M h).symm_apply_apply x

end Helpers

/-! ### 1. Strict convexity, uniqueness, and reduced estimator for linear PVF-LASSO -/

section StrictConvexityAndEstimator

/-- Block-diagonal design operator `blockDesignOp X` is injective when each block `X u` has
injective `mulVec`. -/
theorem injective_blockDesignOp {m p : ℕ} {n : Fin m → ℕ}
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) : Function.Injective (blockDesignOp X) := by
  intro β₁ β₂ hβ; ext u j
  have hu : (X u).toEuclideanLin (β₁ u) = (X u).toEuclideanLin (β₂ u) := by
    simpa only [blockDesignOp_apply] using congrArg (fun z : RespVec n ↦ z u) hβ
  exact congrArg (fun v : Fin p → ℝ ↦ v j) (hX u (congrArg WithLp.ofLp hu))

private lemma pvfSmoothLoss_one_eq_norm_sq {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) :
    pvfSmoothLoss X Y (fun _ ↦ 1) = fun z : BlockVec m p ↦ ‖Y - blockDesignOp X z‖ ^ 2 := by
  funext z; rw [pvfSmoothLoss_def, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [blockDesignOp_apply]

/-- Strict convexity of the unweighted squared-error loss `pvfSmoothLoss X Y (fun _ ↦ 1)` when
each block design matrix `X u` has full column rank (`Injective (X u).mulVec`). -/
theorem strictConvexOn_pvfSmoothLoss_one_of_injective {m p : ℕ} {n : Fin m → ℕ}
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (Y : RespVec n) :
    StrictConvexOn ℝ Set.univ (pvfSmoothLoss X Y (fun _ ↦ 1)) := by
  rw [pvfSmoothLoss_one_eq_norm_sq X Y]
  refine ⟨convex_univ, fun β₁ _ β₂ _ hne a b ha hb hab ↦ ?_⟩
  have hid (u v : RespVec n) :
      a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    calc a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ((a * ‖u‖) ^ 2 + 2 * (a * (b * ⟪u, v⟫_ℝ)) + (b * ‖v‖) ^ 2)
        = (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) -
          ((a * ‖u‖) ^ 2 + 2 * (a * (b * ⟪u, v⟫_ℝ)) + (b * ‖v‖) ^ 2) := by rw [hab, one_mul]
      _ = a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by ring
  have hcomb : Y - blockDesignOp X (a • β₁ + b • β₂) =
      a • (Y - blockDesignOp X β₁) + b • (Y - blockDesignOp X β₂) := by
    calc Y - blockDesignOp X (a • β₁ + b • β₂)
        = (a + b) • Y - (a • blockDesignOp X β₁ + b • blockDesignOp X β₂) := by
            rw [hab, one_smul, map_add, map_smul, map_smul]
      _ = a • (Y - blockDesignOp X β₁) + b • (Y - blockDesignOp X β₂) := by module
  have hdiff_ne : (Y - blockDesignOp X β₁) - (Y - blockDesignOp X β₂) ≠ 0 := by
    rw [show (Y - blockDesignOp X β₁) - (Y - blockDesignOp X β₂) =
      blockDesignOp X (β₂ - β₁) by rw [map_sub]; abel]
    intro h0; exact hne (sub_eq_zero.1
      (injective_blockDesignOp hX (h0.trans (map_zero (blockDesignOp X)).symm))).symm
  have hpos : 0 < a * b * ‖(Y - blockDesignOp X β₁) - (Y - blockDesignOp X β₂)‖ ^ 2 := by
    have : 0 < ‖(Y - blockDesignOp X β₁) - (Y - blockDesignOp X β₂)‖ := norm_pos_iff.2 hdiff_ne
    positivity
  simp only [smul_eq_mul]; rw [hcomb]
  linarith [hid (Y - blockDesignOp X β₁) (Y - blockDesignOp X β₂)]

/-- Strict convexity of the unweighted linear PVF-LASSO objective `unweightedPvfObj X Y l` when
`0 ≤ l` and each `X u` has injective `mulVec`. -/
theorem strictConvexOn_unweightedPvfObj_of_injective {m p : ℕ} {n : Fin m → ℕ}
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (Y : RespVec n) {l : ℝ} (hl : 0 ≤ l) :
    StrictConvexOn ℝ Set.univ (unweightedPvfObj X Y l) := by
  have heq : unweightedPvfObj X Y l =
      pvfSmoothLoss X Y (fun _ ↦ 1) + pairPenalty (fun _ _ ↦ l) := by
    funext β; rw [unweightedPvfObj_def, pvfLinearObj_def, ← pvfSmoothLoss_def]; rfl
  rw [heq]
  exact (strictConvexOn_pvfSmoothLoss_one_of_injective hX Y).add_convexOn
    (convexOn_pairPenalty fun _ _ _ ↦ hl)

/-- Existence and uniqueness of the global minimizer of `unweightedPvfObj X Y l` when
`∀ u, Function.Injective (X u).mulVec` and `0 ≤ l`. -/
theorem existsUnique_isMinOn_unweightedPvfObj {m p : ℕ} {n : Fin m → ℕ}
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (Y : RespVec n) {l : ℝ} (hl : 0 ≤ l) :
    ∃! βHat : BlockVec m p, IsMinOn (unweightedPvfObj X Y l) Set.univ βHat := by
  have heq : unweightedPvfObj X Y l =
      fun β : BlockVec m p ↦ ‖Y - blockDesignOp X β‖ ^ 2 + pairPenalty (fun _ _ ↦ l) β := by
    funext β; exact unweightedPvfObj_eq_norm_sq_add X Y l β
  rw [heq]; exact existsUnique_isMinOn_norm_sq_add_pen (injective_blockDesignOp hX) Y
    (continuous_pairPenalty (fun _ _ ↦ l)) (pairPenalty_nonneg fun _ _ _ ↦ hl)
    (heq ▸ strictConvexOn_unweightedPvfObj_of_injective hX Y hl)

/-- Global minimizer of the unweighted linear PVF-LASSO objective `unweightedPvfObj X Y l`,
chosen via `Classical.choose` when a minimizer exists and `0` otherwise. -/
noncomputable def pvfLinearEst {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (l : ℝ) : BlockVec m p :=
  @dite _ (∃ βHat, IsMinOn (unweightedPvfObj X Y l) Set.univ βHat) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)
theorem pvfLinearEst_def {m p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (l : ℝ) :
    pvfLinearEst X Y l =
      @dite _ (∃ βHat, IsMinOn (unweightedPvfObj X Y l) Set.univ βHat) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl
theorem pvfLinearEst_isMinOn {m p : ℕ} {n : Fin m → ℕ}
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (Y : RespVec n) {l : ℝ} (hl : 0 ≤ l) :
    IsMinOn (unweightedPvfObj X Y l) Set.univ (pvfLinearEst X Y l) := by
  have hex := (existsUnique_isMinOn_unweightedPvfObj hX Y hl).exists
  rw [pvfLinearEst_def, dite_eq_left hex]; exact Classical.choose_spec hex
theorem eq_pvfLinearEst_of_isMinOn {m p : ℕ} {n : Fin m → ℕ}
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (Y : RespVec n) {l : ℝ} (hl : 0 ≤ l)
    {βHat : BlockVec m p} (hmin : IsMinOn (unweightedPvfObj X Y l) Set.univ βHat) :
    βHat = pvfLinearEst X Y l :=
  (existsUnique_isMinOn_unweightedPvfObj hX Y hl).unique hmin (pvfLinearEst_isMinOn hX Y hl)

/-- The collapsing operator `collapseOp sizes` is injective when every group size is positive
and `∑ u, sizes u = m`. -/
theorem injective_collapseOp_of_pos {m s p : ℕ} {sizes : Fin s → ℕ}
    (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m) :
    Function.Injective (collapseOp (m := m) (p := p) sizes) := by
  intro γ₁ γ₂ hγ; ext u j
  have hlt : groupStart sizes u < m := by
    have := groupStart_add_sizes_le_sum sizes u; have := hpos u; omega
  have hi : collapseOp sizes γ₁ ⟨groupStart sizes u, hlt⟩ =
      collapseOp sizes γ₂ ⟨groupStart sizes u, hlt⟩ := congrArg (fun z : BlockVec m p ↦ z _) hγ
  rw [collapseOp_apply sizes hsum, collapseOp_apply sizes hsum,
    groupIdx_mk_groupStart sizes hsum (hpos u)] at hi
  exact congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v j) hi

/-- Existence and uniqueness of the global minimizer of the reduced PVF-LASSO objective
`γ ↦ unweightedPvfObj X Y l (collapseOp sizes γ)`. -/
theorem existsUnique_isMinOn_reducedPvfObj {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (Y : RespVec n) {l : ℝ} (hl : 0 ≤ l) :
    ∃! γHat : BlockVec s p,
      IsMinOn (fun γ ↦ unweightedPvfObj X Y l (collapseOp sizes γ)) Set.univ γHat := by
  have hinj_A : Function.Injective (collapseOp (m := m) (p := p) sizes) :=
    injective_collapseOp_of_pos hpos hsum
  have hinj_T : Function.Injective ((blockDesignOp X).comp (collapseOp (m := m) (p := p) sizes)) :=
    fun _ _ h ↦ hinj_A (injective_blockDesignOp hX h)
  have hstrict : StrictConvexOn ℝ Set.univ
      (fun γ : BlockVec s p ↦ unweightedPvfObj X Y l (collapseOp sizes γ)) := by
    refine ⟨convex_univ, fun γ₁ _ γ₂ _ hne a b ha hb hab ↦ ?_⟩
    simpa [map_add, map_smul] using
      (strictConvexOn_unweightedPvfObj_of_injective hX Y hl).2
        (Set.mem_univ (collapseOp sizes γ₁)) (Set.mem_univ (collapseOp sizes γ₂))
        (fun h ↦ hne (hinj_A h)) ha hb hab
  have heq : (fun γ : BlockVec s p ↦ unweightedPvfObj X Y l (collapseOp sizes γ)) =
      fun γ : BlockVec s p ↦
        ‖Y - ((blockDesignOp X).comp (collapseOp (m := m) sizes)) γ‖ ^ 2 +
          pairPenalty (fun _ _ ↦ l) (collapseOp (m := m) sizes γ) := by
    funext γ; exact unweightedPvfObj_eq_norm_sq_add X Y l (collapseOp sizes γ)
  rw [heq]; exact existsUnique_isMinOn_norm_sq_add_pen hinj_T Y
    ((continuous_pairPenalty (fun _ _ ↦ l)).comp (collapseOp sizes).continuous_of_finiteDimensional)
    (fun γ ↦ pairPenalty_nonneg (fun _ _ _ ↦ hl) (collapseOp sizes γ)) (heq ▸ hstrict)

/-- Global minimizer of the reduced PVF-LASSO objective
`γ ↦ unweightedPvfObj X Y l (collapseOp sizes γ)`. -/
noncomputable def reducedPvfEst {m s p : ℕ} {n : Fin m → ℕ} (sizes : Fin s → ℕ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (l : ℝ) : BlockVec s p :=
  @dite _ (∃ γHat, IsMinOn (fun γ ↦ unweightedPvfObj X Y l (collapseOp sizes γ)) Set.univ γHat)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)
theorem reducedPvfEst_def {m s p : ℕ} {n : Fin m → ℕ} (sizes : Fin s → ℕ)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (Y : RespVec n) (l : ℝ) :
    reducedPvfEst sizes X Y l =
      @dite _ (∃ γHat, IsMinOn (fun γ ↦ unweightedPvfObj X Y l (collapseOp sizes γ)) Set.univ γHat)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl
theorem reducedPvfEst_isMinOn {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (Y : RespVec n) {l : ℝ} (hl : 0 ≤ l) :
    IsMinOn (fun γ ↦ unweightedPvfObj X Y l (collapseOp sizes γ)) Set.univ
      (reducedPvfEst sizes X Y l) := by
  have hex := (existsUnique_isMinOn_reducedPvfObj hpos hsum hX Y hl).exists
  rw [reducedPvfEst_def, dite_eq_left hex]; exact Classical.choose_spec hex
theorem eq_reducedPvfEst_of_isMinOn {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (Y : RespVec n) {l : ℝ} (hl : 0 ≤ l)
    {γHat : BlockVec s p}
    (hmin : IsMinOn (fun γ ↦ unweightedPvfObj X Y l (collapseOp sizes γ)) Set.univ γHat) :
    γHat = reducedPvfEst sizes X Y l :=
  (existsUnique_isMinOn_reducedPvfObj hpos hsum hX Y hl).unique hmin
    (reducedPvfEst_isMinOn hpos hsum hX Y hl)

end StrictConvexityAndEstimator

/-! ### 2. Fréchet differentiability on distinct parameters, normal equations, and perturbation -/

section ReducedCalculusAndPerturbation

private lemma pairPenalty_collapseOp_eq_sum_active {m s p : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ u, sizes u = m) (l : ℝ) (γ : BlockVec s p) :
    pairPenalty (fun _ _ ↦ l) (collapseOp (m := m) sizes γ) =
      ∑ q ∈ activePairs (m := m) sizes, l * pairNorm q.1 q.2 (collapseOp (m := m) sizes γ) := by
  rw [pairPenalty_def, ← activePairs_union_inactivePairs (m := m) sizes,
    Finset.sum_union (disjoint_activePairs_inactivePairs sizes), add_eq_left]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  have hidx := ((mem_inactivePairs_iff sizes hsum).1 hq).2
  simp [pairNorm_apply, collapseOp_apply sizes hsum, hidx]

private lemma hasGradientAt_norm_of_ne_zero {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {x₀ : F} (hx₀ : x₀ ≠ 0) :
    HasGradientAt (fun x : F ↦ ‖x‖) (‖x₀‖⁻¹ • x₀) x₀ := by
  have hx_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  have hsqrt := (hasStrictFDerivAt_norm_sq x₀).hasFDerivAt.sqrt (pow_ne_zero 2 hx_pos.ne')
  have hfn : (fun x : F ↦ √(‖x‖ ^ 2)) = (fun x : F ↦ ‖x‖) :=
    funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
  rw [hfn] at hsqrt; rw [hasGradientAt_iff_hasFDerivAt]; convert hsqrt using 1; ext v
  simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Real.sqrt_sq hx_pos.le]
  field_simp [hx_pos.ne']

/-- On any parameter vector `γ` with pairwise distinct group entries, the collapsed penalty
has gradient `l • (collapseOp sizes).adjoint (betweenSubgrad sizes γ)`. -/
theorem hasGradientAt_pairPenalty_collapseOp {m s p : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ u, sizes u = m) (l : ℝ) {γ : BlockVec s p} (hγ : Pairwise (fun k r ↦ γ k ≠ γ r)) :
    HasGradientAt (fun γ' : BlockVec s p ↦ pairPenalty (fun _ _ ↦ l) (collapseOp (m := m) sizes γ'))
      (l • (collapseOp (m := m) sizes).adjoint (betweenSubgrad (m := m) sizes γ)) γ := by
  have hfn : (fun γ' : BlockVec s p ↦ pairPenalty (fun _ _ ↦ l) (collapseOp (m := m) sizes γ')) =
      ∑ q ∈ activePairs (m := m) sizes, fun γ' : BlockVec s p ↦
        l * ‖collapseOp (m := m) sizes γ' q.1 - collapseOp (m := m) sizes γ' q.2‖ := by
    funext γ'; rw [pairPenalty_collapseOp_eq_sum_active sizes hsum l γ', Finset.sum_apply]
    simp only [pairNorm_apply]
  rw [hfn, hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ q ∈ activePairs (m := m) sizes,
      HasFDerivAt
        (fun γ' : BlockVec s p ↦ l * ‖collapseOp (m := m) sizes γ' q.1 - collapseOp sizes γ' q.2‖)
        (InnerProductSpace.toDual ℝ (BlockVec s p) (l • (collapseOp (m := m) sizes).adjoint
          (blockEmbed q.1 (‖collapseOp (m := m) sizes γ q.1 - collapseOp sizes γ q.2‖⁻¹ •
              (collapseOp sizes γ q.1 - collapseOp sizes γ q.2)) -
            blockEmbed q.2 (‖collapseOp (m := m) sizes γ q.1 - collapseOp sizes γ q.2‖⁻¹ •
              (collapseOp sizes γ q.1 - collapseOp sizes γ q.2))))) γ := by
    intro q hq
    have hd_ne : collapseOp (m := m) sizes γ q.1 - collapseOp sizes γ q.2 ≠ 0 := by
      rw [collapseOp_apply sizes hsum, collapseOp_apply sizes hsum]
      exact sub_ne_zero.2 (hγ ((mem_activePairs_iff sizes hsum).1 hq).2)
    let L : BlockVec s p →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      { toLinearMap :=
          { toFun := fun γ' ↦ collapseOp (m := m) sizes γ' q.1 - collapseOp sizes γ' q.2
            map_add' := fun _ _ ↦ by simp [map_add]; abel
            map_smul' := fun _ _ ↦ by simp [map_smul, smul_sub] }
        cont := ((PiLp.continuous_apply 2 _ q.1).comp
          (collapseOp (m := m) sizes).continuous_of_finiteDimensional).sub
          ((PiLp.continuous_apply 2 _ q.2).comp
            (collapseOp (m := m) sizes).continuous_of_finiteDimensional) }
    have hcomp :=
      ((hasGradientAt_norm_of_ne_zero hd_ne).hasFDerivAt.comp γ L.hasFDerivAt).const_mul l
    refine hcomp.congr_fderiv ?_; ext h
    have hL : L h = collapseOp (m := m) sizes h q.1 - collapseOp sizes h q.2 := rfl
    simp only [smul_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, hL, real_inner_smul_left, LinearMap.adjoint_inner_left, inner_sub_left,
      inner_sub_right, inner_blockEmbed_left]
  refine (HasFDerivAt.sum hterm).congr_fderiv ?_; ext h
  simp only [FunLike.coe_sum, Finset.sum_apply, InnerProductSpace.toDual_apply_apply,
    betweenSubgrad_def, map_sum, Finset.smul_sum]

/-- Fréchet derivative of `γ' ↦ pairPenalty (fun _ _ ↦ l) (collapseOp sizes γ')` at `γ` with
pairwise distinct group entries. -/
theorem hasFDerivAt_pairPenalty_collapseOp {m s p : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ u, sizes u = m) (l : ℝ) {γ : BlockVec s p} (hγ : Pairwise (fun k r ↦ γ k ≠ γ r)) :
    HasFDerivAt (fun γ' : BlockVec s p ↦ pairPenalty (fun _ _ ↦ l) (collapseOp (m := m) sizes γ'))
      (InnerProductSpace.toDual ℝ (BlockVec s p)
        (l • (collapseOp (m := m) sizes).adjoint (betweenSubgrad (m := m) sizes γ))) γ :=
  (hasGradientAt_pairPenalty_collapseOp sizes hsum l hγ).hasFDerivAt

/-- Differentiability of `γ' ↦ pairPenalty (fun _ _ ↦ l) (collapseOp sizes γ')` at `γ` with
pairwise distinct group entries. -/
theorem differentiableAt_pairPenalty_collapseOp {m s p : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ u, sizes u = m) (l : ℝ) {γ : BlockVec s p} (hγ : Pairwise (fun k r ↦ γ k ≠ γ r)) :
    DifferentiableAt ℝ
      (fun γ' : BlockVec s p ↦ pairPenalty (fun _ _ ↦ l) (collapseOp (m := m) sizes γ')) γ :=
  (hasFDerivAt_pairPenalty_collapseOp sizes hsum l hγ).differentiableAt

/-- Reduced normal equation satisfied by `γHat = reducedPvfEst sizes X Y l` whenever its
group components are pairwise distinct. -/
theorem reducedPvfEst_normal_eq {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (Y : RespVec n) {l : ℝ} (hl : 0 ≤ l)
    (hγHat : Pairwise (fun k r ↦ reducedPvfEst sizes X Y l k ≠ reducedPvfEst sizes X Y l r)) :
    2 • ((collapseOp (m := m) sizes).adjoint
        (gramOp X (collapseOp sizes (reducedPvfEst sizes X Y l)) - (blockDesignOp X).adjoint Y)) +
      l • (collapseOp (m := m) sizes).adjoint
        (betweenSubgrad (m := m) sizes (reducedPvfEst sizes X Y l)) = 0 := by
  let γHat := reducedPvfEst sizes X Y l
  have hsmooth : HasGradientAt (fun γ' ↦ pvfSmoothLoss X Y (fun _ ↦ 1) (collapseOp sizes γ'))
      ((collapseOp (m := m) sizes).adjoint
        (2 • (gramOp X (collapseOp sizes γHat) - (blockDesignOp X).adjoint Y))) γHat := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp := (hasGradientAt_pvfSmoothLoss_one X Y (collapseOp sizes γHat)).hasFDerivAt.comp
      γHat (collapseOp sizes).toContinuousLinearMap.hasFDerivAt
    refine hcomp.congr_fderiv ?_; ext h
    simp [InnerProductSpace.toDual_apply_apply, LinearMap.adjoint_inner_left]
  have htot : HasGradientAt (fun γ' ↦ unweightedPvfObj X Y l (collapseOp sizes γ'))
      (2 • ((collapseOp (m := m) sizes).adjoint
          (gramOp X (collapseOp sizes γHat) - (blockDesignOp X).adjoint Y)) +
        l • (collapseOp (m := m) sizes).adjoint (betweenSubgrad (m := m) sizes γHat)) γHat := by
    have heq : (fun γ' : BlockVec s p ↦ unweightedPvfObj X Y l (collapseOp (m := m) sizes γ')) =
        (fun γ' : BlockVec s p ↦ pvfSmoothLoss X Y (fun _ ↦ 1) (collapseOp (m := m) sizes γ') +
          pairPenalty (fun _ _ ↦ l) (collapseOp (m := m) sizes γ')) := by
      funext γ'; rw [unweightedPvfObj_def, pvfLinearObj_def, ← pvfSmoothLoss_def]
    rw [heq, hasGradientAt_iff_hasFDerivAt, map_add, ← map_nsmul]; exact hsmooth.hasFDerivAt.add
      (hasGradientAt_pairPenalty_collapseOp sizes hsum l hγHat).hasFDerivAt
  exact eq_zero_of_isMinOn_of_hasGradientAt (reducedPvfEst_isMinOn hpos hsum hX Y hl) htot

/-- Normalized-vector perturbation bound: for nonzero `v, w : EuclideanSpace ℝ (Fin p)`,
`‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ ≤ 2 * ‖v - w‖ / ‖v‖`. -/
theorem norm_inv_smul_sub_inv_smul_le {p : ℕ} {v w : EuclideanSpace ℝ (Fin p)}
    (hv : v ≠ 0) (hw : w ≠ 0) : ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ ≤ 2 * ‖v - w‖ / ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv; have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hsplit : ‖v‖⁻¹ • v - ‖w‖⁻¹ • w = ‖v‖⁻¹ • (v - w) + (‖v‖⁻¹ - ‖w‖⁻¹) • w := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖‖v‖⁻¹ • (v - w)‖ = ‖v - w‖ / ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le), div_eq_inv_mul]
  have h2 : ‖(‖v‖⁻¹ - ‖w‖⁻¹) • w‖ ≤ ‖v - w‖ / ‖v‖ := by
    have hinv : ‖v‖⁻¹ - ‖w‖⁻¹ = (‖w‖ - ‖v‖) / (‖v‖ * ‖w‖) := by
      field_simp [hv_pos.ne', hw_pos.ne']
    rw [norm_smul, Real.norm_eq_abs, hinv, abs_div, abs_of_pos (mul_pos hv_pos hw_pos)]
    calc |‖w‖ - ‖v‖| / (‖v‖ * ‖w‖) * ‖w‖ = |‖w‖ - ‖v‖| / ‖v‖ := by
          field_simp [hv_pos.ne', hw_pos.ne']
      _ ≤ ‖w - v‖ / ‖v‖ := div_le_div_of_nonneg_right (abs_norm_sub_norm_le w v) hv_pos.le
      _ = ‖v - w‖ / ‖v‖ := by rw [norm_sub_rev]
  calc ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ = ‖‖v‖⁻¹ • (v - w) + (‖v‖⁻¹ - ‖w‖⁻¹) • w‖ := by rw [hsplit]
    _ ≤ ‖‖v‖⁻¹ • (v - w)‖ + ‖(‖v‖⁻¹ - ‖w‖⁻¹) • w‖ := norm_add_le _ _
    _ ≤ ‖v - w‖ / ‖v‖ + ‖v - w‖ / ‖v‖ := add_le_add h1.le h2
    _ = 2 * ‖v - w‖ / ‖v‖ := by ring

/-- Lipschitz-type perturbation bound for `betweenSubgrad sizes` in a ball around a well-separated
parameter vector `γ₀`. -/
theorem norm_betweenSubgrad_sub_le {m s p : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ u, sizes u = m)
    {γ₀ γHat : BlockVec s p} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ k r : Fin s, k ≠ r → δ ≤ ‖γ₀ k - γ₀ r‖) (hclose : ‖γHat - γ₀‖ < δ / 3) :
    Pairwise (fun k r ↦ γHat k ≠ γHat r) ∧
      ‖betweenSubgrad (m := m) sizes γHat - betweenSubgrad (m := m) sizes γ₀‖ ≤
        8 * ((activePairs (m := m) sizes).card : ℝ) / δ * ‖γHat - γ₀‖ := by
  have hdiff_pair : ∀ k r : Fin s, ‖(γ₀ k - γ₀ r) - (γHat k - γHat r)‖ ≤ 2 * ‖γHat - γ₀‖ := by
    intro k r
    rw [show (γ₀ k - γ₀ r) - (γHat k - γHat r) = (γ₀ - γHat) k - (γ₀ - γHat) r by
      simp only [PiLp.sub_apply]; abel]
    calc ‖(γ₀ - γHat) k - (γ₀ - γHat) r‖ ≤ ‖(γ₀ - γHat) k‖ + ‖(γ₀ - γHat) r‖ := norm_sub_le _ _
      _ ≤ ‖γ₀ - γHat‖ + ‖γ₀ - γHat‖ :=
          add_le_add (PiLp.norm_apply_le (p := 2) _ k) (PiLp.norm_apply_le (p := 2) _ r)
      _ = 2 * ‖γHat - γ₀‖ := by rw [norm_sub_rev]; ring
  have hpair : Pairwise (fun k r ↦ γHat k ≠ γHat r) := by
    intro k r hkr heq; have h1 := hsep k r hkr; have h2 := hdiff_pair k r
    rw [heq, sub_self, sub_zero] at h2; linarith [norm_nonneg (γHat - γ₀)]
  refine ⟨hpair, ?_⟩
  rw [betweenSubgrad_def, betweenSubgrad_def, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ q ∈ activePairs (m := m) sizes, _ ≤
        ∑ _ ∈ activePairs (m := m) sizes, (8 / δ * ‖γHat - γ₀‖) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hidx_ne : groupIdx sizes hsum q.1 ≠ groupIdx sizes hsum q.2 :=
          ((mem_activePairs_iff sizes hsum).1 hq).2
        let v := collapseOp (m := m) sizes γ₀ q.1 - collapseOp sizes γ₀ q.2
        let w := collapseOp (m := m) sizes γHat q.1 - collapseOp sizes γHat q.2
        have hv_eq : v = γ₀ (groupIdx sizes hsum q.1) - γ₀ (groupIdx sizes hsum q.2) := by
          simp [v, collapseOp_apply sizes hsum]
        have hw_eq : w = γHat (groupIdx sizes hsum q.1) - γHat (groupIdx sizes hsum q.2) := by
          simp [w, collapseOp_apply sizes hsum]
        have hv_norm : δ ≤ ‖v‖ := hv_eq ▸ hsep _ _ hidx_ne
        have hv_ne : v ≠ 0 := norm_pos_iff.1 (hδ.trans_le hv_norm)
        have hw_ne : w ≠ 0 := by rw [hw_eq]; exact sub_ne_zero.2 (hpair hidx_ne)
        have hvw : ‖v - w‖ ≤ 2 * ‖γHat - γ₀‖ := by rw [hv_eq, hw_eq]; exact hdiff_pair _ _
        have hrew : (blockEmbed q.1 (‖w‖⁻¹ • w) - blockEmbed q.2 (‖w‖⁻¹ • w)) -
            (blockEmbed q.1 (‖v‖⁻¹ • v) - blockEmbed q.2 (‖v‖⁻¹ • v)) =
            blockEmbed q.1 (‖w‖⁻¹ • w - ‖v‖⁻¹ • v) - blockEmbed q.2 (‖w‖⁻¹ • w - ‖v‖⁻¹ • v) := by
          rw [map_sub, map_sub]; abel
        change ‖(blockEmbed q.1 (‖w‖⁻¹ • w) - blockEmbed q.2 (‖w‖⁻¹ • w)) -
          (blockEmbed q.1 (‖v‖⁻¹ • v) - blockEmbed q.2 (‖v‖⁻¹ • v))‖ ≤ _
        rw [hrew]; have hunit := norm_inv_smul_sub_inv_smul_le hv_ne hw_ne
        rw [norm_sub_rev (‖v‖⁻¹ • v) (‖w‖⁻¹ • w)] at hunit
        calc ‖blockEmbed q.1 (‖w‖⁻¹ • w - ‖v‖⁻¹ • v) - blockEmbed q.2 (‖w‖⁻¹ • w - ‖v‖⁻¹ • v)‖
            ≤ ‖blockEmbed q.1 (‖w‖⁻¹ • w - ‖v‖⁻¹ • v)‖ +
                ‖blockEmbed q.2 (‖w‖⁻¹ • w - ‖v‖⁻¹ • v)‖ := norm_sub_le _ _
          _ = 2 * ‖‖w‖⁻¹ • w - ‖v‖⁻¹ • v‖ := by rw [norm_blockEmbed, norm_blockEmbed]; ring
          _ ≤ 2 * (2 * ‖v - w‖ / ‖v‖) := by linarith
          _ ≤ 2 * (2 * (2 * ‖γHat - γ₀‖) / δ) := by
              have hdiv : 2 * ‖v - w‖ / ‖v‖ ≤ 2 * (2 * ‖γHat - γ₀‖) / δ :=
                div_le_div₀ (by positivity) (by linarith) hδ hv_norm
              linarith
          _ = 8 / δ * ‖γHat - γ₀‖ := by ring
    _ = 8 * ((activePairs (m := m) sizes).card : ℝ) / δ * ‖γHat - γ₀‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

end ReducedCalculusAndPerturbation

/-! ### 3. Irrepresentable condition bridge -/

section IrrepresentableCondition

/-- Reduced Gram operator `Aᵀ Xᵀ X A : BlockVec s p →ₗ[ℝ] BlockVec s p`. -/
noncomputable def reducedGramOp {m s p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (sizes : Fin s → ℕ) :
    BlockVec s p →ₗ[ℝ] BlockVec s p := (collapseOp sizes).adjoint ∘ₗ gramOp X ∘ₗ collapseOp sizes
theorem reducedGramOp_def {m s p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (sizes : Fin s → ℕ) :
    reducedGramOp X sizes = (collapseOp sizes).adjoint ∘ₗ gramOp X ∘ₗ collapseOp sizes := by rfl

theorem bijective_reducedGramOp {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) : Function.Bijective (reducedGramOp X sizes) := by
  have hinj : Function.Injective (reducedGramOp X sizes) := by
    intro γ₁ γ₂ hγ; rw [← sub_eq_zero]; let d := γ₁ - γ₂
    have hd0 : reducedGramOp X sizes d = 0 := by simp only [d, map_sub, hγ, sub_self]
    have hnorm0 : ‖blockDesignOp X (collapseOp sizes d)‖ ^ 2 = 0 := by
      have hin : ⟪d, reducedGramOp X sizes d⟫_ℝ = 0 := by rw [hd0, inner_zero_right]
      rw [reducedGramOp_def, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.adjoint_inner_right, gramOp_def, LinearMap.comp_apply,
        LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq] at hin
      exact hin
    have hTd0 : blockDesignOp X (collapseOp sizes d) = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)
    have hAd0 : collapseOp (m := m) sizes d = 0 :=
      injective_blockDesignOp hX (hTd0.trans (map_zero (blockDesignOp X)).symm)
    exact injective_collapseOp_of_pos hpos hsum
      (hAd0.trans (map_zero (collapseOp (m := m) sizes)).symm)
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- Projected between-group subgradient `(Aᵀ Xᵀ X A)⁻¹ Aᵀ v₀`. -/
noncomputable def irrepProj {m s p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (sizes : Fin s → ℕ) (γ₀ : BlockVec s p) :
    BlockVec s p :=
  linMapInv (reducedGramOp X sizes) ((collapseOp (m := m) sizes).adjoint (betweenSubgrad sizes γ₀))
theorem irrepProj_def {m s p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (sizes : Fin s → ℕ) (γ₀ : BlockVec s p) :
    irrepProj X sizes γ₀ = linMapInv (reducedGramOp X sizes)
      ((collapseOp (m := m) sizes).adjoint (betweenSubgrad sizes γ₀)) := by rfl

/-- Irrepresentable residual vector `Xᵀ X A (Aᵀ Xᵀ X A)⁻¹ Aᵀ v₀ - v₀` in `BlockVec m p`. -/
noncomputable def irrepVector {m s p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (sizes : Fin s → ℕ) (γ₀ : BlockVec s p) :
    BlockVec m p := gramOp X (collapseOp sizes (irrepProj X sizes γ₀)) - betweenSubgrad sizes γ₀
theorem irrepVector_def {m s p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (sizes : Fin s → ℕ) (γ₀ : BlockVec s p) :
    irrepVector X sizes γ₀ =
      gramOp X (collapseOp sizes (irrepProj X sizes γ₀)) - betweenSubgrad sizes γ₀ := by rfl

/-- Within-group contrast vector `B_uᵀ Xᵀ X A (Aᵀ Xᵀ X A)⁻¹ Aᵀ v₀` on group `u`. -/
noncomputable def irrepContrast {m s p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (sizes : Fin s → ℕ) (γ₀ : BlockVec s p)
    (u : Fin s) : PiLp 2 (fun _ : Fin (sizes u - 1) ↦ EuclideanSpace ℝ (Fin p)) :=
  (blockContrastOp (m := m) sizes u).adjoint (gramOp X (collapseOp sizes (irrepProj X sizes γ₀)))
theorem irrepContrast_def {m s p : ℕ} {n : Fin m → ℕ}
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (sizes : Fin s → ℕ) (γ₀ : BlockVec s p)
    (u : Fin s) : irrepContrast X sizes γ₀ u = (blockContrastOp (m := m) sizes u).adjoint
      (gramOp X (collapseOp sizes (irrepProj X sizes γ₀))) := by rfl

theorem adjoint_collapseOp_irrepVector {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (γ₀ : BlockVec s p) :
    (collapseOp (m := m) sizes).adjoint (irrepVector X sizes γ₀) = 0 := by
  rw [irrepVector_def, map_sub, irrepProj_def]; have h1 : (collapseOp (m := m) sizes).adjoint
      (gramOp X (collapseOp sizes (linMapInv (reducedGramOp X sizes)
        ((collapseOp (m := m) sizes).adjoint (betweenSubgrad sizes γ₀))))) =
      reducedGramOp X sizes (linMapInv (reducedGramOp X sizes)
        ((collapseOp (m := m) sizes).adjoint (betweenSubgrad sizes γ₀))) := by rfl
  rw [h1, apply_linMapInv_apply (bijective_reducedGramOp hpos hsum hX), sub_self]

private lemma betweenSubgrad_mem_range_collapseOp {m s p : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ u, sizes u = m) (γ₀ : BlockVec s p) :
    betweenSubgrad (m := m) sizes γ₀ ∈ LinearMap.range (collapseOp (m := m) sizes) := by
  have hpart : activePairs (m := m) sizes =
      (orderedPairs s).biUnion (fun kl ↦ groupMembers sizes kl.1 ×ˢ groupMembers sizes kl.2) := by
    ext ⟨i, j⟩
    simp only [mem_activePairs_iff sizes hsum, mem_orderedPairs, Finset.mem_biUnion,
      Finset.mem_product]
    constructor
    · rintro ⟨hij, hne⟩
      refine ⟨(groupIdx sizes hsum i, groupIdx sizes hsum j), ?_,
        mem_groupMembers_groupIdx sizes hsum i, mem_groupMembers_groupIdx sizes hsum j⟩
      rcases lt_trichotomy (groupIdx sizes hsum i) (groupIdx sizes hsum j) with hlt | heq | hgt
      · exact hlt
      · exact (hne heq).elim
      · exfalso
        have hi := (mem_groupMembers sizes _ i).1 (mem_groupMembers_groupIdx sizes hsum i)
        have hj := (mem_groupMembers sizes _ j).1 (mem_groupMembers_groupIdx sizes hsum j)
        have hgs := groupStart_add_le_groupStart sizes hgt; have hij_val : i.val < j.val := hij
        omega
    · rintro ⟨⟨k, l⟩, hkl, hi, hj⟩
      have hk := (mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hi
      have hl := (mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hj
      have hi' := (mem_groupMembers sizes k i).1 hi; have hj' := (mem_groupMembers sizes l j).1 hj
      have hgs := groupStart_add_le_groupStart sizes hkl; dsimp only at hgs
      refine ⟨?_, ?_⟩; · change i.val < j.val; omega
      · rw [hk, hl]; exact ne_of_lt hkl
  have hdisj : Set.PairwiseDisjoint (↑(orderedPairs s) : Set (Fin s × Fin s))
      (fun kl ↦ groupMembers (m := m) sizes kl.1 ×ˢ groupMembers (m := m) sizes kl.2) := by
    intro kl₁ _ kl₂ _ hne; simp only [Function.onFun, Finset.disjoint_left, Finset.mem_product]
    rintro ⟨i, j⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
    exact hne (Prod.ext
      (((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 h1a).symm.trans
        ((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 h2a))
      (((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 h1b).symm.trans
        ((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 h2b)))
  rw [betweenSubgrad_def, hpart, Finset.sum_biUnion hdisj]
  refine Submodule.sum_mem _ fun kl _ ↦ ?_; rw [Finset.sum_product]
  let w := ‖γ₀ kl.1 - γ₀ kl.2‖⁻¹ • (γ₀ kl.1 - γ₀ kl.2)
  let T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] BlockVec m p :=
    ∑ i ∈ groupMembers (m := m) sizes kl.1, ∑ j ∈ groupMembers (m := m) sizes kl.2,
      (blockEmbed (m := m) (p := p) i - blockEmbed j)
  have heq : ∑ i ∈ groupMembers (m := m) sizes kl.1, ∑ j ∈ groupMembers sizes kl.2,
      (blockEmbed i (‖collapseOp sizes γ₀ i - collapseOp sizes γ₀ j‖⁻¹ •
          (collapseOp sizes γ₀ i - collapseOp sizes γ₀ j)) -
        blockEmbed j (‖collapseOp sizes γ₀ i - collapseOp sizes γ₀ j‖⁻¹ •
          (collapseOp sizes γ₀ i - collapseOp sizes γ₀ j))) = T w := by
    simp only [T, LinearMap.sum_apply, LinearMap.sub_apply]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hk := (mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hi
    have hl := (mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hj
    simp [w, collapseOp_apply sizes hsum, hk, hl]
  rw [heq]; exact lemma_remove_vector_vecfuse sizes kl.1 kl.2 ⟨w, rfl⟩

theorem adjoint_blockContrastOp_irrepVector {m s p : ℕ} {n : Fin m → ℕ}
    (sizes : Fin s → ℕ) (hsum : ∑ u, sizes u = m)
    (X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ) (γ₀ : BlockVec s p) (u : Fin s) :
    (blockContrastOp (m := m) sizes u).adjoint (irrepVector X sizes γ₀) =
      irrepContrast X sizes γ₀ u := by
  rw [irrepVector_def, map_sub, irrepContrast_def, sub_eq_self]
  obtain ⟨ξ, hξ⟩ := betweenSubgrad_mem_range_collapseOp sizes hsum γ₀
  rw [← hξ]; refine ext_inner_right ℝ fun δ ↦ ?_
  rw [LinearMap.adjoint_inner_left, inner_zero_left]
  have horth := congrArg (fun f ↦ f δ) (lemma_orthogonal_vecfuse_block (m := m) (p := p) sizes u)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at horth
  rw [← LinearMap.adjoint_inner_right, horth, inner_zero_right]

private lemma adjoint_blockContrastOp_apply_block {m s p : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ u, sizes u = m) (u : Fin s) (z : BlockVec m p) (a : Fin (sizes u - 1)) :
    (blockContrastOp sizes u).adjoint z a =
      z ⟨groupStart sizes u + a.val, by have := groupStart_add_sizes_le_sum sizes u; omega⟩ -
        z ⟨groupStart sizes u + a.val + 1, by
          have := groupStart_add_sizes_le_sum sizes u; omega⟩ := by
  have hle : groupStart sizes u + sizes u ≤ m := hsum ▸ groupStart_add_sizes_le_sum sizes u
  refine ext_inner_right ℝ fun v ↦ ?_
  let δ : PiLp 2 (fun _ : Fin (sizes u - 1) ↦ EuclideanSpace ℝ (Fin p)) := PiLp.single 2 a v
  have h1 : ⟪(blockContrastOp sizes u).adjoint z, δ⟫_ℝ =
      ⟪(blockContrastOp sizes u).adjoint z a, v⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single a]; · simp [δ]
    · intro b _ hba; simp [δ, hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have h2 : ⟪(blockContrastOp sizes u).adjoint z, δ⟫_ℝ =
      ⟪z ⟨groupStart sizes u + a.val, by omega⟩ -
        z ⟨groupStart sizes u + a.val + 1, by omega⟩, v⟫_ℝ := by
    rw [LinearMap.adjoint_inner_left, blockContrastOp_apply sizes u hle, inner_sum,
      Finset.sum_eq_single a]
    · simp [δ, inner_sub_right, inner_blockEmbed_right, inner_sub_left]
    · intro b _ hba; simp [δ, hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  rw [← h1, h2]

private lemma sum_inactivePairs_apply_local {m s p : ℕ} (sizes : Fin s → ℕ)
    (hsum : ∑ v, sizes v = m) (g : Fin m × Fin m → EuclideanSpace ℝ (Fin p)) (k : Fin m) :
    (∑ q ∈ inactivePairs sizes, (blockEmbed q.1 (g q) - blockEmbed q.2 (g q))) k =
      (∑ j ∈ (groupMembers sizes (groupIdx sizes hsum k)).filter (k < ·), g (k, j)) -
        (∑ i ∈ (groupMembers sizes (groupIdx sizes hsum k)).filter (· < k), g (i, k)) := by
  let u := groupIdx sizes hsum k
  have hku : k ∈ groupMembers sizes u := mem_groupMembers_groupIdx sizes hsum k
  rw [piLp_sum_apply]
  have hsplit : ∀ q ∈ inactivePairs sizes, (blockEmbed q.1 (g q) - blockEmbed q.2 (g q)) k =
      (if q.1 = k then g q else 0) - (if q.2 = k then g q else 0) := fun q _ ↦ by
    rw [PiLp.sub_apply]; congr 1
    · by_cases h1 : q.1 = k <;> simp [h1, blockEmbed_apply_of_ne, Ne.symm]
    · by_cases h2 : q.2 = k <;> simp [h2, blockEmbed_apply_of_ne, Ne.symm]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter]
  congr 1
  · refine Finset.sum_bij (fun q _ ↦ q.2) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun q hq ↦ congrArg g (Prod.ext (Finset.mem_filter.1 hq).2 rfl))
    · obtain ⟨hq_in, hq1⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq_ord, hq_eq⟩ := (mem_inactivePairs_iff sizes hsum).1 hq_in
      exact Finset.mem_filter.2 ⟨(mem_groupMembers_iff_groupIdx_eq sizes hsum).2
        (hq_eq.symm.trans (hq1 ▸ rfl)), hq1 ▸ mem_orderedPairs.1 hq_ord⟩
    · exact Prod.ext ((Finset.mem_filter.1 hq₁).2.trans (Finset.mem_filter.1 hq₂).2.symm) h
    · obtain ⟨hju, hkj⟩ := Finset.mem_filter.1 hj
      exact ⟨(k, j), Finset.mem_filter.2 ⟨(mem_inactivePairs_iff sizes hsum).2
        ⟨mem_orderedPairs.2 hkj, ((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hku).trans
          ((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hju).symm⟩, rfl⟩, rfl⟩
  · refine Finset.sum_bij (fun q _ ↦ q.1) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
      (fun i hi ↦ ?_) (fun q hq ↦ congrArg g (Prod.ext rfl (Finset.mem_filter.1 hq).2))
    · obtain ⟨hq_in, hq2⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq_ord, hq_eq⟩ := (mem_inactivePairs_iff sizes hsum).1 hq_in
      exact Finset.mem_filter.2 ⟨(mem_groupMembers_iff_groupIdx_eq sizes hsum).2
        (hq_eq.trans (hq2 ▸ rfl)), hq2 ▸ mem_orderedPairs.1 hq_ord⟩
    · exact Prod.ext h ((Finset.mem_filter.1 hq₁).2.trans (Finset.mem_filter.1 hq₂).2.symm)
    · obtain ⟨hiu, hik⟩ := Finset.mem_filter.1 hi
      exact ⟨(i, k), Finset.mem_filter.2 ⟨(mem_inactivePairs_iff sizes hsum).2
        ⟨mem_orderedPairs.2 hik, ((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hiu).trans
          ((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hku).symm⟩, rfl⟩, rfl⟩

private lemma sum_Ico_sub_local {G : Type*} [AddCommGroup G] (f : ℕ → G) {k n : ℕ} (hkn : k ≤ n) :
    ∑ a ∈ Finset.Ico k n, (f a - f (a + 1)) = f k - f n := by
  induction hkn with | refl => simp | @step m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; abel

/-- Sufficiency of the contrast-norm irrepresentable bound for membership in
`(1 - η) • sameGroupSubdiffSum sizes`. -/
theorem irrepVector_mem_smul_sameGroupSubdiffSum {m s p : ℕ} {n : Fin m → ℕ} {sizes : Fin s → ℕ}
    (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (γ₀ : BlockVec s p) {η : ℝ} (hη : η ≤ 1)
    (hirrep : ∀ u : Fin s, ∀ a : Fin (sizes u - 1),
      ‖irrepContrast X sizes γ₀ u a‖ ≤ (1 - η) * (sizes u : ℝ) / ((sizes u : ℝ) - 1)) :
    irrepVector X sizes γ₀ ∈ (1 - η) • sameGroupSubdiffSum sizes := by
  let z := irrepVector X sizes γ₀
  have hadj : (collapseOp sizes).adjoint z = 0 := adjoint_collapseOp_irrepVector hpos hsum hX γ₀
  have hle_m : ∀ u : Fin s, groupStart sizes u + sizes u ≤ m :=
    fun u ↦ hsum ▸ groupStart_add_sizes_le_sum sizes u
  have hpair_diff : ∀ q ∈ inactivePairs sizes,
      ‖z q.1 - z q.2‖ ≤ (1 - η) * (sizes (groupIdx sizes hsum q.1) : ℝ) := by
    intro q hq; obtain ⟨hq_ord, hq_eq⟩ := (mem_inactivePairs_iff sizes hsum).1 hq
    let u := groupIdx sizes hsum q.1
    have hq1_mem : q.1 ∈ groupMembers sizes u := mem_groupMembers_groupIdx sizes hsum q.1
    have hq2_mem : q.2 ∈ groupMembers sizes u :=
      (mem_groupMembers_iff_groupIdx_eq sizes hsum).2 hq_eq.symm
    have hsizes2 : 2 ≤ sizes u := by
      rw [← card_groupMembers_eq sizes hsum u]
      exact Finset.one_lt_card.2 ⟨q.1, hq1_mem, q.2, hq2_mem, ne_of_lt (mem_orderedPairs.1 hq_ord)⟩
    have h1 := (mem_groupMembers sizes u q.1).1 hq1_mem
    have h2 := (mem_groupMembers sizes u q.2).1 hq2_mem
    have hlt_val : q.1.val < q.2.val := mem_orderedPairs.1 hq_ord
    let a := q.1.val - groupStart sizes u; let b := q.2.val - groupStart sizes u
    have hab : a ≤ b := by omega
    have hle_u := hle_m u
    let idx : ℕ → Fin m := fun t ↦ if ht : t < sizes u then ⟨groupStart sizes u + t, by omega⟩
      else ⟨groupStart sizes u, by have := hpos u; omega⟩
    have hidx_lt : ∀ {t : ℕ} (ht : t < sizes u), idx t = ⟨groupStart sizes u + t, by omega⟩ :=
      fun ht ↦ dite_eq_left ht
    have hq1_eq : q.1 = idx a := by rw [hidx_lt (by omega)]; ext; simp [a]; omega
    have hq2_eq : q.2 = idx b := by rw [hidx_lt (by omega)]; ext; simp [b]; omega
    have htele : z q.1 - z q.2 = ∑ t ∈ Finset.Ico a b, (z (idx t) - z (idx (t + 1))) := by
      rw [hq1_eq, hq2_eq]; exact (sum_Ico_sub_local (fun t ↦ z (idx t)) hab).symm
    calc ‖z q.1 - z q.2‖
        = ‖∑ t ∈ Finset.Ico a b, (z (idx t) - z (idx (t + 1)))‖ := by rw [htele]
      _ ≤ ∑ t ∈ Finset.Ico a b, ‖z (idx t) - z (idx (t + 1))‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.Ico a b, ((1 - η) * (sizes u : ℝ) / ((sizes u : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht_lt : t < sizes u - 1 := by have := (Finset.mem_Ico.1 ht).2; omega
          have hsub_eq : z (idx t) - z (idx (t + 1)) = irrepContrast X sizes γ₀ u ⟨t, ht_lt⟩ := by
            rw [hidx_lt (by omega), hidx_lt (by omega),
              ← adjoint_blockContrastOp_irrepVector sizes hsum X γ₀ u]
            exact (adjoint_blockContrastOp_apply_block sizes hsum u z ⟨t, ht_lt⟩).symm
          rw [hsub_eq]; exact hirrep u ⟨t, ht_lt⟩
      _ = ((b - a : ℕ) : ℝ) * ((1 - η) * (sizes u : ℝ) / ((sizes u : ℝ) - 1)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ((sizes u : ℝ) - 1) * ((1 - η) * (sizes u : ℝ) / ((sizes u : ℝ) - 1)) := by
          have hba_le : ((b - a : ℕ) : ℝ) ≤ (sizes u : ℝ) - 1 := by
            have hcast : ((b - a + 1 : ℕ) : ℝ) ≤ (sizes u : ℝ) := by
              exact_mod_cast (by omega : b - a + 1 ≤ sizes u)
            push_cast at hcast; linarith
          have hfrac_nonneg : 0 ≤ (1 - η) * (sizes u : ℝ) / ((sizes u : ℝ) - 1) := by
            have : (2 : ℝ) ≤ sizes u := by exact_mod_cast hsizes2
            exact div_nonneg (mul_nonneg (sub_nonneg.2 hη) (Nat.cast_nonneg _)) (by linarith)
          exact mul_le_mul_of_nonneg_right hba_le hfrac_nonneg
      _ = (1 - η) * (sizes u : ℝ) := by
          have : (2 : ℝ) ≤ sizes u := by exact_mod_cast hsizes2
          field_simp [show (sizes u : ℝ) - 1 ≠ 0 by linarith]
  rcases eq_or_lt_of_le hη with rfl | hη_lt
  · rw [sub_self]
    have hz0 : z = 0 := by
      ext k r
      have hzu : ∑ j ∈ groupMembers sizes (groupIdx sizes hsum k), z j = 0 := by
        simpa [adjoint_collapseOp_apply] using congrArg (fun w : BlockVec s p ↦ w _) hadj
      have hconst : ∀ j ∈ groupMembers sizes (groupIdx sizes hsum k), z j = z k := by
        intro j hj; rcases lt_trichotomy j k with hjk | rfl | hkj
        · have h0 := hpair_diff (j, k) ((mem_inactivePairs_iff sizes hsum).2
            ⟨mem_orderedPairs.2 hjk, (mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hj⟩)
          simp only [sub_self, zero_mul] at h0
          exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _)))
        · rfl
        · have h0 := hpair_diff (k, j) ((mem_inactivePairs_iff sizes hsum).2
            ⟨mem_orderedPairs.2 hkj, ((mem_groupMembers_iff_groupIdx_eq sizes hsum).1 hj).symm⟩)
          simp only [sub_self, zero_mul] at h0
          exact (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _)))).symm
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        card_groupMembers_eq sizes hsum] at hzu
      have hpos_r : (0 : ℝ) < sizes (groupIdx sizes hsum k) := by
        exact_mod_cast hpos (groupIdx sizes hsum k)
      have hzk0 : z k = 0 := by
        rcases smul_eq_zero.1 hzu with hc | hz'; · exfalso; linarith
        · exact hz'
      simp [hzk0]
    change z ∈ (0 : ℝ) • sameGroupSubdiffSum sizes
    rw [hz0]; exact ⟨0, zero_mem_sameGroupSubdiffSum sizes, smul_zero 0⟩
  · have hδ_pos : 0 < 1 - η := sub_pos.2 hη_lt
    let α : Fin m × Fin m → EuclideanSpace ℝ (Fin p) := fun q ↦
      ((1 - η) * (sizes (groupIdx sizes hsum q.1) : ℝ))⁻¹ • (z q.1 - z q.2)
    refine ⟨∑ q ∈ inactivePairs sizes, (blockEmbed q.1 (α q) - blockEmbed q.2 (α q)),
      mem_sameGroupSubdiffSum_iff.2 ⟨α, fun q hq ↦ ?_, rfl⟩, ?_⟩
    · let u := groupIdx sizes hsum q.1
      have hsizes_pos : (0 : ℝ) < sizes u := by exact_mod_cast hpos u
      have hpos_prod : 0 < (1 - η) * (sizes u : ℝ) := mul_pos hδ_pos hsizes_pos
      rw [show ‖α q‖ = ((1 - η) * (sizes u : ℝ))⁻¹ * ‖z q.1 - z q.2‖ by
        simp only [α, u, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hpos_prod],
        inv_mul_le_one₀ hpos_prod]
      exact hpair_diff q hq
    · dsimp only; rw [Finset.smul_sum]; ext k r
      have hmap : ∑ q ∈ inactivePairs sizes,
          (1 - η) • (blockEmbed q.1 (α q) - blockEmbed q.2 (α q)) =
          ∑ q ∈ inactivePairs sizes,
            (blockEmbed q.1 ((1 - η) • α q) - blockEmbed q.2 ((1 - η) • α q)) :=
        Finset.sum_congr rfl fun q _ ↦ by rw [smul_sub, ← map_smul, ← map_smul]
      rw [hmap, sum_inactivePairs_apply_local sizes hsum (fun q ↦ (1 - η) • α q) k]
      let u := groupIdx sizes hsum k
      have hsizes_pos : (0 : ℝ) < sizes u := by exact_mod_cast hpos u
      rw [Finset.sum_congr rfl (fun j (_ : j ∈ (groupMembers sizes u).filter (k < ·)) ↦ show
          (1 - η) • α (k, j) = (sizes u : ℝ)⁻¹ • (z k - z j) by
            simp only [α, u, smul_smul]; congr 1; field_simp [hδ_pos.ne', hsizes_pos.ne']),
        Finset.sum_congr rfl (fun i (hi : i ∈ (groupMembers sizes u).filter (· < k)) ↦ show
          (1 - η) • α (i, k) = -((sizes u : ℝ)⁻¹ • (z k - z i)) by
            have hgi : groupIdx sizes hsum i = u :=
              (mem_groupMembers_iff_groupIdx_eq sizes hsum).1 (Finset.mem_filter.1 hi).1
            simp only [α, hgi, smul_smul, ← smul_neg, neg_sub]; congr 1
            field_simp [hδ_pos.ne', hsizes_pos.ne']),
        Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_filter, Finset.sum_filter,
        ← Finset.sum_add_distrib]
      have hpart_sum : ∑ j ∈ groupMembers sizes u,
          ((if k < j then (sizes u : ℝ)⁻¹ • (z k - z j) else 0) +
            (if j < k then (sizes u : ℝ)⁻¹ • (z k - z j) else 0)) =
          ∑ j ∈ groupMembers sizes u, (sizes u : ℝ)⁻¹ • (z k - z j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rcases lt_trichotomy k j with h | rfl | h <;> simp [*, lt_asymm]
      have hzu : ∑ j ∈ groupMembers sizes u, z j = 0 := by
        simpa [adjoint_collapseOp_apply] using congrArg (fun w : BlockVec s p ↦ w u) hadj
      have hzk : ∑ j ∈ groupMembers sizes u, (sizes u : ℝ)⁻¹ • (z k - z j) = z k := by
        rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℝ, hzu, sub_zero, card_groupMembers_eq sizes hsum u,
          smul_smul, inv_mul_cancel₀ hsizes_pos.ne', one_smul]
      exact congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ x r) (hpart_sum.trans hzk)

/-- Uniform contrast bound `‖irrepContrast X sizes γ₀ u a‖ ≤ 1 - η` implies
`irrepVector X sizes γ₀ ∈ (1 - η) • sameGroupSubdiffSum sizes`. -/
theorem irrepVector_mem_smul_sameGroupSubdiffSum_of_le_one_sub {m s p : ℕ} {n : Fin m → ℕ}
    {sizes : Fin s → ℕ} (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (γ₀ : BlockVec s p) {η : ℝ} (hη : η ≤ 1)
    (hirrep : ∀ u : Fin s, ∀ a : Fin (sizes u - 1), ‖irrepContrast X sizes γ₀ u a‖ ≤ 1 - η) :
    irrepVector X sizes γ₀ ∈ (1 - η) • sameGroupSubdiffSum sizes := by
  refine irrepVector_mem_smul_sameGroupSubdiffSum hpos hsum hX γ₀ hη fun u a ↦ ?_
  have ha : 2 ≤ sizes u := by have := a.isLt; omega
  have h1 : (2 : ℝ) ≤ sizes u := by exact_mod_cast ha
  have hden : 0 < (sizes u : ℝ) - 1 := by linarith
  rw [mul_div_assoc]; exact (hirrep u a).trans
    (le_mul_of_one_le_right (sub_nonneg.2 hη) ((one_le_div hden).2 (by linarith)))

/-- When all non-singleton groups have size `2` and `‖irrepContrast X sizes γ₀ u a‖ ≤ 2 - η`,
`irrepVector X sizes γ₀ ∈ (1 - η / 2) • sameGroupSubdiffSum sizes`. -/
theorem irrepVector_mem_smul_sameGroupSubdiffSum_of_size_two {m s p : ℕ} {n : Fin m → ℕ}
    {sizes : Fin s → ℕ} (hpos : ∀ u, 0 < sizes u) (hsum : ∑ u, sizes u = m)
    {X : ∀ u : Fin m, Matrix (Fin (n u)) (Fin p) ℝ}
    (hX : ∀ u, Function.Injective (X u).mulVec) (γ₀ : BlockVec s p) {η : ℝ} (hη : η ≤ 2)
    (hsize : ∀ u : Fin s, sizes u = 1 ∨ sizes u = 2)
    (hirrep : ∀ u : Fin s, ∀ a : Fin (sizes u - 1), ‖irrepContrast X sizes γ₀ u a‖ ≤ 2 - η) :
    irrepVector X sizes γ₀ ∈ (1 - η / 2) • sameGroupSubdiffSum sizes := by
  refine irrepVector_mem_smul_sameGroupSubdiffSum hpos hsum hX γ₀ (by linarith) fun u a ↦ ?_
  rcases hsize u with h1 | h2
  · exact absurd a.isLt (by omega)
  · simp only [h2, Nat.cast_ofNat]; linarith [hirrep u a]

end IrrepresentableCondition

end Papers.arxiv_2511_06542
