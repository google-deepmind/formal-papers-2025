module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Yildiz, D. Kayki, E. Gudekli,
   "Continuity Norm Framework for the Evolution of Nonsingular Matrices", arXiv:2507.20742,
   https://arxiv.org/abs/2507.20742v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: L. Yıldız, D. Kaykı, and E. Güdekli,
"Continuity Norm Framework for the Evolution of Nonsingular Matrices", arXiv:2507.20742 (v1),
https://arxiv.org/abs/2507.20742v1.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.UnitaryPropagator
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Continuity Norm Framework: Core Definitions, Regularization, and Continuity Norms

This module formalizes the core definitions and structural properties from Sections 1 and 3 of
`arXiv:2507.20742v1` (*Continuity Norm Framework for the Evolution of Nonsingular Matrices*,
L. Yıldız, D. Kaykı, and E. Güdekli):

1. **Continuity functional** (`Papers.arxiv_2507_20742.continuityFunctional`,
   Section 1.2, Eq. (1)):
   $C[M(t)] = |\det[M(t)]| + \alpha (\frac{d}{dt} \det[M(t)])^2$, together with nonnegativity,
   zero-set characterization, positivity at simple determinant crossings, continuity and compact
   interval boundedness, and explicit counterexamples showing failure of homogeneity, subadditivity,
   and definiteness.
2. **Singularity-adapted and Tikhonov-regularized feedback functionals**
   (`Papers.arxiv_2507_20742.singularFeedback`,
   `Papers.arxiv_2507_20742.regularizedFeedback`,
   `Papers.arxiv_2507_20742.scalarDetFeedback`,
   `Papers.arxiv_2507_20742.radialFeedback`,
   Section 1.3, Eqs. (2)–(3), and Section 3.3):
   $f_\epsilon[M] = \gamma \det(M) (M^\top M + \epsilon I)^{-1} M^\top$, positive definiteness and
   invertibility of $M^\top M + \epsilon I$ for $\epsilon > 0$, global $C^m$ smoothness of
   $f_\epsilon$, and convergence $f_\epsilon[M] \to \gamma \det(M) M^{-1}$ as $\epsilon \to 0^+$
   when $\det(M)$ is a unit.
3. **Continuity norms** (`Papers.arxiv_2507_20742.continuityNormOp` and
   `Papers.arxiv_2507_20742.continuityNormFrob`,
   Section 3.2, Eq. (5)):
   $\|M(t)\|_C = \|M^{-1}(t) \frac{dM(t)}{dt}\|$ in both the $L^\infty$ operator norm and the
   Frobenius norm (in strictly separated scoped-norm sections), with submultiplicativity, left
   $\mathrm{GL}(n)$-invariance, right $\mathrm{U}(n)$-invariance for the Frobenius norm, and
   compact-interval boundedness.

## Main declarations

* `Papers.arxiv_2507_20742.continuityFunctional`
* `Papers.arxiv_2507_20742.singularFeedback`, `Papers.arxiv_2507_20742.regularizedFeedback`,
  `Papers.arxiv_2507_20742.scalarDetFeedback`, `Papers.arxiv_2507_20742.radialFeedback`
* `Papers.arxiv_2507_20742.continuityNormOp`, `Papers.arxiv_2507_20742.continuityNormFrob`
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology ContDiff

namespace Papers.arxiv_2507_20742

/-! ### 1. Continuity Functional -/

section ContinuityFunctional

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

/-- The **continuity functional** of a time-dependent square matrix `M : ℝ → Matrix n n 𝕜` with
sensitivity parameter `α : ℝ` evaluated at time `t : ℝ`:
`C[M(t)] = ‖det(M(t))‖ + α * ‖(d/dt) det(M(t))‖ ^ 2`. -/
noncomputable def continuityFunctional (M : ℝ → Matrix n n 𝕜) (α t : ℝ) : ℝ :=
  ‖(M t).det‖ + α * ‖deriv (fun s ↦ (M s).det) t‖ ^ 2

/-- Defining formula for `Papers.arxiv_2507_20742.continuityFunctional`. -/
theorem continuityFunctional_def (M : ℝ → Matrix n n 𝕜) (α t : ℝ) :
    continuityFunctional M α t = ‖(M t).det‖ + α * ‖deriv (fun s ↦ (M s).det) t‖ ^ 2 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.continuityFunctional`. -/
@[simp, grind =]
theorem continuityFunctional_apply (M : ℝ → Matrix n n 𝕜) (α t : ℝ) :
    continuityFunctional M α t = ‖(M t).det‖ + α * ‖deriv (fun s ↦ (M s).det) t‖ ^ 2 := rfl

/-- Over `ℝ`, `continuityFunctional M α t` simplifies to
`|(M t).det| + α * (deriv (fun s ↦ (M s).det) t) ^ 2`. -/
theorem continuityFunctional_real_eq (M : ℝ → Matrix n n ℝ) (α t : ℝ) :
    continuityFunctional M α t =
      |(M t).det| + α * (deriv (fun s ↦ (M s).det) t) ^ 2 := by
  simp only [continuityFunctional_apply, Real.norm_eq_abs, sq_abs]

/-- For `α ≥ 0`, the continuity functional is everywhere nonnegative. -/
theorem continuityFunctional_nonneg (M : ℝ → Matrix n n 𝕜) {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    0 ≤ continuityFunctional M α t := by
  rw [continuityFunctional_apply]
  positivity

/-- For `α > 0`, `continuityFunctional M α t = 0` if and only if both `(M t).det = 0` and
`deriv (fun s ↦ (M s).det) t = 0`. -/
theorem continuityFunctional_eq_zero_iff (M : ℝ → Matrix n n 𝕜) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    continuityFunctional M α t = 0 ↔
      (M t).det = 0 ∧ deriv (fun s ↦ (M s).det) t = 0 := by
  rw [continuityFunctional_apply]
  constructor
  · intro h
    have h1 : 0 ≤ ‖(M t).det‖ := norm_nonneg _
    have h2 : 0 ≤ α * ‖deriv (fun s ↦ (M s).det) t‖ ^ 2 := by positivity
    have hz1 : ‖(M t).det‖ = 0 := by linarith
    have hz2 : α * ‖deriv (fun s ↦ (M s).det) t‖ ^ 2 = 0 := by linarith
    refine ⟨norm_eq_zero.mp hz1, ?_⟩
    rcases mul_eq_zero.mp hz2 with hα0 | hsq
    · exact absurd hα0 hα.ne'
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro ⟨hdet, hderiv⟩
    simp [hdet, hderiv]

/-- At any transverse zero crossing where `deriv (fun s ↦ (M s).det) t ≠ 0` and `α > 0`,
`continuityFunctional M α t > 0`. -/
theorem continuityFunctional_pos_of_deriv_ne_zero (M : ℝ → Matrix n n 𝕜) {α : ℝ} (hα : 0 < α)
    {t : ℝ} (hd : deriv (fun s ↦ (M s).det) t ≠ 0) :
    0 < continuityFunctional M α t := by
  rw [continuityFunctional_apply]
  have h1 : 0 ≤ ‖(M t).det‖ := norm_nonneg _
  have h2 : 0 < α * ‖deriv (fun s ↦ (M s).det) t‖ ^ 2 := by
    exact mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hd))
  linarith

/-- Whenever `(M t).det ≠ 0` and `α ≥ 0`, `continuityFunctional M α t > 0`. -/
theorem continuityFunctional_pos_of_det_ne_zero (M : ℝ → Matrix n n 𝕜) {α : ℝ} (hα : 0 ≤ α)
    {t : ℝ} (hdet : (M t).det ≠ 0) :
    0 < continuityFunctional M α t := by
  rw [continuityFunctional_apply]
  have h1 : 0 < ‖(M t).det‖ := norm_pos_iff.mpr hdet
  have h2 : 0 ≤ α * ‖deriv (fun s ↦ (M s).det) t‖ ^ 2 := by positivity
  linarith

section ContinuityFunctionalRegularity

open scoped Matrix.Norms.Operator

private theorem deriv_det_eq_fderiv_det {M : ℝ → Matrix n n ℝ} {t : ℝ}
    (hM : DifferentiableAt ℝ M t) :
    deriv (fun s ↦ (M s).det) t = fderiv ℝ Matrix.det (M t) (deriv M t) := by
  have hcomp := (Matrix.differentiable_det (M t)).hasFDerivAt.comp_hasDerivAt t hM.hasDerivAt
  exact hcomp.deriv

/-- If `M : ℝ → Matrix n n ℝ` is differentiable at every point of `[t₀, t_f]` and `deriv M` is
continuous on `[t₀, t_f]`, then `t ↦ continuityFunctional M α t` is continuous on `[t₀, t_f]`. -/
theorem continuousOn_continuityFunctional {M : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ}
    (hM : ∀ t ∈ Icc t₀ t_f, DifferentiableAt ℝ M t)
    (hM' : ContinuousOn (deriv M) (Icc t₀ t_f)) (α : ℝ) :
    ContinuousOn (continuityFunctional M α) (Icc t₀ t_f) := by
  have hMcont : ContinuousOn M (Icc t₀ t_f) :=
    fun t ht ↦ (hM t ht).continuousAt.continuousWithinAt
  have hdet_cont : ContinuousOn (fun t ↦ ‖(M t).det‖) (Icc t₀ t_f) :=
    (Matrix.differentiable_det.continuous.comp_continuousOn hMcont).norm
  have hfderiv_cont :
      ContinuousOn (fun t ↦ fderiv ℝ Matrix.det (M t)) (Icc t₀ t_f) :=
    ((Matrix.contDiff_det (n := n) (𝕜 := ℝ) (r := 1)).continuous_fderiv
      (by norm_num)).comp_continuousOn hMcont
  have hderiv_det_cont :
      ContinuousOn (fun t ↦ deriv (fun s ↦ (M s).det) t) (Icc t₀ t_f) :=
    (hfderiv_cont.clm_apply hM').congr fun t ht ↦ deriv_det_eq_fderiv_det (hM t ht)
  exact hdet_cont.add (continuousOn_const.mul (hderiv_det_cont.norm.pow 2))

/-- If `M : ℝ → Matrix n n ℝ` is globally `C^1`, then `t ↦ continuityFunctional M α t` is globally
continuous on `ℝ`. -/
theorem continuous_continuityFunctional_of_contDiff {M : ℝ → Matrix n n ℝ}
    (hM : ContDiff ℝ 1 M) (α : ℝ) :
    Continuous (continuityFunctional M α) := by
  have hdiff : Differentiable ℝ M := hM.differentiable (by norm_num)
  have hM' : Continuous (deriv M) := hM.continuous_deriv (by norm_num)
  have hdet_cont : Continuous (fun t ↦ ‖(M t).det‖) :=
    (Matrix.differentiable_det.continuous.comp hM.continuous).norm
  have hfderiv_cont : Continuous (fun t ↦ fderiv ℝ Matrix.det (M t)) :=
    ((Matrix.contDiff_det (n := n) (𝕜 := ℝ) (r := 1)).continuous_fderiv
      (by norm_num)).comp hM.continuous
  have hderiv_det_cont : Continuous (fun t ↦ deriv (fun s ↦ (M s).det) t) :=
    (hfderiv_cont.clm_apply hM').congr fun t ↦ (deriv_det_eq_fderiv_det (hdiff t)).symm
  exact hdet_cont.add (continuous_const.mul (hderiv_det_cont.norm.pow 2))

/-- On a compact interval `[t₀, t_f]` (`t₀ < t_f`), any `C^1` trajectory `M` with `α ≥ 0` has
bounded continuity functional `continuityFunctional M α t ≤ C` for all `t ∈ [t₀, t_f]`. -/
theorem exists_bound_continuityFunctional {M : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (ht : t₀ < t_f)
    (hM : ContDiffOn ℝ 1 M (Icc t₀ t_f)) {α : ℝ} (hα : 0 ≤ α) :
    ∃ C : ℝ, ∀ t ∈ Icc t₀ t_f, continuityFunctional M α t ≤ C := by
  have hdet_cd : ContDiffOn ℝ 1 (fun s ↦ (M s).det) (Icc t₀ t_f) :=
    (Matrix.contDiff_det (n := n) (𝕜 := ℝ) (r := 1)).comp_contDiffOn hM
  have hg_cont : ContinuousOn (derivWithin (fun s ↦ (M s).det) (Icc t₀ t_f)) (Icc t₀ t_f) :=
    hdet_cd.continuousOn_derivWithin (uniqueDiffOn_Icc ht) le_rfl
  let h : ℝ → ℝ := fun t ↦
    ‖(M t).det‖ + α * ‖derivWithin (fun s ↦ (M s).det) (Icc t₀ t_f) t‖ ^ 2
  have hh_cont : ContinuousOn h (Icc t₀ t_f) :=
    (hdet_cd.continuousOn.norm).add (continuousOn_const.mul (hg_cont.norm.pow 2))
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t₀, left_mem_Icc.mpr ht.le⟩ hh_cont
  refine ⟨h t_max, fun t htm ↦ ?_⟩
  have hle_h : continuityFunctional M α t ≤ h t := by
    rw [continuityFunctional_apply]
    by_cases hdiff : DifferentiableAt ℝ (fun s ↦ (M s).det) t
    · rw [← hdiff.derivWithin ((uniqueDiffOn_Icc ht) t htm)]
    · rw [deriv_zero_of_not_differentiableAt hdiff, norm_zero, sq, mul_zero, mul_zero, add_zero]
      have hnonneg : 0 ≤ α * ‖derivWithin (fun s ↦ (M s).det) (Icc t₀ t_f) t‖ ^ 2 := by
        positivity
      linarith
  exact hle_h.trans (ht_max htm)

end ContinuityFunctionalRegularity

/-! #### Counterexamples Showing `continuityFunctional` Is Not a Matrix Norm -/

/-- For every nonempty dimension `n`, `continuityFunctional` fails homogeneity: scaling `M` by `c`
scales the determinant term by `|c|^n` and the squared derivative term by `|c|^(2n)`. -/
theorem not_homog_continuityFunctional [Nonempty n] :
    ∃ (M : ℝ → Matrix n n ℝ) (c α t : ℝ),
      0 < α ∧ continuityFunctional (fun s ↦ c • M s) α t ≠ |c| * continuityFunctional M α t := by
  let M : ℝ → Matrix n n ℝ := fun s ↦ (s + 1) • (1 : Matrix n n ℝ)
  refine ⟨M, 2, 1, 0, zero_lt_one, ?_⟩
  have hdetM : ∀ s : ℝ, (M s).det = (s + 1) ^ Fintype.card n := fun s ↦ by simp [M]
  have h2M : ∀ s : ℝ, (2 : ℝ) • M s = (2 * (s + 1)) • (1 : Matrix n n ℝ) := by
    intro s
    ext i j
    simp [M, mul_assoc]
  have hdet2M : ∀ s : ℝ, ((2 * (s + 1)) • (1 : Matrix n n ℝ)).det =
      (2 : ℝ) ^ Fintype.card n * (s + 1) ^ Fintype.card n := by
    intro s
    rw [Matrix.det_smul, Matrix.det_one, mul_one, mul_pow]
  rw [continuityFunctional_real_eq, continuityFunctional_real_eq]
  simp_rw [h2M, hdet2M, hdetM]
  have hderivM : deriv (fun s : ℝ ↦ (s + 1) ^ Fintype.card n) 0 = (Fintype.card n : ℝ) := by
    have hd : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ Fintype.card n)
        ((Fintype.card n : ℝ) * (0 + 1) ^ (Fintype.card n - 1) * 1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).add_const 1).pow (Fintype.card n)
    rw [hd.deriv]
    norm_num
  have hderiv2M : deriv (fun s : ℝ ↦ 2 ^ Fintype.card n * (s + 1) ^ Fintype.card n) 0 =
      (2 : ℝ) ^ Fintype.card n * (Fintype.card n : ℝ) := by
    have hd : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) ^ Fintype.card n * (s + 1) ^ Fintype.card n)
        ((2 : ℝ) ^ Fintype.card n *
          ((Fintype.card n : ℝ) * (0 + 1) ^ (Fintype.card n - 1) * 1)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).add_const 1).pow (Fintype.card n)).const_mul
        ((2 : ℝ) ^ Fintype.card n)
    rw [hd.deriv]
    norm_num
  rw [hderiv2M, hderivM]
  set k : ℕ := Fintype.card n
  have hkpos : 1 ≤ k := Fintype.card_pos
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkpos
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
  have hsq_pos : 0 < (k : ℝ) ^ 2 := by positivity
  have hpow4 : (4 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by norm_num) hpow2 2
  have hmul4 : (4 : ℝ) * (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k * (k : ℝ)) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hpow4 (sq_nonneg _)
  norm_num
  linarith

/-- For `2 × 2` matrices, `continuityFunctional` fails subadditivity (the triangle inequality):
`diag(1, 0)` and `diag(0, 1)` are both singular with zero continuity functional, while their sum
`I₂` has continuity functional `1`. -/
theorem not_subadd_continuityFunctional :
    ∃ (M₁ M₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (α t : ℝ),
      0 < α ∧
        ¬ (continuityFunctional (fun s ↦ M₁ s + M₂ s) α t ≤
          continuityFunctional M₁ α t + continuityFunctional M₂ α t) := by
  let E₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let E₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  refine ⟨fun _ ↦ E₁, fun _ ↦ E₂, 1, 0, zero_lt_one, ?_⟩
  have hdet1 : E₁.det = 0 := by rw [Matrix.det_fin_two]; simp [E₁]
  have hdet2 : E₂.det = 0 := by rw [Matrix.det_fin_two]; simp [E₂]
  have hdet12 : (E₁ + E₂).det = 1 := by rw [Matrix.det_fin_two]; simp [E₁, E₂]
  simp only [continuityFunctional_real_eq, hdet1, hdet2, hdet12, deriv_const', ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  norm_num

/-- For `2 × 2` matrices, `continuityFunctional` fails definiteness: a nonzero singular constant
matrix such as `diag(1, 0)` has `continuityFunctional M α t = 0` despite `M t ≠ 0`. -/
theorem not_definite_continuityFunctional :
    ∃ (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (α t : ℝ),
      0 < α ∧ continuityFunctional M α t = 0 ∧ M t ≠ 0 := by
  let E₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨fun _ ↦ E₁, 1, 0, zero_lt_one, ?_, ?_⟩
  · have hdet1 : E₁.det = 0 := by rw [Matrix.det_fin_two]; simp [E₁]
    simp [hdet1]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [E₁] at h00

end ContinuityFunctional

/-! ### 2. Feedback Functionals and Tikhonov Regularization -/

section FeedbackFunctionals

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Singular inverse-modulated feedback functional `f[M] = γ • (det M • M⁻¹)`. -/
noncomputable def singularFeedback {𝕜 : Type*} [CommRing 𝕜] (M : Matrix n n 𝕜) (γ : 𝕜) :
    Matrix n n 𝕜 :=
  γ • (M.det • M⁻¹)

/-- Defining formula for `Papers.arxiv_2507_20742.singularFeedback`. -/
theorem singularFeedback_def {𝕜 : Type*} [CommRing 𝕜] (M : Matrix n n 𝕜) (γ : 𝕜) :
    singularFeedback M γ = γ • (M.det • M⁻¹) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.singularFeedback`. -/
@[simp, grind =]
theorem singularFeedback_apply {𝕜 : Type*} [CommRing 𝕜] (M : Matrix n n 𝕜) (γ : 𝕜) :
    singularFeedback M γ = γ • (M.det • M⁻¹) := rfl

/-- Tikhonov-regularized singularity-adapted feedback functional
`f_ε[M] = γ • (det M • ((Mᵀ * M + ε • 1)⁻¹ * Mᵀ))`. -/
noncomputable def regularizedFeedback {𝕜 : Type*} [CommRing 𝕜] (M : Matrix n n 𝕜) (γ ε : 𝕜) :
    Matrix n n 𝕜 :=
  γ • (M.det • ((Mᵀ * M + ε • 1)⁻¹ * Mᵀ))

/-- Defining formula for `Papers.arxiv_2507_20742.regularizedFeedback`. -/
theorem regularizedFeedback_def {𝕜 : Type*} [CommRing 𝕜] (M : Matrix n n 𝕜) (γ ε : 𝕜) :
    regularizedFeedback M γ ε = γ • (M.det • ((Mᵀ * M + ε • 1)⁻¹ * Mᵀ)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.regularizedFeedback`. -/
@[simp, grind =]
theorem regularizedFeedback_apply {𝕜 : Type*} [CommRing 𝕜] (M : Matrix n n 𝕜) (γ ε : 𝕜) :
    regularizedFeedback M γ ε = γ • (M.det • ((Mᵀ * M + ε • 1)⁻¹ * Mᵀ)) := rfl

/-- Scalar-identity determinant feedback `f[M] = (γ * det M) • 1`. -/
def scalarDetFeedback {𝕜 : Type*} [CommRing 𝕜] (M : Matrix n n 𝕜) (γ : 𝕜) :
    Matrix n n 𝕜 :=
  (γ * M.det) • 1

/-- Defining formula for `Papers.arxiv_2507_20742.scalarDetFeedback`. -/
theorem scalarDetFeedback_def {𝕜 : Type*} [CommRing 𝕜] (M : Matrix n n 𝕜) (γ : 𝕜) :
    scalarDetFeedback M γ = (γ * M.det) • 1 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.scalarDetFeedback`. -/
@[simp, grind =]
theorem scalarDetFeedback_apply {𝕜 : Type*} [CommRing 𝕜] (M : Matrix n n 𝕜) (γ : 𝕜) :
    scalarDetFeedback M γ = (γ * M.det) • 1 := rfl

/-- Matrix-proportional determinant feedback `f[M] = (γ * det M) • M`, for which
`Tr(M⁻¹ f[M]) = γ n det M`. -/
def radialFeedback {𝕜 : Type*} [CommRing 𝕜] (M : Matrix n n 𝕜) (γ : 𝕜) :
    Matrix n n 𝕜 :=
  (γ * M.det) • M

/-- Defining formula for `Papers.arxiv_2507_20742.radialFeedback`. -/
theorem radialFeedback_def {𝕜 : Type*} [CommRing 𝕜] (M : Matrix n n 𝕜) (γ : 𝕜) :
    radialFeedback M γ = (γ * M.det) • M := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.radialFeedback`. -/
@[simp, grind =]
theorem radialFeedback_apply {𝕜 : Type*} [CommRing 𝕜] (M : Matrix n n 𝕜) (γ : 𝕜) :
    radialFeedback M γ = (γ * M.det) • M := rfl

/-- For any nonsingular matrix `M`, `singularFeedback M γ` coincides with `γ • M.adjugate`. -/
theorem singularFeedback_eq_smul_adjugate {𝕜 : Type*} [CommRing 𝕜] {M : Matrix n n 𝕜}
    (hM : IsUnit M.det) (γ : 𝕜) :
    singularFeedback M γ = γ • M.adjugate := by
  obtain ⟨u, hu⟩ := hM
  ext i j
  simp only [singularFeedback_apply, Matrix.inv_def, ← hu, Ring.inverse_unit, Matrix.smul_apply,
    smul_eq_mul]
  rw [← mul_assoc (u : 𝕜), Units.mul_inv, one_mul]

/-- For any real matrix `M : Matrix n n ℝ` and `ε > 0`, the Tikhonov normal matrix
`Mᵀ * M + ε • 1` is symmetric positive definite. -/
theorem posDef_transpose_mul_add_smul_one (M : Matrix n n ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Mᵀ * M + ε • 1).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have h1 : (Mᵀ * M).IsHermitian := by
      ext i j
      simp [Matrix.mul_apply, mul_comm]
    have h2 : (ε • (1 : Matrix n n ℝ)).IsHermitian := by
      ext i j
      simp [Matrix.one_apply, eq_comm]
    exact h1.add h2
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hxpos : 0 < x i * x i := mul_self_pos.mpr hi
    have hxnorm : 0 < x ⬝ᵥ x :=
      hxpos.trans_le (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))
    have hquad : star x ⬝ᵥ (Mᵀ * M + ε • 1).mulVec x =
        (M.mulVec x) ⬝ᵥ (M.mulVec x) + ε * (x ⬝ᵥ x) := by
      simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]
    have hnonneg : 0 ≤ (M.mulVec x) ⬝ᵥ (M.mulVec x) :=
      Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
    have hpos : 0 < ε * (x ⬝ᵥ x) := mul_pos hε hxnorm
    linarith

/-- For any real matrix `M : Matrix n n ℝ` and `ε > 0`, `det(Mᵀ * M + ε • 1) > 0`. -/
theorem det_pos_transpose_mul_add_smul_one (M : Matrix n n ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < (Mᵀ * M + ε • 1).det :=
  (posDef_transpose_mul_add_smul_one M hε).det_pos

/-- For any real matrix `M : Matrix n n ℝ` and `ε > 0`, `Mᵀ * M + ε • 1` is a unit in
`Matrix n n ℝ`, even when `M` itself is singular. -/
theorem isUnit_transpose_mul_add_smul_one (M : Matrix n n ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (Mᵀ * M + ε • 1) :=
  (posDef_transpose_mul_add_smul_one M hε).isUnit

section RegularizedFeedbackSmoothness

open scoped Matrix.Norms.Operator

/-- For fixed `ε > 0`, the Tikhonov normal map `M ↦ Mᵀ * M + ε • 1` is `C^m` smooth on
`Matrix n n ℝ` for every smoothness order `m : WithTop ℕ∞`. -/
theorem contDiff_transpose_mul_add_smul_one {m : WithTop ℕ∞} (ε : ℝ) :
    ContDiff ℝ m (fun M : Matrix n n ℝ ↦ Mᵀ * M + ε • 1) := by
  let trCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    { toLinearMap := Matrix.transposeLinearEquiv n n ℝ ℝ
      cont := continuous_id.matrix_transpose }
  exact (trCLM.contDiff.mul contDiff_id).add contDiff_const

/-- For fixed `ε > 0` and `γ : ℝ`, the regularized feedback functional `M ↦ f_ε[M]` is `C^m`
smooth everywhere on `Matrix n n ℝ`, including across the singular locus `det M = 0`. -/
theorem contDiff_regularizedFeedback {m : WithTop ℕ∞} (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ m (fun M : Matrix n n ℝ ↦ regularizedFeedback M γ ε) := by
  have hdet : ContDiff ℝ m (fun M : Matrix n n ℝ ↦ M.det) :=
    Matrix.contDiff_det
  have hnorm : ContDiff ℝ m (fun M : Matrix n n ℝ ↦ Mᵀ * M + ε • 1) :=
    contDiff_transpose_mul_add_smul_one ε
  have hinv : ContDiff ℝ m (fun M : Matrix n n ℝ ↦ (Mᵀ * M + ε • 1)⁻¹) :=
    (Matrix.contDiffOn_inv_isUnit (n := n) (𝕜 := ℝ) (m := m)).comp_contDiff hnorm fun M ↦
      isUnit_transpose_mul_add_smul_one M hε
  let trCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    { toLinearMap := Matrix.transposeLinearEquiv n n ℝ ℝ
      cont := continuous_id.matrix_transpose }
  have hinner : ContDiff ℝ m (fun M : Matrix n n ℝ ↦ M.det • ((Mᵀ * M + ε • 1)⁻¹ * trCLM M)) :=
    hdet.smul (hinv.mul trCLM.contDiff)
  have hgamma : ContDiff ℝ m (fun _ : Matrix n n ℝ ↦ γ) := contDiff_const
  have hfun : (fun M : Matrix n n ℝ ↦ regularizedFeedback M γ ε) =
      fun M ↦ γ • (M.det • ((Mᵀ * M + ε • 1)⁻¹ * trCLM M)) := rfl
  rw [hfun]
  exact hgamma.smul hinner

/-- For fixed `ε > 0` and `γ : ℝ`, the regularized feedback functional `M ↦ f_ε[M]` is continuous
everywhere on `Matrix n n ℝ`. -/
theorem continuous_regularizedFeedback (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun M : Matrix n n ℝ ↦ regularizedFeedback M γ ε) :=
  (contDiff_regularizedFeedback (m := 0) γ hε).continuous

/-- As `ε → 0⁺`, the Tikhonov-regularized feedback `regularizedFeedback M γ ε` converges to the
exact inverse-modulated feedback `singularFeedback M γ` whenever `M` is nonsingular
(`IsUnit M.det`). -/
theorem tendsto_regularizedFeedback_nhdsWithin_zero {M : Matrix n n ℝ} (hM : IsUnit M.det)
    (γ : ℝ) :
    Tendsto (fun ε : ℝ ↦ regularizedFeedback M γ ε) (𝓝[>] 0) (𝓝 (singularFeedback M γ)) := by
  have hMunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hM
  have hMtdet : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact hM
  have hMtunit : IsUnit Mᵀ := (Matrix.isUnit_iff_isUnit_det Mᵀ).mpr hMtdet
  have hprod_unit : IsUnit (Mᵀ * M) := hMtunit.mul hMunit
  have hpath : Tendsto (fun ε : ℝ ↦ Mᵀ * M + ε • (1 : Matrix n n ℝ))
      (𝓝 (0 : ℝ)) (𝓝 (Mᵀ * M)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ Mᵀ * M + ε • (1 : Matrix n n ℝ))
        (𝓝 (0 : ℝ)) (𝓝 (Mᵀ * M + (0 : ℝ) • (1 : Matrix n n ℝ))) :=
      tendsto_const_nhds.add (continuous_id.smul continuous_const).continuousAt
    simpa only [zero_smul, add_zero] using h0
  have hinv_contAt : ContinuousAt (Inv.inv : Matrix n n ℝ → Matrix n n ℝ) (Mᵀ * M) :=
    (Matrix.contDiffAt_inv_of_isUnit hprod_unit (m := 0)).continuousAt
  have hinv : Tendsto (fun ε : ℝ ↦ (Mᵀ * M + ε • (1 : Matrix n n ℝ))⁻¹)
      (𝓝 (0 : ℝ)) (𝓝 ((Mᵀ * M)⁻¹)) :=
    hinv_contAt.tendsto.comp hpath
  have hprod_inv : (Mᵀ * M)⁻¹ * Mᵀ = M⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMtdet, Matrix.mul_one]
  have ht : Tendsto (fun ε : ℝ ↦ γ • (M.det • ((Mᵀ * M + ε • (1 : Matrix n n ℝ))⁻¹ * Mᵀ)))
      (𝓝 (0 : ℝ)) (𝓝 (γ • (M.det • ((Mᵀ * M)⁻¹ * Mᵀ)))) :=
    ((hinv.mul tendsto_const_nhds).const_smul M.det).const_smul γ
  have hfull : Tendsto (fun ε : ℝ ↦ regularizedFeedback M γ ε)
      (𝓝 (0 : ℝ)) (𝓝 (singularFeedback M γ)) := by
    simpa only [regularizedFeedback_apply, singularFeedback_apply, hprod_inv] using ht
  exact hfull.mono_left nhdsWithin_le_nhds

end RegularizedFeedbackSmoothness

end FeedbackFunctionals

/-! ### 3. Continuity Norm (`‖M(t)⁻¹ M'(t)‖`) in Operator and Frobenius Norms -/

private lemma inv_mul_const_mul_eq {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    {C : Matrix n n 𝕜} (hC : IsUnit C) (M M' : Matrix n n 𝕜) :
    (C * M)⁻¹ * (C * M') = M⁻¹ * M' := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc C⁻¹ C,
    Matrix.nonsing_inv_mul C hCdet, Matrix.one_mul]

private lemma inv_mul_const_unitary_eq {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (M M' : Matrix n n ℂ) :
    (M * U)⁻¹ * (M' * U) = Uᴴ * (M⁻¹ * M') * U := by
  have hstar_mul : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUinv : U⁻¹ = Uᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.inv_eq_left_inv hstar_mul
  rw [Matrix.mul_inv_rev, hUinv]
  simp only [Matrix.mul_assoc]

section InvContinuityHelper

open scoped Matrix.Norms.Operator

private lemma continuousOn_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℝ} {s : Set ℝ} (hM : ContinuousOn M s)
    (hunit : ∀ t ∈ s, IsUnit (M t)) :
    ContinuousOn (fun t ↦ (M t)⁻¹) s :=
  (Matrix.contDiffOn_inv_isUnit (n := n) (𝕜 := ℝ) (m := 0)).continuousOn.comp hM hunit

end InvContinuityHelper

section ContinuityNormOperator

open scoped Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {𝕜 : Type*} [RCLike 𝕜]

/-- The **continuity norm** `‖M(t)⁻¹ * deriv M t‖` of a matrix path `M : ℝ → Matrix n n 𝕜`
measured in the $L^\infty$ operator norm. -/
noncomputable def continuityNormOp (M : ℝ → Matrix n n 𝕜) (t : ℝ) : ℝ :=
  ‖(M t)⁻¹ * deriv M t‖

/-- Defining formula for `Papers.arxiv_2507_20742.continuityNormOp`. -/
theorem continuityNormOp_def (M : ℝ → Matrix n n 𝕜) (t : ℝ) :
    continuityNormOp M t = ‖(M t)⁻¹ * deriv M t‖ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.continuityNormOp`. -/
@[simp, grind =]
theorem continuityNormOp_apply (M : ℝ → Matrix n n 𝕜) (t : ℝ) :
    continuityNormOp M t = ‖(M t)⁻¹ * deriv M t‖ := rfl

/-- The operator continuity norm is everywhere nonnegative. -/
theorem continuityNormOp_nonneg (M : ℝ → Matrix n n 𝕜) (t : ℝ) :
    0 ≤ continuityNormOp M t :=
  norm_nonneg _

/-- Submultiplicativity bound `continuityNormOp M t ≤ ‖(M t)⁻¹‖ * ‖deriv M t‖`. -/
theorem continuityNormOp_le_norm_inv_mul_norm_deriv (M : ℝ → Matrix n n 𝕜) (t : ℝ) :
    continuityNormOp M t ≤ ‖(M t)⁻¹‖ * ‖deriv M t‖ :=
  norm_mul_le _ _

/-- Left-multiplication invariance of `continuityNormOp` under any constant invertible matrix
`C : Matrix n n 𝕜` when `M` is differentiable at `t`. -/
theorem continuityNormOp_const_mul {C : Matrix n n 𝕜} (hC : IsUnit C)
    {M : ℝ → Matrix n n 𝕜} {t : ℝ} (hM : DifferentiableAt ℝ M t) :
    continuityNormOp (fun s ↦ C * M s) t = continuityNormOp M t := by
  have hderiv : deriv (fun s ↦ C * M s) t = C * deriv M t :=
    (hM.hasDerivAt.const_mul C).deriv
  rw [continuityNormOp_apply, continuityNormOp_apply, hderiv,
    inv_mul_const_mul_eq hC (M t) (deriv M t)]

/-- Substitution identity for `continuityNormOp` along a differentiable trajectory. -/
theorem continuityNormOp_eq_of_hasDerivAt {M : ℝ → Matrix n n 𝕜} {M' : Matrix n n 𝕜} {t : ℝ}
    (hM : HasDerivAt M M' t) :
    continuityNormOp M t = ‖(M t)⁻¹ * M'‖ := by
  rw [continuityNormOp_apply]
  congr 2
  exact hM.deriv

/-- If `M : ℝ → Matrix n n ℝ` is differentiable on `[t₀, t_f]` (`t₀ ≤ t_f`), `deriv M` is
continuous on `[t₀, t_f]`, and `M t` is invertible for every `t ∈ [t₀, t_f]`, then
`continuityNormOp M t` is continuous and bounded on `[t₀, t_f]`. -/
theorem exists_bound_continuityNormOp {M : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    (hM : ∀ t ∈ Icc t₀ t_f, DifferentiableAt ℝ M t)
    (hM' : ContinuousOn (deriv M) (Icc t₀ t_f))
    (hunit : ∀ t ∈ Icc t₀ t_f, IsUnit (M t)) :
    ∃ C : ℝ, ∀ t ∈ Icc t₀ t_f, continuityNormOp M t ≤ C := by
  have hMcont : ContinuousOn M (Icc t₀ t_f) :=
    fun t ht ↦ (hM t ht).continuousAt.continuousWithinAt
  have hinv_cont : ContinuousOn (fun t ↦ (M t)⁻¹) (Icc t₀ t_f) :=
    continuousOn_inv_of_isUnit hMcont hunit
  have hnorm_cont : ContinuousOn (continuityNormOp M) (Icc t₀ t_f) :=
    (hinv_cont.mul hM').norm.congr fun _ _ ↦ rfl
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t₀, left_mem_Icc.mpr ht⟩ hnorm_cont
  exact ⟨continuityNormOp M t_max, fun t htm ↦ ht_max htm⟩

end ContinuityNormOperator

section ContinuityNormFrobenius

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {𝕜 : Type*} [RCLike 𝕜]

/-- The **continuity norm** `‖M(t)⁻¹ * deriv M t‖` of a matrix path `M : ℝ → Matrix n n 𝕜`
measured in the Frobenius norm. -/
noncomputable def continuityNormFrob (M : ℝ → Matrix n n 𝕜) (t : ℝ) : ℝ :=
  ‖(M t)⁻¹ * deriv M t‖

/-- Defining formula for `Papers.arxiv_2507_20742.continuityNormFrob`. -/
theorem continuityNormFrob_def (M : ℝ → Matrix n n 𝕜) (t : ℝ) :
    continuityNormFrob M t = ‖(M t)⁻¹ * deriv M t‖ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2507_20742.continuityNormFrob`. -/
@[simp, grind =]
theorem continuityNormFrob_apply (M : ℝ → Matrix n n 𝕜) (t : ℝ) :
    continuityNormFrob M t = ‖(M t)⁻¹ * deriv M t‖ := rfl

/-- The Frobenius continuity norm is everywhere nonnegative. -/
theorem continuityNormFrob_nonneg (M : ℝ → Matrix n n 𝕜) (t : ℝ) :
    0 ≤ continuityNormFrob M t :=
  norm_nonneg _

/-- Submultiplicativity bound `continuityNormFrob M t ≤ ‖(M t)⁻¹‖ * ‖deriv M t‖` in the
Frobenius norm. -/
theorem continuityNormFrob_le_norm_inv_mul_norm_deriv (M : ℝ → Matrix n n 𝕜) (t : ℝ) :
    continuityNormFrob M t ≤ ‖(M t)⁻¹‖ * ‖deriv M t‖ :=
  Matrix.frobenius_norm_mul _ _

/-- Left-multiplication invariance of `continuityNormFrob` under any constant invertible matrix
`C : Matrix n n 𝕜` when `M` is differentiable at `t`. -/
theorem continuityNormFrob_const_mul {C : Matrix n n 𝕜} (hC : IsUnit C)
    {M : ℝ → Matrix n n 𝕜} {t : ℝ} (hM : DifferentiableAt ℝ M t) :
    continuityNormFrob (fun s ↦ C * M s) t = continuityNormFrob M t := by
  have hderiv : deriv (fun s ↦ C * M s) t = C * deriv M t :=
    (hM.hasDerivAt.const_mul C).deriv
  rw [continuityNormFrob_apply, continuityNormFrob_apply, hderiv,
    inv_mul_const_mul_eq hC (M t) (deriv M t)]

/-- Right-unitary invariance of `continuityNormFrob` over `ℂ`: multiplying `M` on the right by a
constant unitary matrix `U ∈ Matrix.unitaryGroup n ℂ` leaves `continuityNormFrob` unchanged. -/
theorem continuityNormFrob_mul_unitary {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    {M : ℝ → Matrix n n ℂ} {t : ℝ} (hM : DifferentiableAt ℝ M t) :
    continuityNormFrob (fun s ↦ M s * U) t = continuityNormFrob M t := by
  have hderiv : deriv (fun s ↦ M s * U) t = deriv M t * U :=
    (hM.hasDerivAt.mul_const U).deriv
  have hconj : (M t * U)⁻¹ * (deriv M t * U) = Uᴴ * ((M t)⁻¹ * deriv M t) * U :=
    inv_mul_const_unitary_eq hU (M t) (deriv M t)
  rw [continuityNormFrob_apply, continuityNormFrob_apply, hderiv, hconj]
  have hsq : ‖Uᴴ * ((M t)⁻¹ * deriv M t) * U‖ ^ 2 = ‖(M t)⁻¹ * deriv M t‖ ^ 2 :=
    Matrix.frobenius_norm_sq_conj_unitary U ((M t)⁻¹ * deriv M t) hU
  nlinarith [norm_nonneg (Uᴴ * ((M t)⁻¹ * deriv M t) * U), norm_nonneg ((M t)⁻¹ * deriv M t)]

/-- Substitution identity for `continuityNormFrob` along a differentiable trajectory. -/
theorem continuityNormFrob_eq_of_hasDerivAt {M : ℝ → Matrix n n 𝕜} {M' : Matrix n n 𝕜} {t : ℝ}
    (hM : HasDerivAt M M' t) :
    continuityNormFrob M t = ‖(M t)⁻¹ * M'‖ := by
  rw [continuityNormFrob_apply]
  congr 2
  exact hM.deriv

/-- If `M : ℝ → Matrix n n ℝ` is differentiable on `[t₀, t_f]` (`t₀ ≤ t_f`), `deriv M` is
continuous on `[t₀, t_f]`, and `M t` is invertible for every `t ∈ [t₀, t_f]`, then
`continuityNormFrob M t` is continuous and bounded on `[t₀, t_f]`. -/
theorem exists_bound_continuityNormFrob {M : ℝ → Matrix n n ℝ} {t₀ t_f : ℝ} (ht : t₀ ≤ t_f)
    (hM : ∀ t ∈ Icc t₀ t_f, DifferentiableAt ℝ M t)
    (hM' : ContinuousOn (deriv M) (Icc t₀ t_f))
    (hunit : ∀ t ∈ Icc t₀ t_f, IsUnit (M t)) :
    ∃ C : ℝ, ∀ t ∈ Icc t₀ t_f, continuityNormFrob M t ≤ C := by
  have hMcont : ContinuousOn M (Icc t₀ t_f) :=
    fun t ht ↦ (hM t ht).continuousAt.continuousWithinAt
  have hinv_cont : ContinuousOn (fun t ↦ (M t)⁻¹) (Icc t₀ t_f) :=
    continuousOn_inv_of_isUnit hMcont hunit
  have hnorm_cont : ContinuousOn (continuityNormFrob M) (Icc t₀ t_f) :=
    (hinv_cont.mul hM').norm.congr fun _ _ ↦ rfl
  obtain ⟨t_max, _, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t₀, left_mem_Icc.mpr ht⟩ hnorm_cont
  exact ⟨continuityNormFrob M t_max, fun t htm ↦ ht_max htm⟩

end ContinuityNormFrobenius

end Papers.arxiv_2507_20742

end
