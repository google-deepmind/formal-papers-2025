module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09613.SchwingerSimplex
public import Papers.arxiv_2504_09613.LoopCholesky
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Simplex Parametrization and Reduced Schwinger-Gaussian Kernels

Defines the canonical open-simplex edge parametrization `simplexParam`, totalized Cholesky map
`choleskyOrOne`, and the intermediate reduced Schwinger/Gaussian kernels connecting the Schwinger
integral to the `gammaMeasure` × `openSimplex` × `stdGaussian` representation (`Sec 2.6`,
`feynsamp.tex:310-354`) under standard Lean axioms:

## Main declarations

- `Papers.«arxiv-2504.09613».choleskyOrOne`, `Papers.«arxiv-2504.09613».choleskyOrOne_of_posDef`,
  `Papers.«arxiv-2504.09613».choleskyOrOne_mul_transpose_of_posDef`.
- `Papers.«arxiv-2504.09613».simplexParam`, `Papers.«arxiv-2504.09613».simplexParam_pos_of_mem`,
  `Papers.«arxiv-2504.09613».sum_simplexParam`, `Papers.«arxiv-2504.09613».measurable_simplexParam`.
- `Papers.«arxiv-2504.09613».schwingerReducedKernel`,
  `Papers.«arxiv-2504.09613».simplexWeight`, `Papers.«arxiv-2504.09613».simplexLoopMom`,
  `Papers.«arxiv-2504.09613».schwingerSimplexKernel`,
  `Papers.«arxiv-2504.09613».schwingerReducedKernel_eq_gaussian`,
  `Papers.«arxiv-2504.09613».schwingerReducedKernel_eq_stdGaussian`,
  `Papers.«arxiv-2504.09613».feynmanIntegralENNReal_eq_k_simplex`,
  `Papers.«arxiv-2504.09613».schwinger_y_lam_step`.

## Source correspondence

- Section 2.6 (`feynsamp.tex:310-354`): rescaling `t = λ / V`, Gaussian momentum change of
  variables, and intermediate simplex kernel identities.
-/

public section

namespace Papers.arxiv_2504_09613

open Set MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal InnerProductSpace

/-! ### Reduced Schwinger-Simplex and Gaussian Kernels -/

section ReducedSchwingerKernels

private lemma sum_smul_matrix_mul_eq' {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] (A B : Matrix ι ι ℝ) (hAB : A * B = 1) (v : ι → V) (i : ι) :
    ∑ j : ι, A i j • ∑ k : ι, B j k • v k = v i := by
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, fun k ↦ show ∑ j : ι, A i j * B j k = (1 : Matrix ι ι ℝ) i k
    from by rw [← hAB, Matrix.mul_apply], Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Canonical Cholesky factor of `L` when `L.PosDef`, defaulting to `1` otherwise. -/
noncomputable def choleskyOrOne {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (L : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  @dite (Matrix ι ι ℝ) L.PosDef (Classical.propDecidable _) (fun h ↦ choleskyFactor h) (fun _ ↦ 1)

/-- Unfolding characterization of `choleskyOrOne`. -/
theorem choleskyOrOne_def {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (L : Matrix ι ι ℝ) : choleskyOrOne L = @dite (Matrix ι ι ℝ) L.PosDef
      (Classical.propDecidable _) (fun h ↦ choleskyFactor h) (fun _ ↦ 1) := by rw [choleskyOrOne]

/-- On positive definite matrices, `choleskyOrOne L` equals `choleskyFactor`. -/
@[simp] theorem choleskyOrOne_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {L : Matrix ι ι ℝ} (hL : L.PosDef) : choleskyOrOne L = choleskyFactor hL := by
  rw [choleskyOrOne_def]; split_ifs; rfl

/-- On positive definite matrices, `choleskyOrOne L * (choleskyOrOne L)ᵀ = L`. -/
theorem choleskyOrOne_mul_transpose_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    choleskyOrOne L * (choleskyOrOne L)ᵀ = L := by
  rw [choleskyOrOne_of_posDef hL, choleskyFactor_mul_transpose hL]

/-- Canonical simplex parametrization on any nonempty finite edge type `E`. -/
noncomputable def simplexParam {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E)
    (y : Fin (Fintype.card E - 1) → ℝ) : E → ℝ :=
  fun e ↦ simplexLift y (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hE).symm e)

/-- Unfolding characterization of `simplexParam`. -/
theorem simplexParam_def {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E)
    (y : Fin (Fintype.card E - 1) → ℝ) : simplexParam hE y =
      fun e ↦ simplexLift y (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hE).symm e) :=
  funext fun _ ↦ by rw [simplexParam]

/-- Pointwise evaluation of `simplexParam`. -/
@[simp] theorem simplexParam_apply {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E)
    (y : Fin (Fintype.card E - 1) → ℝ) (e : E) : simplexParam hE y e =
      simplexLift y (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hE).symm e) := by
  rw [simplexParam_def]

/-- Every coordinate of `simplexParam` is strictly positive on `openSimplex`. -/
theorem simplexParam_pos_of_mem {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E)
    {y : Fin (Fintype.card E - 1) → ℝ} (hy : y ∈ openSimplex (Fintype.card E - 1)) (e : E) :
    0 < simplexParam hE y e := by rw [simplexParam_apply]; exact simplexLift_pos_of_mem hy _

/-- The coordinates of `simplexParam` sum to `1`. -/
theorem sum_simplexParam {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E)
    (y : Fin (Fintype.card E - 1) → ℝ) : ∑ e : E, simplexParam hE y e = 1 := by
  simp_rw [simplexParam_apply]
  rw [Fintype.sum_equiv (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hE).symm) _
    (simplexLift y) (fun _ ↦ rfl), sum_simplexLift]

/-- `simplexParam` is measurable. -/
theorem measurable_simplexParam {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E) :
    Measurable (simplexParam hE) := measurable_pi_iff.mpr fun e ↦ by
  simp_rw [simplexParam_apply]; exact (measurable_pi_apply _).comp (measurable_simplexLift _)

private lemma measurable_schurPolyV {ι E : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]
    {D : ℕ} (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ) :
    Measurable (schurPolyV M p m) := by
  have hL : Continuous (schwingerLaplacian M) :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ by simp_rw [schwingerLaplacian_apply]; fun_prop
  have hu : ∀ ℓ, Continuous fun x : E → ℝ ↦ loopShiftVec M p x ℓ := fun ℓ ↦ by
    simp_rw [loopShiftVec_apply]; fun_prop
  have hinv : ∀ ℓ ℓ', Measurable fun x : E → ℝ ↦ (schwingerLaplacian M x)⁻¹ ℓ ℓ' := fun ℓ ℓ' ↦ by
    rw [show (fun x : E → ℝ ↦ (schwingerLaplacian M x)⁻¹ ℓ ℓ') =
        fun x ↦ (schwingerLaplacian M x).det⁻¹ * (schwingerLaplacian M x).adjugate ℓ ℓ' from
      funext fun x ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
    exact hL.matrix_det.measurable.inv.mul
      ((continuous_apply ℓ').comp ((continuous_apply ℓ).comp hL.matrix_adjugate)).measurable
  rw [show schurPolyV M p m = fun x : E → ℝ ↦ ∑ e : E, x e * (‖p e‖ ^ 2 + m e ^ 2) -
    ∑ ℓ : ι, ∑ ℓ' : ι, ⟪loopShiftVec M p x ℓ, loopShiftVec M p x ℓ'⟫_ℝ *
      (schwingerLaplacian M x)⁻¹ ℓ ℓ' from funext fun x ↦ schurPolyV_def M p m x]
  exact (Finset.measurable_sum Finset.univ fun e _ ↦ (measurable_pi_apply e).mul measurable_const
    ).sub (Finset.measurable_sum Finset.univ fun ℓ _ ↦ Finset.measurable_sum Finset.univ
      fun ℓ' _ ↦ ((hu ℓ).inner (hu ℓ')).measurable.mul (hinv ℓ ℓ'))

private lemma lintegral_Ioi_div_const {v : ℝ} (hv : 0 < v) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ioi (0 : ℝ), g t =
      ∫⁻ lam in Set.Ioi (0 : ℝ), ENNReal.ofReal v⁻¹ * g (lam / v) := by
  let L : ℝ →L[ℝ] ℝ := v⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have himg : (fun lam : ℝ ↦ lam / v) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨_, hl, h⟩ ↦ h ▸ div_pos hl hv,
      fun ht ↦ ⟨t * v, mul_pos ht hv, mul_div_cancel_right₀ t hv.ne'⟩⟩
  have hderiv : ∀ lam ∈ Set.Ioi (0 : ℝ),
      HasFDerivWithinAt (fun x : ℝ ↦ x / v) L (Set.Ioi (0 : ℝ)) lam := fun _ _ ↦ by
    rw [show (fun x : ℝ ↦ x / v) = fun x ↦ L x from funext fun x ↦ by
      simp [L, smul_eq_mul, div_eq_inv_mul, mul_comm]]
    exact L.hasFDerivAt.hasFDerivWithinAt
  have hdet : |(L : ℝ →L[ℝ] ℝ).det| = v⁻¹ := by
    change |LinearMap.det (v⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))| = v⁻¹
    rw [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one,
      abs_of_pos (inv_pos.mpr hv)]
  conv_lhs => rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    measurableSet_Ioi hderiv (fun _ _ _ _ h ↦ by
      simpa [div_mul_cancel₀ _ hv.ne'] using congr_arg (· * v) h) g]
  simp_rw [hdet]

private lemma lintegral_loopMomentumFromGaussian_eq {ι E : Type*} [Fintype E] [Fintype ι]
    [DecidableEq ι] {D : ℕ} (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D)) (m x : E → ℝ)
    {Q : Matrix ι ι ℝ} (hL : (schwingerLaplacian M x).PosDef)
    (hQ : schwingerLaplacian M x = Q * Qᵀ) {lam : ℝ} (hlam : 0 < lam)
    (hV : 0 < schurPolyV M p m x) {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ k : ι → EuclideanSpace ℝ (Fin D), f k * ENNReal.ofReal (Real.exp
        (-(lam / schurPolyV M p m x * ∑ e : E, x e * propagator M p m e k)))) =
      ENNReal.ofReal ((schurPolyV M p m x / (2 * lam)) ^ ((D * Fintype.card ι : ℝ) / 2) *
          (schwingerLaplacian M x).det ^ (-((D : ℝ) / 2)) * Real.exp (-lam)) *
        ∫⁻ q : ι → EuclideanSpace ℝ (Fin D), f (loopMomentumFromGaussian M p m x Q lam q) *
          ENNReal.ofReal (Real.exp (-(∑ ℓ : ι, ‖q ℓ‖ ^ 2) / 2)) := by
  let s : ℝ := Real.sqrt (schurPolyV M p m x / (2 * lam))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hV (by positivity))
  have hQ_det_sq : Q.det ^ 2 = (schwingerLaplacian M x).det := by
    conv_lhs => rw [sq]; rhs; rw [← Matrix.det_transpose Q]
    rw [← Matrix.det_mul, ← hQ]
  have hQt_unit : IsUnit Qᵀ.det := by
    rw [Matrix.det_transpose]; refine IsUnit.mk0 _ fun h0 ↦ ?_
    rw [h0, zero_pow two_ne_zero] at hQ_det_sq; linarith [hL.det_pos]
  let c : ι → EuclideanSpace ℝ (Fin D) :=
    fun ℓ ↦ ∑ ℓ' : ι, (schwingerLaplacian M x)⁻¹ ℓ ℓ' • loopShiftVec M p x ℓ'
  let ψ := loopMomentumFromGaussian M p m x Q lam
  let ψInv : (ι → EuclideanSpace ℝ (Fin D)) → (ι → EuclideanSpace ℝ (Fin D)) :=
    fun k ℓ ↦ s⁻¹ • ∑ ℓ' : ι, Qᵀ ℓ ℓ' • (k ℓ' + c ℓ')
  have hleft : ∀ q, ψInv (ψ q) = q := fun q ↦ funext fun a ↦ by
    dsimp only [ψ, ψInv]
    simp_rw [fun ℓ ↦ show loopMomentumFromGaussian M p m x Q lam q ℓ + c ℓ =
        s • ∑ ℓ' : ι, (Qᵀ)⁻¹ ℓ ℓ' • q ℓ' from by simp [c, s, loopMomentumFromGaussian_apply],
      smul_comm _ s, ← Finset.smul_sum]
    rw [sum_smul_matrix_mul_eq' Qᵀ (Qᵀ)⁻¹ (Matrix.mul_nonsing_inv Qᵀ hQt_unit) q a,
      smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  have hright : ∀ k, ψ (ψInv k) = k := fun k ↦ funext fun a ↦ by
    dsimp only [ψ, ψInv]; rw [loopMomentumFromGaussian_apply]
    simp_rw [smul_comm _ s⁻¹, ← Finset.smul_sum]
    rw [sum_smul_matrix_mul_eq' (Qᵀ)⁻¹ Qᵀ (Matrix.nonsing_inv_mul Qᵀ hQt_unit)
      (fun b ↦ k b + c b) a, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    exact add_sub_cancel_right (k a) (c a)
  have hderiv : ∀ q ∈ (Set.univ : Set (ι → EuclideanSpace ℝ (Fin D))),
      HasFDerivWithinAt ψ (fderiv ℝ ψ q) Set.univ q := fun q _ ↦ by
    rw [(hasFDerivAt_loopMomentumFromGaussian M p m x Q lam q).fderiv]
    exact (hasFDerivAt_loopMomentumFromGaussian M p m x Q lam q).hasFDerivWithinAt
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ hderiv
    (fun q₁ _ q₂ _ h ↦ by have h' := congr_arg ψInv h; rwa [hleft q₁, hleft q₂] at h')
    (fun k ↦ f k * ENNReal.ofReal (Real.exp
      (-(lam / schurPolyV M p m x * ∑ e : E, x e * propagator M p m e k))))
  have himg : ψ '' Set.univ = Set.univ :=
    Set.eq_univ_of_forall fun k ↦ ⟨ψInv k, mem_univ _, hright k⟩
  have hq_meas : Measurable fun q : ι → EuclideanSpace ℝ (Fin D) ↦
      f (loopMomentumFromGaussian M p m x Q lam q) *
        ENNReal.ofReal (Real.exp (-(∑ ℓ : ι, ‖q ℓ‖ ^ 2) / 2)) :=
    (hf.comp (continuous_iff_continuousAt.mpr fun q ↦
      (hasFDerivAt_loopMomentumFromGaussian M p m x Q lam q).continuousAt).measurable).mul
      (by fun_prop)
  rw [himg, Measure.restrict_univ] at hcov; rw [hcov, ← lintegral_const_mul _ hq_meas]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  have hdet_nn : 0 ≤ (schurPolyV M p m x / (2 * lam)) ^ ((D * Fintype.card ι : ℝ) / 2) *
      (schwingerLaplacian M x).det ^ (-((D : ℝ) / 2)) :=
    mul_nonneg (Real.rpow_nonneg (div_pos hV (by positivity)).le _)
      (Real.rpow_nonneg hL.det_pos.le _)
  dsimp only [ψ]
  rw [abs_det_fderiv_loopMomentumFromGaussian M p m x hL hQ hlam hV.le q, ← neg_mul,
    sum_weighted_propagator_loopMomentumFromGaussian M p m x hL hQ hlam hV q,
    sub_eq_add_neg, Real.exp_add, mul_comm (Real.exp _), ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_mul hdet_nn]; ring

private lemma pi_stdGaussian_eq_withDensity (ι : Type*) [Fintype ι] (D : ℕ) :
    Measure.pi (fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))) =
      (Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))).withDensity
        fun q ↦ ENNReal.ofReal ((2 * Real.pi) ^ (-((D * Fintype.card ι : ℝ) / 2)) *
          Real.exp (-(∑ ℓ : ι, ‖q ℓ‖ ^ 2) / 2)) := by
  let w₀ : EuclideanSpace ℝ (Fin D) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin D) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
  have _ : ∀ _ : ι, SigmaFinite ((volume : Measure (EuclideanSpace ℝ (Fin D))).withDensity w₀) :=
    fun _ ↦ by rw [← TauCeti.Probability.stdGaussian_eq_withDensity]; infer_instance
  rw [show Measure.pi (fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))) =
      (Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))).withDensity
        fun q ↦ ∏ ℓ : ι, w₀ (q ℓ) by
    simp_rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact TauCeti.pi_withDensity _ fun _ ↦ by fun_prop]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [w₀]; rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity]; congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    Fintype.card_fin, show ((2 * Real.pi) ^ (-(D : ℝ) / 2)) ^ Fintype.card ι =
      (2 * Real.pi) ^ (-((D * Fintype.card ι : ℝ) / 2)) from by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring,
    ← Finset.sum_div, Finset.sum_neg_distrib]

/-- Lebesgue integration against `gammaMeasure ω₀ 1` in terms of `Ioi 0` density. -/
theorem lintegral_gammaMeasure_one_eq {ω₀ : ℝ} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ lam, g lam ∂gammaMeasure ω₀ 1 = ∫⁻ lam in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((Real.Gamma ω₀)⁻¹ * lam ^ (ω₀ - 1) * Real.exp (-lam)) * g lam := by
  have hae : ∀ᵐ lam ∂gammaMeasure ω₀ 1, lam ∈ Set.Ioi (0 : ℝ) :=
    TauCeti.Probability.ae_pos_gammaMeasure ω₀ 1
  rw [← Measure.restrict_eq_self_of_ae_mem hae,
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg]
  exact setLIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ by
    dsimp only [Pi.mul_apply]
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg (mem_Ioi.mp hlam).le, Real.one_rpow, one_div,
      one_mul]

/-- Reduced Schwinger-Gaussian integrand kernel `K(λ, y)` after the rescaling `t = λ / V`. -/
noncomputable def schwingerReducedKernel {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι] {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    (f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞) (lam : ℝ)
    (y : Fin (Fintype.card E - 1) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e)) /
      (schurPolyV M p m (simplexParam hE y)) ^
        ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2) *
      Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2)) *
      (lam / schurPolyV M p m (simplexParam hE y)) ^
        ((D * Fintype.card ι : ℝ) / 2) * Real.exp lam) *
    ∫⁻ k : ι → EuclideanSpace ℝ (Fin D), f k * ENNReal.ofReal (Real.exp
      (-(lam / schurPolyV M p m (simplexParam hE y) *
        ∑ e : E, simplexParam hE y e * propagator M p m e k)))

/-- Unfolding characterization of `schwingerReducedKernel`. -/
theorem schwingerReducedKernel_def {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι] {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    (f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞) (lam : ℝ)
    (y : Fin (Fintype.card E - 1) → ℝ) :
    schwingerReducedKernel hE M p m ν f lam y =
      ENNReal.ofReal ((∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e)) /
          (schurPolyV M p m (simplexParam hE y)) ^
            ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2) *
          Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2)) *
          (lam / schurPolyV M p m (simplexParam hE y)) ^
            ((D * Fintype.card ι : ℝ) / 2) * Real.exp lam) *
        ∫⁻ k : ι → EuclideanSpace ℝ (Fin D), f k * ENNReal.ofReal (Real.exp
          (-(lam / schurPolyV M p m (simplexParam hE y) *
            ∑ e : E, simplexParam hE y e * propagator M p m e k))) := by
  rw [schwingerReducedKernel]

/-- Joint measurability of `schwingerReducedKernel` in `(λ, y)`. -/
theorem measurable_schwingerReducedKernel {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι] {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (schwingerReducedKernel hE M p m ν f)) := by
  have hx := measurable_simplexParam hE; have hV := (measurable_schurPolyV M p m).comp hx
  change Measurable fun q : ℝ × (Fin (Fintype.card E - 1) → ℝ) ↦
    schwingerReducedKernel hE M p m ν f q.1 q.2
  simp_rw [schwingerReducedKernel_def]
  have h1 : Measurable fun y : Fin (Fintype.card E - 1) → ℝ ↦
      ∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e) :=
    Finset.measurable_prod Finset.univ fun e _ ↦
      (((measurable_pi_apply e).comp hx).pow_const _).div_const _
  refine (Measurable.ennreal_ofReal (((((h1.comp measurable_snd).div
      ((hV.comp measurable_snd).pow_const _)).mul measurable_const).mul
      ((measurable_fst.div (hV.comp measurable_snd)).pow_const _)).mul measurable_fst.exp)).mul
    (Measurable.lintegral_prod_right (ν := Measure.pi fun _ ↦ volume)
      (f := fun (q : ℝ × (Fin (Fintype.card E - 1) → ℝ)) (k : ι → EuclideanSpace ℝ (Fin D)) ↦
        f k * ENNReal.ofReal (Real.exp (-(q.1 / schurPolyV M p m (simplexParam hE q.2) *
          ∑ e : E, simplexParam hE q.2 e * propagator M p m e k)))) ?_)
  exact (hf.comp measurable_snd).mul (Measurable.ennreal_ofReal (Measurable.exp (Measurable.neg
    (((measurable_fst.comp measurable_fst).div (hV.comp (measurable_snd.comp measurable_fst))).mul
      (Finset.measurable_sum Finset.univ fun e _ ↦
        (((measurable_pi_apply e).comp hx).comp (measurable_snd.comp measurable_fst)).mul
          ((measurable_propagator M p m e).comp measurable_snd))))))

/-- Slice measurability of `schwingerReducedKernel` in `y` for fixed `λ`. -/
theorem measurable_schwingerReducedKernel_y {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι] {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f) (lam : ℝ) :
    Measurable (schwingerReducedKernel hE M p m ν f lam) := by
  have h1 := (measurable_schwingerReducedKernel hE M p m ν hf).comp
    ((measurable_const (a := lam)).prodMk measurable_id)
  have h2 : (Function.uncurry (schwingerReducedKernel hE M p m ν f) ∘
      fun y : Fin (Fintype.card E - 1) → ℝ ↦ (lam, id y)) =
      schwingerReducedKernel hE M p m ν f lam := funext fun _ ↦ rfl
  rwa [h2] at h1

private lemma schwingerReducedKernel_factor_eq {D : ℕ} (Lcard : ℕ)
    {P V detL sν lam : ℝ} (hlam : 0 < lam) (hV : 0 < V) (hdet : 0 < detL) :
    (P / V ^ (sν - (D * Lcard : ℝ) / 2) * Real.pi ^ (-((D * Lcard : ℝ) / 2)) *
        (lam / V) ^ ((D * Lcard : ℝ) / 2) * Real.exp lam) *
      ((V / (2 * lam)) ^ ((D * Lcard : ℝ) / 2) * detL ^ (-((D : ℝ) / 2)) * Real.exp (-lam)) =
    (P / (detL ^ ((D : ℝ) / 2) * V ^ (sν - (D * Lcard : ℝ) / 2))) *
      (2 * Real.pi) ^ (-((D * Lcard : ℝ) / 2)) := by
  have hlam_pow : (lam / V) ^ ((D * Lcard : ℝ) / 2) *
      (V / (2 * lam)) ^ ((D * Lcard : ℝ) / 2) = (2 : ℝ) ^ (-((D * Lcard : ℝ) / 2)) := by
    rw [← Real.mul_rpow (div_pos hlam hV).le (div_pos hV (by positivity)).le,
      show (lam / V) * (V / (2 * lam)) = (2 : ℝ)⁻¹ from by field_simp [hlam.ne', hV.ne'],
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  rw [show detL ^ (-((D : ℝ) / 2)) = (detL ^ ((D : ℝ) / 2))⁻¹ from Real.rpow_neg hdet.le _]
  calc _ = P / V ^ (sν - (D * Lcard : ℝ) / 2) * (detL ^ ((D : ℝ) / 2))⁻¹ *
          ((Real.pi ^ (-((D * Lcard : ℝ) / 2)) * ((lam / V) ^ ((D * Lcard : ℝ) / 2) *
            (V / (2 * lam)) ^ ((D * Lcard : ℝ) / 2))) * (Real.exp lam * Real.exp (-lam))) := by
          ring
    _ = _ := by rw [hlam_pow, ← Real.mul_rpow Real.pi_pos.le (by positivity), mul_comm Real.pi 2,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring

/-- Gaussian integral identity for `schwingerReducedKernel` via Cholesky `Q`. -/
theorem schwingerReducedKernel_eq_gaussian {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι] {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ) (Q : Matrix ι ι ℝ)
    {y : Fin (Fintype.card E - 1) → ℝ} (hy : y ∈ openSimplex (Fintype.card E - 1))
    (hL : (schwingerLaplacian M (simplexParam hE y)).PosDef)
    (hQ : schwingerLaplacian M (simplexParam hE y) = Q * Qᵀ)
    (hV : 0 < schurPolyV M p m (simplexParam hE y))
    (hν : ∀ e, 0 < ν e) {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f)
    {lam : ℝ} (hlam : 0 < lam) :
    schwingerReducedKernel hE M p m ν f lam y =
      ENNReal.ofReal ((∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e)) /
          ((schwingerLaplacian M (simplexParam hE y)).det ^ ((D : ℝ) / 2) *
            schurPolyV M p m (simplexParam hE y) ^
              ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2))) *
        ∫⁻ q : ι → EuclideanSpace ℝ (Fin D),
          ENNReal.ofReal ((2 * Real.pi) ^ (-((D * Fintype.card ι : ℝ) / 2)) *
              Real.exp (-(∑ ℓ : ι, ‖q ℓ‖ ^ 2) / 2)) *
            f (loopMomentumFromGaussian M p m (simplexParam hE y) Q lam q) := by
  have hcov := lintegral_loopMomentumFromGaussian_eq M p m (simplexParam hE y) hL hQ hlam hV hf
  rw [schwingerReducedKernel_def]; change _ * (∫⁻ k, _) = _
  have hP_nn : 0 ≤ ∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e) :=
    Finset.prod_nonneg fun e _ ↦ div_nonneg (Real.rpow_nonneg
      (simplexParam_pos_of_mem hE hy e).le _) (Real.Gamma_pos_of_pos (hν e)).le
  have hA_nn : 0 ≤ (∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e)) /
      schurPolyV M p m (simplexParam hE y) ^ ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2) *
      Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2)) *
      (lam / schurPolyV M p m (simplexParam hE y)) ^ ((D * Fintype.card ι : ℝ) / 2) *
        Real.exp lam := by have := hV.le; have := (div_pos hlam hV).le; positivity
  have hC_nn : 0 ≤ (∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e)) /
      ((schwingerLaplacian M (simplexParam hE y)).det ^ ((D : ℝ) / 2) *
        schurPolyV M p m (simplexParam hE y) ^ ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2)) :=
    div_nonneg hP_nn (mul_nonneg (Real.rpow_nonneg hL.det_pos.le _) (Real.rpow_nonneg hV.le _))
  have hq_meas : Measurable fun q : ι → EuclideanSpace ℝ (Fin D) ↦
      f (loopMomentumFromGaussian M p m (simplexParam hE y) Q lam q) *
        ENNReal.ofReal (Real.exp (-(∑ ℓ : ι, ‖q ℓ‖ ^ 2) / 2)) :=
    (hf.comp (continuous_iff_continuousAt.mpr fun q ↦
      (hasFDerivAt_loopMomentumFromGaussian M p m _ Q lam q).continuousAt).measurable).mul
      (by fun_prop)
  have hpi : (∫⁻ q : ι → EuclideanSpace ℝ (Fin D),
      ENNReal.ofReal ((2 * Real.pi) ^ (-((D * Fintype.card ι : ℝ) / 2)) *
        Real.exp (-(∑ ℓ : ι, ‖q ℓ‖ ^ 2) / 2)) *
        f (loopMomentumFromGaussian M p m (simplexParam hE y) Q lam q)) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-((D * Fintype.card ι : ℝ) / 2))) *
        ∫⁻ q : ι → EuclideanSpace ℝ (Fin D),
          f (loopMomentumFromGaussian M p m (simplexParam hE y) Q lam q) *
            ENNReal.ofReal (Real.exp (-(∑ ℓ : ι, ‖q ℓ‖ ^ 2) / 2)) := by
    rw [← lintegral_const_mul _ hq_meas]
    exact lintegral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
      dsimp only; rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]; ring)
  rw [hcov, ← mul_assoc, ← ENNReal.ofReal_mul hA_nn, hpi, ← mul_assoc (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul hC_nn]
  exact congrArg₂ (· * ·) (congrArg ENNReal.ofReal
    (schwingerReducedKernel_factor_eq (Fintype.card ι) hlam hV hL.det_pos)) rfl

/-- Simplex weight density `∏ (x_e^(ν_e - 1)/Γ(ν_e)) / (U^{D/2} V^{ω_0})` on `openSimplex`. -/
noncomputable def simplexWeight {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι] {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    (y : Fin (Fintype.card E - 1) → ℝ) : ℝ :=
  (∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e)) /
    ((schwingerLaplacian M (simplexParam hE y)).det ^ ((D : ℝ) / 2) *
      schurPolyV M p m (simplexParam hE y) ^ ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2))

/-- Unfolding characterization of `simplexWeight`. -/
theorem simplexWeight_def {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι] {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    (y : Fin (Fintype.card E - 1) → ℝ) :
    simplexWeight hE M p m ν y =
      (∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e)) /
        ((schwingerLaplacian M (simplexParam hE y)).det ^ ((D : ℝ) / 2) *
          schurPolyV M p m (simplexParam hE y) ^
            ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2)) := by
  rw [simplexWeight]

/-- Loop momenta constructed from open-simplex coordinate `y`, scale `λ`, and Gaussian `q`. -/
noncomputable def simplexLoopMom {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι] [LinearOrder ι] {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ)
    (y : Fin (Fintype.card E - 1) → ℝ) (lam : ℝ) :
    (ι → EuclideanSpace ℝ (Fin D)) → (ι → EuclideanSpace ℝ (Fin D)) :=
  loopMomentumFromGaussian M p m (simplexParam hE y)
    (choleskyOrOne (schwingerLaplacian M (simplexParam hE y))) lam

/-- Unfolding characterization of `simplexLoopMom`. -/
theorem simplexLoopMom_def {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι] [LinearOrder ι] {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m : E → ℝ)
    (y : Fin (Fintype.card E - 1) → ℝ) (lam : ℝ) :
    simplexLoopMom hE M p m y lam =
      loopMomentumFromGaussian M p m (simplexParam hE y)
        (choleskyOrOne (schwingerLaplacian M (simplexParam hE y))) lam := by
  rw [simplexLoopMom]

/-- Standard-Gaussian expectation form of `schwingerReducedKernel`. -/
theorem schwingerReducedKernel_eq_stdGaussian {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι] [LinearOrder ι] {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    {y : Fin (Fintype.card E - 1) → ℝ} (hy : y ∈ openSimplex (Fintype.card E - 1))
    (hL : (schwingerLaplacian M (simplexParam hE y)).PosDef)
    (hV : 0 < schurPolyV M p m (simplexParam hE y))
    (hν : ∀ e, 0 < ν e) {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f)
    {lam : ℝ} (hlam : 0 < lam) :
    schwingerReducedKernel hE M p m ν f lam y = ENNReal.ofReal (simplexWeight hE M p m ν y) *
      ∫⁻ q : ι → EuclideanSpace ℝ (Fin D), f (simplexLoopMom hE M p m y lam q)
        ∂(Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))) := by
  have hmeas_q : Measurable fun q : ι → EuclideanSpace ℝ (Fin D) ↦
      f (simplexLoopMom hE M p m y lam q) := by
    rw [simplexLoopMom_def]
    exact hf.comp (continuous_iff_continuousAt.mpr fun q ↦
      (hasFDerivAt_loopMomentumFromGaussian M p m _ _ lam q).continuousAt).measurable
  rw [schwingerReducedKernel_eq_gaussian hE M p m ν
      (choleskyOrOne (schwingerLaplacian M (simplexParam hE y))) hy hL
      (choleskyOrOne_mul_transpose_of_posDef hL).symm hV hν hf hlam,
    pi_stdGaussian_eq_withDensity ι D, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      hmeas_q,
    ← simplexWeight_def]
  simp only [simplexLoopMom_def]; rfl

/-- Pre-rescaling Schwinger-simplex integrand kernel in `(k, t, y)`. -/
noncomputable def schwingerSimplexKernel {ι E : Type*} [Fintype ι] [Fintype E]
    {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    (f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞) (k : ι → EuclideanSpace ℝ (Fin D))
    (t : ℝ) (y : Fin (Fintype.card E - 1) → ℝ) : ℝ≥0∞ :=
  f k * ENNReal.ofReal (t ^ ((∑ e : E, ν e) - 1) *
    (∏ e : E, simplexParam hE y e ^ (ν e - 1)) *
    Real.exp (-(t * ∑ e : E, simplexParam hE y e * propagator M p m e k)))

/-- Unfolding characterization of `schwingerSimplexKernel`. -/
theorem schwingerSimplexKernel_def {ι E : Type*} [Fintype ι] [Fintype E]
    {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    (f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞) (k : ι → EuclideanSpace ℝ (Fin D))
    (t : ℝ) (y : Fin (Fintype.card E - 1) → ℝ) :
    schwingerSimplexKernel hE M p m ν f k t y = f k * ENNReal.ofReal (t ^ ((∑ e : E, ν e) - 1) *
      (∏ e : E, simplexParam hE y e ^ (ν e - 1)) *
      Real.exp (-(t * ∑ e : E, simplexParam hE y e * propagator M p m e k))) := by
  rw [schwingerSimplexKernel]

private lemma measurable_schwingerSimplexKernel {ι E : Type*} [Fintype ι] [Fintype E]
    {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun r : ((ι → EuclideanSpace ℝ (Fin D)) × ℝ) ×
        (Fin (Fintype.card E - 1) → ℝ) ↦
      schwingerSimplexKernel hE M p m ν f r.1.1 r.1.2 r.2 := by
  have hx : ∀ e : E, Measurable fun y : Fin (Fintype.card E - 1) → ℝ ↦ simplexParam hE y e :=
    fun e ↦ (measurable_pi_apply e).comp (measurable_simplexParam hE)
  have hk : Measurable fun r : ((ι → EuclideanSpace ℝ (Fin D)) × ℝ) ×
      (Fin (Fintype.card E - 1) → ℝ) ↦ r.1.1 := measurable_fst.comp measurable_fst
  have ht : Measurable fun r : ((ι → EuclideanSpace ℝ (Fin D)) × ℝ) ×
      (Fin (Fintype.card E - 1) → ℝ) ↦ r.1.2 := measurable_snd.comp measurable_fst
  simp_rw [schwingerSimplexKernel_def]
  exact (hf.comp hk).mul (Measurable.ennreal_ofReal (((ht.pow_const _).mul
    (Finset.measurable_prod Finset.univ fun e _ ↦ ((hx e).comp measurable_snd).pow_const _)).mul
    (Measurable.exp (Measurable.neg (ht.mul (Finset.measurable_sum Finset.univ fun e _ ↦
      ((hx e).comp measurable_snd).mul ((measurable_propagator M p m e).comp hk)))))))

/-- Composition measurability of `schwingerSimplexKernel`. -/
theorem measurable_schwingerSimplexKernel_comp {γ ι E : Type*} [Fintype ι] [Fintype E]
    [MeasurableSpace γ] {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f)
    {gk : γ → ι → EuclideanSpace ℝ (Fin D)} {gt : γ → ℝ}
    {gy : γ → Fin (Fintype.card E - 1) → ℝ}
    (hgk : Measurable gk) (hgt : Measurable gt) (hgy : Measurable gy) :
    Measurable fun q : γ ↦ schwingerSimplexKernel hE M p m ν f (gk q) (gt q) (gy q) :=
  (measurable_schwingerSimplexKernel hE M p m ν hf).comp ((hgk.prodMk hgt).prodMk hgy)

/-- Fubini/Schwinger reduction of `feynmanIntegralENNReal` to `(y, t, k)`. -/
theorem feynmanIntegralENNReal_eq_k_simplex {ι E : Type*} [Fintype ι] [Fintype E]
    {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ)
    (hD : ∀ᵐ k ∂(Measure.pi fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin D)))),
      ∀ e : E, 0 < propagator M p m e k)
    (hν : ∀ e, 0 < ν e) {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f) :
    feynmanIntegralENNReal D M p m ν f =
      ENNReal.ofReal (Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2)) *
          ∏ e : E, (Real.Gamma (ν e))⁻¹) *
        ∫⁻ y in openSimplex (Fintype.card E - 1), ∫⁻ t in Set.Ioi (0 : ℝ),
          ∫⁻ k : ι → EuclideanSpace ℝ (Fin D), schwingerSimplexKernel hE M p m ν f k t y := by
  let n : ℕ := Fintype.card E - 1
  let eE : E ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hE).symm
  let Φ := schwingerSimplexKernel hE M p m ν f
  let Ψ := schwingerSimplexKernel hE M p m ν (fun _ ↦ 1)
  have h1m : Measurable (fun _ : ι → EuclideanSpace ℝ (Fin D) ↦ (1 : ℝ≥0∞)) := measurable_const
  have h_inner : ∀ (k : ι → EuclideanSpace ℝ (Fin D)),
      (∀ e : E, 0 < propagator M p m e k) →
      f k * ENNReal.ofReal (feynmanIntegrand M p m ν k) =
        ENNReal.ofReal (∏ e : E, (Real.Gamma (ν e))⁻¹) *
          ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ y in openSimplex n, Φ k t y := fun k hk ↦ by
    rw [feynmanIntegrand_apply, prod_propagator_rpow_inv_eq_lintegral M p m ν k hk hν,
      ← ENNReal.ofReal_prod_of_nonneg fun e _ ↦ inv_nonneg.mpr (Real.Gamma_pos_of_pos (hν e)).le]
    have hsymm : ∀ (x' : Fin (n + 1) → ℝ) (e : E),
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) eE).symm x' e = x' (eE e) :=
      fun _ _ ↦ rfl
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) eE).symm ⁻¹'
          Set.univ.pi (fun _ : E ↦ Set.Ioi (0 : ℝ)) =
        Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Ioi (0 : ℝ)) := by
      ext x'; simp only [mem_preimage, mem_univ_pi, hsymm]
      exact ⟨fun h j ↦ by simpa only [eE.apply_symm_apply] using h (eE.symm j), fun h e ↦ h _⟩
    have htrans : (∫⁻ x' in Set.univ.pi (fun _ : E ↦ Set.Ioi (0 : ℝ)), ∏ e : E, ENNReal.ofReal
          (x' e ^ (ν e - 1) * Real.exp (-(x' e * propagator M p m e k)))) =
        ∫⁻ x' in Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Ioi (0 : ℝ)),
          ∏ j : Fin (n + 1), ENNReal.ofReal (x' j ^ (ν (eE.symm j) - 1) *
            Real.exp (-(x' j * propagator M p m (eE.symm j) k))) := by
      rw [← (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) eE
          ).symm.setLIntegral_comp_preimage_emb
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) eE).symm.measurableEmbedding, hpre]
      exact setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun x' _ ↦
        Fintype.prod_equiv eE _ _ fun e ↦ by rw [hsymm, eE.symm_apply_apply]
    rw [htrans, lintegral_Ioi_pi_schwinger_kernel_eq_simplex n,
      show (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ y in openSimplex n, ENNReal.ofReal
          (t ^ ((∑ j : Fin (n + 1), ν (eE.symm j)) - 1) *
            (∏ j : Fin (n + 1), simplexLift y j ^ (ν (eE.symm j) - 1)) *
            Real.exp (-(t * ∑ j : Fin (n + 1),
              simplexLift y j * propagator M p m (eE.symm j) k)))) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ y in openSimplex n, Ψ k t y from
      setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        setLIntegral_congr_fun (measurableSet_openSimplex n) fun y _ ↦ by
          dsimp only [Ψ]; rw [schwingerSimplexKernel_def, one_mul]; simp_rw [simplexParam_apply]
          rw [Fintype.sum_equiv eE.symm _ ν fun _ ↦ rfl, Fintype.prod_equiv eE.symm _
            (fun e ↦ simplexLift y (eE e) ^ (ν e - 1)) fun j ↦ by simp, Fintype.sum_equiv
            eE.symm _ (fun e ↦ simplexLift y (eE e) * propagator M p m e k) fun j ↦ by simp]]
    have hΨ_ty : Measurable (Function.uncurry fun (t : ℝ) (y : Fin n → ℝ) ↦ Ψ k t y) := by
      rw [(funext fun _ ↦ rfl : (Function.uncurry fun (t : ℝ) (y : Fin n → ℝ) ↦ Ψ k t y) =
        fun q : ℝ × (Fin n → ℝ) ↦ schwingerSimplexKernel hE M p m ν (fun _ ↦ 1) k q.1 q.2)]
      exact measurable_schwingerSimplexKernel_comp hE M p m ν h1m measurable_const measurable_fst
        measurable_snd
    rw [mul_left_comm, ← lintegral_const_mul (f k)
      (Measurable.lintegral_prod_right (ν := volume.restrict (openSimplex n)) hΨ_ty)]
    refine congrArg _ (setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
    have hΨ_y : Measurable fun y : Fin n → ℝ ↦ Ψ k t y :=
      measurable_schwingerSimplexKernel_comp hE M p m ν h1m measurable_const measurable_const
        measurable_id
    rw [← lintegral_const_mul (f k) hΨ_y]
    exact setLIntegral_congr_fun (measurableSet_openSimplex n) fun y _ ↦ by
      dsimp only [Ψ, Φ]; rw [schwingerSimplexKernel_def, schwingerSimplexKernel_def,
        ← mul_assoc, mul_one]
  have hD' : ∀ᵐ k ∂(volume : Measure (ι → EuclideanSpace ℝ (Fin D))),
      ∀ e : E, 0 < propagator M p m e k := by rw [volume_pi]; exact hD
  rw [feynmanIntegralENNReal_def, ← volume_pi,
    lintegral_congr_ae (hD'.mono fun k hk ↦ h_inner k hk)]
  have hΦ_qy : Measurable (Function.uncurry fun (q : (ι → EuclideanSpace ℝ (Fin D)) × ℝ)
      (y : Fin n → ℝ) ↦ Φ q.1 q.2 y) := by
    rw [(funext fun _ ↦ rfl : (Function.uncurry fun (q : (ι → EuclideanSpace ℝ (Fin D)) × ℝ)
        (y : Fin n → ℝ) ↦ Φ q.1 q.2 y) =
      fun r : ((ι → EuclideanSpace ℝ (Fin D)) × ℝ) × (Fin n → ℝ) ↦
        schwingerSimplexKernel hE M p m ν f r.1.1 r.1.2 r.2)]
    exact measurable_schwingerSimplexKernel hE M p m ν hf
  have hΦ_kt : Measurable (Function.uncurry fun (k : ι → EuclideanSpace ℝ (Fin D)) (t : ℝ) ↦
      ∫⁻ y in openSimplex n, Φ k t y) := by
    rw [(funext fun _ ↦ rfl : (Function.uncurry fun (k : ι → EuclideanSpace ℝ (Fin D)) (t : ℝ) ↦
      ∫⁻ y in openSimplex n, Φ k t y) = fun q ↦ ∫⁻ y in openSimplex n, Φ q.1 q.2 y)]
    exact Measurable.lintegral_prod_right (ν := volume.restrict (openSimplex n)) hΦ_qy
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right (ν := volume.restrict (Set.Ioi 0))
    hΦ_kt), ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]; congr 1
  have hkt : (∫⁻ k, ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ y in openSimplex n, Φ k t y) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ k, ∫⁻ y in openSimplex n, Φ k t y :=
    lintegral_lintegral_swap hΦ_kt.aemeasurable
  have hty : (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ k, ∫⁻ y in openSimplex n, Φ k t y) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ y in openSimplex n, ∫⁻ k, Φ k t y :=
    setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ lintegral_lintegral_swap (by
      rw [(funext fun _ ↦ rfl : (Function.uncurry fun k (y : Fin n → ℝ) ↦ Φ k t y) =
        fun r : (ι → EuclideanSpace ℝ (Fin D)) × (Fin n → ℝ) ↦
          schwingerSimplexKernel hE M p m ν f r.1 t r.2)]
      exact measurable_schwingerSimplexKernel_comp hE M p m ν hf measurable_fst measurable_const
        measurable_snd :
      Measurable (Function.uncurry fun k (y : Fin n → ℝ) ↦ Φ k t y)).aemeasurable
  have hΦ_yk : Measurable (Function.uncurry fun (q : ℝ × (Fin n → ℝ))
      (k : ι → EuclideanSpace ℝ (Fin D)) ↦ Φ k q.1 q.2) := by
    rw [(funext fun _ ↦ rfl : (Function.uncurry fun (q : ℝ × (Fin n → ℝ))
        (k : ι → EuclideanSpace ℝ (Fin D)) ↦ Φ k q.1 q.2) =
      fun r : (ℝ × (Fin n → ℝ)) × (ι → EuclideanSpace ℝ (Fin D)) ↦
        schwingerSimplexKernel hE M p m ν f r.2 r.1.1 r.1.2)]
    exact measurable_schwingerSimplexKernel_comp hE M p m ν hf measurable_snd
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
  rw [hkt, hty]
  change (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ y in openSimplex n, ∫⁻ k, Φ k t y) =
    ∫⁻ y in openSimplex n, ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ k, Φ k t y
  exact lintegral_lintegral_swap (Measurable.lintegral_prod_right (ν := volume) hΦ_yk).aemeasurable

private lemma schwinger_t_rescale_factor {d sν lam V cΓ P : ℝ} (hlam : 0 < lam) (hV : 0 < V) :
    (Real.pi ^ (-(d / 2)) * cΓ) * V⁻¹ * ((lam / V) ^ (sν - 1) * P) =
      (lam ^ (sν - d / 2 - 1) * Real.exp (-lam)) *
        ((P * cΓ) / V ^ (sν - d / 2) * Real.pi ^ (-(d / 2)) * (lam / V) ^ (d / 2) *
          Real.exp lam) := by
  have hlam2 : lam ^ (sν - d / 2 - 1) * (lam / V) ^ (d / 2) = lam ^ (sν - 1) * V ^ (-(d / 2)) := by
    rw [Real.div_rpow hlam.le hV.le, div_eq_mul_inv (lam ^ _), Real.rpow_neg hV.le, ← mul_assoc,
      ← Real.rpow_add hlam]; congr 1; congr 1; ring
  have hV2 : V⁻¹ * V ^ (-(sν - 1)) = V ^ (-(sν - d / 2)) * V ^ (-(d / 2)) := by
    rw [← Real.rpow_neg_one V, ← Real.rpow_add hV, ← Real.rpow_add hV]; congr 1; ring
  rw [Real.div_rpow hlam.le hV.le, div_eq_mul_inv (lam ^ _), ← Real.rpow_neg hV.le]
  calc _ = Real.pi ^ (-(d / 2)) * (P * cΓ) * (V⁻¹ * V ^ (-(sν - 1))) * lam ^ (sν - 1) := by ring
    _ = (P * cΓ) / V ^ (sν - d / 2) * Real.pi ^ (-(d / 2)) * (lam ^ (sν - d / 2 - 1) *
          (lam / V) ^ (d / 2)) * (Real.exp (-lam) * Real.exp lam) := by
        rw [hV2, hlam2, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.rpow_neg hV.le,
          div_eq_mul_inv]; ring
    _ = _ := by ring

/-- Pointwise rescaling step `t = λ / V(y)` converting `schwingerSimplexKernel` to
`schwingerReducedKernel`. -/
theorem schwinger_y_lam_step {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ)
    (p : E → EuclideanSpace ℝ (Fin D)) (m ν : E → ℝ) (hν : ∀ e, 0 < ν e)
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f)
    {y : Fin (Fintype.card E - 1) → ℝ} (hy : y ∈ openSimplex (Fintype.card E - 1))
    (hVx : 0 < schurPolyV M p m (simplexParam hE y)) :
    ENNReal.ofReal (Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2)) *
        ∏ e : E, (Real.Gamma (ν e))⁻¹) *
      (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ k : ι → EuclideanSpace ℝ (Fin D),
        schwingerSimplexKernel hE M p m ν f k t y) =
      ∫⁻ lam in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (lam ^ ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2 - 1) *
          Real.exp (-lam)) * schwingerReducedKernel hE M p m ν f lam y := by
  rw [lintegral_Ioi_div_const hVx]
  have hmeas_lk : Measurable (Function.uncurry fun (lam : ℝ) (k : ι → EuclideanSpace ℝ (Fin D)) ↦
      schwingerSimplexKernel hE M p m ν f k (lam / schurPolyV M p m (simplexParam hE y)) y) := by
    rw [(funext fun _ ↦ rfl : (Function.uncurry fun (lam : ℝ)
        (k : ι → EuclideanSpace ℝ (Fin D)) ↦ schwingerSimplexKernel hE M p m ν f k
          (lam / schurPolyV M p m (simplexParam hE y)) y) =
      fun q : ℝ × (ι → EuclideanSpace ℝ (Fin D)) ↦ schwingerSimplexKernel hE M p m ν f q.2
        (q.1 / schurPolyV M p m (simplexParam hE y)) y)]
    exact measurable_schwingerSimplexKernel_comp hE M p m ν hf measurable_snd
      (measurable_fst.div_const _) measurable_const
  have hmeas_lam : Measurable fun lam : ℝ ↦
      ENNReal.ofReal (schurPolyV M p m (simplexParam hE y))⁻¹ *
        ∫⁻ k : ι → EuclideanSpace ℝ (Fin D), schwingerSimplexKernel hE M p m ν f k
          (lam / schurPolyV M p m (simplexParam hE y)) y :=
    measurable_const.mul (Measurable.lintegral_prod_right
      (ν := (volume : Measure (ι → EuclideanSpace ℝ (Fin D)))) hmeas_lk)
  rw [← lintegral_const_mul _ hmeas_lam]
  refine setLIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  have hlam_pos : 0 < lam := mem_Ioi.mp hlam
  have hmeas_k : Measurable fun k : ι → EuclideanSpace ℝ (Fin D) ↦
      f k * ENNReal.ofReal (Real.exp (-(lam / schurPolyV M p m (simplexParam hE y) *
        ∑ e : E, simplexParam hE y e * propagator M p m e k))) :=
    hf.mul (Measurable.ennreal_ofReal (Measurable.exp (Measurable.neg (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun e _ ↦
        measurable_const.mul (measurable_propagator M p m e))))))
  have hpull : (∫⁻ k : ι → EuclideanSpace ℝ (Fin D), schwingerSimplexKernel hE M p m ν f k
        (lam / schurPolyV M p m (simplexParam hE y)) y) =
      ENNReal.ofReal ((lam / schurPolyV M p m (simplexParam hE y)) ^ ((∑ e : E, ν e) - 1) *
          ∏ e : E, simplexParam hE y e ^ (ν e - 1)) *
        ∫⁻ k : ι → EuclideanSpace ℝ (Fin D), f k * ENNReal.ofReal (Real.exp
          (-(lam / schurPolyV M p m (simplexParam hE y) *
            ∑ e : E, simplexParam hE y e * propagator M p m e k))) := by
    rw [← lintegral_const_mul _ hmeas_k]
    exact lintegral_congr_ae (Filter.Eventually.of_forall fun k ↦ by
      dsimp only
      rw [schwingerSimplexKernel_def, ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg
          (div_pos hlam_pos hVx).le _)
        (Finset.prod_nonneg fun e _ ↦ Real.rpow_nonneg (simplexParam_pos_of_mem hE hy e).le _))]
      ring)
  rw [hpull, schwingerReducedKernel_def]
  have h1_nn : 0 ≤ Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2)) * ∏ e : E, (Real.Gamma (ν e))⁻¹ :=
    mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
      (Finset.prod_nonneg fun e _ ↦ inv_nonneg.mpr (Real.Gamma_pos_of_pos (hν e)).le)
  have h3_nn : 0 ≤ lam ^ ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2 - 1) * Real.exp (-lam) :=
    mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (Real.exp_pos _).le
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h1_nn,
    ← ENNReal.ofReal_mul (mul_nonneg h1_nn (inv_nonneg.mpr hVx.le)), ← ENNReal.ofReal_mul h3_nn]
  refine congrArg₂ (· * ·) (congrArg ENNReal.ofReal ?_) rfl
  rw [schwinger_t_rescale_factor hlam_pos hVx, ← Finset.prod_mul_distrib]; simp_rw [div_eq_mul_inv]

end ReducedSchwingerKernels

end Papers.arxiv_2504_09613
