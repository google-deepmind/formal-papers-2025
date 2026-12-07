module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09007.Regularity

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Regularity and Non-Twice-Differentiability of the Asymmetric-Quadratic Location Model

Concrete instantiation of the `C^{1,1}` asymmetric-quadratic location family
`{P_θ : θ ∈ ℝ^1}` with piecewise-quadratic negative log-density `asymQuadPotential a b (z - θ_0)`
(`0 < a < b`), proving that it satisfies `IsRegularIIDModel` while strictly failing
`HasTwiceDiffLikelihood` at every parameter point `θ₀`
(`imreview.tex`, `arXiv:2507.09007v2`, Section 3.3.2, Theorem 3).

## Main declarations

- `Papers.arxiv_2507_09007.asymQuadPotential`,
  `Papers.arxiv_2507_09007.asymQuadNormConst`,
  `Papers.arxiv_2507_09007.asymQuadDensity`,
  `Papers.arxiv_2507_09007.asymQuadMeasure`,
  `Papers.arxiv_2507_09007.asymQuadScore`,
  `Papers.arxiv_2507_09007.asymQuadFisherVal`,
  `Papers.arxiv_2507_09007.asymQuadFisherInfo`
- `Papers.arxiv_2507_09007.isRegularIIDModel_asymQuad`
- `Papers.arxiv_2507_09007.not_hasTwiceDiffLikelihood_asymQuad`

## Source correspondence

Corresponds to `imreview.tex` (`arXiv:2507.09007v2`):
- Section 3.3.2, Theorem 3 (`imreview.tex:509-532`): non-Gaussian `C^{1,1}`
  location family satisfying the first-order regularity conditions (`IsRegularIIDModel`) without
  a second derivative of the log-likelihood (`¬ HasTwiceDiffLikelihood`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Asymmetric-Quadratic Location Model Definitions -/

section AsymQuadDefs

/-- Piecewise-quadratic potential `t ↦ a t^2 / 2` for `t ≥ 0` and `b t^2 / 2` for `t < 0`. -/
def asymQuadPotential (a b t : ℝ) : ℝ :=
  if 0 ≤ t then a * t ^ 2 / 2 else b * t ^ 2 / 2

lemma asymQuadPotential_def (a b t : ℝ) :
    asymQuadPotential a b t = if 0 ≤ t then a * t ^ 2 / 2 else b * t ^ 2 / 2 := by rfl

/-- Normalization constant `√(π / (2a)) + √(π / (2b))` for the asymmetric-quadratic density. -/
def asymQuadNormConst (a b : ℝ) : ℝ :=
  Real.sqrt (Real.pi / (2 * a)) + Real.sqrt (Real.pi / (2 * b))

lemma asymQuadNormConst_def (a b : ℝ) :
    asymQuadNormConst a b = Real.sqrt (Real.pi / (2 * a)) + Real.sqrt (Real.pi / (2 * b)) := by
  rfl

lemma asymQuadNormConst_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < asymQuadNormConst a b := by
  rw [asymQuadNormConst_def]
  exact add_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))

/-- Asymmetric-quadratic location density `p_θ(z) = C⁻¹ exp(-asymQuadPotential a b (z - θ₀))`. -/
def asymQuadDensity (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : ℝ :=
  (asymQuadNormConst a b)⁻¹ * Real.exp (-asymQuadPotential a b (z - θ.ofLp 0))

lemma asymQuadDensity_def (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    asymQuadDensity a b θ z =
      (asymQuadNormConst a b)⁻¹ * Real.exp (-asymQuadPotential a b (z - θ.ofLp 0)) := by rfl

lemma asymQuadDensity_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (θ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : 0 < asymQuadDensity a b θ z := by
  rw [asymQuadDensity_def]
  exact mul_pos (inv_pos.mpr (asymQuadNormConst_pos ha hb)) (Real.exp_pos _)

/-- Asymmetric-quadratic location probability measure `P_θ` on `ℝ` wrt `volume`. -/
def asymQuadMeasure (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) : Measure ℝ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (asymQuadDensity a b θ z)

lemma asymQuadMeasure_def (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    asymQuadMeasure a b θ =
      volume.withDensity fun z ↦ ENNReal.ofReal (asymQuadDensity a b θ z) := by rfl

/-- Score vector `∂_θ log p_θ(z)` of the asymmetric-quadratic location family in `ℝ^1`. -/
def asymQuadScore (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ if θ.ofLp 0 ≤ z then a * (z - θ.ofLp 0) else b * (z - θ.ofLp 0)

lemma asymQuadScore_def (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    asymQuadScore a b θ z =
      WithLp.toLp 2 fun _ ↦ if θ.ofLp 0 ≤ z then a * (z - θ.ofLp 0) else b * (z - θ.ofLp 0) := by
  rfl

@[simp]
lemma asymQuadScore_apply (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) (i : Fin 1) :
    (asymQuadScore a b θ z).ofLp i =
      if θ.ofLp 0 ≤ z then a * (z - θ.ofLp 0) else b * (z - θ.ofLp 0) := by rfl

/-- Scalar Fisher information `E_θ[s_θ(Z)^2]` of the asymmetric-quadratic location model. -/
def asymQuadFisherVal (a b : ℝ) : ℝ :=
  (asymQuadNormConst a b)⁻¹ *
    (a * Real.sqrt (Real.pi / (2 * a)) + b * Real.sqrt (Real.pi / (2 * b)))

lemma asymQuadFisherVal_def (a b : ℝ) :
    asymQuadFisherVal a b = (asymQuadNormConst a b)⁻¹ *
      (a * Real.sqrt (Real.pi / (2 * a)) + b * Real.sqrt (Real.pi / (2 * b))) := by rfl

lemma asymQuadFisherVal_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < asymQuadFisherVal a b := by
  rw [asymQuadFisherVal_def]
  have hC := asymQuadNormConst_pos ha hb
  positivity

/-- Constant `1 × 1` Fisher information matrix for the asymmetric-quadratic location model. -/
def asymQuadFisherInfo (a b : ℝ) (_ : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ asymQuadFisherVal a b

lemma asymQuadFisherInfo_def (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    asymQuadFisherInfo a b θ = Matrix.of fun _ _ ↦ asymQuadFisherVal a b := by rfl

@[simp]
lemma asymQuadFisherInfo_apply (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) (i j : Fin 1) :
    asymQuadFisherInfo a b θ i j = asymQuadFisherVal a b := by rfl

end AsymQuadDefs

/-! ### 2. Half-Line Gaussian Integrals and Moment Identities -/

section AsymQuadIntegrals

private lemma ite_nonneg_left {α : Type*} {t : ℝ} {x y : α} (ht : 0 ≤ t) :
    (if 0 ≤ t then x else y) = x :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

private lemma ite_nonneg_right {α : Type*} {t : ℝ} {x y : α} (ht : t < 0) :
    (if 0 ≤ t then x else y) = y :=
  ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim

private lemma fin1_norm_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v.ofLp 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma fin1_inner_eq (u v : EuclideanSpace ℝ (Fin 1)) :
    ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp [RCLike.inner_apply, mul_comm]

private lemma asymQuadPotential_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    0 ≤ asymQuadPotential a b t := by
  rw [asymQuadPotential_def]; split_ifs <;> positivity

private lemma measurable_asymQuadPotential (a b : ℝ) : Measurable (asymQuadPotential a b) := by
  have heq : asymQuadPotential a b = fun t : ℝ ↦ if 0 ≤ t then a * t ^ 2 / 2 else b * t ^ 2 / 2 :=
    funext fun t ↦ asymQuadPotential_def a b t
  rw [heq]
  exact Measurable.ite measurableSet_Ici
    ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2)
    ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2)

private lemma integrable_exp_neg_asymQuadPotential {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable fun t : ℝ ↦ Real.exp (-asymQuadPotential a b t) := by
  have hle : ∀ t : ℝ, Real.exp (-asymQuadPotential a b t) ≤
      Real.exp (-(min a b / 2) * t ^ 2) := fun t ↦ by
    refine Real.exp_le_exp.mpr ?_
    rw [asymQuadPotential_def]
    split_ifs
    · nlinarith [min_le_left a b, sq_nonneg t]
    · nlinarith [min_le_right a b, sq_nonneg t]
  refine Integrable.mono' (integrable_exp_neg_mul_sq (by positivity : 0 < min a b / 2)) ?_
    (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle t)
  exact (Real.continuous_exp.measurable.comp
    (measurable_asymQuadPotential a b).neg).aestronglyMeasurable

private lemma measurable_asymQuadDensity (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    Measurable (asymQuadDensity a b θ) := by
  have heq : asymQuadDensity a b θ = fun z : ℝ ↦
      (asymQuadNormConst a b)⁻¹ * Real.exp (-asymQuadPotential a b (z - θ.ofLp 0)) :=
    funext fun z ↦ asymQuadDensity_def a b θ z
  rw [heq]
  exact measurable_const.mul
    (Real.continuous_exp.measurable.comp ((measurable_asymQuadPotential a b).comp
      (measurable_id.sub_const _)).neg)

private lemma integrableOn_Ioi_pow_mul_exp_neg_half {c : ℝ} (hc : 0 < c) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-(c * t ^ 2 / 2))) (Ioi 0) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [show (0 : ℝ) ≤ k by positivity]
  refine (integrableOn_rpow_mul_exp_neg_mul_sq (half_pos hc) hk).congr_fun
    (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast t k, show -(c / 2) * t ^ 2 = -(c * t ^ 2 / 2) from by ring]

private lemma integrable_and_integral_split {f : ℝ → ℝ}
    (hf_pos : IntegrableOn f (Ioi 0)) (hf_neg : IntegrableOn (fun t ↦ f (-t)) (Ioi 0)) :
    Integrable f ∧ ∫ t : ℝ, f t = (∫ t in Ioi (0 : ℝ), f (-t)) + ∫ t in Ioi (0 : ℝ), f t := by
  have hIio : IntegrableOn f (Iio 0) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa only [Function.comp_def, neg_preimage, neg_Iio, neg_zero] using hf_neg
  have hf : Integrable f := by
    rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    exact ⟨hIio, hf_pos⟩
  refine ⟨hf, ?_⟩
  rw [← integral_add_compl measurableSet_Ioi hf, compl_Ioi, ← integral_comp_neg_Ioi 0 f, neg_zero,
    add_comm]

private lemma integral_Ioi_exp_neg_half {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(c * t ^ 2 / 2)) = Real.sqrt (Real.pi / (2 * c)) := by
  have h := integral_gaussian_Ioi (c / 2)
  have heq : (fun t : ℝ ↦ Real.exp (-(c * t ^ 2 / 2))) = fun t ↦ Real.exp (-(c / 2) * t ^ 2) := by
    ext t; congr 1; ring
  rw [heq, h]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

private lemma integral_Ioi_mul_exp_neg_half {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), c * t * Real.exp (-(c * t ^ 2 / 2)) = 1 := by
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-(c * t ^ 2 / 2))
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (c * t * Real.exp (-(c * t ^ 2 / 2))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(c * x ^ 2 / 2)) (-c * t) t :=
      ((((hasDerivAt_pow 2 t).const_mul c).div_const 2).neg).congr_deriv (by ring)
    exact (h1.exp.neg).congr_deriv (by ring)
  have hint : IntegrableOn (fun t : ℝ ↦ c * t * Real.exp (-(c * t ^ 2 / 2))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_pow_mul_exp_neg_half hc 1).const_mul c)
      (fun t _ ↦ by ring) measurableSet_Ioi
  have htop : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(c / 2) * t ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (by linarith))
    have hF : F = fun t ↦ -Real.exp (-(c / 2) * t ^ 2) := by
      ext t; dsimp [F]; congr 2; ring
    rw [hF, show (0 : ℝ) = -0 from neg_zero.symm]
    exact hexp.neg
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  dsimp [F] at hres
  simpa using hres

private lemma integral_Ioi_sq_mul_exp_neg_half {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), (c * t) ^ 2 * Real.exp (-(c * t ^ 2 / 2)) =
      c * Real.sqrt (Real.pi / (2 * c)) := by
  let F : ℝ → ℝ := fun t ↦ -(c * t) * Real.exp (-(c * t ^ 2 / 2))
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F
      (-c * Real.exp (-(c * t ^ 2 / 2)) + (c * t) ^ 2 * Real.exp (-(c * t ^ 2 / 2))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ -(c * x)) (-c) t := by
      rw [show (fun x : ℝ ↦ -(c * x)) = fun x ↦ (-c) * x from by ext x; ring]
      simpa using (hasDerivAt_id t).const_mul (-c)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(c * x ^ 2 / 2)))
        (-(c * t) * Real.exp (-(c * t ^ 2 / 2))) t := by
      have hp : HasDerivAt (fun x : ℝ ↦ -(c * x ^ 2 / 2)) (-c * t) t :=
        ((((hasDerivAt_pow 2 t).const_mul c).div_const 2).neg).congr_deriv (by ring)
      exact hp.exp.congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hint1 : IntegrableOn (fun t : ℝ ↦ -c * Real.exp (-(c * t ^ 2 / 2))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_pow_mul_exp_neg_half hc 0).const_mul (-c))
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hint2 : IntegrableOn (fun t : ℝ ↦ (c * t) ^ 2 * Real.exp (-(c * t ^ 2 / 2))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_pow_mul_exp_neg_half hc 2).const_mul (c ^ 2))
      (fun t _ ↦ by ring) measurableSet_Ioi
  have htop : Tendsto F atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (1 : ℝ) * Real.exp (-(c / 2) * t ^ 2)) atTop (𝓝 0) :=
      (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (half_pos hc) 1).tendsto_zero_of_tendsto
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
    have hlim2 : Tendsto (fun t : ℝ ↦ (-c) * (t ^ (1 : ℝ) * Real.exp (-(c / 2) * t ^ 2)))
        atTop (𝓝 0) := by simpa using hlim.const_mul (-c)
    refine hlim2.congr' (Eventually.of_forall fun t ↦ ?_)
    dsimp [F]
    rw [Real.rpow_one, show -(c / 2) * t ^ 2 = -(c * t ^ 2 / 2) from by ring]
    ring
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.add hint2) htop
  dsimp [F] at hres
  simp only [mul_zero, neg_zero, zero_mul, sub_zero] at hres
  rw [integral_add hint1 hint2, integral_const_mul, integral_Ioi_exp_neg_half hc] at hres
  linarith

private lemma integral_with_asymQuadDensity_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → E) :
    ∫ t : ℝ, g t ∂(asymQuadMeasure a b 0) = ∫ t : ℝ, asymQuadDensity a b 0 t • g t := by
  have hm0 : Measurable fun t : ℝ ↦ ENNReal.ofReal (asymQuadDensity a b 0 t) :=
    (measurable_asymQuadDensity a b 0).ennreal_ofReal
  have hlt0 : ∀ᵐ t ∂(volume : Measure ℝ),
      ENNReal.ofReal (asymQuadDensity a b 0 t) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [asymQuadMeasure_def, integral_withDensity_eq_integral_toReal_smul hm0 hlt0]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (asymQuadDensity_pos ha hb 0 t).le]

private lemma integrable_with_asymQuadDensity_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {g : ℝ → E} :
    Integrable g (asymQuadMeasure a b 0) ↔
      Integrable (fun t : ℝ ↦ asymQuadDensity a b 0 t • g t) := by
  have hm0 : Measurable fun t : ℝ ↦ ENNReal.ofReal (asymQuadDensity a b 0 t) :=
    (measurable_asymQuadDensity a b 0).ennreal_ofReal
  have hlt0 : ∀ᵐ t ∂(volume : Measure ℝ),
      ENNReal.ofReal (asymQuadDensity a b 0 t) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [asymQuadMeasure_def, integrable_withDensity_iff_integrable_smul' hm0 hlt0]
  refine integrable_congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (asymQuadDensity_pos ha hb 0 t).le]

private lemma asymQuad_zero_integral_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g gpos gneg : ℝ → ℝ)
    (hpos : EqOn (fun t ↦ asymQuadDensity a b 0 t * g t) gpos (Ioi 0))
    (hneg : EqOn (fun t ↦ asymQuadDensity a b 0 (-t) * g (-t)) gneg (Ioi 0))
    (hip : IntegrableOn gpos (Ioi 0)) (hin : IntegrableOn gneg (Ioi 0)) :
    Integrable g (asymQuadMeasure a b 0) ∧
      ∫ t : ℝ, g t ∂(asymQuadMeasure a b 0) =
        (∫ t in Ioi (0 : ℝ), gneg t) + ∫ t in Ioi (0 : ℝ), gpos t := by
  let f : ℝ → ℝ := fun t ↦ asymQuadDensity a b 0 t * g t
  have hf_pos : IntegrableOn f (Ioi 0) :=
    hip.congr_fun (fun t ht ↦ (hpos ht).symm) measurableSet_Ioi
  have hf_neg : IntegrableOn (fun t ↦ f (-t)) (Ioi 0) :=
    hin.congr_fun (fun t ht ↦ (hneg ht).symm) measurableSet_Ioi
  obtain ⟨hf_int, hsplit⟩ := integrable_and_integral_split hf_pos hf_neg
  refine ⟨(integrable_with_asymQuadDensity_zero ha hb).mpr hf_int, ?_⟩
  rw [integral_with_asymQuadDensity_zero ha hb]
  change ∫ t : ℝ, f t = _
  rw [hsplit, setIntegral_congr_fun measurableSet_Ioi hneg,
    setIntegral_congr_fun measurableSet_Ioi hpos]

private lemma integral_asymQuadDensity_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t : ℝ, asymQuadDensity a b 0 t = 1 := by
  let C : ℝ := asymQuadNormConst a b
  have hC_pos : 0 < C := asymQuadNormConst_pos ha hb
  have hpos : EqOn (asymQuadDensity a b 0)
      (fun t ↦ C⁻¹ * Real.exp (-(a * t ^ 2 / 2))) (Ioi 0) := fun t ht ↦ by
    rw [asymQuadDensity_def, PiLp.zero_apply, sub_zero, asymQuadPotential_def,
      ite_nonneg_left (mem_Ioi.mp ht).le]
  have hneg : EqOn (fun t ↦ asymQuadDensity a b 0 (-t))
      (fun t ↦ C⁻¹ * Real.exp (-(b * t ^ 2 / 2))) (Ioi 0) := fun t ht ↦ by
    dsimp only
    rw [asymQuadDensity_def, PiLp.zero_apply, sub_zero, asymQuadPotential_def,
      ite_nonneg_right (neg_lt_zero.mpr (mem_Ioi.mp ht)), neg_sq]
  have hip : IntegrableOn (fun t ↦ C⁻¹ * Real.exp (-(a * t ^ 2 / 2))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_pow_mul_exp_neg_half ha 0).const_mul C⁻¹)
      (fun t _ ↦ by ring) measurableSet_Ioi
  have hin : IntegrableOn (fun t ↦ C⁻¹ * Real.exp (-(b * t ^ 2 / 2))) (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_pow_mul_exp_neg_half hb 0).const_mul C⁻¹)
      (fun t _ ↦ by ring) measurableSet_Ioi
  obtain ⟨_, hsplit⟩ := integrable_and_integral_split
    (hip.congr_fun (fun t ht ↦ (hpos ht).symm) measurableSet_Ioi)
    (hin.congr_fun (fun t ht ↦ (hneg ht).symm) measurableSet_Ioi)
  rw [hsplit, setIntegral_congr_fun measurableSet_Ioi hneg,
    setIntegral_congr_fun measurableSet_Ioi hpos, integral_const_mul, integral_const_mul,
    integral_Ioi_exp_neg_half hb, integral_Ioi_exp_neg_half ha, ← mul_add,
    add_comm (Real.sqrt (Real.pi / (2 * b)))]
  exact inv_mul_cancel₀ hC_pos.ne'

private lemma isProb_asymQuadMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (θ : EuclideanSpace ℝ (Fin 1)) : IsProbabilityMeasure (asymQuadMeasure a b θ) := by
  refine ⟨?_⟩
  rw [asymQuadMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hshift : ∫⁻ z : ℝ, ENNReal.ofReal (asymQuadDensity a b θ z) =
      ∫⁻ t : ℝ, ENNReal.ofReal (asymQuadDensity a b 0 t) := by
    refine (lintegral_congr fun z ↦ ?_).trans (lintegral_sub_right_eq_self
      (μ := (volume : Measure ℝ)) (fun t ↦ ENNReal.ofReal (asymQuadDensity a b 0 t)) (θ.ofLp 0))
    simp [asymQuadDensity_def]
  have hint : Integrable (asymQuadDensity a b 0) := by
    have heq : asymQuadDensity a b 0 =
        fun t ↦ (asymQuadNormConst a b)⁻¹ * Real.exp (-asymQuadPotential a b t) := by
      ext t; simp [asymQuadDensity_def]
    rw [heq]
    exact (integrable_exp_neg_asymQuadPotential ha hb).const_mul _
  rw [hshift, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun t ↦ (asymQuadDensity_pos ha hb 0 t).le),
    integral_asymQuadDensity_zero ha hb, ENNReal.ofReal_one]

private lemma integral_sub_asymQuadMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : EuclideanSpace ℝ (Fin 1)) (g : ℝ → E) :
    ∫ z : ℝ, g (z - θ.ofLp 0) ∂(asymQuadMeasure a b θ) =
      ∫ t : ℝ, g t ∂(asymQuadMeasure a b 0) := by
  have hmθ : Measurable fun z : ℝ ↦ ENNReal.ofReal (asymQuadDensity a b θ z) :=
    (measurable_asymQuadDensity a b θ).ennreal_ofReal
  have hm0 : Measurable fun t : ℝ ↦ ENNReal.ofReal (asymQuadDensity a b 0 t) :=
    (measurable_asymQuadDensity a b 0).ennreal_ofReal
  have hltθ : ∀ᵐ z ∂(volume : Measure ℝ),
      ENNReal.ofReal (asymQuadDensity a b θ z) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hlt0 : ∀ᵐ t ∂(volume : Measure ℝ),
      ENNReal.ofReal (asymQuadDensity a b 0 t) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [asymQuadMeasure_def, asymQuadMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hmθ hltθ,
    integral_withDensity_eq_integral_toReal_smul hm0 hlt0]
  have htoRealθ (z : ℝ) : (ENNReal.ofReal (asymQuadDensity a b θ z)).toReal =
      asymQuadDensity a b 0 (z - θ.ofLp 0) := by
    rw [ENNReal.toReal_ofReal (asymQuadDensity_pos ha hb θ z).le, asymQuadDensity_def,
      asymQuadDensity_def, PiLp.zero_apply, sub_zero]
  have htoReal0 (t : ℝ) : (ENNReal.ofReal (asymQuadDensity a b 0 t)).toReal =
      asymQuadDensity a b 0 t :=
    ENNReal.toReal_ofReal (asymQuadDensity_pos ha hb 0 t).le
  simp_rw [htoRealθ, htoReal0]
  exact integral_sub_right_eq_self (fun t ↦ asymQuadDensity a b 0 t • g t) (θ.ofLp 0)

private lemma integrable_sub_asymQuadMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : EuclideanSpace ℝ (Fin 1)) (g : ℝ → E)
    (hg : Integrable g (asymQuadMeasure a b 0)) :
    Integrable (fun z : ℝ ↦ g (z - θ.ofLp 0)) (asymQuadMeasure a b θ) := by
  have hmθ : Measurable fun z : ℝ ↦ ENNReal.ofReal (asymQuadDensity a b θ z) :=
    (measurable_asymQuadDensity a b θ).ennreal_ofReal
  have hltθ : ∀ᵐ z ∂(volume : Measure ℝ),
      ENNReal.ofReal (asymQuadDensity a b θ z) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [asymQuadMeasure_def, integrable_withDensity_iff_integrable_smul' hmθ hltθ]
  have hg' := (integrable_with_asymQuadDensity_zero ha hb).mp hg
  have htoRealθ (z : ℝ) : (ENNReal.ofReal (asymQuadDensity a b θ z)).toReal =
      asymQuadDensity a b 0 (z - θ.ofLp 0) := by
    rw [ENNReal.toReal_ofReal (asymQuadDensity_pos ha hb θ z).le, asymQuadDensity_def,
      asymQuadDensity_def, PiLp.zero_apply, sub_zero]
  simp_rw [htoRealθ]
  exact hg'.comp_sub_right (θ.ofLp 0)

private lemma integral_score0_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ (asymQuadScore a b 0 t).ofLp 0) (asymQuadMeasure a b 0) ∧
      ∫ t : ℝ, (asymQuadScore a b 0 t).ofLp 0 ∂(asymQuadMeasure a b 0) = 0 := by
  let C : ℝ := asymQuadNormConst a b
  have h := asymQuad_zero_integral_split ha hb (fun t ↦ (asymQuadScore a b 0 t).ofLp 0)
    (fun t ↦ C⁻¹ * (a * t * Real.exp (-(a * t ^ 2 / 2))))
    (fun t ↦ (-C⁻¹) * (b * t * Real.exp (-(b * t ^ 2 / 2))))
    (fun t ht ↦ by
      dsimp only
      rw [asymQuadDensity_def, asymQuadScore_apply, PiLp.zero_apply, sub_zero,
        asymQuadPotential_def, ite_nonneg_left (mem_Ioi.mp ht).le,
        ite_nonneg_left (mem_Ioi.mp ht).le]
      dsimp only [C]; ring)
    (fun t ht ↦ by
      dsimp only
      have hlt : -t < 0 := neg_lt_zero.mpr (mem_Ioi.mp ht)
      rw [asymQuadDensity_def, asymQuadScore_apply, PiLp.zero_apply, sub_zero,
        asymQuadPotential_def, ite_nonneg_right hlt, ite_nonneg_right hlt, neg_sq]
      dsimp only [C]; ring)
    (IntegrableOn.congr_fun
      (((integrableOn_Ioi_pow_mul_exp_neg_half ha 1).const_mul a).const_mul C⁻¹)
      (fun t _ ↦ by ring) measurableSet_Ioi)
    (IntegrableOn.congr_fun
      (((integrableOn_Ioi_pow_mul_exp_neg_half hb 1).const_mul b).const_mul (-C⁻¹))
      (fun t _ ↦ by ring) measurableSet_Ioi)
  refine ⟨h.1, ?_⟩
  rw [h.2, integral_const_mul, integral_const_mul, integral_Ioi_mul_exp_neg_half hb,
    integral_Ioi_mul_exp_neg_half ha]
  ring

private lemma integral_score0_sq_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ ((asymQuadScore a b 0 t).ofLp 0) ^ 2) (asymQuadMeasure a b 0) ∧
      ∫ t : ℝ, ((asymQuadScore a b 0 t).ofLp 0) ^ 2 ∂(asymQuadMeasure a b 0) =
        asymQuadFisherVal a b := by
  let C : ℝ := asymQuadNormConst a b
  have h := asymQuad_zero_integral_split ha hb (fun t ↦ ((asymQuadScore a b 0 t).ofLp 0) ^ 2)
    (fun t ↦ C⁻¹ * ((a * t) ^ 2 * Real.exp (-(a * t ^ 2 / 2))))
    (fun t ↦ C⁻¹ * ((b * t) ^ 2 * Real.exp (-(b * t ^ 2 / 2))))
    (fun t ht ↦ by
      dsimp only
      rw [asymQuadDensity_def, asymQuadScore_apply, PiLp.zero_apply, sub_zero,
        asymQuadPotential_def, ite_nonneg_left (mem_Ioi.mp ht).le,
        ite_nonneg_left (mem_Ioi.mp ht).le]
      dsimp only [C]; ring)
    (fun t ht ↦ by
      dsimp only
      have hlt : -t < 0 := neg_lt_zero.mpr (mem_Ioi.mp ht)
      rw [asymQuadDensity_def, asymQuadScore_apply, PiLp.zero_apply, sub_zero,
        asymQuadPotential_def, ite_nonneg_right hlt, ite_nonneg_right hlt, neg_sq]
      dsimp only [C]; ring)
    (IntegrableOn.congr_fun
      (((integrableOn_Ioi_pow_mul_exp_neg_half ha 2).const_mul (a ^ 2)).const_mul C⁻¹)
      (fun t _ ↦ by ring) measurableSet_Ioi)
    (IntegrableOn.congr_fun
      (((integrableOn_Ioi_pow_mul_exp_neg_half hb 2).const_mul (b ^ 2)).const_mul C⁻¹)
      (fun t _ ↦ by ring) measurableSet_Ioi)
  refine ⟨h.1, ?_⟩
  rw [h.2, integral_const_mul, integral_const_mul, integral_Ioi_sq_mul_exp_neg_half hb,
    integral_Ioi_sq_mul_exp_neg_half ha, ← mul_add, add_comm (b * _), asymQuadFisherVal_def]

private lemma integrable_pow_asymQuadMeasure_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k) (asymQuadMeasure a b 0) := by
  let C : ℝ := asymQuadNormConst a b
  exact (asymQuad_zero_integral_split ha hb (fun t ↦ |t| ^ k)
    (fun t ↦ C⁻¹ * (t ^ k * Real.exp (-(a * t ^ 2 / 2))))
    (fun t ↦ C⁻¹ * (t ^ k * Real.exp (-(b * t ^ 2 / 2))))
    (fun t ht ↦ by
      dsimp only
      rw [asymQuadDensity_def, PiLp.zero_apply, sub_zero, asymQuadPotential_def,
        ite_nonneg_left (mem_Ioi.mp ht).le, abs_of_pos (mem_Ioi.mp ht)]
      dsimp only [C]; ring)
    (fun t ht ↦ by
      dsimp only
      rw [asymQuadDensity_def, PiLp.zero_apply, sub_zero, asymQuadPotential_def,
        ite_nonneg_right (neg_lt_zero.mpr (mem_Ioi.mp ht)), neg_sq, abs_neg,
        abs_of_pos (mem_Ioi.mp ht)]
      dsimp only [C]; ring)
    ((integrableOn_Ioi_pow_mul_exp_neg_half ha k).const_mul C⁻¹)
    ((integrableOn_Ioi_pow_mul_exp_neg_half hb k).const_mul C⁻¹)).1

end AsymQuadIntegrals

/-! ### 3. Pointwise Bounds, Regularity Verification, and Non-Twice-Differentiability -/

section AsymQuadRegularity

private lemma asymQuadPotential_taylor_bounds (a b t₁ t₂ : ℝ) :
    let s₀ : ℝ → ℝ := fun t ↦ if 0 ≤ t then a * t else b * t
    (min a b / 2) * (t₂ - t₁) ^ 2 ≤
        asymQuadPotential a b t₂ - asymQuadPotential a b t₁ - s₀ t₁ * (t₂ - t₁) ∧
      asymQuadPotential a b t₂ - asymQuadPotential a b t₁ - s₀ t₁ * (t₂ - t₁) ≤
        (max a b / 2) * (t₂ - t₁) ^ 2 := by
  intro s₀
  have ha_ge : min a b ≤ a := min_le_left _ _
  have hb_ge : min a b ≤ b := min_le_right _ _
  have ha_le : a ≤ max a b := le_max_left _ _
  have hb_le : b ≤ max a b := le_max_right _ _
  rw [asymQuadPotential_def, asymQuadPotential_def]
  dsimp only [s₀]
  by_cases h1 : 0 ≤ t₁ <;> by_cases h2 : 0 ≤ t₂
  · simp only [h1, h2, ↓reduceIte]
    rw [show a * t₂ ^ 2 / 2 - a * t₁ ^ 2 / 2 - a * t₁ * (t₂ - t₁) = (a / 2) * (t₂ - t₁) ^ 2
      from by ring]
    exact ⟨by nlinarith [sq_nonneg (t₂ - t₁)], by nlinarith [sq_nonneg (t₂ - t₁)]⟩
  · simp only [h1, h2, ↓reduceIte]
    have ht2 : t₂ < 0 := not_le.mp h2
    have hprod : 0 ≤ -t₁ * t₂ := mul_nonneg_of_nonpos_of_nonpos (by linarith) ht2.le
    have hmin : (min a b / 2) * (t₂ - t₁) ^ 2 =
        (min a b / 2) * t₂ ^ 2 + (min a b / 2) * t₁ ^ 2 + min a b * (-t₁ * t₂) := by ring
    have hmax : (max a b / 2) * (t₂ - t₁) ^ 2 =
        (max a b / 2) * t₂ ^ 2 + (max a b / 2) * t₁ ^ 2 + max a b * (-t₁ * t₂) := by ring
    rw [show b * t₂ ^ 2 / 2 - a * t₁ ^ 2 / 2 - a * t₁ * (t₂ - t₁) =
        (b / 2) * t₂ ^ 2 + (a / 2) * t₁ ^ 2 + a * (-t₁ * t₂) from by ring, hmin, hmax]
    exact ⟨by nlinarith [sq_nonneg t₁, sq_nonneg t₂], by nlinarith [sq_nonneg t₁, sq_nonneg t₂]⟩
  · simp only [h1, h2, ↓reduceIte]
    have ht1 : t₁ < 0 := not_le.mp h1
    have hprod : 0 ≤ -t₁ * t₂ := mul_nonneg (by linarith) h2
    have hmin : (min a b / 2) * (t₂ - t₁) ^ 2 =
        (min a b / 2) * t₂ ^ 2 + (min a b / 2) * t₁ ^ 2 + min a b * (-t₁ * t₂) := by ring
    have hmax : (max a b / 2) * (t₂ - t₁) ^ 2 =
        (max a b / 2) * t₂ ^ 2 + (max a b / 2) * t₁ ^ 2 + max a b * (-t₁ * t₂) := by ring
    rw [show a * t₂ ^ 2 / 2 - b * t₁ ^ 2 / 2 - b * t₁ * (t₂ - t₁) =
        (a / 2) * t₂ ^ 2 + (b / 2) * t₁ ^ 2 + b * (-t₁ * t₂) from by ring, hmin, hmax]
    exact ⟨by nlinarith [sq_nonneg t₁, sq_nonneg t₂], by nlinarith [sq_nonneg t₁, sq_nonneg t₂]⟩
  · simp only [h1, h2, ↓reduceIte]
    rw [show b * t₂ ^ 2 / 2 - b * t₁ ^ 2 / 2 - b * t₁ * (t₂ - t₁) = (b / 2) * (t₂ - t₁) ^ 2
      from by ring]
    exact ⟨by nlinarith [sq_nonneg (t₂ - t₁)], by nlinarith [sq_nonneg (t₂ - t₁)]⟩

private lemma log_asymQuadDensity_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (θ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    Real.log (asymQuadDensity a b θ z) =
      Real.log ((asymQuadNormConst a b)⁻¹) - asymQuadPotential a b (z - θ.ofLp 0) := by
  have hC : 0 < (asymQuadNormConst a b)⁻¹ := inv_pos.mpr (asymQuadNormConst_pos ha hb)
  rw [asymQuadDensity_def, Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp,
    ← sub_eq_add_neg]

private lemma log_asymQuadDensity_taylor {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    -(max a b / 2) * ‖θ₂ - θ₁‖ ^ 2 ≤
        Real.log (asymQuadDensity a b θ₂ z) - Real.log (asymQuadDensity a b θ₁ z) -
          ⟪θ₂ - θ₁, asymQuadScore a b θ₁ z⟫ ∧
      Real.log (asymQuadDensity a b θ₂ z) - Real.log (asymQuadDensity a b θ₁ z) -
          ⟪θ₂ - θ₁, asymQuadScore a b θ₁ z⟫ ≤
        -(min a b / 2) * ‖θ₂ - θ₁‖ ^ 2 := by
  have hnorm : ‖θ₂ - θ₁‖ ^ 2 = ((z - θ₂.ofLp 0) - (z - θ₁.ofLp 0)) ^ 2 := by
    rw [fin1_norm_eq_abs, sq_abs, PiLp.sub_apply]; ring
  have hinner : ⟪θ₂ - θ₁, asymQuadScore a b θ₁ z⟫ =
      -((if 0 ≤ z - θ₁.ofLp 0 then a * (z - θ₁.ofLp 0) else b * (z - θ₁.ofLp 0)) *
        ((z - θ₂.ofLp 0) - (z - θ₁.ofLp 0))) := by
    rw [fin1_inner_eq, PiLp.sub_apply, asymQuadScore_apply]
    simp only [sub_nonneg]
    ring
  have hdiff : Real.log (asymQuadDensity a b θ₂ z) - Real.log (asymQuadDensity a b θ₁ z) -
        ⟪θ₂ - θ₁, asymQuadScore a b θ₁ z⟫ =
      -(asymQuadPotential a b (z - θ₂.ofLp 0) - asymQuadPotential a b (z - θ₁.ofLp 0) -
        (if 0 ≤ z - θ₁.ofLp 0 then a * (z - θ₁.ofLp 0) else b * (z - θ₁.ofLp 0)) *
          ((z - θ₂.ofLp 0) - (z - θ₁.ofLp 0))) := by
    rw [log_asymQuadDensity_eq ha hb θ₂ z, log_asymQuadDensity_eq ha hb θ₁ z, hinner]; ring
  obtain ⟨hlb, hub⟩ := asymQuadPotential_taylor_bounds a b (z - θ₁.ofLp 0) (z - θ₂.ofLp 0)
  rw [hdiff, hnorm]
  exact ⟨by linarith, by linarith⟩

private lemma hasFDerivAt_log_asymQuadDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (θ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    HasFDerivAt (fun ϑ ↦ Real.log (asymQuadDensity a b ϑ z))
      (innerSL ℝ (asymQuadScore a b θ z)) θ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let c : ℝ := max a b / 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have ho : (fun h : EuclideanSpace ℝ (Fin 1) ↦ c * ‖h‖ ^ 2) =o[𝓝 0] id := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1))
      (by positivity : 0 < ε / c)] with h hh
    simp only [Metric.mem_ball, dist_zero_right] at hh
    rw [id_eq, Real.norm_of_nonneg (by positivity), sq]
    calc
      c * (‖h‖ * ‖h‖) = (c * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hh.le hc_pos.le).trans_eq (mul_div_cancel₀ ε hc_pos.ne'))
        (norm_nonneg h)
  refine Asymptotics.IsBigO.trans_isLittleO ?_ ho
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ ?_)
  obtain ⟨hlb, hub⟩ := log_asymQuadDensity_taylor ha hb θ (θ + h) z
  rw [add_sub_cancel_left] at hlb hub
  have hmin_nn : 0 ≤ min a b := le_min ha.le hb.le
  have hlb' : -(c * ‖h‖ ^ 2) ≤
      Real.log (asymQuadDensity a b (θ + h) z) - Real.log (asymQuadDensity a b θ z) -
        ⟪h, asymQuadScore a b θ z⟫ := by
    dsimp only [c]; linarith only [hlb]
  have hub' : Real.log (asymQuadDensity a b (θ + h) z) - Real.log (asymQuadDensity a b θ z) -
      ⟪h, asymQuadScore a b θ z⟫ ≤ c * ‖h‖ ^ 2 :=
    hub.trans ((mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (by positivity))
  have hle : |Real.log (asymQuadDensity a b (θ + h) z) - Real.log (asymQuadDensity a b θ z) -
      (innerSL ℝ (asymQuadScore a b θ z)) h| ≤ c * ‖h‖ ^ 2 := by
    rw [innerSL_apply_apply, real_inner_comm]
    exact abs_le.mpr ⟨hlb', hub'⟩
  rw [Real.norm_eq_abs, one_mul, Real.norm_of_nonneg (by positivity)]
  exact hle

private lemma abs_asymQuadPotential_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t₁ t₂ : ℝ) :
    |asymQuadPotential a b t₁ - asymQuadPotential a b t₂| ≤
      max a b * max |t₁| |t₂| * |t₁ - t₂| := by
  have ha_le : a ≤ max a b := le_max_left _ _
  have hb_le : b ≤ max a b := le_max_right _ _
  have hm1 : |t₁| ≤ max |t₁| |t₂| := le_max_left _ _
  have hm2 : |t₂| ≤ max |t₁| |t₂| := le_max_right _ _
  rw [asymQuadPotential_def, asymQuadPotential_def]
  by_cases h1 : 0 ≤ t₁ <;> by_cases h2 : 0 ≤ t₂
  · simp only [h1, h2, ↓reduceIte]
    rw [show a * t₁ ^ 2 / 2 - a * t₂ ^ 2 / 2 = (a / 2) * (t₁ + t₂) * (t₁ - t₂) from by ring,
      abs_mul, abs_mul, abs_of_pos (half_pos ha)]
    have hadd : |t₁ + t₂| ≤ 2 * max |t₁| |t₂| := (abs_add_le t₁ t₂).trans (by linarith)
    calc
      a / 2 * |t₁ + t₂| * |t₁ - t₂|
          ≤ max a b / 2 * (2 * max |t₁| |t₂|) * |t₁ - t₂| := by gcongr
      _ = max a b * max |t₁| |t₂| * |t₁ - t₂| := by ring
  · simp only [h1, h2, ↓reduceIte]
    have ht2 : t₂ < 0 := not_le.mp h2
    have hdiff : |t₁ - t₂| = t₁ - t₂ := abs_of_nonneg (by linarith)
    have h1n : t₁ ^ 2 ≤ max |t₁| |t₂| * |t₁ - t₂| := by
      have ht1 : t₁ ≤ max |t₁| |t₂| := (le_abs_self t₁).trans hm1
      exact (show t₁ ^ 2 = t₁ * t₁ by ring).trans_le
        (mul_le_mul ht1 (by linarith) h1 (by positivity))
    have h2n : t₂ ^ 2 ≤ max |t₁| |t₂| * |t₁ - t₂| := by
      have hmt2 : -t₂ ≤ max |t₁| |t₂| := (abs_of_neg ht2).symm ▸ hm2
      exact (show t₂ ^ 2 = (-t₂) * (-t₂) by ring).trans_le
        (mul_le_mul hmt2 (by linarith) (by linarith) (by positivity))
    have ha1 : a * t₁ ^ 2 ≤ max a b * (max |t₁| |t₂| * |t₁ - t₂|) :=
      mul_le_mul ha_le h1n (sq_nonneg t₁) (by positivity)
    have hb2 : b * t₂ ^ 2 ≤ max a b * (max |t₁| |t₂| * |t₁ - t₂|) :=
      mul_le_mul hb_le h2n (sq_nonneg t₂) (by positivity)
    rw [abs_le]
    constructor <;> linarith only [ha1, hb2, show 0 ≤ a * t₁ ^ 2 by positivity,
      show 0 ≤ b * t₂ ^ 2 by positivity]
  · simp only [h1, h2, ↓reduceIte]
    have ht1 : t₁ < 0 := not_le.mp h1
    have hdiff : |t₁ - t₂| = t₂ - t₁ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have h1n : t₁ ^ 2 ≤ max |t₁| |t₂| * |t₁ - t₂| := by
      have hmt1 : -t₁ ≤ max |t₁| |t₂| := (abs_of_neg ht1).symm ▸ hm1
      exact (show t₁ ^ 2 = (-t₁) * (-t₁) by ring).trans_le
        (mul_le_mul hmt1 (by linarith) (by linarith) (by positivity))
    have h2n : t₂ ^ 2 ≤ max |t₁| |t₂| * |t₁ - t₂| := by
      have ht2 : t₂ ≤ max |t₁| |t₂| := (le_abs_self t₂).trans hm2
      exact (show t₂ ^ 2 = t₂ * t₂ by ring).trans_le
        (mul_le_mul ht2 (by linarith) h2 (by positivity))
    have ha2 : a * t₂ ^ 2 ≤ max a b * (max |t₁| |t₂| * |t₁ - t₂|) :=
      mul_le_mul ha_le h2n (sq_nonneg t₂) (by positivity)
    have hb1 : b * t₁ ^ 2 ≤ max a b * (max |t₁| |t₂| * |t₁ - t₂|) :=
      mul_le_mul hb_le h1n (sq_nonneg t₁) (by positivity)
    rw [abs_le]
    constructor <;> linarith only [ha2, hb1, show 0 ≤ a * t₂ ^ 2 by positivity,
      show 0 ≤ b * t₁ ^ 2 by positivity]
  · simp only [h1, h2, ↓reduceIte]
    rw [show b * t₁ ^ 2 / 2 - b * t₂ ^ 2 / 2 = (b / 2) * (t₁ + t₂) * (t₁ - t₂) from by ring,
      abs_mul, abs_mul, abs_of_pos (half_pos hb)]
    have hadd : |t₁ + t₂| ≤ 2 * max |t₁| |t₂| := (abs_add_le t₁ t₂).trans (by linarith)
    calc
      b / 2 * |t₁ + t₂| * |t₁ - t₂|
          ≤ max a b / 2 * (2 * max |t₁| |t₂|) * |t₁ - t₂| := by gcongr
      _ = max a b * max |t₁| |t₂| * |t₁ - t₂| := by ring

private lemma abs_asymQuadScore0_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t₁ t₂ : ℝ) :
    |(if 0 ≤ t₁ then a * t₁ else b * t₁) - (if 0 ≤ t₂ then a * t₂ else b * t₂)| ≤
      max a b * |t₁ - t₂| := by
  have ha_le : a ≤ max a b := le_max_left _ _
  have hb_le : b ≤ max a b := le_max_right _ _
  by_cases h1 : 0 ≤ t₁ <;> by_cases h2 : 0 ≤ t₂
  · simp only [h1, h2, ↓reduceIte, ← mul_sub, abs_mul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_right ha_le (abs_nonneg _)
  · simp only [h1, h2, ↓reduceIte]
    have ht2 : t₂ < 0 := not_le.mp h2
    rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by linarith)]
    nlinarith
  · simp only [h1, h2, ↓reduceIte]
    have ht1 : t₁ < 0 := not_le.mp h1
    rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by linarith)]
    nlinarith
  · simp only [h1, h2, ↓reduceIte, ← mul_sub, abs_mul, abs_of_pos hb]
    exact mul_le_mul_of_nonneg_right hb_le (abs_nonneg _)

private lemma asymQuad_expectation_remainder_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (θ ϑ : EuclideanSpace ℝ (Fin 1)) :
    ‖(∫ z : ℝ, (asymQuadScore a b ϑ z - asymQuadScore a b θ z) ∂(asymQuadMeasure a b θ)) +
        (asymQuadFisherInfo a b θ).toEuclideanLin (ϑ - θ)‖ ≤
      (asymQuadNormConst a b)⁻¹ * |b - a| * ‖ϑ - θ‖ ^ 2 := by
  let _ : IsProbabilityMeasure (asymQuadMeasure a b 0) := isProb_asymQuadMeasure ha hb 0
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let δ : ℝ := ϑ.ofLp 0 - θ.ofLp 0
  let s₀ : ℝ → ℝ := fun u ↦ if 0 ≤ u then a * u else b * u
  let lin : ℝ → ℝ := fun u ↦ if 0 ≤ u then -a * δ else -b * δ
  let rem : ℝ → ℝ := fun u ↦ (s₀ (u - δ) - s₀ u) - lin u
  have hscore_eq (z : ℝ) : asymQuadScore a b ϑ z - asymQuadScore a b θ z =
      (s₀ ((z - θ.ofLp 0) - δ) - s₀ (z - θ.ofLp 0)) • e₀ := by
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, asymQuadScore_apply, e₀, mul_one]
    dsimp only [s₀, δ]
    have hsub : (z - θ.ofLp 0) - (ϑ.ofLp 0 - θ.ofLp 0) = z - ϑ.ofLp 0 := by ring
    rw [hsub]
    by_cases h1 : ϑ.ofLp 0 ≤ z <;> by_cases h2 : θ.ofLp 0 ≤ z
    · simp [h1, h2, sub_nonneg.mpr h1, sub_nonneg.mpr h2]
    · simp [h1, h2, sub_nonneg.mpr h1, not_le.mpr (sub_neg.mpr (not_le.mp h2))]
    · simp [h1, h2, not_le.mpr (sub_neg.mpr (not_le.mp h1)), sub_nonneg.mpr h2]
    · simp [h1, h2, not_le.mpr (sub_neg.mpr (not_le.mp h1)),
        not_le.mpr (sub_neg.mpr (not_le.mp h2))]
  have hint_sc : ∫ z : ℝ, (asymQuadScore a b ϑ z - asymQuadScore a b θ z)
      ∂(asymQuadMeasure a b θ) =
      (∫ u : ℝ, (s₀ (u - δ) - s₀ u) ∂(asymQuadMeasure a b 0)) • e₀ := by
    simp_rw [hscore_eq]
    rw [integral_sub_asymQuadMeasure ha hb θ (fun u ↦ (s₀ (u - δ) - s₀ u) • e₀),
      integral_smul_const]
  have hfish_eq : (asymQuadFisherInfo a b θ).toEuclideanLin (ϑ - θ) =
      (asymQuadFisherVal a b * δ) • e₀ := by
    ext i
    rw [Fin.fin_one_eq_zero i]
    change (Matrix.toLpLin 2 2 (asymQuadFisherInfo a b θ) (ϑ - θ)).ofLp 0 = _
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, asymQuadFisherInfo_apply, δ, e₀]
  have hlin_int : Integrable lin (asymQuadMeasure a b 0) := by
    refine Integrable.of_bound
      (Measurable.ite measurableSet_Ici measurable_const measurable_const).aestronglyMeasurable
      (max a b * |δ|) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [lin]
    split_ifs <;> rw [abs_mul, abs_neg]
    · exact mul_le_mul_of_nonneg_right ((abs_of_pos ha).le.trans (le_max_left _ _)) (abs_nonneg δ)
    · exact mul_le_mul_of_nonneg_right ((abs_of_pos hb).le.trans (le_max_right _ _)) (abs_nonneg δ)
  have hlin_val : ∫ u : ℝ, lin u ∂(asymQuadMeasure a b 0) = -(asymQuadFisherVal a b * δ) := by
    let C : ℝ := asymQuadNormConst a b
    have h := asymQuad_zero_integral_split ha hb lin
      (fun u ↦ (-a * δ * C⁻¹) * Real.exp (-(a * u ^ 2 / 2)))
      (fun u ↦ (-b * δ * C⁻¹) * Real.exp (-(b * u ^ 2 / 2)))
      (fun u hu ↦ by
        dsimp only [lin]
        rw [asymQuadDensity_def, PiLp.zero_apply, sub_zero, asymQuadPotential_def,
          ite_nonneg_left (mem_Ioi.mp hu).le, ite_nonneg_left (mem_Ioi.mp hu).le]
        dsimp only [C]; ring)
      (fun u hu ↦ by
        dsimp only [lin]
        have hlt : -u < 0 := neg_lt_zero.mpr (mem_Ioi.mp hu)
        rw [asymQuadDensity_def, PiLp.zero_apply, sub_zero, asymQuadPotential_def,
          ite_nonneg_right hlt, ite_nonneg_right hlt, neg_sq]
        dsimp only [C]; ring)
      (IntegrableOn.congr_fun
        ((integrableOn_Ioi_pow_mul_exp_neg_half ha 0).const_mul (-a * δ * C⁻¹))
        (fun u _ ↦ by rw [pow_zero, one_mul]) measurableSet_Ioi)
      (IntegrableOn.congr_fun
        ((integrableOn_Ioi_pow_mul_exp_neg_half hb 0).const_mul (-b * δ * C⁻¹))
        (fun u _ ↦ by rw [pow_zero, one_mul]) measurableSet_Ioi)
    rw [h.2, integral_const_mul, integral_const_mul, integral_Ioi_exp_neg_half hb,
      integral_Ioi_exp_neg_half ha, asymQuadFisherVal_def]
    ring
  have hdiff_int : Integrable (fun u ↦ s₀ (u - δ) - s₀ u) (asymQuadMeasure a b 0) := by
    have hm : Measurable (fun u ↦ s₀ (u - δ) - s₀ u) :=
      ((Measurable.ite measurableSet_Ici (measurable_const.mul measurable_id)
        (measurable_const.mul measurable_id)).comp (measurable_id.sub_const _)).sub
        (Measurable.ite measurableSet_Ici (measurable_const.mul measurable_id)
          (measurable_const.mul measurable_id))
    refine Integrable.of_bound hm.aestronglyMeasurable (max a b * |δ|) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_asymQuadScore0_sub_le ha hb (u - δ) u).trans_eq
      (by rw [sub_sub_cancel_left, abs_neg])
  have hsum_eq : (∫ z : ℝ, (asymQuadScore a b ϑ z - asymQuadScore a b θ z)
        ∂(asymQuadMeasure a b θ)) +
      (asymQuadFisherInfo a b θ).toEuclideanLin (ϑ - θ) =
      (∫ u : ℝ, rem u ∂(asymQuadMeasure a b 0)) • e₀ := by
    rw [hint_sc, hfish_eq, ← add_smul, show asymQuadFisherVal a b * δ =
        -∫ u : ℝ, lin u ∂(asymQuadMeasure a b 0) by linarith [hlin_val],
      ← sub_eq_add_neg, ← integral_sub hdiff_int hlin_int]
  have he0_norm : ‖e₀‖ = 1 := by rw [fin1_norm_eq_abs]; simp [e₀]
  have hrem_bd (u : ℝ) :
      ‖asymQuadDensity a b 0 u * rem u‖ ≤
        (Ico (min 0 δ) (max 0 δ)).indicator
          (fun _ ↦ (asymQuadNormConst a b)⁻¹ * |b - a| * |δ|) u := by
    have hp_nn : 0 ≤ asymQuadDensity a b 0 u := (asymQuadDensity_pos ha hb 0 u).le
    have hp_le : asymQuadDensity a b 0 u ≤ (asymQuadNormConst a b)⁻¹ := by
      rw [asymQuadDensity_def, PiLp.zero_apply, sub_zero]
      exact mul_le_of_le_one_right (inv_pos.mpr (asymQuadNormConst_pos ha hb)).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (asymQuadPotential_nonneg ha.le hb.le u)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
    by_cases hu : u ∈ Ico (min 0 δ) (max 0 δ)
    · rw [Set.indicator_of_mem hu]
      rcases le_total 0 δ with hδ | hδ
      · rw [min_eq_left hδ, max_eq_right hδ, mem_Ico] at hu
        have hrem_eq : rem u = (b - a) * (u - δ) := by
          dsimp [rem, s₀, lin]
          rw [ite_nonneg_right (sub_neg.mpr hu.2), ite_nonneg_left hu.1, ite_nonneg_left hu.1]
          ring
        have hrem_abs : |rem u| ≤ |b - a| * |δ| := by
          rw [hrem_eq, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_of_nonpos (sub_nonpos.mpr hu.2.le), abs_of_nonneg hδ]
          linarith [hu.1]
        exact (mul_le_mul hp_le hrem_abs (abs_nonneg _)
          (inv_pos.mpr (asymQuadNormConst_pos ha hb)).le).trans_eq (by ring)
      · rw [min_eq_right hδ, max_eq_left hδ, mem_Ico] at hu
        have hrem_eq : rem u = (a - b) * (u - δ) := by
          dsimp [rem, s₀, lin]
          rw [ite_nonneg_left (sub_nonneg.mpr hu.1), ite_nonneg_right hu.2, ite_nonneg_right hu.2]
          ring
        have hrem_abs : |rem u| ≤ |b - a| * |δ| := by
          rw [hrem_eq, abs_mul, abs_sub_comm a b]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonpos hδ]
          linarith [hu.2]
        exact (mul_le_mul hp_le hrem_abs (abs_nonneg _)
          (inv_pos.mpr (asymQuadNormConst_pos ha hb)).le).trans_eq (by ring)
    · rw [Set.indicator_of_notMem hu]
      have hrem_zero : rem u = 0 := by
        rw [mem_Ico, not_and_or, not_le, not_lt] at hu
        rcases le_total 0 δ with hδ | hδ
        · rw [min_eq_left hδ, max_eq_right hδ] at hu
          rcases hu with hu0 | huδ
          · dsimp [rem, s₀, lin]
            rw [ite_nonneg_right (by linarith), ite_nonneg_right hu0, ite_nonneg_right hu0]
            ring
          · dsimp [rem, s₀, lin]
            rw [ite_nonneg_left (sub_nonneg.mpr huδ), ite_nonneg_left (hδ.trans huδ),
              ite_nonneg_left (hδ.trans huδ)]
            ring
        · rw [min_eq_right hδ, max_eq_left hδ] at hu
          rcases hu with huδ | hu0
          · dsimp [rem, s₀, lin]
            rw [ite_nonneg_right (by linarith), ite_nonneg_right (huδ.trans_le hδ),
              ite_nonneg_right (huδ.trans_le hδ)]
            ring
          · dsimp [rem, s₀, lin]
            rw [ite_nonneg_left (sub_nonneg.mpr (hδ.trans hu0)), ite_nonneg_left hu0,
              ite_nonneg_left hu0]
            ring
      rw [hrem_zero, abs_zero, mul_zero]
  have hind_int : Integrable ((Ico (min 0 δ) (max 0 δ)).indicator
      (fun _ ↦ (asymQuadNormConst a b)⁻¹ * |b - a| * |δ|)) := by
    rw [integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (hs := measure_Ico_lt_top.ne)
  have hrem_int : Integrable (fun u ↦ asymQuadDensity a b 0 u * rem u) :=
    (integrable_with_asymQuadDensity_zero ha hb).mp (hdiff_int.sub hlin_int)
  rw [hsum_eq, norm_smul, he0_norm, mul_one, integral_with_asymQuadDensity_zero ha hb]
  calc
    ‖∫ u : ℝ, asymQuadDensity a b 0 u * rem u‖
        ≤ ∫ u : ℝ, ‖asymQuadDensity a b 0 u * rem u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, (Ico (min 0 δ) (max 0 δ)).indicator
          (fun _ ↦ (asymQuadNormConst a b)⁻¹ * |b - a| * |δ|) u :=
        integral_mono hrem_int.norm hind_int hrem_bd
    _ = ((asymQuadNormConst a b)⁻¹ * |b - a| * |δ|) *
          (volume.real (Ico (min 0 δ) (max 0 δ))) := by
        rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_comm]
    _ = (asymQuadNormConst a b)⁻¹ * |b - a| * ‖ϑ - θ‖ ^ 2 := by
        rw [Real.volume_real_Ico_of_le min_le_max, max_sub_min_eq_abs, sub_zero]
        have hnorm : ‖ϑ - θ‖ = |δ| := by rw [fin1_norm_eq_abs, PiLp.sub_apply]
        rw [hnorm, sq]; ring

private lemma measurable_asymQuadScore (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    Measurable (asymQuadScore a b θ) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hfn : asymQuadScore a b θ = fun z ↦
      (if θ.ofLp 0 ≤ z then a * (z - θ.ofLp 0) else b * (z - θ.ofLp 0)) • e₀ := by
    ext z i; simp only [asymQuadScore_apply, PiLp.smul_apply, smul_eq_mul, e₀, mul_one]
  rw [hfn]
  exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
    (measurable_const.mul (measurable_id.sub_const _))
    (measurable_const.mul (measurable_id.sub_const _))).smul_const e₀

private lemma asymQuad_covMatrix_score {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.covMatrix ((asymQuadMeasure a b θ).map (asymQuadScore a b θ)) =
      asymQuadFisherInfo a b θ := by
  have _ : IsProbabilityMeasure (asymQuadMeasure a b θ) := isProb_asymQuadMeasure ha hb θ
  have _ : IsProbabilityMeasure (asymQuadMeasure a b 0) := isProb_asymQuadMeasure ha hb 0
  have hmeas_sc := measurable_asymQuadScore a b θ
  have hmeas_coord : Measurable (fun z : ℝ ↦ (asymQuadScore a b θ z).ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.measurable.comp hmeas_sc
  have hshift_fn : (fun z : ℝ ↦ (asymQuadScore a b θ z).ofLp 0) =
      fun z ↦ (asymQuadScore a b 0 (z - θ.ofLp 0)).ofLp 0 := by
    ext z; simp only [asymQuadScore_apply, PiLp.zero_apply, sub_zero, sub_nonneg]
  have hint_sq : Integrable (fun z : ℝ ↦ ((asymQuadScore a b θ z).ofLp 0) ^ 2)
      (asymQuadMeasure a b θ) := by
    rw [show (fun z : ℝ ↦ ((asymQuadScore a b θ z).ofLp 0) ^ 2) =
        fun z ↦ ((asymQuadScore a b 0 (z - θ.ofLp 0)).ofLp 0) ^ 2 from
          by ext z; simp only [asymQuadScore_apply, PiLp.zero_apply, sub_zero, sub_nonneg]]
    exact integrable_sub_asymQuadMeasure ha hb θ
      (fun t ↦ ((asymQuadScore a b 0 t).ofLp 0) ^ 2) (integral_score0_sq_eq ha hb).1
  have hmem2 : MemLp (fun z : ℝ ↦ (asymQuadScore a b θ z).ofLp 0) 2 (asymQuadMeasure a b θ) :=
    (memLp_two_iff_integrable_sq hmeas_coord.aestronglyMeasurable).mpr hint_sq
  have hmean0 : ∫ z : ℝ, (asymQuadScore a b θ z).ofLp 0 ∂(asymQuadMeasure a b θ) = 0 := by
    rw [hshift_fn, integral_sub_asymQuadMeasure ha hb θ (fun t ↦ (asymQuadScore a b 0 t).ofLp 0),
      (integral_score0_zero ha hb).2]
  have hsq_val : ∫ z : ℝ, ((asymQuadScore a b θ z).ofLp 0) ^ 2 ∂(asymQuadMeasure a b θ) =
      asymQuadFisherVal a b := by
    rw [show (fun z : ℝ ↦ ((asymQuadScore a b θ z).ofLp 0) ^ 2) =
        fun z ↦ ((asymQuadScore a b 0 (z - θ.ofLp 0)).ofLp 0) ^ 2 from
          by ext z; simp only [asymQuadScore_apply, PiLp.zero_apply, sub_zero, sub_nonneg],
      integral_sub_asymQuadMeasure ha hb θ (fun t ↦ ((asymQuadScore a b 0 t).ofLp 0) ^ 2),
      (integral_score0_sq_eq ha hb).2]
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, asymQuadFisherInfo_apply,
    TauCeti.covMatrix_apply]
  have hproj_aesm : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      ((asymQuadMeasure a b θ).map (asymQuadScore a b θ)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).continuous.aestronglyMeasurable
  rw [covariance_map_fun hproj_aesm hproj_aesm hmeas_sc.aemeasurable]
  change cov[fun z ↦ (asymQuadScore a b θ z).ofLp 0,
    fun z ↦ (asymQuadScore a b θ z).ofLp 0; asymQuadMeasure a b θ] = asymQuadFisherVal a b
  rw [covariance_eq_sub hmem2 hmem2]
  have hmul_eq : (asymQuadMeasure a b θ)[(fun z ↦ (asymQuadScore a b θ z).ofLp 0) *
      (fun z ↦ (asymQuadScore a b θ z).ofLp 0)] =
      ∫ z : ℝ, ((asymQuadScore a b θ z).ofLp 0) ^ 2 ∂(asymQuadMeasure a b θ) :=
    integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [Pi.mul_apply]; ring)
  rw [hmul_eq, hsq_val, hmean0, mul_zero, sub_zero]

private lemma asymQuad_score_cube_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (K : Set (EuclideanSpace ℝ (Fin 1))) :
    ∃ C₃ : ℝ,
      (∀ θ ∈ K,
        Integrable (fun z : ℝ ↦ ‖asymQuadScore a b θ z‖ ^ 3) (asymQuadMeasure a b θ)) ∧
      ∀ θ ∈ K,
        ∫ z : ℝ, ‖asymQuadScore a b θ z‖ ^ 3 ∂(asymQuadMeasure a b θ) ≤ C₃ := by
  let C₃ : ℝ := ∫ t : ℝ, ‖asymQuadScore a b 0 t‖ ^ 3 ∂(asymQuadMeasure a b 0)
  have hnorm0 (t : ℝ) : ‖asymQuadScore a b 0 t‖ ^ 3 ≤ (max a b) ^ 3 * |t| ^ 3 := by
    rw [fin1_norm_eq_abs, asymQuadScore_apply, PiLp.zero_apply, sub_zero]
    have hsc : |if 0 ≤ t then a * t else b * t| ≤ max a b * |t| := by
      split_ifs
      · rw [abs_mul, abs_of_pos ha]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      · rw [abs_mul, abs_of_pos hb]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    calc
      |if 0 ≤ t then a * t else b * t| ^ 3 ≤ (max a b * |t|) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hsc 3
      _ = (max a b) ^ 3 * |t| ^ 3 := by ring
  have hint0 : Integrable (fun t : ℝ ↦ ‖asymQuadScore a b 0 t‖ ^ 3) (asymQuadMeasure a b 0) := by
    have hm : Measurable fun t : ℝ ↦ ‖asymQuadScore a b 0 t‖ ^ 3 :=
      ((measurable_asymQuadScore a b 0).norm).pow_const 3
    exact Integrable.mono'
      ((integrable_pow_asymQuadMeasure_zero ha hb 3).const_mul ((max a b) ^ 3))
      hm.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]; exact hnorm0 t)
  have heq_fn (θ : EuclideanSpace ℝ (Fin 1)) :
      (fun z : ℝ ↦ ‖asymQuadScore a b θ z‖ ^ 3) =
        fun z ↦ ‖asymQuadScore a b 0 (z - θ.ofLp 0)‖ ^ 3 := by
    ext z
    rw [fin1_norm_eq_abs, fin1_norm_eq_abs, asymQuadScore_apply, asymQuadScore_apply,
      PiLp.zero_apply, sub_zero]
    simp only [sub_nonneg]
  refine ⟨C₃, fun θ _ ↦ ?_, fun θ _ ↦ ?_⟩
  · rw [heq_fn θ]
    exact integrable_sub_asymQuadMeasure ha hb θ (fun t ↦ ‖asymQuadScore a b 0 t‖ ^ 3) hint0
  · rw [heq_fn θ, integral_sub_asymQuadMeasure ha hb θ (fun t ↦ ‖asymQuadScore a b 0 t‖ ^ 3)]

private lemma asymQuad_wald_outer_separation {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (K : Set (EuclideanSpace ℝ (Fin 1))) (hK_comp : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∃ K_out, K ⊆ K_out ∧ K_out ⊆ (univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsCompact K_out ∧ ∃ (g_out L_out : ℝ → ℝ) (C_g C_L C_v : ℝ),
        Measurable g_out ∧ Measurable L_out ∧ (∀ z, 0 ≤ L_out z) ∧
        (∀ θ ∈ K, Integrable (fun z ↦ (g_out z) ^ 2) (asymQuadMeasure a b θ) ∧
          ∫ z, (g_out z) ^ 2 ∂(asymQuadMeasure a b θ) ≤ C_g ∧
          ∫ z, g_out z ∂(asymQuadMeasure a b θ) ≤ -2 * η) ∧
        (∀ θ ∈ K, Integrable (fun z ↦ (L_out z) ^ 2) (asymQuadMeasure a b θ) ∧
          ∫ z, (L_out z) ^ 2 ∂(asymQuadMeasure a b θ) ≤ C_L) ∧
        (∀ θ ∈ K, ∀ ϑ ∈ univ \ K_out, ∀ z,
          Real.log (asymQuadDensity a b ϑ z) - Real.log (asymQuadDensity a b θ z) ≤ g_out z) ∧
        (∀ ϑ₁ ∈ K_out, ∀ ϑ₂ ∈ K_out, ∀ z,
          |Real.log (asymQuadDensity a b ϑ₁ z) - Real.log (asymQuadDensity a b ϑ₂ z)| ≤
            L_out z * ‖ϑ₁ - ϑ₂‖) ∧
        (∀ θ ∈ K, ∀ ϑ ∈ K_out,
          Integrable (fun z ↦ (Real.log (asymQuadDensity a b ϑ z) -
              Real.log (asymQuadDensity a b θ z)) ^ 2) (asymQuadMeasure a b θ) ∧
            ∫ z, (Real.log (asymQuadDensity a b ϑ z) -
              Real.log (asymQuadDensity a b θ z)) ^ 2 ∂(asymQuadMeasure a b θ) ≤ C_v) ∧
        (∀ θ ∈ K, ∀ ϑ ∈ K_out, δ ≤ ‖ϑ - θ‖ →
          ∫ z, (Real.log (asymQuadDensity a b ϑ z) -
            Real.log (asymQuadDensity a b θ z)) ∂(asymQuadMeasure a b θ) ≤ -2 * η) := by
  let a_min : ℝ := min a b
  let b_max : ℝ := max a b
  have ha_min_pos : 0 < a_min := by dsimp [a_min]; positivity
  have hb_max_pos : 0 < b_max := by dsimp [b_max]; positivity
  obtain ⟨R_K, hR_K⟩ := hK_comp.isBounded.subset_closedBall 0
  let M_K : ℝ := max R_K 1
  have hK_M : ∀ θ ∈ K, |θ.ofLp 0| ≤ M_K := fun θ hθ ↦ by
    have h := hR_K hθ
    rw [Metric.mem_closedBall, dist_zero_right, fin1_norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  let α : ℝ := min (1 / 4 : ℝ) (Real.sqrt (a_min / (8 * b_max)))
  have hα_pos : 0 < α := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hα_le : α ≤ 1 / 4 := min_le_left _ _
  have hα_sq : α ^ 2 ≤ a_min / (8 * b_max) :=
    (pow_le_pow_left₀ hα_pos.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
  let γ₀ : Measure ℝ := asymQuadMeasure a b 0
  have _ : IsProbabilityMeasure γ₀ := isProb_asymQuadMeasure ha hb 0
  have hI2_int : Integrable (fun y : ℝ ↦ |y| ^ 2) γ₀ := integrable_pow_asymQuadMeasure_zero ha hb 2
  have hI4_int : Integrable (fun y : ℝ ↦ |y| ^ 4) γ₀ := integrable_pow_asymQuadMeasure_zero ha hb 4
  let H_tail : ℝ → ℝ := fun y ↦
    b_max * (8 * |y| ^ 4 + 8 * M_K ^ 4) + (b_max * M_K ^ 2 + 2) * (2 * |y| ^ 2 + 2 * M_K ^ 2)
  have hH_int : Integrable H_tail γ₀ :=
    (((hI4_int.const_mul 8).add (integrable_const _)).const_mul b_max).add
      (((hI2_int.const_mul 2).add (integrable_const _)).const_mul (b_max * M_K ^ 2 + 2))
  let B_mom : ℝ := ∫ y : ℝ, H_tail y ∂γ₀
  have hH_nn : ∀ y : ℝ, 0 ≤ H_tail y := fun y ↦ by dsimp [H_tail]; positivity
  let R_out : ℝ := max (max M_K 1)
    (max (Real.sqrt ((8 * (b_max * M_K ^ 2 + 2)) / a_min) + 1) (Real.sqrt (B_mom + 1) / α + 1))
  have hR_ge_M : M_K ≤ R_out := (le_max_left _ _).trans (le_max_left _ _)
  have hR_pos : 0 < R_out :=
    lt_of_lt_of_le zero_lt_one ((le_max_right M_K 1).trans (le_max_left _ _))
  have hR_quad : b_max * M_K ^ 2 + 2 ≤ (a_min / 8) * R_out ^ 2 := by
    have h1 : Real.sqrt ((8 * (b_max * M_K ^ 2 + 2)) / a_min) ≤ R_out := by
      have h1' := (le_max_left (Real.sqrt ((8 * (b_max * M_K ^ 2 + 2)) / a_min) + 1)
        (Real.sqrt (B_mom + 1) / α + 1)).trans (le_max_right (max M_K 1) _)
      linarith only [h1']
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity)] at h2
    have h3 : 8 * (b_max * M_K ^ 2 + 2) ≤ a_min * R_out ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h2 ha_min_pos.le
      rwa [mul_div_cancel₀ _ ha_min_pos.ne'] at hmul
    linarith only [h3]
  have hR_tail : B_mom / (α * R_out) ^ 2 ≤ 1 := by
    have hB_nn : 0 ≤ B_mom := integral_nonneg hH_nn
    have h1 : Real.sqrt (B_mom + 1) / α ≤ R_out := by
      have h1' := (le_max_right (Real.sqrt ((8 * (b_max * M_K ^ 2 + 2)) / a_min) + 1)
        (Real.sqrt (B_mom + 1) / α + 1)).trans (le_max_right (max M_K 1) _)
      linarith only [h1']
    have h2 : Real.sqrt (B_mom + 1) ≤ α * R_out := by
      have hmul := mul_le_mul_of_nonneg_left h1 hα_pos.le
      rwa [mul_div_cancel₀ _ hα_pos.ne'] at hmul
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rw [Real.sq_sqrt (by positivity)] at h3
    exact (div_le_one (by positivity : 0 < (α * R_out) ^ 2)).mpr (by linarith only [h3])
  let η : ℝ := min (1 / 2 : ℝ) (a_min * δ ^ 2 / 4)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  let K_out : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 R_out
  let g_out : ℝ → ℝ := fun z ↦
    if |z| ≤ α * R_out then (-2 : ℝ) else b_max * (|z| ^ 2 + M_K ^ 2)
  let L_out : ℝ → ℝ := fun z ↦ b_max * (|z| + R_out)
  let H_g2 : ℝ → ℝ := fun y ↦ 4 + 2 * b_max ^ 2 * (8 * |y| ^ 4 + 8 * M_K ^ 4 + M_K ^ 4)
  let H_L2 : ℝ → ℝ := fun y ↦ 2 * b_max ^ 2 * (2 * |y| ^ 2 + 2 * M_K ^ 2 + R_out ^ 2)
  let C_g : ℝ := ∫ y : ℝ, H_g2 y ∂γ₀
  let C_L : ℝ := ∫ y : ℝ, H_L2 y ∂γ₀
  let C_v : ℝ := (R_out + M_K) ^ 2 * C_L
  have hHg2_int : Integrable H_g2 γ₀ :=
    (integrable_const _).add
      ((((hI4_int.const_mul 8).add (integrable_const _)).add
        (integrable_const _)).const_mul (2 * b_max ^ 2))
  have hHL2_int : Integrable H_L2 γ₀ :=
    (((hI2_int.const_mul 2).add (integrable_const _)).add
      (integrable_const _)).const_mul (2 * b_max ^ 2)
  have hmeas_abs : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  have hg_meas : Measurable g_out :=
    Measurable.ite (measurableSet_le hmeas_abs measurable_const) measurable_const
      (measurable_const.mul ((hmeas_abs.pow_const 2).add_const _))
  have hL_meas : Measurable L_out := measurable_const.mul (hmeas_abs.add_const _)
  have hz_shift_sq (z θ₀ : ℝ) (hθ₀ : |θ₀| ≤ M_K) : |z| ^ 2 ≤ 2 * |z - θ₀| ^ 2 + 2 * M_K ^ 2 := by
    have h1 : |z| ≤ |θ₀| + |z - θ₀| := by simpa [add_sub_cancel] using abs_add_le θ₀ (z - θ₀)
    have h2 : |z| ^ 2 ≤ (|θ₀| + |z - θ₀|) ^ 2 := pow_le_pow_left₀ (abs_nonneg z) h1 2
    have hθsq : |θ₀| ^ 2 ≤ M_K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hθ₀ 2
    nlinarith only [h2, hθsq, sq_nonneg (|θ₀| - |z - θ₀|)]
  have hz_shift_p4 (z θ₀ : ℝ) (hθ₀ : |θ₀| ≤ M_K) : |z| ^ 4 ≤ 8 * |z - θ₀| ^ 4 + 8 * M_K ^ 4 := by
    have h2 := hz_shift_sq z θ₀ hθ₀
    have h4 : |z| ^ 4 ≤ (2 * |z - θ₀| ^ 2 + 2 * M_K ^ 2) ^ 2 :=
      (show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring).trans_le (pow_le_pow_left₀ (sq_nonneg _) h2 2)
    nlinarith only [h4, sq_nonneg (|z - θ₀| ^ 2 - M_K ^ 2)]
  have hL2_bound_of_mem {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ K) :
      Integrable (fun z : ℝ ↦ (L_out z) ^ 2) (asymQuadMeasure a b θ) ∧
        ∫ z : ℝ, (L_out z) ^ 2 ∂(asymQuadMeasure a b θ) ≤ C_L := by
    have hL2_dom (z : ℝ) : (L_out z) ^ 2 ≤ H_L2 (z - θ.ofLp 0) := by
      have hz2 := hz_shift_sq z (θ.ofLp 0) (hK_M θ hθ)
      dsimp only [L_out, H_L2]
      nlinarith only [hz2, sq_nonneg (|z| - R_out), sq_nonneg b_max]
    have hcomp_int := integrable_sub_asymQuadMeasure ha hb θ H_L2 hHL2_int
    have hL2_int : Integrable (fun z : ℝ ↦ (L_out z) ^ 2) (asymQuadMeasure a b θ) :=
      Integrable.mono' hcomp_int (hL_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hL2_dom z)
    refine ⟨hL2_int, (integral_mono hL2_int hcomp_int hL2_dom).trans_eq
      (integral_sub_asymQuadMeasure ha hb θ H_L2)⟩
  have hLip_out {ϑ₁ ϑ₂ : EuclideanSpace ℝ (Fin 1)} (hϑ₁ : ϑ₁ ∈ K_out) (hϑ₂ : ϑ₂ ∈ K_out)
      (z : ℝ) : |Real.log (asymQuadDensity a b ϑ₁ z) - Real.log (asymQuadDensity a b ϑ₂ z)| ≤
        L_out z * ‖ϑ₁ - ϑ₂‖ := by
    rw [Metric.mem_closedBall, dist_zero_right, fin1_norm_eq_abs] at hϑ₁ hϑ₂
    rw [log_asymQuadDensity_eq ha hb ϑ₁ z, log_asymQuadDensity_eq ha hb ϑ₂ z,
      show (Real.log ((asymQuadNormConst a b)⁻¹) - asymQuadPotential a b (z - ϑ₁.ofLp 0)) -
          (Real.log ((asymQuadNormConst a b)⁻¹) - asymQuadPotential a b (z - ϑ₂.ofLp 0)) =
        asymQuadPotential a b (z - ϑ₂.ofLp 0) - asymQuadPotential a b (z - ϑ₁.ofLp 0) by ring]
    have hpot := abs_asymQuadPotential_sub_le ha hb (z - ϑ₂.ofLp 0) (z - ϑ₁.ofLp 0)
    have hmax : max |z - ϑ₂.ofLp 0| |z - ϑ₁.ofLp 0| ≤ |z| + R_out :=
      max_le ((abs_sub z (ϑ₂.ofLp 0)).trans (by linarith only [hϑ₂]))
        ((abs_sub z (ϑ₁.ofLp 0)).trans (by linarith only [hϑ₁]))
    rw [show |(z - ϑ₂.ofLp 0) - (z - ϑ₁.ofLp 0)| = ‖ϑ₁ - ϑ₂‖ by
      rw [fin1_norm_eq_abs, PiLp.sub_apply]; congr 1; ring] at hpot
    exact hpot.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax hb_max_pos.le) (norm_nonneg _))
  refine ⟨η, hη_pos, K_out, fun θ hθ ↦ ?_, subset_univ _, isCompact_closedBall 0 R_out,
    g_out, L_out, C_g, C_L, C_v, hg_meas, hL_meas, fun z ↦ by dsimp [L_out]; positivity,
    fun θ hθ ↦ ?_, fun θ hθ ↦ hL2_bound_of_mem hθ, fun θ hθ ϑ hϑ z ↦ ?_,
    fun ϑ₁ hϑ₁ ϑ₂ hϑ₂ z ↦ hLip_out hϑ₁ hϑ₂ z, fun θ hθ ϑ hϑ ↦ ?_,
    fun θ hθ ϑ hϑ hdist ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, fin1_norm_eq_abs]
    exact (hK_M θ hθ).trans hR_ge_M
  · have hθ_norm := hK_M θ hθ
    have hg2_dom (z : ℝ) : (g_out z) ^ 2 ≤ H_g2 (z - θ.ofLp 0) := by
      have hz4 := hz_shift_p4 z (θ.ofLp 0) hθ_norm
      dsimp only [g_out, H_g2]
      split_ifs
      · norm_num; positivity
      · nlinarith only [hz4, sq_nonneg (|z| ^ 2 - M_K ^ 2), sq_nonneg b_max]
    have hcomp_g2 := integrable_sub_asymQuadMeasure ha hb θ H_g2 hHg2_int
    have hg2_int : Integrable (fun z : ℝ ↦ (g_out z) ^ 2) (asymQuadMeasure a b θ) :=
      Integrable.mono' hcomp_g2 (hg_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg2_dom z)
    have hg2_bound : ∫ z : ℝ, (g_out z) ^ 2 ∂(asymQuadMeasure a b θ) ≤ C_g :=
      (integral_mono hg2_int hcomp_g2 hg2_dom).trans_eq
        (integral_sub_asymQuadMeasure ha hb θ H_g2)
    have _ : IsProbabilityMeasure (asymQuadMeasure a b θ) := isProb_asymQuadMeasure ha hb θ
    have hg_int1 : Integrable g_out (asymQuadMeasure a b θ) :=
      ((memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr hg2_int).integrable one_le_two
    have hg_dom (z : ℝ) : g_out z ≤ -2 + (if α * R_out < |z| then
        (b_max * (|z| ^ 2 + M_K ^ 2) + 2) else 0) := by
      dsimp only [g_out]
      by_cases hz : |z| ≤ α * R_out
      · have hnot : ¬ α * R_out < |z| := not_lt.mpr hz
        simp only [hz, hnot, ↓reduceIte, add_zero, le_refl]
      · have hlt : α * R_out < |z| := not_le.mp hz
        simp only [hz, hlt, ↓reduceIte]
        linarith only []
    have htail_dom (z : ℝ) :
        (if α * R_out < |z| then (b_max * (|z| ^ 2 + M_K ^ 2) + 2) else 0) ≤
          H_tail (z - θ.ofLp 0) / (α * R_out) ^ 2 := by
      have hz2 := hz_shift_sq z (θ.ofLp 0) hθ_norm
      have hz4 := hz_shift_p4 z (θ.ofLp 0) hθ_norm
      split_ifs with hlt
      · have hden : 0 < (α * R_out) ^ 2 := by positivity
        have h1 : 1 ≤ |z| ^ 2 / (α * R_out) ^ 2 :=
          (one_le_div hden).mpr (pow_le_pow_left₀ (by positivity) hlt.le 2)
        calc
          b_max * (|z| ^ 2 + M_K ^ 2) + 2
              = (b_max * |z| ^ 2 + (b_max * M_K ^ 2 + 2)) * 1 := by ring
          _ ≤ (b_max * |z| ^ 2 + (b_max * M_K ^ 2 + 2)) * (|z| ^ 2 / (α * R_out) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (b_max * |z| ^ 4 + (b_max * M_K ^ 2 + 2) * |z| ^ 2) / (α * R_out) ^ 2 := by ring
          _ ≤ H_tail (z - θ.ofLp 0) / (α * R_out) ^ 2 := by dsimp only [H_tail]; gcongr
      · exact div_nonneg (hH_nn _) (sq_nonneg _)
    have hH_comp_int :=
      (integrable_sub_asymQuadMeasure ha hb θ H_tail hH_int).div_const ((α * R_out) ^ 2)
    have hg_mean_le : ∫ z : ℝ, g_out z ∂(asymQuadMeasure a b θ) ≤ -2 * η := by
      have hupper_int : Integrable (fun z : ℝ ↦ -2 + H_tail (z - θ.ofLp 0) / (α * R_out) ^ 2)
          (asymQuadMeasure a b θ) := (integrable_const _).add hH_comp_int
      have hg_le_int := integral_mono hg_int1 hupper_int
        fun z ↦ (hg_dom z).trans (add_le_add_right (htail_dom z) _)
      have hint_val : ∫ z : ℝ, (-2 + H_tail (z - θ.ofLp 0) / (α * R_out) ^ 2)
            ∂(asymQuadMeasure a b θ) = -2 + B_mom / (α * R_out) ^ 2 := by
        rw [integral_add (integrable_const _) hH_comp_int, integral_const, integral_div,
          probReal_univ, one_smul, integral_sub_asymQuadMeasure ha hb θ H_tail]
      have hη_le : η ≤ 1 / 2 := min_le_left _ _
      linarith only [hg_le_int, hint_val, hR_tail, hη_le]
    exact ⟨hg2_int, hg2_bound, hg_mean_le⟩
  · rw [log_asymQuadDensity_eq ha hb ϑ z, log_asymQuadDensity_eq ha hb θ z,
      show (Real.log ((asymQuadNormConst a b)⁻¹) - asymQuadPotential a b (z - ϑ.ofLp 0)) -
          (Real.log ((asymQuadNormConst a b)⁻¹) - asymQuadPotential a b (z - θ.ofLp 0)) =
        asymQuadPotential a b (z - θ.ofLp 0) - asymQuadPotential a b (z - ϑ.ofLp 0) by ring]
    have hpot_ub : asymQuadPotential a b (z - θ.ofLp 0) ≤ b_max * (|z| ^ 2 + M_K ^ 2) := by
      have hθn := hK_M θ hθ
      have hs1 : |z - θ.ofLp 0| ≤ |z| + M_K := (abs_sub z (θ.ofLp 0)).trans (by linarith only [hθn])
      have hs2 : (z - θ.ofLp 0) ^ 2 ≤ (|z| + M_K) ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hs1 2)
      have hs : (z - θ.ofLp 0) ^ 2 ≤ 2 * |z| ^ 2 + 2 * M_K ^ 2 := by
        nlinarith only [hs2, sq_nonneg (|z| - M_K)]
      rw [asymQuadPotential_def]
      split_ifs
      · calc
          a * (z - θ.ofLp 0) ^ 2 / 2
              ≤ b_max * (2 * |z| ^ 2 + 2 * M_K ^ 2) / 2 := by gcongr; exact le_max_left a b
          _ = b_max * (|z| ^ 2 + M_K ^ 2) := by ring
      · calc
          b * (z - θ.ofLp 0) ^ 2 / 2
              ≤ b_max * (2 * |z| ^ 2 + 2 * M_K ^ 2) / 2 := by gcongr; exact le_max_right a b
          _ = b_max * (|z| ^ 2 + M_K ^ 2) := by ring
    have hpot_lb : (a_min / 2) * (z - ϑ.ofLp 0) ^ 2 ≤ asymQuadPotential a b (z - ϑ.ofLp 0) := by
      rw [asymQuadPotential_def]
      split_ifs
      · nlinarith only [min_le_left a b, sq_nonneg (z - ϑ.ofLp 0)]
      · nlinarith only [min_le_right a b, sq_nonneg (z - ϑ.ofLp 0)]
    have hpot_nn : 0 ≤ asymQuadPotential a b (z - ϑ.ofLp 0) :=
      asymQuadPotential_nonneg ha.le hb.le _
    dsimp only [g_out]
    split_ifs with hz_in
    · have hϑ_gt : R_out < |ϑ.ofLp 0| := by
        have hnot := hϑ.2
        rwa [Metric.mem_closedBall, dist_zero_right, fin1_norm_eq_abs, not_le] at hnot
      have hzϑ : (1 - α) * R_out ≤ |z - ϑ.ofLp 0| := by
        have htri := abs_sub_abs_le_abs_sub (ϑ.ofLp 0) z
        rw [abs_sub_comm] at htri
        linarith only [htri, hϑ_gt, hz_in]
      have hlb_zϑ : (a_min / 2) * ((1 - α) * R_out) ^ 2 ≤
          asymQuadPotential a b (z - ϑ.ofLp 0) := by
        have h2 : ((1 - α) * R_out) ^ 2 ≤ (z - ϑ.ofLp 0) ^ 2 := by
          rw [← sq_abs (z - ϑ.ofLp 0)]
          exact pow_le_pow_left₀ (mul_nonneg (by linarith only [hα_le]) hR_pos.le) hzϑ 2
        exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hpot_lb
      have h1a : (1 / 2 : ℝ) ≤ (1 - α) ^ 2 := by nlinarith only [hα_pos, hα_le]
      have hlb_R : (a_min / 4) * R_out ^ 2 ≤ asymQuadPotential a b (z - ϑ.ofLp 0) := by
        have hm1 := mul_le_mul_of_nonneg_left h1a (by positivity : 0 ≤ a_min / 2)
        have hm2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg R_out)
        exact (by linarith only [hm2] :
          (a_min / 4) * R_out ^ 2 ≤ (a_min / 2) * ((1 - α) * R_out) ^ 2).trans hlb_zϑ
      have hc1 : b_max * |z| ^ 2 ≤ (a_min / 8) * R_out ^ 2 := by
        have hz2 : |z| ^ 2 ≤ α ^ 2 * R_out ^ 2 :=
          (pow_le_pow_left₀ (abs_nonneg _) hz_in 2).trans_eq (by ring)
        have hc2 : b_max * α ^ 2 ≤ a_min / 8 :=
          (mul_le_mul_of_nonneg_left hα_sq hb_max_pos.le).trans_eq (by field_simp [hb_max_pos.ne'])
        calc
          b_max * |z| ^ 2 ≤ b_max * (α ^ 2 * R_out ^ 2) :=
            mul_le_mul_of_nonneg_left hz2 hb_max_pos.le
          _ = (b_max * α ^ 2) * R_out ^ 2 := by ring
          _ ≤ (a_min / 8) * R_out ^ 2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg R_out)
      linarith only [hpot_ub, hc1, hR_quad, hlb_R]
    · linarith only [hpot_ub, hpot_nn]
  · obtain ⟨hL2_int, hL2_bound⟩ := hL2_bound_of_mem hθ
    have hθ_norm := hK_M θ hθ
    have hθ_out : θ ∈ K_out := by
      rw [Metric.mem_closedBall, dist_zero_right, fin1_norm_eq_abs]; exact hθ_norm.trans hR_ge_M
    have hdiff_dist : ‖ϑ - θ‖ ≤ R_out + M_K := by
      rw [Metric.mem_closedBall, dist_zero_right] at hϑ
      have hθn : ‖θ‖ ≤ M_K := by rw [fin1_norm_eq_abs]; exact hθ_norm
      exact (norm_sub_le ϑ θ).trans (add_le_add hϑ hθn)
    have hpt_le (z : ℝ) :
        (Real.log (asymQuadDensity a b ϑ z) - Real.log (asymQuadDensity a b θ z)) ^ 2 ≤
          (R_out + M_K) ^ 2 * (L_out z) ^ 2 := by
      have habs := hLip_out hϑ hθ_out z
      have hsq : (Real.log (asymQuadDensity a b ϑ z) - Real.log (asymQuadDensity a b θ z)) ^ 2 ≤
          (L_out z * ‖ϑ - θ‖) ^ 2 := by
        rw [← sq_abs (Real.log (asymQuadDensity a b ϑ z) - Real.log (asymQuadDensity a b θ z))]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc
        (Real.log (asymQuadDensity a b ϑ z) - Real.log (asymQuadDensity a b θ z)) ^ 2
            ≤ (L_out z) ^ 2 * ‖ϑ - θ‖ ^ 2 := hsq.trans_eq (mul_pow _ _ 2)
        _ ≤ (L_out z) ^ 2 * (R_out + M_K) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff_dist 2) (sq_nonneg _)
        _ = (R_out + M_K) ^ 2 * (L_out z) ^ 2 := by ring
    have hmeas_diff : Measurable fun z : ℝ ↦
        Real.log (asymQuadDensity a b ϑ z) - Real.log (asymQuadDensity a b θ z) :=
      ((measurable_asymQuadDensity a b ϑ).log).sub ((measurable_asymQuadDensity a b θ).log)
    have hint_sq : Integrable
        (fun z : ℝ ↦ (Real.log (asymQuadDensity a b ϑ z) - Real.log (asymQuadDensity a b θ z)) ^ 2)
        (asymQuadMeasure a b θ) :=
      Integrable.mono' (hL2_int.const_mul ((R_out + M_K) ^ 2))
        (hmeas_diff.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le z)
    refine ⟨hint_sq, ?_⟩
    calc
      ∫ z : ℝ, (Real.log (asymQuadDensity a b ϑ z) - Real.log (asymQuadDensity a b θ z)) ^ 2
          ∂(asymQuadMeasure a b θ)
          ≤ ∫ z : ℝ, (R_out + M_K) ^ 2 * (L_out z) ^ 2 ∂(asymQuadMeasure a b θ) :=
        integral_mono hint_sq (hL2_int.const_mul _) hpt_le
      _ = (R_out + M_K) ^ 2 * ∫ z : ℝ, (L_out z) ^ 2 ∂(asymQuadMeasure a b θ) :=
        integral_const_mul _ _
      _ ≤ C_v := mul_le_mul_of_nonneg_left hL2_bound (sq_nonneg _)
  · have _ : IsProbabilityMeasure (asymQuadMeasure a b θ) := isProb_asymQuadMeasure ha hb θ
    have hpt (z : ℝ) :
        Real.log (asymQuadDensity a b ϑ z) - Real.log (asymQuadDensity a b θ z) ≤
          (ϑ.ofLp 0 - θ.ofLp 0) * (asymQuadScore a b θ z).ofLp 0 -
            (a_min / 2) * ‖ϑ - θ‖ ^ 2 := by
      have h := (log_asymQuadDensity_taylor ha hb θ ϑ z).2
      rw [fin1_inner_eq, PiLp.sub_apply] at h
      linarith only [h]
    have hshift : (fun z : ℝ ↦ (asymQuadScore a b θ z).ofLp 0) =
        fun z ↦ (asymQuadScore a b 0 (z - θ.ofLp 0)).ofLp 0 := by
      ext z; simp only [asymQuadScore_apply, PiLp.zero_apply, sub_zero, sub_nonneg]
    have hsc_int : Integrable (fun z : ℝ ↦ (asymQuadScore a b θ z).ofLp 0)
        (asymQuadMeasure a b θ) := by
      rw [hshift]
      exact integrable_sub_asymQuadMeasure ha hb θ
        (fun t ↦ (asymQuadScore a b 0 t).ofLp 0) (integral_score0_zero ha hb).1
    have hsc_mean : ∫ z : ℝ, (asymQuadScore a b θ z).ofLp 0 ∂(asymQuadMeasure a b θ) = 0 := by
      rw [hshift, integral_sub_asymQuadMeasure ha hb θ (fun t ↦ (asymQuadScore a b 0 t).ofLp 0),
        (integral_score0_zero ha hb).2]
    have hlog_int : Integrable
        (fun z : ℝ ↦ Real.log (asymQuadDensity a b ϑ z) - Real.log (asymQuadDensity a b θ z))
        (asymQuadMeasure a b θ) := by
      have hL2_int := (hL2_bound_of_mem hθ).1
      have hθ_out : θ ∈ K_out := by
        rw [Metric.mem_closedBall, dist_zero_right, fin1_norm_eq_abs]
        exact (hK_M θ hθ).trans hR_ge_M
      have hmeas_diff : Measurable fun z : ℝ ↦
          Real.log (asymQuadDensity a b ϑ z) - Real.log (asymQuadDensity a b θ z) :=
        ((measurable_asymQuadDensity a b ϑ).log).sub ((measurable_asymQuadDensity a b θ).log)
      have hL1 : Integrable L_out (asymQuadMeasure a b θ) :=
        ((memLp_two_iff_integrable_sq hL_meas.aestronglyMeasurable).mpr hL2_int).integrable
          one_le_two
      exact Integrable.mono' (hL1.mul_const ‖ϑ - θ‖) hmeas_diff.aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hLip_out hϑ hθ_out z)
    have hub_int : Integrable
        (fun z : ℝ ↦ (ϑ.ofLp 0 - θ.ofLp 0) * (asymQuadScore a b θ z).ofLp 0 -
          (a_min / 2) * ‖ϑ - θ‖ ^ 2) (asymQuadMeasure a b θ) :=
      (hsc_int.const_mul _).sub (integrable_const _)
    have hint_le := integral_mono hlog_int hub_int hpt
    rw [integral_sub (hsc_int.const_mul _) (integrable_const _), integral_const_mul, hsc_mean,
      mul_zero, zero_sub, integral_const, probReal_univ, one_smul] at hint_le
    have h1 : a_min * δ ^ 2 ≤ a_min * ‖ϑ - θ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hdist 2) ha_min_pos.le
    have hη_le : η ≤ a_min * δ ^ 2 / 4 := min_le_right _ _
    linarith only [hint_le, h1, hη_le]

/-- **Regularity of the `C^{1,1}` asymmetric-quadratic location model**: for any `0 < a` and
`0 < b`, the family `{P_θ : θ ∈ ℝ^1}` satisfies all clauses of `IsRegularIIDModel`. -/
theorem isRegularIIDModel_asymQuad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsRegularIIDModel (volume : Measure ℝ) (asymQuadMeasure a b) univ (asymQuadDensity a b)
      (asymQuadScore a b) (asymQuadFisherInfo a b) where
  isOpen_paramSet := isOpen_univ
  pos_density _ _ z := asymQuadDensity_pos ha hb _ z
  measurable_density θ _ := measurable_asymQuadDensity a b θ
  eq_withDensity _ _ := rfl
  isProb θ _ := isProb_asymQuadMeasure ha hb θ
  hasFDerivAt_log_density θ _ z := hasFDerivAt_log_asymQuadDensity ha hb θ z
  continuousOn_log_density z := fun θ _ ↦
    (hasFDerivAt_log_asymQuadDensity ha hb θ z).continuousAt.continuousWithinAt
  measurable_score θ _ := measurable_asymQuadScore a b θ
  integral_score_eq_zero θ _ := by
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hfn (z : ℝ) : asymQuadScore a b θ z =
        ((asymQuadScore a b 0 (z - θ.ofLp 0)).ofLp 0) • e₀ := by
      ext i
      simp only [asymQuadScore_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, e₀, mul_one,
        sub_zero, sub_nonneg]
    simp_rw [hfn]
    rw [integral_sub_asymQuadMeasure ha hb θ (fun t ↦ ((asymQuadScore a b 0 t).ofLp 0) • e₀),
      integral_smul_const, (integral_score0_zero ha hb).2, zero_smul]
  covMatrix_score θ _ := asymQuad_covMatrix_score ha hb θ
  posDef_fisherInfo θ _ := by
    rw [asymQuadFisherInfo_def]
    refine ⟨by ext i j; simp, fun x hx ↦ ?_⟩
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_one,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_one]
    simp only [star_trivial, Matrix.of_apply]
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (Finsupp.ext fun i ↦ by rw [Fin.fin_one_eq_zero i, h0]; rfl)
    have hv := asymQuadFisherVal_pos ha hb
    nlinarith only [hv, sq_pos_of_ne_zero hx0]
  continuousOn_fisherInfo := by
    rw [show asymQuadFisherInfo a b = fun _ ↦ Matrix.of fun _ _ ↦ asymQuadFisherVal a b from
      funext fun _ ↦ asymQuadFisherInfo_def a b _]
    exact continuousOn_const
  score_cube_bound K _ _ := asymQuad_score_cube_bound ha hb K
  local_score_and_concavity _ _ := by
    let M₀ : ℝ := max a b
    let κ₀ : ℝ := min a b
    have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
    have hκ₀_pos : 0 < κ₀ := by dsimp [κ₀]; positivity
    have hCexp_nn : 0 ≤ (asymQuadNormConst a b)⁻¹ * |b - a| :=
      mul_nonneg (inv_nonneg.mpr (asymQuadNormConst_pos ha hb).le) (abs_nonneg _)
    refine ⟨1, zero_lt_one, subset_univ _, fun _ ↦ M₀, fun _ ↦ κ₀, M₀ ^ 2,
      (asymQuadNormConst a b)⁻¹ * |b - a|, κ₀, κ₀ ^ 2,
      measurable_const, fun _ ↦ hM₀_pos.le, measurable_const, hκ₀_pos, hCexp_nn,
      fun θ _ ↦ ?_, fun θ _ ↦ ?_, fun z θ₁ _ θ₂ _ ↦ ?_, fun θ _ ϑ _ ↦ ?_, fun z θ₁ _ θ₂ _ ↦ ?_⟩
    · have _ : IsProbabilityMeasure (asymQuadMeasure a b θ) := isProb_asymQuadMeasure ha hb θ
      exact ⟨integrable_const _, by simp⟩
    · have _ : IsProbabilityMeasure (asymQuadMeasure a b θ) := isProb_asymQuadMeasure ha hb θ
      exact ⟨integrable_const _, by simp, by simp⟩
    · rw [fin1_norm_eq_abs, fin1_norm_eq_abs, PiLp.sub_apply, PiLp.sub_apply,
        asymQuadScore_apply, asymQuadScore_apply]
      have hsc := abs_asymQuadScore0_sub_le ha hb (z - θ₁.ofLp 0) (z - θ₂.ofLp 0)
      simpa [sub_nonneg, sub_sub_sub_cancel_left, abs_sub_comm (θ₂.ofLp 0) (θ₁.ofLp 0)] using hsc
    · exact asymQuad_expectation_remainder_le ha hb θ ϑ
    · have ht := (log_asymQuadDensity_taylor ha hb θ₁ θ₂ z).2
      dsimp only [κ₀]; linarith only [ht]
  wald_outer_separation K _ hK_comp δ hδ := asymQuad_wald_outer_separation ha hb K hK_comp hδ

/-- **Refutation of `HasTwiceDiffLikelihood` for the asymmetric-quadratic location family**:
when `0 < a < b`, the score `ϑ ↦ asymQuadScore a b ϑ (θ₀.ofLp 0)` has distinct left and right
directional derivatives `-a ≠ -b` at `ϑ = θ₀`, so no `obsInfoOne` can witness
`HasTwiceDiffLikelihood` at any `θ₀ : EuclideanSpace ℝ (Fin 1)`. -/
theorem not_hasTwiceDiffLikelihood_asymQuad {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ (θ₀ : EuclideanSpace ℝ (Fin 1))
      (obsInfoOne : EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ),
      ¬ HasTwiceDiffLikelihood (asymQuadMeasure a b) univ (asymQuadScore a b) θ₀ obsInfoOne := by
  intro θ₀ obsInfoOne h
  obtain ⟨r₀, hr₀, _, hdiff, _⟩ := h.exists_nhds_twiceDiff
  let z : ℝ := θ₀.ofLp 0
  have hf := hdiff z θ₀ (Metric.mem_closedBall_self hr₀.le)
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ θ₀ + t • e₀
  have hγ : HasDerivAt γ e₀ 0 := by
    simpa [γ] using (((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add θ₀)
  have hγ0 : γ 0 = θ₀ := by simp [γ]
  let f' : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    -Matrix.toEuclideanCLM (𝕜 := ℝ) (obsInfoOne θ₀ z)
  have hf0 : HasFDerivAt (fun ϑ ↦ asymQuadScore a b ϑ z) f' (γ 0) := by
    change HasFDerivAt (fun ϑ ↦ asymQuadScore a b ϑ z) f' θ₀ at hf
    rwa [hγ0]
  let s : ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) (f' e₀)
  have hcomp : HasDerivAt
      (fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) (asymQuadScore a b (γ t) z)) s 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt.comp_hasDerivAt 0
      (hf0.comp_hasDerivAt 0 hγ)
  let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then -a * t else -b * t
  have hg_eq : (fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0)
      (asymQuadScore a b (γ t) z)) = g := by
    ext t
    simp only [EuclideanSpace.coe_proj, asymQuadScore_apply, γ, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e₀, mul_one, z, add_le_iff_nonpos_right]
    dsimp [g]
    split_ifs <;> ring
  rw [hg_eq] at hcomp
  have hsl : Tendsto (slope g 0) (𝓝[≠] 0) (𝓝 s) := hasDerivAt_iff_tendsto_slope.mp hcomp
  let negSeq : ℕ → ℝ := fun n ↦ -((n : ℝ) + 1)⁻¹
  let posSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hpos0 : Tendsto posSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hneg_tend : Tendsto negSeq atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ ?_)
    · simpa [negSeq, posSeq] using hpos0.neg
    · exact neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hpos_tend : Tendsto posSeq atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpos0
      (Eventually.of_forall fun n ↦ ?_)
    exact inv_ne_zero (by positivity)
  have hneg_slope : (fun n : ℕ ↦ slope g 0 (negSeq n)) = fun _ ↦ -a := by
    ext n
    have hlt : negSeq n < 0 := neg_lt_zero.mpr (inv_pos.mpr (by positivity))
    simp only [slope_def_field, g, ite_eq_left_iff.mpr (fun hk ↦ absurd hlt.le hk),
      ite_eq_left_iff.mpr (fun hk ↦ absurd (le_rfl : (0 : ℝ) ≤ 0) hk), mul_zero, sub_zero]
    field_simp [hlt.ne]
  have hpos_slope : (fun n : ℕ ↦ slope g 0 (posSeq n)) = fun _ ↦ -b := by
    ext n
    have hgt : 0 < posSeq n := inv_pos.mpr (by positivity)
    simp only [slope_def_field, g, ite_eq_right_iff.mpr (fun hk ↦ absurd hk (not_le.mpr hgt)),
      ite_eq_left_iff.mpr (fun hk ↦ absurd (le_rfl : (0 : ℝ) ≤ 0) hk), mul_zero, sub_zero]
    field_simp [hgt.ne']
  have hsa : s = -a := by
    have h1 := hsl.comp hneg_tend
    rw [Function.comp_def, hneg_slope] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hsb : s = -b := by
    have h1 := hsl.comp hpos_tend
    rw [Function.comp_def, hpos_slope] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  linarith only [hsa, hsb, hab]

end AsymQuadRegularity

end Papers.arxiv_2507_09007
