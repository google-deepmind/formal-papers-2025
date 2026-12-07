module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Giacomo Dimarco, Federica
   Ferrarese, Lorenzo Pareschi, "Robust feedback control of collisional plasma dynamics in
   presence of uncertainties", arXiv:2505.19992 (v2), https://arxiv.org/abs/2505.19992. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.VlasovPoisson
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# 2D Vlasov–Poisson–BGK Model and Continuous Optimal Control Formulation

Formalization of Section 2.1 and the BGK relaxation properties of Section 2.2 from
Albi, Dimarco, Ferrarese, and Pareschi (`arXiv:2505.19992v2`):

1. **Planar Lorentz force and macroscopic moments**: the orthogonal magnetic cross product
   `v × (0, 0, B)`, Lorentz acceleration field `E(t, x) + v × B(t, x)`, zero magnetic work,
   charge density (bridged to `KineticTransport.vlasovMacroscopicDensity`), mean velocity, and
   2D kinetic temperature.
2. **2D Maxwellian and BGK collision operator**: exact moment conservation (mass, momentum,
   temperature/energy) proved via product Gaussian measures, and conservation along the
   exponential relaxation step.
3. **Continuous robust optimal control functional**: running moment-tracking and variance costs,
   unified statistical robustness operator `statOperator` covering both probability expectation
   and worst-case boundary-temperature selection, and the continuous objective functional.

## Main declarations

* `Papers.«arxiv-2505.19992».orthogonalCrossB`,
  `Papers.«arxiv-2505.19992».orthogonalCrossB_inner_self`,
  `Papers.«arxiv-2505.19992».lorentzForce`
* `Papers.«arxiv-2505.19992».chargeDensity`, `Papers.«arxiv-2505.19992».meanVelocity`,
  `Papers.«arxiv-2505.19992».temperature`
* `Papers.«arxiv-2505.19992».localMaxwellian`, `Papers.«arxiv-2505.19992».bgkOperator`,
  `Papers.«arxiv-2505.19992».relaxationStep`
* `Papers.«arxiv-2505.19992».integral_localMaxwellian`,
  `Papers.«arxiv-2505.19992».integral_smul_localMaxwellian`,
  `Papers.«arxiv-2505.19992».integral_norm_sq_sub_localMaxwellian`,
  `Papers.«arxiv-2505.19992».bgkOperator_conserves_moments`,
  `Papers.«arxiv-2505.19992».relaxationStep_conserves_moments`,
  `Papers.«arxiv-2505.19992».hasDerivAt_relaxationStep_eq_bgkOperator`
* `Papers.«arxiv-2505.19992».linearDiscrepancyD`,
  `Papers.«arxiv-2505.19992».introControlObjective`,
  `Papers.«arxiv-2505.19992».statOperator`, `Papers.«arxiv-2505.19992».expectationOperator`,
  `Papers.«arxiv-2505.19992».worstCaseOperator`,
  `Papers.«arxiv-2505.19992».continuousControlObjective`

## Source correspondence

* `ADFP.tex` (`arXiv:2505.19992v2`):
  `\eqref{eq:control_pb}`–`\eqref{eq:D_continuos}`,
  `\label{sec:problem_setting}` (`\eqref{eq:density}`–`\eqref{eq:R_max}`), and
  `\eqref{collision}`, `\eqref{eq:collision_step}` in `\label{sec:num_methods}`.
-/

public section

namespace Papers.arxiv_2505_19992

open MeasureTheory ProbabilityTheory PaperLib.Analysis
open scoped Real ENNReal NNReal

local notation "Ed2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Planar Lorentz force and macroscopic moments -/

section PlanarDynamics

/-- Planar cross product `v × (0, 0, B) = (B * v_y, -B * v_x)` for an orthogonal external
magnetic field aligned along the third axis. -/
noncomputable def orthogonalCrossB (v : Ed2) (B : ℝ) : Ed2 :=
  WithLp.toLp 2 ![B * v 1, -B * v 0]

lemma orthogonalCrossB_def (v : Ed2) (B : ℝ) :
    orthogonalCrossB v B = WithLp.toLp 2 ![B * v 1, -B * v 0] := by rfl

@[simp, grind =]
lemma orthogonalCrossB_zero_comp (v : Ed2) (B : ℝ) :
    orthogonalCrossB v B 0 = B * v 1 := by rfl

@[simp, grind =]
lemma orthogonalCrossB_one_comp (v : Ed2) (B : ℝ) :
    orthogonalCrossB v B 1 = -B * v 0 := by
  simp [orthogonalCrossB_def]

@[simp, grind =]
lemma orthogonalCrossB_zero_field (v : Ed2) : orthogonalCrossB v 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Orthogonality of the planar Lorentz magnetic force: `⟪v, v × (0, 0, B)⟫ = 0`, so the
magnetic field performs zero work on particle kinetic energy. -/
theorem orthogonalCrossB_inner_self (v : Ed2) (B : ℝ) :
    inner ℝ v (orthogonalCrossB v B) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, orthogonalCrossB_zero_comp,
    orthogonalCrossB_one_comp]
  ring

/-- Total Lorentz acceleration `E(t, x) + v × (0, 0, B(t, x))` acting on electrons in the
perpendicular phase-space plane. -/
noncomputable def lorentzForce (E : ℝ → Ed2 → Ed2) (B : ℝ → Ed2 → ℝ) (t : ℝ)
    (x v : Ed2) : Ed2 :=
  E t x + orthogonalCrossB v (B t x)

lemma lorentzForce_def (E : ℝ → Ed2 → Ed2) (B : ℝ → Ed2 → ℝ) :
    lorentzForce E B = fun t x v ↦ E t x + orthogonalCrossB v (B t x) := by rfl

@[simp, grind =]
lemma lorentzForce_apply (E : ℝ → Ed2 → Ed2) (B : ℝ → Ed2 → ℝ) (t : ℝ) (x v : Ed2) :
    lorentzForce E B t x v = E t x + orthogonalCrossB v (B t x) := by rfl

/-- Charge density `ρ(f) = ∫ v, f v` on `Ed2`. -/
noncomputable def chargeDensity (f : Ed2 → ℝ) : ℝ := ∫ v : Ed2, f v

lemma chargeDensity_def (f : Ed2 → ℝ) : chargeDensity f = ∫ v : Ed2, f v := by rfl

/-- Bridge between `chargeDensity (f t x)` and `KineticTransport.vlasovMacroscopicDensity 2 f t x`.
-/
theorem chargeDensity_eq_vlasovMacroscopicDensity (f : ℝ → Ed2 → Ed2 → ℝ) (t : ℝ) (x : Ed2) :
    chargeDensity (f t x) = KineticTransport.vlasovMacroscopicDensity 2 f t x := by
  rw [chargeDensity_def, KineticTransport.vlasovMacroscopicDensity_def]

/-- Mean velocity `U(f) = (ρ(f))⁻¹ • ∫ v, f v • v` on `Ed2`. -/
noncomputable def meanVelocity (f : Ed2 → ℝ) : Ed2 :=
  (chargeDensity f)⁻¹ • ∫ v : Ed2, f v • v

lemma meanVelocity_def (f : Ed2 → ℝ) :
    meanVelocity f = (chargeDensity f)⁻¹ • ∫ v : Ed2, f v • v := by rfl

/-- Planar kinetic temperature `T(f) = (2 * ρ(f))⁻¹ * ∫ v, ‖v - U(f)‖^2 * f v` on `Ed2`. -/
noncomputable def temperature (f : Ed2 → ℝ) : ℝ :=
  (2 * chargeDensity f)⁻¹ * ∫ v : Ed2, ‖v - meanVelocity f‖ ^ 2 * f v

lemma temperature_def (f : Ed2 → ℝ) :
    temperature f = (2 * chargeDensity f)⁻¹ * ∫ v : Ed2, ‖v - meanVelocity f‖ ^ 2 * f v := by
  rfl

/-- Local 2D Maxwellian equilibrium
`M[ρ, U, T](v) = (ρ / (2 * π * T)) * exp(-‖v - U‖^2 / (2 * T))`. -/
noncomputable def localMaxwellian (ρ : ℝ) (U : Ed2) (T : ℝ) (v : Ed2) : ℝ :=
  (ρ / (2 * Real.pi * T)) * Real.exp (-‖v - U‖ ^ 2 / (2 * T))

lemma localMaxwellian_def (ρ : ℝ) (U : Ed2) (T : ℝ) :
    localMaxwellian ρ U T =
      fun v ↦ (ρ / (2 * Real.pi * T)) * Real.exp (-‖v - U‖ ^ 2 / (2 * T)) := by rfl

@[simp, grind =]
lemma localMaxwellian_apply (ρ : ℝ) (U : Ed2) (T : ℝ) (v : Ed2) :
    localMaxwellian ρ U T v =
      (ρ / (2 * Real.pi * T)) * Real.exp (-‖v - U‖ ^ 2 / (2 * T)) := by rfl

/-- Relaxation BGK collision operator `Q(f) = μ * (M[ρ(f), U(f), T(f)] - f)`. -/
noncomputable def bgkOperator (μ : ℝ) (f : Ed2 → ℝ) (v : Ed2) : ℝ :=
  μ * (localMaxwellian (chargeDensity f) (meanVelocity f) (temperature f) v - f v)

lemma bgkOperator_def (μ : ℝ) (f : Ed2 → ℝ) :
    bgkOperator μ f =
      fun v ↦ μ * (localMaxwellian (chargeDensity f) (meanVelocity f) (temperature f) v - f v) := by
  rfl

@[simp, grind =]
lemma bgkOperator_apply (μ : ℝ) (f : Ed2 → ℝ) (v : Ed2) :
    bgkOperator μ f v =
      μ * (localMaxwellian (chargeDensity f) (meanVelocity f) (temperature f) v - f v) := by rfl

/-- Pointwise Vlasov–Poisson–BGK residual at `(t, x, v)` for fixed uncertainty `z`, coupling
the planar Lorentz transport operator with the self-consistent BGK relaxation operator
`ε⁻¹ * bgkOperator μ (f t x) v`. -/
noncomputable def vlasovBGKResidual (ε μ : ℝ)
    (E : ℝ → Ed2 → Ed2) (B : ℝ → Ed2 → ℝ) (f : ℝ → Ed2 → Ed2 → ℝ)
    (t : ℝ) (x v : Ed2) : ℝ :=
  deriv (fun s ↦ f s x v) t + fderiv ℝ (fun y ↦ f t y v) x v +
    fderiv ℝ (fun u ↦ f t x u) v (lorentzForce E B t x v) -
    ε⁻¹ * bgkOperator μ (f t x) v

lemma vlasovBGKResidual_def (ε μ : ℝ)
    (E : ℝ → Ed2 → Ed2) (B : ℝ → Ed2 → ℝ) (f : ℝ → Ed2 → Ed2 → ℝ)
    (t : ℝ) (x v : Ed2) :
    vlasovBGKResidual ε μ E B f t x v =
      deriv (fun s ↦ f s x v) t + fderiv ℝ (fun y ↦ f t y v) x v +
        fderiv ℝ (fun u ↦ f t x u) v (lorentzForce E B t x v) -
        ε⁻¹ * bgkOperator μ (f t x) v := by rfl

/-- When `B = 0`, the transport part of `vlasovBGKResidual` coincides with
`KineticTransport.vlasovTransportEval 2 E f`. -/
theorem vlasovBGKResidual_zero_field (ε μ : ℝ)
    (E : ℝ → Ed2 → Ed2) (f : ℝ → Ed2 → Ed2 → ℝ) (t : ℝ) (x v : Ed2) :
    vlasovBGKResidual ε μ E (fun _ _ ↦ 0) f t x v =
      KineticTransport.vlasovTransportEval 2 E f t x v -
        ε⁻¹ * bgkOperator μ (f t x) v := by
  simp [vlasovBGKResidual_def]

end PlanarDynamics

/-! ### 2. Local 2D Maxwellian and BGK moment conservation -/

section BGKMomentConservation

/-- Exact exponential BGK relaxation step `f* = exp(-ν * h) * f + (1 - exp(-ν * h)) * M(f)`. -/
noncomputable def relaxationStep (ν h : ℝ) (f : Ed2 → ℝ) (v : Ed2) : ℝ :=
  Real.exp (-ν * h) * f v +
    (1 - Real.exp (-ν * h)) * localMaxwellian (chargeDensity f) (meanVelocity f) (temperature f) v

lemma relaxationStep_def (ν h : ℝ) (f : Ed2 → ℝ) :
    relaxationStep ν h f = fun v ↦ Real.exp (-ν * h) * f v +
      (1 - Real.exp (-ν * h)) *
        localMaxwellian (chargeDensity f) (meanVelocity f) (temperature f) v := by rfl

@[simp, grind =]
lemma relaxationStep_apply (ν h : ℝ) (f : Ed2 → ℝ) (v : Ed2) :
    relaxationStep ν h f v = Real.exp (-ν * h) * f v +
      (1 - Real.exp (-ν * h)) *
        localMaxwellian (chargeDensity f) (meanVelocity f) (temperature f) v := by rfl

private lemma ed2_norm_sq_eq (v U : Ed2) :
    ‖v - U‖ ^ 2 = (v 0 - U 0) ^ 2 + (v 1 - U 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma localMaxwellian_eq_mul_gaussianPDFReal (ρ : ℝ) (U : Ed2) {T : ℝ} (hT : 0 < T)
    (v : Ed2) :
    localMaxwellian ρ U T v =
      ρ * (gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) (v 0) *
        gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) (v 1)) := by
  rw [localMaxwellian_apply, ed2_norm_sq_eq]
  have hsqrt : √(2 * Real.pi * T) ^ 2 = 2 * Real.pi * T := Real.sq_sqrt (by positivity)
  have hexp :
      Real.exp (-((v 0 - U 0) ^ 2 + (v 1 - U 1) ^ 2) / (2 * T)) =
        Real.exp (-(v 0 - U 0) ^ 2 / (2 * T)) * Real.exp (-(v 1 - U 1) ^ 2 / (2 * T)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  have hpiT : 2 * Real.pi * T ≠ 0 := by positivity
  have hsq : √(2 * Real.pi * T) ≠ 0 := by positivity
  calc
    ρ / (2 * Real.pi * T) *
        (Real.exp (-(v 0 - U 0) ^ 2 / (2 * T)) * Real.exp (-(v 1 - U 1) ^ 2 / (2 * T)))
        = ρ * ((√(2 * Real.pi * T))⁻¹ * Real.exp (-(v 0 - U 0) ^ 2 / (2 * T)) *
            ((√(2 * Real.pi * T))⁻¹ * Real.exp (-(v 1 - U 1) ^ 2 / (2 * T)))) := by
          field_simp [hpiT, hsq]
          rw [hsqrt]
          ring

private noncomputable def ed2ToProd : Ed2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_ed2ToProd : MeasurePreserving ed2ToProd volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma ed2ToProd_symm_comp_zero (p : ℝ × ℝ) : (ed2ToProd.symm p) 0 = p.1 := by
  simp [ed2ToProd]

private lemma ed2ToProd_symm_comp_one (p : ℝ × ℝ) : (ed2ToProd.symm p) 1 = p.2 := by
  simp [ed2ToProd]

private lemma nnreal_ne_zero_of_pos {T : ℝ} (hT : 0 < T) : (⟨T, hT.le⟩ : ℝ≥0) ≠ 0 :=
  fun h ↦ hT.ne' (congrArg Subtype.val h)

private lemma integrable_gaussianPDFReal_prod (μ₀ μ₁ : ℝ) (v : ℝ≥0) :
    Integrable (fun p : ℝ × ℝ ↦ gaussianPDFReal μ₀ v p.1 * gaussianPDFReal μ₁ v p.2) :=
  (integrable_gaussianPDFReal μ₀ v).mul_prod (integrable_gaussianPDFReal μ₁ v)

private lemma integrable_id_mul_gaussianPDFReal (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal μ (⟨T, hT.le⟩ : ℝ≥0) x) := by
  let vT : ℝ≥0 := ⟨T, hT.le⟩
  have hv : vT ≠ 0 := nnreal_ne_zero_of_pos hT
  have hm : MemLp id 1 (gaussianReal μ vT) := memLp_id_gaussianReal 1
  have hint : Integrable (fun x : ℝ ↦ x) (gaussianReal μ vT) := memLp_one_iff_integrable.mp hm
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hint
  simpa [toReal_gaussianPDF, mul_comm, smul_eq_mul] using hint

private lemma integrable_sq_sub_mul_gaussianPDFReal (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun x : ℝ ↦ (x - μ) ^ 2 * gaussianPDFReal μ (⟨T, hT.le⟩ : ℝ≥0) x) := by
  let vT : ℝ≥0 := ⟨T, hT.le⟩
  have hv : vT ≠ 0 := nnreal_ne_zero_of_pos hT
  have hm : MemLp id 2 (gaussianReal μ vT) := memLp_id_gaussianReal 2
  have hm_sub : MemLp (fun x : ℝ ↦ x - μ) 2 (gaussianReal μ vT) := hm.sub (memLp_const μ)
  have hint : Integrable (fun x : ℝ ↦ (x - μ) ^ 2) (gaussianReal μ vT) := by
    simpa [Real.norm_eq_abs, sq_abs] using hm_sub.integrable_sq
  rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff
    (measurable_gaussianPDF _ _) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hint
  simpa [toReal_gaussianPDF, mul_comm, smul_eq_mul] using hint

private lemma integral_id_mul_gaussianPDFReal (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ, x * gaussianPDFReal μ (⟨T, hT.le⟩ : ℝ≥0) x = μ := by
  let vT : ℝ≥0 := ⟨T, hT.le⟩
  have hv : vT ≠ 0 := nnreal_ne_zero_of_pos hT
  calc
    ∫ x : ℝ, x * gaussianPDFReal μ vT x
        = ∫ x : ℝ, gaussianPDFReal μ vT x • x := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp [mul_comm, smul_eq_mul]
    _ = ∫ x : ℝ, x ∂gaussianReal μ vT := (integral_gaussianReal_eq_integral_smul hv).symm
    _ = μ := integral_id_gaussianReal

private lemma integral_sq_sub_mul_gaussianPDFReal (μ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ x : ℝ, (x - μ) ^ 2 * gaussianPDFReal μ (⟨T, hT.le⟩ : ℝ≥0) x = T := by
  let vT : ℝ≥0 := ⟨T, hT.le⟩
  have hv : vT ≠ 0 := nnreal_ne_zero_of_pos hT
  calc
    ∫ x : ℝ, (x - μ) ^ 2 * gaussianPDFReal μ vT x
        = ∫ x : ℝ, gaussianPDFReal μ vT x • (x - μ) ^ 2 := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          simp [mul_comm, smul_eq_mul]
    _ = ∫ x : ℝ, (x - μ) ^ 2 ∂gaussianReal μ vT :=
          (integral_gaussianReal_eq_integral_smul hv).symm
    _ = Var[fun x ↦ x; gaussianReal μ vT] := by
          rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal]
    _ = T := by rw [variance_fun_id_gaussianReal]; rfl

/-- Integrability of the 2D local Maxwellian on `Ed2` whenever `0 < T`. -/
theorem integrable_localMaxwellian (ρ : ℝ) (U : Ed2) {T : ℝ} (hT : 0 < T) :
    Integrable (localMaxwellian ρ U T) := by
  rw [← volume_preserving_ed2ToProd.symm.integrable_comp_emb ed2ToProd.symm.measurableEmbedding]
  have heq : (localMaxwellian ρ U T ∘ ed2ToProd.symm) =
      fun p : ℝ × ℝ ↦
        ρ * (gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1 *
          gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2) := by
    ext p
    dsimp only [Function.comp_apply]
    rw [localMaxwellian_eq_mul_gaussianPDFReal ρ U hT, ed2ToProd_symm_comp_zero,
      ed2ToProd_symm_comp_one]
  rw [heq]
  exact (integrable_gaussianPDFReal_prod (U 0) (U 1) (⟨T, hT.le⟩ : ℝ≥0)).const_mul ρ

/-- Mass of the 2D local Maxwellian: `∫ v, M[ρ, U, T](v) = ρ` for `0 < T`. -/
theorem integral_localMaxwellian (ρ : ℝ) (U : Ed2) {T : ℝ} (hT : 0 < T) :
    ∫ v : Ed2, localMaxwellian ρ U T v = ρ := by
  have hv : (⟨T, hT.le⟩ : ℝ≥0) ≠ 0 := nnreal_ne_zero_of_pos hT
  rw [← volume_preserving_ed2ToProd.symm.integral_comp'
    (fun v : Ed2 ↦ localMaxwellian ρ U T v)]
  have heq : (fun p : ℝ × ℝ ↦ localMaxwellian ρ U T (ed2ToProd.symm p)) =
      fun p : ℝ × ℝ ↦
        ρ * (gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1 *
          gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2) := by
    ext p
    rw [localMaxwellian_eq_mul_gaussianPDFReal ρ U hT, ed2ToProd_symm_comp_zero,
      ed2ToProd_symm_comp_one]
  rw [heq, integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0))
      (gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0)),
    integral_gaussianPDFReal_eq_one (U 0) hv, integral_gaussianPDFReal_eq_one (U 1) hv,
    mul_one, mul_one]

/-- Integrability of `v ↦ M[ρ, U, T](v) • v` on `Ed2` when `0 < T`. -/
theorem integrable_smul_localMaxwellian (ρ : ℝ) (U : Ed2) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : Ed2 ↦ localMaxwellian ρ U T v • v) := by
  rw [← volume_preserving_ed2ToProd.symm.integrable_comp_emb ed2ToProd.symm.measurableEmbedding]
  have hcomp : ∀ i : Fin 2, Integrable (fun p : ℝ × ℝ ↦
      localMaxwellian ρ U T (ed2ToProd.symm p) * (ed2ToProd.symm p) i) := by
    intro i
    fin_cases i <;> dsimp
    · have heq : (fun p : ℝ × ℝ ↦
          localMaxwellian ρ U T (ed2ToProd.symm p) * (ed2ToProd.symm p) 0) =
          fun p : ℝ × ℝ ↦ ρ * ((p.1 * gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1) *
            gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2) := by
        ext p
        rw [localMaxwellian_eq_mul_gaussianPDFReal ρ U hT, ed2ToProd_symm_comp_zero,
          ed2ToProd_symm_comp_one]
        ring
      rw [heq]
      exact ((integrable_id_mul_gaussianPDFReal (U 0) hT).mul_prod
        (integrable_gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0))).const_mul ρ
    · have heq : (fun p : ℝ × ℝ ↦
          localMaxwellian ρ U T (ed2ToProd.symm p) * (ed2ToProd.symm p) 1) =
          fun p : ℝ × ℝ ↦ ρ * (gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1 *
            (p.2 * gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2)) := by
        ext p
        rw [localMaxwellian_eq_mul_gaussianPDFReal ρ U hT, ed2ToProd_symm_comp_zero,
          ed2ToProd_symm_comp_one]
        ring
      rw [heq]
      exact ((integrable_gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0)).mul_prod
        (integrable_id_mul_gaussianPDFReal (U 1) hT)).const_mul ρ
  have hpi : Integrable (fun p : ℝ × ℝ ↦
      fun i : Fin 2 ↦ localMaxwellian ρ U T (ed2ToProd.symm p) * (ed2ToProd.symm p) i) := by
    have heq : (fun p : ℝ × ℝ ↦
        fun i : Fin 2 ↦ localMaxwellian ρ U T (ed2ToProd.symm p) * (ed2ToProd.symm p) i) =
        fun p : ℝ × ℝ ↦
          (localMaxwellian ρ U T (ed2ToProd.symm p) * (ed2ToProd.symm p) 0) •
            Pi.single 0 (1 : ℝ) +
          (localMaxwellian ρ U T (ed2ToProd.symm p) * (ed2ToProd.symm p) 1) •
            Pi.single 1 (1 : ℝ) := by
      funext p
      ext j
      fin_cases j <;> simp
    rw [heq]
    exact ((hcomp 0).smul_const _).add ((hcomp 1).smul_const _)
  let equivCLM : (Fin 2 → ℝ) →L[ℝ] Ed2 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hcomp_eq : ((fun v : Ed2 ↦ localMaxwellian ρ U T v • v) ∘ ed2ToProd.symm) =
      fun p : ℝ × ℝ ↦ equivCLM (fun i : Fin 2 ↦
        localMaxwellian ρ U T (ed2ToProd.symm p) * (ed2ToProd.symm p) i) := by
    funext p
    ext i
    simp [equivCLM]
  rw [hcomp_eq]
  exact equivCLM.integrable_comp hpi

/-- Momentum of the 2D local Maxwellian: `∫ v, M[ρ, U, T](v) • v = ρ • U` for `0 < T`. -/
theorem integral_smul_localMaxwellian (ρ : ℝ) (U : Ed2) {T : ℝ} (hT : 0 < T) :
    ∫ v : Ed2, localMaxwellian ρ U T v • v = ρ • U := by
  have hv : (⟨T, hT.le⟩ : ℝ≥0) ≠ 0 := nnreal_ne_zero_of_pos hT
  have hint := integrable_smul_localMaxwellian ρ U hT
  ext i
  have hcoord : (∫ v : Ed2, localMaxwellian ρ U T v • v) i =
      ∫ v : Ed2, localMaxwellian ρ U T v * v i := by
    let proj : Ed2 →L[ℝ] ℝ := (EuclideanSpace.proj i : Ed2 →L[ℝ] ℝ)
    simpa [proj, smul_eq_mul] using (proj.integral_comp_comm hint).symm
  rw [hcoord, PiLp.smul_apply, smul_eq_mul,
    ← volume_preserving_ed2ToProd.symm.integral_comp'
      (fun v : Ed2 ↦ localMaxwellian ρ U T v * v i)]
  fin_cases i <;> dsimp
  · have heq : (fun p : ℝ × ℝ ↦
        localMaxwellian ρ U T (ed2ToProd.symm p) * (ed2ToProd.symm p) 0) =
        fun p : ℝ × ℝ ↦ ρ * ((p.1 * gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1) *
          gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2) := by
      ext p
      rw [localMaxwellian_eq_mul_gaussianPDFReal ρ U hT, ed2ToProd_symm_comp_zero,
        ed2ToProd_symm_comp_one]
      ring
    rw [heq, integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul (fun x ↦ x * gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) x)
        (gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0)),
      integral_id_mul_gaussianPDFReal (U 0) hT, integral_gaussianPDFReal_eq_one (U 1) hv,
      mul_one]
  · have heq : (fun p : ℝ × ℝ ↦
        localMaxwellian ρ U T (ed2ToProd.symm p) * (ed2ToProd.symm p) 1) =
        fun p : ℝ × ℝ ↦ ρ * (gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1 *
          (p.2 * gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2)) := by
      ext p
      rw [localMaxwellian_eq_mul_gaussianPDFReal ρ U hT, ed2ToProd_symm_comp_zero,
        ed2ToProd_symm_comp_one]
      ring
    rw [heq, integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul (gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0))
        (fun y ↦ y * gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) y),
      integral_gaussianPDFReal_eq_one (U 0) hv, integral_id_mul_gaussianPDFReal (U 1) hT,
      one_mul]

/-- Integrability of `v ↦ ‖v - U‖^2 * M[ρ, U, T](v)` on `Ed2` when `0 < T`. -/
theorem integrable_norm_sq_sub_localMaxwellian (ρ : ℝ) (U : Ed2) {T : ℝ} (hT : 0 < T) :
    Integrable (fun v : Ed2 ↦ ‖v - U‖ ^ 2 * localMaxwellian ρ U T v) := by
  rw [← volume_preserving_ed2ToProd.symm.integrable_comp_emb ed2ToProd.symm.measurableEmbedding]
  have heq : ((fun v : Ed2 ↦ ‖v - U‖ ^ 2 * localMaxwellian ρ U T v) ∘ ed2ToProd.symm) =
      fun p : ℝ × ℝ ↦
        ρ * (((p.1 - U 0) ^ 2 * gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1) *
            gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2 +
          gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1 *
            ((p.2 - U 1) ^ 2 * gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2)) := by
    ext p
    dsimp only [Function.comp_apply]
    rw [localMaxwellian_eq_mul_gaussianPDFReal ρ U hT, ed2_norm_sq_eq,
      ed2ToProd_symm_comp_zero, ed2ToProd_symm_comp_one]
    ring
  rw [heq]
  have h1 : Integrable (fun p : ℝ × ℝ ↦
      ((p.1 - U 0) ^ 2 * gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1) *
        gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2) :=
    (integrable_sq_sub_mul_gaussianPDFReal (U 0) hT).mul_prod
      (integrable_gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0))
  have h2 : Integrable (fun p : ℝ × ℝ ↦
      gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1 *
        ((p.2 - U 1) ^ 2 * gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2)) :=
    (integrable_gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0)).mul_prod
      (integrable_sq_sub_mul_gaussianPDFReal (U 1) hT)
  exact (h1.add h2).const_mul ρ

/-- Second centered velocity moment of the 2D local Maxwellian:
`∫ v, ‖v - U‖^2 * M[ρ, U, T](v) = 2 * ρ * T` for `0 < T`. -/
theorem integral_norm_sq_sub_localMaxwellian (ρ : ℝ) (U : Ed2) {T : ℝ} (hT : 0 < T) :
    ∫ v : Ed2, ‖v - U‖ ^ 2 * localMaxwellian ρ U T v = 2 * ρ * T := by
  have hv : (⟨T, hT.le⟩ : ℝ≥0) ≠ 0 := nnreal_ne_zero_of_pos hT
  rw [← volume_preserving_ed2ToProd.symm.integral_comp'
    (fun v : Ed2 ↦ ‖v - U‖ ^ 2 * localMaxwellian ρ U T v)]
  have h1 : Integrable (fun p : ℝ × ℝ ↦
      ((p.1 - U 0) ^ 2 * gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1) *
        gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2) :=
    (integrable_sq_sub_mul_gaussianPDFReal (U 0) hT).mul_prod
      (integrable_gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0))
  have h2 : Integrable (fun p : ℝ × ℝ ↦
      gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1 *
        ((p.2 - U 1) ^ 2 * gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2)) :=
    (integrable_gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0)).mul_prod
      (integrable_sq_sub_mul_gaussianPDFReal (U 1) hT)
  have heq : (fun p : ℝ × ℝ ↦
      ‖ed2ToProd.symm p - U‖ ^ 2 * localMaxwellian ρ U T (ed2ToProd.symm p)) =
      fun p : ℝ × ℝ ↦
        ρ * (((p.1 - U 0) ^ 2 * gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1) *
            gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2 +
          gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) p.1 *
            ((p.2 - U 1) ^ 2 * gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) p.2)) := by
    ext p
    rw [localMaxwellian_eq_mul_gaussianPDFReal ρ U hT, ed2_norm_sq_eq,
      ed2ToProd_symm_comp_zero, ed2ToProd_symm_comp_one]
    ring
  rw [heq, integral_const_mul, integral_add h1 h2, Measure.volume_eq_prod,
    integral_prod_mul (fun x ↦ (x - U 0) ^ 2 * gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0) x)
      (gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0)),
    integral_prod_mul (gaussianPDFReal (U 0) (⟨T, hT.le⟩ : ℝ≥0))
      (fun y ↦ (y - U 1) ^ 2 * gaussianPDFReal (U 1) (⟨T, hT.le⟩ : ℝ≥0) y),
    integral_sq_sub_mul_gaussianPDFReal (U 0) hT, integral_gaussianPDFReal_eq_one (U 1) hv,
    integral_gaussianPDFReal_eq_one (U 0) hv, integral_sq_sub_mul_gaussianPDFReal (U 1) hT]
  ring

/-- Macroscopic moments `(ρ, U, T)` of `localMaxwellian ρ U T` agree with `(ρ, U, T)` whenever
`ρ ≠ 0` and `0 < T`. -/
theorem moments_localMaxwellian {ρ : ℝ} (hρ : ρ ≠ 0) (U : Ed2) {T : ℝ} (hT : 0 < T) :
    chargeDensity (localMaxwellian ρ U T) = ρ ∧
      meanVelocity (localMaxwellian ρ U T) = U ∧
      temperature (localMaxwellian ρ U T) = T := by
  have hmass := integral_localMaxwellian ρ U hT
  have hmom := integral_smul_localMaxwellian ρ U hT
  have hU : meanVelocity (localMaxwellian ρ U T) = U := by
    rw [meanVelocity_def, chargeDensity_def, hmass, hmom, inv_smul_smul₀ hρ]
  refine ⟨hmass, hU, ?_⟩
  rw [temperature_def, chargeDensity_def, hmass, hU, integral_norm_sq_sub_localMaxwellian ρ U hT]
  have h2ρ : 2 * ρ ≠ 0 := mul_ne_zero two_ne_zero hρ
  field_simp [h2ρ]

/-- **BGK collision moment conservation**: for any phase-space velocity profile `f` with `ρ(f) ≠ 0`,
`0 < T(f)`, and finite mass, momentum, and centered second moment, the BGK operator
`bgkOperator μ f` annihilates mass, momentum, and kinetic energy. -/
theorem bgkOperator_conserves_moments (μ : ℝ) {f : Ed2 → ℝ} (hρ : chargeDensity f ≠ 0)
    (hT : 0 < temperature f) (hf0 : Integrable f)
    (hf1 : Integrable (fun v : Ed2 ↦ f v • v))
    (hf2 : Integrable (fun v : Ed2 ↦ ‖v - meanVelocity f‖ ^ 2 * f v)) :
    (∫ v : Ed2, bgkOperator μ f v = 0) ∧
      (∫ v : Ed2, bgkOperator μ f v • v = 0) ∧
      (∫ v : Ed2, ‖v - meanVelocity f‖ ^ 2 * bgkOperator μ f v = 0) ∧
      (∫ v : Ed2, ‖v‖ ^ 2 * bgkOperator μ f v = 0) := by
  set ρ := chargeDensity f
  set U := meanVelocity f
  set T := temperature f
  set M := localMaxwellian ρ U T
  have hM0 : Integrable M := integrable_localMaxwellian ρ U hT
  have hM1 : Integrable (fun v : Ed2 ↦ M v • v) := integrable_smul_localMaxwellian ρ U hT
  have hM2 : Integrable (fun v : Ed2 ↦ ‖v - U‖ ^ 2 * M v) :=
    integrable_norm_sq_sub_localMaxwellian ρ U hT
  have h0 : ∫ v : Ed2, bgkOperator μ f v = 0 := by
    simp only [bgkOperator_def]
    rw [integral_const_mul, integral_sub hM0 hf0, integral_localMaxwellian ρ U hT,
      ← chargeDensity_def, sub_self, mul_zero]
  have h1 : ∫ v : Ed2, bgkOperator μ f v • v = 0 := by
    have heq : (fun v : Ed2 ↦ bgkOperator μ f v • v) =
        fun v ↦ μ • (M v • v - f v • v) := by
      funext v
      rw [bgkOperator_apply]
      dsimp only [M, ρ, U, T]
      rw [mul_sub, sub_smul, mul_smul, mul_smul, smul_sub]
    rw [heq, integral_smul, integral_sub hM1 hf1, integral_smul_localMaxwellian ρ U hT]
    have hmom : ∫ v : Ed2, f v • v = ρ • U := by
      change ∫ v : Ed2, f v • v = chargeDensity f • meanVelocity f
      rw [meanVelocity_def, smul_inv_smul₀ hρ]
    rw [hmom, sub_self, smul_zero]
  have h2 : ∫ v : Ed2, ‖v - U‖ ^ 2 * bgkOperator μ f v = 0 := by
    have heq : (fun v : Ed2 ↦ ‖v - U‖ ^ 2 * bgkOperator μ f v) =
        fun v ↦ μ * (‖v - U‖ ^ 2 * M v - ‖v - U‖ ^ 2 * f v) := by
      funext v
      rw [bgkOperator_apply]
      change ‖v - U‖ ^ 2 * (μ * (M v - f v)) = μ * (‖v - U‖ ^ 2 * M v - ‖v - U‖ ^ 2 * f v)
      ring
    rw [heq, integral_const_mul, integral_sub hM2 hf2,
      integral_norm_sq_sub_localMaxwellian ρ U hT]
    have henergy : ∫ v : Ed2, ‖v - U‖ ^ 2 * f v = 2 * ρ * T := by
      change ∫ v : Ed2, ‖v - meanVelocity f‖ ^ 2 * f v = 2 * chargeDensity f * temperature f
      rw [temperature_def, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hρ), one_mul]
    rw [henergy, sub_self, mul_zero]
  have hnorm_sq : ∀ v : Ed2, ‖v‖ ^ 2 = ‖v - U‖ ^ 2 + 2 * inner ℝ v U - ‖U‖ ^ 2 := by
    intro v
    have hsub := norm_sub_sq_real v U
    linarith
  have hf_inner : Integrable (fun v : Ed2 ↦ inner ℝ v U * f v) := by
    have hcomp := (innerSL ℝ U).integrable_comp hf1
    refine hcomp.congr (ae_of_all _ fun v ↦ ?_)
    simp [real_inner_comm, mul_comm]
  have hM_inner : Integrable (fun v : Ed2 ↦ inner ℝ v U * M v) := by
    have hcomp := (innerSL ℝ U).integrable_comp hM1
    refine hcomp.congr (ae_of_all _ fun v ↦ ?_)
    simp [real_inner_comm, mul_comm]
  have hQ_inner : ∫ v : Ed2, inner ℝ v U * bgkOperator μ f v = 0 := by
    have hint_Q1 : Integrable (fun v : Ed2 ↦ bgkOperator μ f v • v) := by
      have heq : (fun v : Ed2 ↦ bgkOperator μ f v • v) =
          fun v ↦ μ • (M v • v - f v • v) := by
        funext v
        rw [bgkOperator_apply]
        dsimp only [M, ρ, U, T]
        rw [mul_sub, sub_smul, mul_smul, mul_smul, smul_sub]
      rw [heq]
      exact (hM1.sub hf1).smul μ
    have hswap : (fun v : Ed2 ↦ inner ℝ v U * bgkOperator μ f v) =
        fun v ↦ (innerSL ℝ U) (bgkOperator μ f v • v) := by
      funext v
      simp [real_inner_comm, mul_comm]
    rw [hswap, (innerSL ℝ U).integral_comp_comm hint_Q1, h1, map_zero]
  have hQ2 : ∫ v : Ed2, ‖v‖ ^ 2 * bgkOperator μ f v = 0 := by
    have hint_Q : Integrable (fun v : Ed2 ↦ ‖U‖ ^ 2 * bgkOperator μ f v) := by
      have heq : (fun v : Ed2 ↦ ‖U‖ ^ 2 * bgkOperator μ f v) =
          fun v ↦ (‖U‖ ^ 2 * μ) * (M v - f v) := by
        funext v; rw [bgkOperator_apply]; ring
      rw [heq]
      exact (hM0.sub hf0).const_mul (‖U‖ ^ 2 * μ)
    have hint_Q2 : Integrable (fun v : Ed2 ↦ ‖v - U‖ ^ 2 * bgkOperator μ f v) := by
      have heq : (fun v : Ed2 ↦ ‖v - U‖ ^ 2 * bgkOperator μ f v) =
          fun v ↦ μ * (‖v - U‖ ^ 2 * M v - ‖v - U‖ ^ 2 * f v) := by
        funext v; rw [bgkOperator_apply]; ring
      rw [heq]
      exact (hM2.sub hf2).const_mul μ
    have hint_Qi : Integrable (fun v : Ed2 ↦ 2 * (inner ℝ v U * bgkOperator μ f v)) := by
      have heq : (fun v : Ed2 ↦ 2 * (inner ℝ v U * bgkOperator μ f v)) =
          fun v ↦ (2 * μ) * (inner ℝ v U * M v - inner ℝ v U * f v) := by
        funext v; rw [bgkOperator_apply]; ring
      rw [heq]
      exact (hM_inner.sub hf_inner).const_mul (2 * μ)
    have hint12 : Integrable (fun v : Ed2 ↦
        ‖v - U‖ ^ 2 * bgkOperator μ f v + 2 * (inner ℝ v U * bgkOperator μ f v)) :=
      hint_Q2.add hint_Qi
    have heq : (fun v : Ed2 ↦ ‖v‖ ^ 2 * bgkOperator μ f v) =
        fun v ↦ (‖v - U‖ ^ 2 * bgkOperator μ f v + 2 * (inner ℝ v U * bgkOperator μ f v)) -
          ‖U‖ ^ 2 * bgkOperator μ f v := by
      funext v
      rw [hnorm_sq v]
      ring
    rw [heq, integral_sub hint12 hint_Q, integral_add hint_Q2 hint_Qi,
      integral_const_mul, integral_const_mul, h2, hQ_inner, h0]
    ring
  exact ⟨h0, h1, h2, hQ2⟩

/-- **Relaxation step moment conservation**: the BGK exponential relaxation step
`f* = exp(-ν*h) * f + (1 - exp(-ν*h)) * M(f)` preserves mass, mean velocity, and temperature. -/
theorem relaxationStep_conserves_moments (ν h : ℝ) {f : Ed2 → ℝ} (hρ : chargeDensity f ≠ 0)
    (hT : 0 < temperature f) (hf0 : Integrable f)
    (hf1 : Integrable (fun v : Ed2 ↦ f v • v))
    (hf2 : Integrable (fun v : Ed2 ↦ ‖v - meanVelocity f‖ ^ 2 * f v)) :
    chargeDensity (relaxationStep ν h f) = chargeDensity f ∧
      meanVelocity (relaxationStep ν h f) = meanVelocity f ∧
      temperature (relaxationStep ν h f) = temperature f := by
  set α := Real.exp (-ν * h)
  set ρ := chargeDensity f
  set U := meanVelocity f
  set T := temperature f
  set M := localMaxwellian ρ U T
  have hM0 : Integrable M := integrable_localMaxwellian ρ U hT
  have hM1 : Integrable (fun v : Ed2 ↦ M v • v) := integrable_smul_localMaxwellian ρ U hT
  have hM2 : Integrable (fun v : Ed2 ↦ ‖v - U‖ ^ 2 * M v) :=
    integrable_norm_sq_sub_localMaxwellian ρ U hT
  have hmass : chargeDensity (relaxationStep ν h f) = ρ := by
    rw [chargeDensity_def]
    have heq : relaxationStep ν h f = fun v ↦ α * f v + (1 - α) * M v := by
      funext v; rw [relaxationStep_apply]
    rw [heq, integral_add (hf0.const_mul α) (hM0.const_mul (1 - α)),
      integral_const_mul, integral_const_mul, integral_localMaxwellian ρ U hT]
    change α * ρ + (1 - α) * ρ = ρ
    ring
  have hmom : meanVelocity (relaxationStep ν h f) = U := by
    rw [meanVelocity_def, hmass]
    have heq : (fun v : Ed2 ↦ relaxationStep ν h f v • v) =
        fun v ↦ α • (f v • v) + (1 - α) • (M v • v) := by
      funext v
      rw [relaxationStep_apply]
      dsimp only [α, M, ρ, U, T]
      rw [add_smul, smul_smul, smul_smul]
    have hint_sum :
        ∫ v : Ed2, (α • (f v • v) + (1 - α) • (M v • v)) =
          (∫ v : Ed2, α • (f v • v)) + ∫ v : Ed2, (1 - α) • (M v • v) :=
      integral_add (hf1.smul α) (hM1.smul (1 - α))
    rw [heq, hint_sum, integral_smul, integral_smul,
      integral_smul_localMaxwellian ρ U hT]
    have hfm : ∫ v : Ed2, f v • v = ρ • U := by
      change ∫ v : Ed2, f v • v = chargeDensity f • meanVelocity f
      rw [meanVelocity_def, smul_inv_smul₀ hρ]
    rw [hfm, ← smul_assoc, ← smul_assoc, ← add_smul, smul_eq_mul, smul_eq_mul,
      show α * ρ + (1 - α) * ρ = ρ by ring, inv_smul_smul₀ hρ]
  refine ⟨hmass, hmom, ?_⟩
  rw [temperature_def, hmass, hmom]
  have heq : (fun v : Ed2 ↦ ‖v - U‖ ^ 2 * relaxationStep ν h f v) =
      fun v ↦ α * (‖v - U‖ ^ 2 * f v) + (1 - α) * (‖v - U‖ ^ 2 * M v) := by
    funext v
    rw [relaxationStep_apply]
    change ‖v - U‖ ^ 2 * (α * f v + (1 - α) * M v) = _
    ring
  rw [heq, integral_add (hf2.const_mul α) (hM2.const_mul (1 - α)),
    integral_const_mul, integral_const_mul, integral_norm_sq_sub_localMaxwellian ρ U hT]
  have hfT : ∫ v : Ed2, ‖v - U‖ ^ 2 * f v = 2 * ρ * T := by
    change ∫ v : Ed2, ‖v - meanVelocity f‖ ^ 2 * f v = 2 * chargeDensity f * temperature f
    rw [temperature_def, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hρ), one_mul]
  rw [hfT]
  have h2ρ : 2 * ρ ≠ 0 := mul_ne_zero two_ne_zero hρ
  field_simp [h2ρ]
  ring

/-- **Exact BGK relaxation ODE solution**: because `relaxationStep` preserves `(ρ, U, T)` so the
local Maxwellian `M(f)` remains constant along the relaxation flow,
`h ↦ relaxationStep (μ / ε) h f v` solves the homogeneous nonlinear BGK initial-value problem
`∂_h f* = ε⁻¹ * Q(f*)`, `f*(0) = f` for `ε ≠ 0`. -/
theorem hasDerivAt_relaxationStep_eq_bgkOperator {ε : ℝ} (hε : ε ≠ 0) (μ h : ℝ)
    {f : Ed2 → ℝ} (hρ : chargeDensity f ≠ 0) (hT : 0 < temperature f)
    (hf0 : Integrable f) (hf1 : Integrable (fun v : Ed2 ↦ f v • v))
    (hf2 : Integrable (fun v : Ed2 ↦ ‖v - meanVelocity f‖ ^ 2 * f v)) (v : Ed2) :
    relaxationStep (μ / ε) 0 f v = f v ∧
      HasDerivAt (fun s ↦ relaxationStep (μ / ε) s f v)
        (ε⁻¹ * bgkOperator μ (relaxationStep (μ / ε) h f) v) h := by
  have hcons := relaxationStep_conserves_moments (μ / ε) h hρ hT hf0 hf1 hf2
  refine ⟨by simp [relaxationStep_apply], ?_⟩
  set Mv := localMaxwellian (chargeDensity f) (meanVelocity f) (temperature f) v
  have hlin : HasDerivAt (fun s : ℝ ↦ -(μ / ε) * s) (-(μ / ε)) h := by
    simpa [mul_one] using (hasDerivAt_id h).const_mul (-(μ / ε))
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(μ / ε) * s))
      (Real.exp (-(μ / ε) * h) * (-(μ / ε))) h :=
    (Real.hasDerivAt_exp (-(μ / ε) * h)).comp h hlin
  have hstep : HasDerivAt (fun s : ℝ ↦
      Real.exp (-(μ / ε) * s) * f v + (1 - Real.exp (-(μ / ε) * s)) * Mv)
      ((Real.exp (-(μ / ε) * h) * (-(μ / ε))) * f v +
        (0 - Real.exp (-(μ / ε) * h) * (-(μ / ε))) * Mv) h :=
    (hexp.mul_const (f v)).add (((hasDerivAt_const h 1).sub hexp).mul_const Mv)
  have hfun : (fun s : ℝ ↦ relaxationStep (μ / ε) s f v) =
      fun s ↦ Real.exp (-(μ / ε) * s) * f v + (1 - Real.exp (-(μ / ε) * s)) * Mv := by
    funext s
    simp [relaxationStep_apply, Mv, neg_div]
  rw [hfun]
  convert hstep using 1
  rw [bgkOperator_apply, hcons.1, hcons.2.1, hcons.2.2, relaxationStep_apply]
  change ε⁻¹ * (μ * (Mv - (Real.exp (-(μ / ε) * h) * f v +
      (1 - Real.exp (-(μ / ε) * h)) * Mv))) =
    Real.exp (-(μ / ε) * h) * -(μ / ε) * f v +
      (0 - Real.exp (-(μ / ε) * h) * -(μ / ε)) * Mv
  field_simp [hε]
  ring

end BGKMomentConservation

/-! ### 3. Continuous optimal control functional and robustness operators -/

section ContinuousControl

/-- Linear target-distribution discrepancy
`D_lin(f, fHat, ψ)(t, z) = ∫ (x, v), ψ x v z * (f t x v z - fHat t x v)`. -/
noncomputable def linearDiscrepancyD {Ωz : Type*} (ψ : Ed2 → Ed2 → Ωz → ℝ)
    (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) (fHat : ℝ → Ed2 → Ed2 → ℝ) (t : ℝ) (z : Ωz) : ℝ :=
  ∫ p : Ed2 × Ed2, ψ p.1 p.2 z * (f t p.1 p.2 z - fHat t p.1 p.2)

lemma linearDiscrepancyD_def {Ωz : Type*} (ψ : Ed2 → Ed2 → Ωz → ℝ)
    (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) (fHat : ℝ → Ed2 → Ed2 → ℝ) (t : ℝ) (z : Ωz) :
    linearDiscrepancyD ψ f fHat t z =
      ∫ p : Ed2 × Ed2, ψ p.1 p.2 z * (f t p.1 p.2 z - fHat t p.1 p.2) := by rfl

/-- Phase-space moment `m(f, ψ)(t, z) = ∫ (x, v), ψ x v z * f t x v z`. -/
noncomputable def momentFunctional {Ωz : Type*} (ψ : Ed2 → Ed2 → Ωz → ℝ)
    (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) (t : ℝ) (z : Ωz) : ℝ :=
  ∫ p : Ed2 × Ed2, ψ p.1 p.2 z * f t p.1 p.2 z

lemma momentFunctional_def {Ωz : Type*} (ψ : Ed2 → Ed2 → Ωz → ℝ)
    (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) (t : ℝ) (z : Ωz) :
    momentFunctional ψ f t z = ∫ p : Ed2 × Ed2, ψ p.1 p.2 z * f t p.1 p.2 z := by rfl

/-- Decomposition of `linearDiscrepancyD` as a difference of `momentFunctional` evaluations when
both weighted integrands are integrable on phase space. -/
theorem linearDiscrepancyD_eq_sub_momentFunctional {Ωz : Type*} (ψ : Ed2 → Ed2 → Ωz → ℝ)
    (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) (fHat : ℝ → Ed2 → Ed2 → ℝ) (t : ℝ) (z : Ωz)
    (hf : Integrable (fun p : Ed2 × Ed2 ↦ ψ p.1 p.2 z * f t p.1 p.2 z))
    (hfHat : Integrable (fun p : Ed2 × Ed2 ↦ ψ p.1 p.2 z * fHat t p.1 p.2)) :
    linearDiscrepancyD ψ f fHat t z =
      momentFunctional ψ f t z - momentFunctional ψ (fun s x v _ ↦ fHat s x v) t z := by
  rw [linearDiscrepancyD_def, momentFunctional_def, momentFunctional_def, ← integral_sub hf hfHat]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  ring

/-- Phase-space variance functional
`m_σ(f, ψ)(t, z) = ∫ (x, v), |ψ x v z - m(f, ψ)(t, z)|^2 * f t x v z`. -/
noncomputable def momentVarianceFunctional {Ωz : Type*} (ψ : Ed2 → Ed2 → Ωz → ℝ)
    (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) (t : ℝ) (z : Ωz) : ℝ :=
  ∫ p : Ed2 × Ed2, (ψ p.1 p.2 z - momentFunctional ψ f t z) ^ 2 * f t p.1 p.2 z

lemma momentVarianceFunctional_def {Ωz : Type*} (ψ : Ed2 → Ed2 → Ωz → ℝ)
    (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) (t : ℝ) (z : Ωz) :
    momentVarianceFunctional ψ f t z =
      ∫ p : Ed2 × Ed2, (ψ p.1 p.2 z - momentFunctional ψ f t z) ^ 2 * f t p.1 p.2 z := by rfl

/-- Quadratic moment-tracking and variance running cost
`D(f, ψ)(t, z) = (α / 2) * |m - ψHat|^2 + (β / 2) * m_σ`. -/
noncomputable def runningCostD {Ωz : Type*} (α β ψHat : ℝ) (ψ : Ed2 → Ed2 → Ωz → ℝ)
    (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) (t : ℝ) (z : Ωz) : ℝ :=
  (α / 2) * (momentFunctional ψ f t z - ψHat) ^ 2 +
    (β / 2) * momentVarianceFunctional ψ f t z

lemma runningCostD_def {Ωz : Type*} (α β ψHat : ℝ) (ψ : Ed2 → Ed2 → Ωz → ℝ)
    (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) (t : ℝ) (z : Ωz) :
    runningCostD α β ψHat ψ f t z =
      (α / 2) * (momentFunctional ψ f t z - ψHat) ^ 2 +
        (β / 2) * momentVarianceFunctional ψ f t z := by rfl

/-- Unified statistical robustness operator `P[φ] = ∫ z, φ z ∂μ` against a probability measure
`μ` on the uncertainty space `Ωz`. -/
noncomputable def statOperator {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    (φ : Ωz → ℝ) : ℝ :=
  ∫ z, φ z ∂μ

lemma statOperator_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz) (φ : Ωz → ℝ) :
    statOperator μ φ = ∫ z, φ z ∂μ := by rfl

@[simp]
lemma statOperator_const {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    [IsProbabilityMeasure μ] (c : ℝ) :
    statOperator μ (fun _ ↦ c) = c := by
  rw [statOperator_def, integral_const, probReal_univ, one_smul]

lemma statOperator_add {Ωz : Type*} [MeasurableSpace Ωz] {μ : Measure Ωz} {φ ψ : Ωz → ℝ}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ) :
    statOperator μ (fun z ↦ φ z + ψ z) = statOperator μ φ + statOperator μ ψ :=
  integral_add hφ hψ

lemma statOperator_const_mul {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz) (c : ℝ)
    (φ : Ωz → ℝ) :
    statOperator μ (fun z ↦ c * φ z) = c * statOperator μ φ :=
  integral_const_mul c φ

lemma statOperator_nonneg {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz) {φ : Ωz → ℝ}
    (hφ : ∀ z, 0 ≤ φ z) :
    0 ≤ statOperator μ φ :=
  integral_nonneg hφ

/-- Expectation robustness operator with probability density `p` wrt `base` on `Ωz`. -/
noncomputable def expectationOperator {Ωz : Type*} [MeasurableSpace Ωz] (base : Measure Ωz)
    (p : Ωz → ℝ) (φ : Ωz → ℝ) : ℝ :=
  statOperator (base.withDensity (fun z ↦ ENNReal.ofReal (p z))) φ

lemma expectationOperator_def {Ωz : Type*} [MeasurableSpace Ωz] (base : Measure Ωz)
    (p : Ωz → ℝ) (φ : Ωz → ℝ) :
    expectationOperator base p φ =
      statOperator (base.withDensity (fun z ↦ ENNReal.ofReal (p z))) φ := by rfl

/-- Worst-case robustness operator evaluating an observable at a chosen maximizer `z₀` of
boundary temperature, represented canonically as `statOperator (Measure.dirac z₀)`. -/
noncomputable def worstCaseOperator {Ωz : Type*} [MeasurableSpace Ωz] (z₀ : Ωz)
    (φ : Ωz → ℝ) : ℝ :=
  statOperator (Measure.dirac z₀) φ

lemma worstCaseOperator_def {Ωz : Type*} [MeasurableSpace Ωz] (z₀ : Ωz) (φ : Ωz → ℝ) :
    worstCaseOperator z₀ φ = statOperator (Measure.dirac z₀) φ := by rfl

@[simp, grind =]
theorem worstCaseOperator_eq_eval {Ωz : Type*} [MeasurableSpace Ωz] [MeasurableSingletonClass Ωz]
    (z₀ : Ωz) (φ : Ωz → ℝ) :
    worstCaseOperator z₀ φ = φ z₀ := by
  simp [worstCaseOperator_def, statOperator_def]

/-- General continuous-time control objective on `[0, t_f]` combining linear target discrepancy
`linearDiscrepancyD` with magnetic control penalization weighted by `γ / 2`. -/
noncomputable def introControlObjective {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    (γ tf : ℝ) (ψ : Ed2 → Ed2 → Ωz → ℝ) (fHat : ℝ → Ed2 → Ed2 → ℝ)
    (B : ℝ → Ed2 → ℝ) (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf,
    (statOperator μ (fun z ↦ linearDiscrepancyD ψ f fHat t z) +
      (γ / 2) * statOperator μ (fun z ↦ ∫ p : Ed2 × Ed2, B t p.1 ^ 2 * f t p.1 p.2 z))

lemma introControlObjective_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    (γ tf : ℝ) (ψ : Ed2 → Ed2 → Ωz → ℝ) (fHat : ℝ → Ed2 → Ed2 → ℝ)
    (B : ℝ → Ed2 → ℝ) (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) :
    introControlObjective μ γ tf ψ fHat B f =
      ∫ t in (0 : ℝ)..tf,
        (statOperator μ (fun z ↦ linearDiscrepancyD ψ f fHat t z) +
          (γ / 2) * statOperator μ (fun z ↦ ∫ p : Ed2 × Ed2, B t p.1 ^ 2 * f t p.1 p.2 z)) := by
  rfl

/-- Continuous-time quadratic moment-tracking optimal control functional `J(B; f)` on `[0, t_f]`.
-/
noncomputable def continuousControlObjective {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    (αx βx ψHatX αv βv ψHatV γ tf : ℝ)
    (ψx ψv : Ed2 → Ed2 → Ωz → ℝ) (B : ℝ → Ed2 → ℝ) (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..tf, statOperator μ fun z ↦
    runningCostD αx βx ψHatX ψx f t z + runningCostD αv βv ψHatV ψv f t z) +
  (γ / 2) * ∫ t in (0 : ℝ)..tf, statOperator μ fun z ↦
    ∫ p : Ed2 × Ed2, B t p.1 ^ 2 * f t p.1 p.2 z

lemma continuousControlObjective_def {Ωz : Type*} [MeasurableSpace Ωz] (μ : Measure Ωz)
    (αx βx ψHatX αv βv ψHatV γ tf : ℝ)
    (ψx ψv : Ed2 → Ed2 → Ωz → ℝ) (B : ℝ → Ed2 → ℝ) (f : ℝ → Ed2 → Ed2 → Ωz → ℝ) :
    continuousControlObjective μ αx βx ψHatX αv βv ψHatV γ tf ψx ψv B f =
      (∫ t in (0 : ℝ)..tf, statOperator μ fun z ↦
        runningCostD αx βx ψHatX ψx f t z + runningCostD αv βv ψHatV ψv f t z) +
      (γ / 2) * ∫ t in (0 : ℝ)..tf, statOperator μ fun z ↦
        ∫ p : Ed2 × Ed2, B t p.1 ^ 2 * f t p.1 p.2 z := by rfl

end ContinuousControl

end Papers.arxiv_2505_19992
