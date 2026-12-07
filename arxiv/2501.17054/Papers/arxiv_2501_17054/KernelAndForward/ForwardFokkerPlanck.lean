module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2501_17054.KernelAndForward.TransitionKernel

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Forward Ornstein--Uhlenbeck Evolution, Forward Density, and Fokker--Planck PDE

Formalization in Lean 4 under standard Lean axioms of the forward Ornstein--Uhlenbeck measure
evolution $\mu_t = \mu_0 \circ \kappa_t$, its Lebesgue density
$\rho(x, t) = \int p_t(y, x)\,\mathrm{d}\mu_0(y)$,
the joint law of $(X_0, X_t)$, integration-by-parts duality between $L$ and $L^*$, the strong and
weak forward Fokker--Planck equations $\partial_t \rho = L^*[\rho]$, and initial convergence as
$t \to 0^+$ from `reverse_diff.tex`.

## Main declarations

* `Papers.arxiv_2501_17054.ouForwardMeasure`,
  `Papers.arxiv_2501_17054.ouForwardDensity`,
  `Papers.arxiv_2501_17054.ouWeightedIntegral`,
  `Papers.arxiv_2501_17054.ouJointLaw`,
  `Papers.arxiv_2501_17054.integral_mul_ouFokkerPlanckOp_eq`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouWeightedIntegral`,
  `Papers.arxiv_2501_17054.hasDerivAt_ouForwardDensity`,
  `Papers.arxiv_2501_17054.tendsto_integral_ouForwardMeasure_zero`,
  `Papers.arxiv_2501_17054.tendsto_ouForwardDensity_zero`.

## Source correspondence

`reverse_diff.tex`:
* Section 2.1 (Eq. (2.1)): `ouForwardMeasure`, `ouForwardDensity`,
  `hasDerivAt_ouForwardDensity`, `tendsto_ouForwardDensity_zero`.
* Section 2.2.2 (Eq. (2.23), Eq. (2.24)): `ouJointLaw`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2501_17054

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 3. Forward OU Evolution, Forward Density, Joint Law, and Fokker--Planck PDE -/

section ForwardFokkerPlanck

/-- Forward Ornstein--Uhlenbeck law `μ₀.bind (ouTransitionKernel t)` at time `t` starting from
initial distribution `μ₀`. -/
def ouForwardMeasure {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) : Measure (Euc(d)) :=
  μ₀.bind (ouTransitionKernel t)

/-- Definitional unfolding of `ouForwardMeasure`. -/
theorem ouForwardMeasure_def {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) :
    ouForwardMeasure μ₀ t = μ₀.bind (ouTransitionKernel t) := by
  unfold ouForwardMeasure; rfl

/-- `ouForwardMeasure μ₀ t` is a finite measure whenever `μ₀` is. -/
instance instIsFiniteMeasure_ouForwardMeasure {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] (t : ℝ) : IsFiniteMeasure (ouForwardMeasure μ₀ t) := by
  rw [ouForwardMeasure_def]; infer_instance

/-- `ouForwardMeasure μ₀ t` is a probability measure whenever `μ₀` is. -/
instance instIsProbabilityMeasure_ouForwardMeasure {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsProbabilityMeasure μ₀] (t : ℝ) : IsProbabilityMeasure (ouForwardMeasure μ₀ t) := by
  rw [ouForwardMeasure_def]; infer_instance

/-- At `t = 0`, `ouForwardMeasure μ₀ 0 = μ₀`. -/
@[simp]
theorem ouForwardMeasure_zero {d : ℕ} (μ₀ : Measure (Euc(d))) :
    ouForwardMeasure μ₀ 0 = μ₀ := by
  rw [ouForwardMeasure_def, ouTransitionKernel_zero]
  exact Measure.id_comp

/-- Semigroup property for `ouForwardMeasure`: for `s ≥ 0` and `t ≥ 0`,
`ouForwardMeasure (ouForwardMeasure μ₀ s) t = ouForwardMeasure μ₀ (s + t)`. -/
theorem ouForwardMeasure_add {d : ℕ} (μ₀ : Measure (Euc(d))) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ouForwardMeasure (ouForwardMeasure μ₀ s) t = ouForwardMeasure μ₀ (s + t) := by
  rw [ouForwardMeasure_def, ouForwardMeasure_def, ouForwardMeasure_def, Measure.comp_assoc,
    ouTransitionKernel_comp (d := d) hs ht]

/-- Forward Ornstein--Uhlenbeck probability density
$\rho(x, t) = \int p_t(y, x)\,\mathrm{d}\mu_0(y)$ evolved from `μ₀` at time `t`. -/
def ouForwardDensity {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) (x : Euc(d)) : ℝ :=
  ∫ y : Euc(d), ouTransitionDensity t y x ∂μ₀

/-- Definitional unfolding of `ouForwardDensity`. -/
theorem ouForwardDensity_def {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) :
    ouForwardDensity μ₀ t = fun x ↦ ∫ y : Euc(d), ouTransitionDensity t y x ∂μ₀ := by
  unfold ouForwardDensity; rfl

/-- Pointwise evaluation of `ouForwardDensity`. -/
@[simp, grind =]
theorem ouForwardDensity_apply {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) (x : Euc(d)) :
    ouForwardDensity μ₀ t x = ∫ y : Euc(d), ouTransitionDensity t y x ∂μ₀ := by
  unfold ouForwardDensity; rfl

/-- Nonnegativity of `ouForwardDensity μ₀ t x`. -/
theorem ouForwardDensity_nonneg {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) (x : Euc(d)) :
    0 ≤ ouForwardDensity μ₀ t x :=
  integral_nonneg fun y ↦ ouTransitionDensity_nonneg t y x

/-- Integrability of `y ↦ ouTransitionDensity t y x` with respect to any finite measure `μ₀`. -/
theorem integrable_ouTransitionDensity_left {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    Integrable (fun y ↦ ouTransitionDensity t y x) μ₀ :=
  (integrable_const ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2))).mono'
    (continuous_ouTransitionDensity_left ht x).aestronglyMeasurable
    (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (ouTransitionDensity_nonneg t y x)]
      exact ouTransitionDensity_le ht y x)

/-- Strict positivity of `ouForwardDensity μ₀ t x` for `t > 0` and any probability measure `μ₀`. -/
theorem ouForwardDensity_pos {d : ℕ} (μ₀ : Measure (Euc(d))) [IsProbabilityMeasure μ₀]
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    0 < ouForwardDensity μ₀ t x := by
  rw [ouForwardDensity_apply, integral_pos_iff_support_of_nonneg_ae
    (.of_forall fun y ↦ ouTransitionDensity_nonneg t y x)
    (integrable_ouTransitionDensity_left μ₀ ht x)]
  have hsup : Function.support (fun y ↦ ouTransitionDensity t y x) = Set.univ := by
    ext y; simp [(ouTransitionDensity_pos ht y x).ne']
  rw [hsup, measure_univ]
  exact zero_lt_one

/-- For `t > 0` and any finite measure `μ₀`, `ouForwardMeasure μ₀ t` has Lebesgue density
`ouForwardDensity μ₀ t`. -/
theorem ouForwardMeasure_eq_withDensity {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) :
    ouForwardMeasure μ₀ t =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ouForwardDensity μ₀ t x)) :=
  bind_ouTransitionKernel_eq_withDensity μ₀ ht

/-- Spatial continuity of `x ↦ ouForwardDensity μ₀ t x` for `t > 0` and finite `μ₀`. -/
theorem continuous_ouForwardDensity {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) :
    Continuous (ouForwardDensity μ₀ t) := by
  let Ct : ℝ := (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2)
  refine continuous_of_dominated (bound := fun _ ↦ Ct)
    (fun x ↦ (continuous_ouTransitionDensity_left ht x).aestronglyMeasurable)
    (fun x ↦ .of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (ouTransitionDensity_nonneg t y x)]
      exact ouTransitionDensity_le ht y x)
    (integrable_const Ct) (.of_forall fun y ↦ continuous_ouTransitionDensity_right ht y)

/-- `ouForwardDensity μ₀ t` is Lebesgue-integrable on `ℝ^d` for `t > 0` and finite `μ₀`. -/
theorem integrable_ouForwardDensity {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) :
    Integrable (ouForwardDensity μ₀ t) volume := by
  refine ⟨(continuous_ouForwardDensity μ₀ ht).aestronglyMeasurable, ?_⟩
  have hlint : ∫⁻ x : Euc(d), ENNReal.ofReal (ouForwardDensity μ₀ t x) ∂volume < ∞ := by
    have heq : (volume.withDensity fun x ↦ ENNReal.ofReal (ouForwardDensity μ₀ t x)) univ =
        ouForwardMeasure μ₀ t univ := by
      rw [ouForwardMeasure_eq_withDensity μ₀ ht]
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, heq]
    exact measure_lt_top (ouForwardMeasure μ₀ t) univ
  have hnn : (fun x ↦ ‖ouForwardDensity μ₀ t x‖ₑ) =
      fun x ↦ ENNReal.ofReal (ouForwardDensity μ₀ t x) := funext fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (ouForwardDensity_nonneg μ₀ t x)]
  rwa [HasFiniteIntegral, hnn]

/-- When `μ₀` is a probability measure and `t > 0`, `∫ x, ouForwardDensity μ₀ t x ∂volume = 1`. -/
theorem integral_ouForwardDensity_eq_one {d : ℕ} (μ₀ : Measure (Euc(d))) [IsProbabilityMeasure μ₀]
    {t : ℝ} (ht : 0 < t) :
    ∫ x : Euc(d), ouForwardDensity μ₀ t x ∂volume = 1 := by
  have hlint : ∫⁻ x : Euc(d), ENNReal.ofReal (ouForwardDensity μ₀ t x) ∂volume = 1 := by
    have heq : (volume.withDensity fun x ↦ ENNReal.ofReal (ouForwardDensity μ₀ t x)) univ =
        ouForwardMeasure μ₀ t univ := by
      rw [ouForwardMeasure_eq_withDensity μ₀ ht]
    simpa [withDensity_apply _ MeasurableSet.univ, measure_univ] using heq
  rw [← ENNReal.ofReal_eq_one,
    ofReal_integral_eq_lintegral_ofReal (integrable_ouForwardDensity μ₀ ht)
      (.of_forall (ouForwardDensity_nonneg μ₀ t))]
  exact hlint

/-- Chapman--Kolmogorov evolution identity for `ouForwardDensity`: for `s, t > 0` and finite `μ₀`,
`ouForwardDensity μ₀ (s + t) x = ∫ z, ouForwardDensity μ₀ s z * ouTransitionDensity t z x ∂volume`.
-/
theorem ouForwardDensity_chapmanKolmogorov {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Euc(d)) :
    ouForwardDensity μ₀ (s + t) x =
      ∫ z : Euc(d), ouForwardDensity μ₀ s z * ouTransitionDensity t z x ∂volume := by
  let rhs : Euc(d) → ℝ := fun z ↦
    ∫ w : Euc(d), ouForwardDensity μ₀ s w * ouTransitionDensity t w z ∂volume
  let Ct : ℝ := (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2)
  have hcont_rhs : Continuous rhs := by
    refine continuous_of_dominated (bound := fun w ↦ ouForwardDensity μ₀ s w * Ct)
      (fun z ↦ ((continuous_ouForwardDensity μ₀ hs).mul
        (continuous_ouTransitionDensity_left ht z)).aestronglyMeasurable)
      (fun z ↦ .of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (ouForwardDensity_nonneg μ₀ s w)
          (ouTransitionDensity_nonneg t w z))]
        exact mul_le_mul_of_nonneg_left (ouTransitionDensity_le ht w z)
          (ouForwardDensity_nonneg μ₀ s w))
      ((integrable_ouForwardDensity μ₀ hs).mul_const Ct) (.of_forall fun w ↦
        continuous_const.mul (continuous_ouTransitionDensity_right ht w))
  have h1 := ouForwardMeasure_eq_withDensity μ₀ (add_pos hs ht)
  rw [← ouForwardMeasure_add μ₀ hs.le ht.le, ouForwardMeasure_eq_withDensity _ ht] at h1
  have hrhs_eq : (fun z ↦ ouForwardDensity (ouForwardMeasure μ₀ s) t z) = rhs := by
    ext z
    rw [ouForwardDensity_apply, ouForwardMeasure_eq_withDensity μ₀ hs,
      integral_withDensity_eq_integral_toReal_smul
        (continuous_ouForwardDensity μ₀ hs).measurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (ouForwardDensity_nonneg μ₀ s w), smul_eq_mul]
  simp_rw [congrFun hrhs_eq] at h1
  have hae : (fun z ↦ ENNReal.ofReal (ouForwardDensity μ₀ (s + t) z)) =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (rhs z) := by
    have ha := Measure.rnDeriv_withDensity (volume : Measure (Euc(d)))
      (continuous_ouForwardDensity μ₀ (add_pos hs ht)).measurable.ennreal_ofReal
    have hb := Measure.rnDeriv_withDensity (volume : Measure (Euc(d)))
      hcont_rhs.measurable.ennreal_ofReal
    rw [← h1] at ha; exact ha.symm.trans hb
  have hae_real : ouForwardDensity μ₀ (s + t) =ᵐ[volume] rhs := by
    filter_upwards [hae] with z hz
    have hrhs_nn : 0 ≤ rhs z := integral_nonneg fun w ↦
      mul_nonneg (ouForwardDensity_nonneg μ₀ s w) (ouTransitionDensity_nonneg t w z)
    have hcon := congrArg ENNReal.toReal hz
    rwa [ENNReal.toReal_ofReal (ouForwardDensity_nonneg μ₀ (s + t) z),
      ENNReal.toReal_ofReal hrhs_nn] at hcon
  exact congrFun ((Continuous.ae_eq_iff_eq volume
    (continuous_ouForwardDensity μ₀ (add_pos hs ht)) hcont_rhs).mp hae_real) x

/-- Expected value $\int \varphi(x)\,\mathrm{d}\mu_t(x)$ of `φ` against `ouForwardMeasure μ₀ t`.
-/
def ouWeightedIntegral {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) (φ : Euc(d) → ℝ) : ℝ :=
  ∫ x : Euc(d), φ x ∂(ouForwardMeasure μ₀ t)

/-- Definitional unfolding of `ouWeightedIntegral`. -/
theorem ouWeightedIntegral_def {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) (φ : Euc(d) → ℝ) :
    ouWeightedIntegral μ₀ t φ = ∫ x : Euc(d), φ x ∂(ouForwardMeasure μ₀ t) := by
  unfold ouWeightedIntegral; rfl

/-- At `t = 0`, `ouWeightedIntegral μ₀ 0 φ = ∫ y, φ y ∂μ₀`. -/
@[simp]
theorem ouWeightedIntegral_zero {d : ℕ} (μ₀ : Measure (Euc(d))) (φ : Euc(d) → ℝ) :
    ouWeightedIntegral μ₀ 0 φ = ∫ y : Euc(d), φ y ∂μ₀ := by
  rw [ouWeightedIntegral_def, ouForwardMeasure_zero]

/-- Density representation of `ouWeightedIntegral` for `t > 0` and finite `μ₀`. -/
theorem ouWeightedIntegral_eq_integral_density {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {t : ℝ} (ht : 0 < t) (φ : Euc(d) → ℝ) :
    ouWeightedIntegral μ₀ t φ = ∫ x : Euc(d), φ x * ouForwardDensity μ₀ t x ∂volume := by
  rw [ouWeightedIntegral_def, ouForwardMeasure_eq_withDensity μ₀ ht,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_ouForwardDensity μ₀ ht).measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (ouForwardDensity_nonneg μ₀ t x), smul_eq_mul, mul_comm]

/-- Joint law of $(X_0, X_t)$ on `Euc(d) × Euc(d)` for initial distribution `μ₀`. -/
def ouJointLaw {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) : Measure (Euc(d) × Euc(d)) :=
  μ₀ ⊗ₘ ouTransitionKernel t

/-- Definitional unfolding of `ouJointLaw`. -/
theorem ouJointLaw_def {d : ℕ} (μ₀ : Measure (Euc(d))) (t : ℝ) :
    ouJointLaw μ₀ t = μ₀ ⊗ₘ ouTransitionKernel t := by
  unfold ouJointLaw; rfl

/-- First marginal of `ouJointLaw μ₀ t` is `μ₀`. -/
@[simp]
theorem ouJointLaw_fst {d : ℕ} (μ₀ : Measure (Euc(d))) [SFinite μ₀] (t : ℝ) :
    (ouJointLaw μ₀ t).fst = μ₀ :=
  Measure.fst_compProd μ₀ (ouTransitionKernel t)

/-- Second marginal of `ouJointLaw μ₀ t` is `ouForwardMeasure μ₀ t`. -/
@[simp]
theorem ouJointLaw_snd {d : ℕ} (μ₀ : Measure (Euc(d))) [SFinite μ₀] (t : ℝ) :
    (ouJointLaw μ₀ t).snd = ouForwardMeasure μ₀ t :=
  Measure.snd_compProd μ₀ (ouTransitionKernel t)

/-- At `t = 0`, `ouJointLaw μ₀ 0 = μ₀.map (fun y ↦ (y, y))`. -/
theorem ouJointLaw_zero {d : ℕ} (μ₀ : Measure (Euc(d))) [SFinite μ₀] :
    ouJointLaw μ₀ 0 = μ₀.map (fun y ↦ (y, y)) := by
  rw [ouJointLaw_def, ouTransitionKernel_zero, Kernel.id,
    Measure.compProd_deterministic measurable_id]; rfl

/-- Product-density formula for `ouJointLaw μ₀ t` when `μ₀` has Lebesgue density `ρ₀ ≥ 0` and
`t > 0`: $\rho(y, 0; x, t) = \rho_0(y)\,p_t(y, x)$. -/
theorem ouJointLaw_eq_withDensity_prod {d : ℕ} {ρ₀ : Euc(d) → ℝ} (hρ₀_m : Measurable ρ₀)
    (hρ₀_nn : ∀ y, 0 ≤ ρ₀ y) {t : ℝ} (ht : 0 < t) :
    ouJointLaw (volume.withDensity fun y ↦ ENNReal.ofReal (ρ₀ y)) t =
      (volume.prod volume).withDensity
        fun p : Euc(d) × Euc(d) ↦ ENNReal.ofReal (ρ₀ p.1 * ouTransitionDensity t p.1 p.2) := by
  rw [ouJointLaw_def]
  have hker : ouTransitionKernel t =
      (Kernel.const (Euc(d)) (volume : Measure (Euc(d)))).withDensity
        (fun y x ↦ ENNReal.ofReal (ouTransitionDensity t y x)) := by
    ext y A hA
    rw [ouTransitionKernel_of_nonneg ht.le,
      ouEuclideanKernelMeasure_eq_withDensity_ouTransitionDensity ht y,
      Kernel.withDensity_apply _ (measurable_ouTransitionDensity_pair t).ennreal_ofReal,
      Kernel.const_apply]
  have hfin : IsSFiniteKernel ((Kernel.const (Euc(d)) (volume : Measure (Euc(d)))).withDensity
      (fun y x ↦ ENNReal.ofReal (ouTransitionDensity t y x))) := by
    rw [← hker]; infer_instance
  rw [hker, Measure.withDensity_compProd_withDensity hρ₀_m.ennreal_ofReal
    (measurable_ouTransitionDensity_pair t).ennreal_ofReal, Measure.compProd_const]
  refine withDensity_congr_ae (.of_forall fun p ↦ ?_)
  exact (ENNReal.ofReal_mul (hρ₀_nn p.1)).symm

private lemma aestronglyMeasurable_fderiv_ouTransitionDensity {d : ℕ} (μ₀ : Measure (Euc(d)))
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    AEStronglyMeasurable (fun y : Euc(d) ↦ fderiv ℝ (ouTransitionDensity t y) x) μ₀ := by
  have heq : (fun y ↦ fderiv ℝ (ouTransitionDensity t y) x) = fun y ↦
      (-(ouTransitionDensity t y x / ouVariance t)) • innerSL ℝ (x - Real.exp (-t) • y) :=
    funext fun y ↦ (hasFDerivAt_ouTransitionDensity ht y x).fderiv
  rw [heq]
  exact (((continuous_ouTransitionDensity_left ht x).div_const _).neg.smul
    ((InnerProductSpace.toDual ℝ (Euc(d))).continuous.comp
      (continuous_const.sub (continuous_const_smul (Real.exp (-t)))))).aestronglyMeasurable

private lemma integrable_fderiv_ouTransitionDensity {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    Integrable (fun y : Euc(d) ↦ fderiv ℝ (ouTransitionDensity t y) x) μ₀ :=
  (integrable_const ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) /
    Real.sqrt (ouVariance t))).mono'
    (aestronglyMeasurable_fderiv_ouTransitionDensity μ₀ ht x)
    (.of_forall fun y ↦ norm_fderiv_ouTransitionDensity_le ht le_rfl y x)

private lemma aestronglyMeasurable_fderiv_eucPartial_ouTransitionDensity {d : ℕ}
    (μ₀ : Measure (Euc(d))) {t : ℝ} (ht : 0 < t) (j : Fin d) (x : Euc(d)) :
    AEStronglyMeasurable
      (fun y : Euc(d) ↦ fderiv ℝ (eucPartial j (ouTransitionDensity t y)) x) μ₀ := by
  have heq : (fun y ↦ fderiv ℝ (eucPartial j (ouTransitionDensity t y)) x) = fun y ↦
      ((ouTransitionDensity t y x / ouVariance t ^ 2) * (x j - Real.exp (-t) * y j)) •
          innerSL ℝ (x - Real.exp (-t) • y) -
        (ouTransitionDensity t y x / ouVariance t) • (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ) :=
    funext fun y ↦ (hasFDerivAt_eucPartial_ouTransitionDensity ht j y x).fderiv
  rw [heq]
  exact ((((continuous_ouTransitionDensity_left ht x).div_const _).mul
    (continuous_const.sub (continuous_const.mul (PiLp.continuous_apply 2
      (fun _ : Fin d ↦ ℝ) j)))).smul ((InnerProductSpace.toDual ℝ (Euc(d))).continuous.comp
        (continuous_const.sub (continuous_const_smul (Real.exp (-t)))))).sub
    (((continuous_ouTransitionDensity_left ht x).div_const _).smul
      continuous_const) |>.aestronglyMeasurable

private lemma integrable_fderiv_eucPartial_ouTransitionDensity {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {t : ℝ} (ht : 0 < t) (j : Fin d) (x : Euc(d)) :
    Integrable (fun y : Euc(d) ↦ fderiv ℝ (eucPartial j (ouTransitionDensity t y)) x) μ₀ :=
  (integrable_const ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) * (3 / ouVariance t))).mono'
    (aestronglyMeasurable_fderiv_eucPartial_ouTransitionDensity μ₀ ht j x)
    (.of_forall fun y ↦ norm_fderiv_eucPartial_ouTransitionDensity_le ht le_rfl j y x)

/-- Spatial Fréchet derivative of `ouForwardDensity μ₀ t` for `t > 0` and finite `μ₀`. -/
theorem hasFDerivAt_ouForwardDensity {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    HasFDerivAt (ouForwardDensity μ₀ t)
      (∫ y : Euc(d), fderiv ℝ (ouTransitionDensity t y) x ∂μ₀) x :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
    (.of_forall fun z ↦ (continuous_ouTransitionDensity_left ht z).aestronglyMeasurable)
    (integrable_ouTransitionDensity_left μ₀ ht x)
    (aestronglyMeasurable_fderiv_ouTransitionDensity μ₀ ht x)
    (.of_forall fun y z _ ↦ norm_fderiv_ouTransitionDensity_le ht le_rfl y z)
    (integrable_const ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) / Real.sqrt (ouVariance t)))
    (.of_forall fun y z _ ↦
      ((hasFDerivAt_ouTransitionDensity ht y z).congr_fderiv
        (hasFDerivAt_ouTransitionDensity ht y z).fderiv.symm))

/-- Spatial coordinate partial derivative of `ouForwardDensity μ₀ t` commutes with `∫ ... ∂μ₀`. -/
theorem eucPartial_ouForwardDensity {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) (i : Fin d) (x : Euc(d)) :
    eucPartial i (ouForwardDensity μ₀ t) x =
      ∫ y : Euc(d), eucPartial i (ouTransitionDensity t y) x ∂μ₀ := by
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).integral_comp_comm
    (integrable_fderiv_ouTransitionDensity μ₀ ht x)
  rw [eucPartial_apply, (hasFDerivAt_ouForwardDensity μ₀ ht x).fderiv]
  exact hcomm.symm

/-- Fréchet derivative of `eucPartial j (ouForwardDensity μ₀ t)` commutes with `∫ ... ∂μ₀`. -/
theorem hasFDerivAt_eucPartial_ouForwardDensity {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {t : ℝ} (ht : 0 < t) (j : Fin d) (x : Euc(d)) :
    HasFDerivAt (eucPartial j (ouForwardDensity μ₀ t))
      (∫ y : Euc(d), fderiv ℝ (eucPartial j (ouTransitionDensity t y)) x ∂μ₀) x := by
  rw [show eucPartial j (ouForwardDensity μ₀ t) =
      fun z ↦ ∫ y : Euc(d), eucPartial j (ouTransitionDensity t y) z ∂μ₀ from
    funext (eucPartial_ouForwardDensity μ₀ ht j)]
  have hm (z : Euc(d)) : AEStronglyMeasurable
      (fun y ↦ eucPartial j (ouTransitionDensity t y) z) μ₀ :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).integrable_comp
      (integrable_fderiv_ouTransitionDensity μ₀ ht z)).aestronglyMeasurable
  have hint : Integrable (fun y ↦ eucPartial j (ouTransitionDensity t y) x) μ₀ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).integrable_comp
      (integrable_fderiv_ouTransitionDensity μ₀ ht x)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
    (.of_forall hm) hint (aestronglyMeasurable_fderiv_eucPartial_ouTransitionDensity μ₀ ht j x)
    (.of_forall fun y z _ ↦ norm_fderiv_eucPartial_ouTransitionDensity_le ht le_rfl j y z)
    (integrable_const ((2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) * (3 / ouVariance t)))
    (.of_forall fun y z _ ↦
      ((hasFDerivAt_eucPartial_ouTransitionDensity ht j y z).congr_fderiv
        (hasFDerivAt_eucPartial_ouTransitionDensity ht j y z).fderiv.symm))

/-- Spatial `C²` regularity of `ouForwardDensity μ₀ t` for every `t > 0` and finite `μ₀`. -/
theorem contDiff_two_ouForwardDensity {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (ouForwardDensity μ₀ t) := by
  let C₂ : ℝ := (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) * (3 / ouVariance t)
  have hdiff : Differentiable ℝ (ouForwardDensity μ₀ t) :=
    fun x ↦ (hasFDerivAt_ouForwardDensity μ₀ ht x).differentiableAt
  have hc1 (j : Fin d) : ContDiff ℝ 1 (eucPartial j (ouForwardDensity μ₀ t)) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1) by norm_num, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x ↦ (hasFDerivAt_eucPartial_ouForwardDensity μ₀ ht j x).differentiableAt,
      fun h ↦ by simp at h, fun w ↦ contDiff_zero.mpr ?_⟩
    have heq_w : (fun x ↦ fderiv ℝ (eucPartial j (ouForwardDensity μ₀ t)) x w) =
        fun x ↦ ∫ y, fderiv ℝ (eucPartial j (ouTransitionDensity t y)) x w ∂μ₀ := by
      ext x
      rw [(hasFDerivAt_eucPartial_ouForwardDensity μ₀ ht j x).fderiv]
      exact ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm
        (integrable_fderiv_eucPartial_ouTransitionDensity μ₀ ht j x)).symm
    rw [heq_w]
    refine continuous_of_dominated (bound := fun _ ↦ C₂ * ‖w‖)
      (fun x ↦ ((ContinuousLinearMap.apply ℝ ℝ w).integrable_comp
        (integrable_fderiv_eucPartial_ouTransitionDensity μ₀ ht j x)).aestronglyMeasurable)
      (fun x ↦ .of_forall fun y ↦ (ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_mul_of_nonneg_right
          (norm_fderiv_eucPartial_ouTransitionDensity_le ht le_rfl j y x) (norm_nonneg w)))
      (integrable_const _) (.of_forall fun y ↦ ?_)
    have hc2 : ContDiff ℝ 2 (ouTransitionDensity t y) :=
      (contDiff_ouTransitionDensity ht y).of_le (by norm_num)
    exact ((contDiff_one_eucPartial hc2 j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) + 1) by norm_num, contDiff_succ_iff_fderiv_apply]
  refine ⟨hdiff, fun h ↦ by simp at h, fun u ↦ ?_⟩
  have heq_u : (fun x ↦ fderiv ℝ (ouForwardDensity μ₀ t) x u) =
      fun x ↦ ∑ j : Fin d, eucPartial j (ouForwardDensity μ₀ t) x * u j := by
    ext x; rw [← inner_eucGrad (ouForwardDensity μ₀ t) x u, inner_eucGrad_eq_sum]
  rw [heq_u]
  exact ContDiff.sum fun j _ ↦ (hc1 j).mul contDiff_const

/-- Second spatial coordinate partial derivative of `ouForwardDensity μ₀ t` commutes with
`∫ ... ∂μ₀` for `t > 0` and finite `μ₀`. -/
theorem eucHessian_ouForwardDensity {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) (i j : Fin d) (x : Euc(d)) :
    eucHessian i j (ouForwardDensity μ₀ t) x =
      ∫ y : Euc(d), eucHessian i j (ouTransitionDensity t y) x ∂μ₀ := by
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).integral_comp_comm
    (integrable_fderiv_eucPartial_ouTransitionDensity μ₀ ht j x)
  rw [eucHessian_apply, eucPartial_apply,
    (hasFDerivAt_eucPartial_ouForwardDensity μ₀ ht j x).fderiv]
  exact hcomm.symm

/-- `ouFokkerPlanckOp (ouForwardDensity μ₀ t) x` commutes with `∫ ... ∂μ₀` for `t > 0` and finite
`μ₀`. -/
theorem ouFokkerPlanckOp_ouForwardDensity {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    ouFokkerPlanckOp (ouForwardDensity μ₀ t) x =
      ∫ y : Euc(d), ouFokkerPlanckOp (ouTransitionDensity t y) x ∂μ₀ := by
  have hdiv_sum : ∀ y : Euc(d),
      ouFokkerPlanckOp (ouTransitionDensity t y) x =
        (d : ℝ) * ouTransitionDensity t y x +
          ∑ i : Fin d, (x i * eucPartial i (ouTransitionDensity t y) x +
            eucHessian i i (ouTransitionDensity t y) x) := fun y ↦ by
    rw [ouFokkerPlanckOp_eq (hasFDerivAt_ouTransitionDensity ht y x).differentiableAt,
      inner_eucGrad_eq_sum, eucLaplacian_apply, add_assoc, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hint_p := integrable_ouTransitionDensity_left μ₀ ht x
  have hint_part (i : Fin d) : Integrable (fun y ↦ eucPartial i (ouTransitionDensity t y) x) μ₀ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).integrable_comp
      (integrable_fderiv_ouTransitionDensity μ₀ ht x)
  have hint_hess (i : Fin d) :
      Integrable (fun y ↦ eucHessian i i (ouTransitionDensity t y) x) μ₀ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).integrable_comp
      (integrable_fderiv_eucPartial_ouTransitionDensity μ₀ ht i x)
  have hhess_eq (i : Fin d) :
      eucHessian i i (ouForwardDensity μ₀ t) x =
        ∫ y : Euc(d), eucHessian i i (ouTransitionDensity t y) x ∂μ₀ :=
    eucHessian_ouForwardDensity μ₀ ht i i x
  have hint_sum : Integrable (fun y : Euc(d) ↦ ∑ i : Fin d,
      (x i * eucPartial i (ouTransitionDensity t y) x +
        eucHessian i i (ouTransitionDensity t y) x)) μ₀ :=
    integrable_finsetSum _ fun i _ ↦ ((hint_part i).const_mul (x i)).add (hint_hess i)
  have hsum_int :
      ∫ y : Euc(d), (∑ i : Fin d, (x i * eucPartial i (ouTransitionDensity t y) x +
        eucHessian i i (ouTransitionDensity t y) x)) ∂μ₀ =
      ∑ i : Fin d, ∫ y : Euc(d), (x i * eucPartial i (ouTransitionDensity t y) x +
        eucHessian i i (ouTransitionDensity t y) x) ∂μ₀ :=
    integral_finsetSum (Finset.univ : Finset (Fin d))
      (fun i _ ↦ ((hint_part i).const_mul (x i)).add (hint_hess i))
  simp_rw [hdiv_sum]
  rw [integral_add (hint_p.const_mul (d : ℝ)) hint_sum, integral_const_mul, hsum_int]
  rw [ouFokkerPlanckOp_eq (hasFDerivAt_ouForwardDensity μ₀ ht x).differentiableAt,
    inner_eucGrad_eq_sum, eucLaplacian_apply, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_add ((hint_part i).const_mul _) (hint_hess i), integral_const_mul,
    ← eucPartial_ouForwardDensity μ₀ ht i x, ← hhess_eq i]
  ring

/-- **Forward Fokker--Planck PDE for `ouForwardDensity`** (Eq. (2.1)):
for every `t > 0`, `x : Euc(d)`, and finite initial measure `μ₀`,
$\partial_t \rho(x, t) = L^*[\rho(\cdot, t)](x)$. -/
theorem hasDerivAt_ouForwardDensity {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    HasDerivAt (fun s ↦ ouForwardDensity μ₀ s x)
      (ouFokkerPlanckOp (ouForwardDensity μ₀ t) x) t := by
  let t₁ : ℝ := t / 2
  have ht₁ : 0 < t₁ := half_pos ht
  let C : ℝ := (2 * Real.pi * ouVariance t₁) ^ (-(d : ℝ) / 2) *
    ((d : ℝ) + ‖x‖ / Real.sqrt (ouVariance t₁) + (2 + (d : ℝ)) / ouVariance t₁)
  have hmem : Set.Ioo t₁ (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (half_lt_self ht) (lt_add_one t)
  have hmeas_s (s : ℝ) : AEStronglyMeasurable (fun y ↦ ouTransitionDensity s y x) μ₀ := by
    by_cases hs : 0 < s
    · exact (continuous_ouTransitionDensity_left hs x).aestronglyMeasurable
    · simp only [ouTransitionDensity_of_nonpos (le_of_not_gt hs)]; exact aestronglyMeasurable_const
  have hF'_meas : AEStronglyMeasurable
      (fun y ↦ ouFokkerPlanckOp (ouTransitionDensity t y) x) μ₀ := by
    have heq : (fun y ↦ ouFokkerPlanckOp (ouTransitionDensity t y) x) = fun y ↦
        ouTransitionDensity t y x * ((d : ℝ) - ⟪x - Real.exp (-t) • y, x⟫ / ouVariance t +
          ‖x - Real.exp (-t) • y‖ ^ 2 / ouVariance t ^ 2 - (d : ℝ) / ouVariance t) :=
      funext fun y ↦ ouFokkerPlanckOp_ouTransitionDensity ht y x
    rw [heq]
    have hc_sub : Continuous (fun y : Euc(d) ↦ x - Real.exp (-t) • y) :=
      continuous_const.sub (continuous_const_smul (Real.exp (-t)))
    exact ((continuous_ouTransitionDensity_left ht x).mul
      (((continuous_const.sub ((hc_sub.inner continuous_const).div_const _)).add
        ((hc_sub.norm.pow 2).div_const _)).sub continuous_const)).aestronglyMeasurable
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ₀)
    (F := fun s y ↦ ouTransitionDensity s y x)
    (F' := fun s y ↦ ouFokkerPlanckOp (ouTransitionDensity s y) x)
    hmem (.of_forall hmeas_s) (integrable_ouTransitionDensity_left μ₀ ht x) hF'_meas
    (.of_forall fun y s hs ↦ by
      rw [Real.norm_eq_abs]
      exact abs_ouFokkerPlanckOp_ouTransitionDensity_le ht₁ hs.1.le y x)
    (integrable_const C)
    (.of_forall fun y s hs ↦ hasDerivAt_ouTransitionDensity (ht₁.trans hs.1) y x)
  rw [ouFokkerPlanckOp_ouForwardDensity μ₀ ht x]
  exact hres.2

private lemma continuous_sum_fin {d n : ℕ} {f : Fin n → Euc(d) → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : Fin n, f i x) := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact continuous_const
  | succ m ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih (fun i ↦ hf i.succ))

/-- **Integration-by-parts duality between `ouFokkerPlanckOp` and `ouGenerator`**: for any
$C^2$ density `p` and compactly supported $C^2$ test function `φ`,
$\int \varphi(x)\,L^*[p](x)\,\mathrm{d}x = \int L[\varphi](x)\,p(x)\,\mathrm{d}x$. -/
theorem integral_mul_ouFokkerPlanckOp_eq {d : ℕ} {p φ : Euc(d) → ℝ}
    (hp : ContDiff ℝ 2 p) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x : Euc(d), φ x * ouFokkerPlanckOp p x ∂volume =
      ∫ x : Euc(d), ouGenerator φ x * p x ∂volume := by
  cases d with
  | zero =>
    have h0 : ∀ x : Euc(0), x = 0 := fun x ↦ Subsingleton.elim x 0
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hfp : ouFokkerPlanckOp p x = 0 := by
      rw [ouFokkerPlanckOp_apply, eucDiv_apply, eucLaplacian_apply]; simp
    have hgen : ouGenerator φ x = 0 := by
      rw [ouGenerator_apply, eucLaplacian_apply]; simp [h0 x]
    dsimp only; rw [hfp, hgen, mul_zero, zero_mul]
  | succ n =>
    let F : Euc(n + 1) → Euc(n + 1) :=
      fun y ↦ φ y • (p y • y + eucGrad p y) - p y • eucGrad φ y
    have hgp : ContDiff ℝ 1 (eucGrad p) := (contDiff_piLp 2).2 fun i ↦ by
      have heq : (fun y ↦ eucGrad p y i) = eucPartial i p := funext (eucGrad_coord p · i)
      rw [heq]; exact contDiff_one_eucPartial hp i
    have hgφ : ContDiff ℝ 1 (eucGrad φ) := (contDiff_piLp 2).2 fun i ↦ by
      have heq : (fun y ↦ eucGrad φ y i) = eucPartial i φ := funext (eucGrad_coord φ · i)
      rw [heq]; exact contDiff_one_eucPartial hφ i
    have hF_c1 : ContDiff ℝ 1 F :=
      ((hφ.of_le (by norm_num)).smul
        (((hp.of_le (by norm_num)).smul contDiff_id).add hgp)).sub
        ((hp.of_le (by norm_num)).smul hgφ)
    have hF_supp : HasCompactSupport F := by
      refine HasCompactSupport.of_support_subset_isCompact hφc fun y hy ↦ ?_
      by_contra hnot
      have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hg0 : eucGrad φ y = 0 := by
        apply ext_inner_right ℝ; intro v
        rw [inner_eucGrad, fderiv_of_notMem_tsupport ℝ hnot]; simp
      exact hy (by simp [F, hφ0, hg0])
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)
    let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun z ↦ e (F (e.symm z))
    have hf_c1 : ContDiff ℝ 1 f := e.contDiff.comp (hF_c1.comp e.symm.contDiff)
    have hf_supp : HasCompactSupport f :=
      (hF_supp.comp_left (map_zero e)).comp_homeomorph e.symm.toHomeomorph
    have hdiv_zero := (MeasureTheory.integral_divergence_eq_zero hf_c1 hf_supp).2
    have hdiv_eq (z : Fin (n + 1) → ℝ) :
        (∑ i : Fin (n + 1), fderiv ℝ f z (Pi.single i 1) i) = eucDiv F (e.symm z) := by
      rw [eucDiv_apply]
      have hfd_f : fderiv ℝ f z =
          e.toContinuousLinearMap.comp
            ((fderiv ℝ F (e.symm z)).comp e.symm.toContinuousLinearMap) :=
        (e.toContinuousLinearMap.hasFDerivAt.comp z
          ((hF_c1.differentiable one_ne_zero (e.symm z)).hasFDerivAt.comp z
            e.symm.toContinuousLinearMap.hasFDerivAt)).fderiv
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfd_i : fderiv ℝ (fun y : Euc(n + 1) ↦ F y i) (e.symm z) =
          (EuclideanSpace.proj i : Euc(n + 1) →L[ℝ] ℝ).comp (fderiv ℝ F (e.symm z)) :=
        ((EuclideanSpace.proj i : Euc(n + 1) →L[ℝ] ℝ).hasFDerivAt.comp (e.symm z)
          (hF_c1.differentiable one_ne_zero (e.symm z)).hasFDerivAt).fderiv
      rw [eucPartial_apply, hfd_i, hfd_f, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      congr 1
    have hcoord_diff (y : Euc(n + 1)) (i : Fin (n + 1)) :
        DifferentiableAt ℝ (fun z : Euc(n + 1) ↦ z i) y :=
      (EuclideanSpace.proj i : Euc(n + 1) →L[ℝ] ℝ).differentiableAt
    have hdg_p_coord (y : Euc(n + 1)) (i : Fin (n + 1)) :
        DifferentiableAt ℝ (eucPartial i p) y :=
      ((contDiff_one_eucPartial hp i).contDiffAt (x := y)).differentiableAt one_ne_zero
    have hdg_φ_coord (y : Euc(n + 1)) (i : Fin (n + 1)) :
        DifferentiableAt ℝ (eucPartial i φ) y :=
      ((contDiff_one_eucPartial hφ i).contDiffAt (x := y)).differentiableAt one_ne_zero
    have hpt (y : Euc(n + 1)) :
        eucDiv F y = φ y * ouFokkerPlanckOp p y - ouGenerator φ y * p y := by
      have hdp : DifferentiableAt ℝ p y := (hp.contDiffAt (x := y)).differentiableAt (by norm_num)
      have hdφ : DifferentiableAt ℝ φ y := (hφ.contDiffAt (x := y)).differentiableAt (by norm_num)
      have hdg_p (i : Fin (n + 1)) :
          DifferentiableAt ℝ (fun z ↦ p z * z i + eucPartial i p z) y :=
        (hdp.fun_mul (hcoord_diff y i)).add (hdg_p_coord y i)
      have hdiff1 (i : Fin (n + 1)) :
          DifferentiableAt ℝ (fun z ↦ φ z * (p z * z i + eucPartial i p z)) y :=
        hdφ.fun_mul (hdg_p i)
      have hdiff2 (i : Fin (n + 1)) :
          DifferentiableAt ℝ (fun z ↦ p z * eucPartial i φ z) y :=
        hdp.fun_mul (hdg_φ_coord y i)
      have hsum_F : eucDiv F y =
          ∑ i : Fin (n + 1), (eucPartial i (fun z ↦ φ z * (p z * z i + eucPartial i p z)) y -
            eucPartial i (fun z ↦ p z * eucPartial i φ z) y) := by
        rw [eucDiv_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heq : (fun z ↦ F z i) =
            fun z ↦ φ z * (p z * z i + eucPartial i p z) - p z * eucPartial i φ z := by
          ext z
          simp only [F, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, eucGrad_coord]
        rw [eucPartial_apply, heq, fderiv_fun_sub (hdiff1 i) (hdiff2 i)]
        simp [eucPartial_apply]
      have hterm1 (i : Fin (n + 1)) :
          eucPartial i (fun z ↦ φ z * (p z * z i + eucPartial i p z)) y =
            eucPartial i φ y * (p y * y i + eucPartial i p y) +
              φ y * (eucPartial i p y * y i + p y + eucHessian i i p y) := by
        have h1 : eucPartial i (fun z ↦ φ z * (p z * z i + eucPartial i p z)) y =
            eucPartial i φ y * (p y * y i + eucPartial i p y) +
              φ y * eucPartial i (fun z ↦ p z * z i + eucPartial i p z) y :=
          eucPartial_mul i hdφ (hdg_p i)
        have h2 : eucPartial i (fun z ↦ p z * z i + eucPartial i p z) y =
            eucPartial i (fun z ↦ p z * z i) y + eucHessian i i p y := by
          rw [eucPartial_apply, fderiv_fun_add (hdp.fun_mul (hcoord_diff y i)) (hdg_p_coord y i)]
          simp [eucPartial_apply, eucHessian_apply]
        have h3 : eucPartial i (fun z ↦ p z * z i) y = eucPartial i p y * y i + p y := by
          rw [eucPartial_mul i hdp (hcoord_diff y i)]
          have hci : eucPartial i (fun z : Euc(n + 1) ↦ z i) y = 1 := by
            change (fderiv ℝ (EuclideanSpace.proj i : Euc(n + 1) →L[ℝ] ℝ) y)
              (EuclideanSpace.single i 1) = 1
            rw [ContinuousLinearMap.fderiv]; simp
          rw [hci, mul_one]
        rw [h1, h2, h3]
      have hterm2 (i : Fin (n + 1)) :
          eucPartial i (fun z ↦ p z * eucPartial i φ z) y =
            eucPartial i p y * eucPartial i φ y + p y * eucHessian i i φ y := by
        rw [eucPartial_mul i hdp (hdg_φ_coord y i), eucHessian_apply]
      rw [hsum_F]
      simp_rw [hterm1, hterm2]
      have hl_p : eucLaplacian p y = ∑ i : Fin (n + 1), eucHessian i i p y := rfl
      have hl_φ : eucLaplacian φ y = ∑ i : Fin (n + 1), eucHessian i i φ y := rfl
      have hcomm_inner : ⟪y, eucGrad φ y⟫ = ⟪eucGrad φ y, y⟫ := real_inner_comm _ _
      rw [ouFokkerPlanckOp_eq hdp, ouGenerator_apply, hcomm_inner,
        inner_eucGrad_eq_sum, inner_eucGrad_eq_sum, hl_p, hl_φ]
      simp_rw [mul_add, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_add,
        Nat.cast_one]
      have hcomm_sum : (∑ x : Fin (n + 1), eucPartial x φ y * eucPartial x p y) =
          ∑ x : Fin (n + 1), eucPartial x p y * eucPartial x φ y :=
        Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      have h1 : (∑ x : Fin (n + 1), eucPartial x φ y * (p y * y x)) =
          p y * ∑ x : Fin (n + 1), eucPartial x φ y * y x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
      rw [hcomm_sum, h1]
      ring
    have hcont_lhs : Continuous (fun x ↦ φ x * ouFokkerPlanckOp p x) := by
      have heq : (fun x ↦ φ x * ouFokkerPlanckOp p x) = fun x ↦
          φ x * ((n + 1 : ℝ) * p x + ⟪eucGrad p x, x⟫ + eucLaplacian p x) := by
        ext x
        simpa [Nat.cast_add, Nat.cast_one] using
          congrArg (φ x * ·) (ouFokkerPlanckOp_eq
            ((hp.contDiffAt (x := x)).differentiableAt (by norm_num)))
      rw [heq]
      have hlap_c : Continuous (eucLaplacian p) := by
        rw [show eucLaplacian p = fun x ↦ ∑ i : Fin (n + 1), eucHessian i i p x from
          funext (eucLaplacian_apply p)]
        exact continuous_sum_fin fun i ↦ continuous_eucPartial (contDiff_one_eucPartial hp i) i
      exact hφ.continuous.mul (((continuous_const.mul hp.continuous).add
        (hgp.continuous.inner continuous_id)).add hlap_c)
    have hcont_rhs : Continuous (fun x ↦ ouGenerator φ x * p x) := by
      have heq : (fun x ↦ ouGenerator φ x * p x) = fun x ↦
          (-⟪x, eucGrad φ x⟫ + eucLaplacian φ x) * p x := by
        ext x; rw [ouGenerator_apply]
      rw [heq]
      have hlap_c : Continuous (eucLaplacian φ) := by
        rw [show eucLaplacian φ = fun x ↦ ∑ i : Fin (n + 1), eucHessian i i φ x from
          funext (eucLaplacian_apply φ)]
        exact continuous_sum_fin fun i ↦ continuous_eucPartial (contDiff_one_eucPartial hφ i) i
      exact (((continuous_id.inner hgφ.continuous).neg).add hlap_c).mul hp.continuous
    have heuc_zero : ∫ y : Euc(n + 1), eucDiv F y ∂volume = 0 := by
      have hmp := PiLp.volume_preserving_toLp (Fin (n + 1))
      have hm : Measurable (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → Euc(n + 1)) := by fun_prop
      have hcont_div : Continuous (eucDiv F) := by
        rw [show eucDiv F = fun y ↦ φ y * ouFokkerPlanckOp p y - ouGenerator φ y * p y from
          funext hpt]
        exact hcont_lhs.sub hcont_rhs
      rw [← hmp.map_eq, integral_map hm.aemeasurable hcont_div.aestronglyMeasurable]
      have hsymm : ∀ z : Fin (n + 1) → ℝ, e.symm z = WithLp.toLp 2 z := fun _ ↦ rfl
      simp_rw [← hsymm, ← hdiv_eq]
      exact hdiv_zero
    have hsupp_rhs : HasCompactSupport (fun x ↦ ouGenerator φ x * p x) := by
      refine HasCompactSupport.of_support_subset_isCompact hφc fun y hy ↦ ?_
      by_contra hnot
      have h0 : ouGenerator φ y = 0 := by
        have hloc : φ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hg0 : eucGrad φ y = 0 := by
          apply ext_inner_right ℝ; intro v; rw [inner_eucGrad, hloc.fderiv_eq]; simp
        have hl0 : eucLaplacian φ y = 0 := by
          rw [eucLaplacian_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hp0 : eucPartial i φ =ᶠ[𝓝 y] 0 := by
            filter_upwards [hloc.eventually_nhds] with z hz
            simp [eucPartial_apply, Filter.EventuallyEq.fderiv_eq hz]
          simp [eucHessian_apply, eucPartial_apply, hp0.fderiv_eq]
        rw [ouGenerator_apply, hg0, hl0, inner_zero_right, neg_zero, add_zero]
      rw [Function.mem_support, h0, zero_mul] at hy
      exact hy rfl
    have hi1 : Integrable (fun x ↦ φ x * ouFokkerPlanckOp p x) volume :=
      hcont_lhs.integrable_of_hasCompactSupport hφc.mul_right
    have hi2 : Integrable (fun x ↦ ouGenerator φ x * p x) volume :=
      hcont_rhs.integrable_of_hasCompactSupport hsupp_rhs
    simp_rw [hpt] at heuc_zero
    rw [integral_sub hi1 hi2] at heuc_zero
    exact sub_eq_zero.mp heuc_zero

/-- Weak-form forward Fokker--Planck evolution for compactly supported $C^2$ test functions `φ`:
$\frac{\mathrm{d}}{\mathrm{d}t} \int \varphi(x)\,\mathrm{d}\mu_t(x) =
\int L[\varphi](x)\,\mathrm{d}\mu_t(x)$ for $t > 0$. -/
theorem hasDerivAt_ouWeightedIntegral {d : ℕ} (μ₀ : Measure (Euc(d))) [IsFiniteMeasure μ₀]
    {t : ℝ} (ht : 0 < t) {φ : Euc(d) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    HasDerivAt (fun s ↦ ouWeightedIntegral μ₀ s φ)
      (ouWeightedIntegral μ₀ t (ouGenerator φ)) t := by
  let t₁ : ℝ := t / 2
  have ht₁ : 0 < t₁ := half_pos ht
  have hmem : Set.Ioo t₁ (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (half_lt_self ht) (lt_add_one t)
  obtain ⟨M₀, hM₀⟩ := hφc.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨R, hR⟩ := hφc.isBounded.subset_closedBall (0 : Euc(d))
  let C : ℝ := (2 * Real.pi * ouVariance t₁) ^ (-(d : ℝ) / 2) *
    ((d : ℝ) + R / Real.sqrt (ouVariance t₁) + (2 + (d : ℝ)) / ouVariance t₁)
  let bound : Euc(d) → ℝ := (tsupport φ).indicator fun _ ↦ M₀ * μ₀.real Set.univ * C
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hφc.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport φ).measurableSet
  have hmeas_s (s : ℝ) : AEStronglyMeasurable
      (fun x ↦ φ x * ouForwardDensity μ₀ s x) volume := by
    by_cases hs : 0 < s
    · exact (hφ.continuous.mul (continuous_ouForwardDensity μ₀ hs)).aestronglyMeasurable
    · have h0 : ∀ x, ouForwardDensity μ₀ s x = 0 := fun x ↦ by
        simp [ouForwardDensity_apply, ouTransitionDensity_of_nonpos (le_of_not_gt hs)]
      simp_rw [h0, mul_zero]; exact aestronglyMeasurable_const
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ φ x * ouFokkerPlanckOp (ouForwardDensity μ₀ t) x) volume := by
    refine (hφ.continuous.mul ?_).aestronglyMeasurable
    have hc2 := contDiff_two_ouForwardDensity μ₀ ht
    have hgp : Continuous (eucGrad (ouForwardDensity μ₀ t)) := ((contDiff_piLp 2).2 fun i ↦ by
      have heq : (fun y ↦ eucGrad (ouForwardDensity μ₀ t) y i) =
          eucPartial i (ouForwardDensity μ₀ t) := funext (eucGrad_coord _ · i)
      rw [heq]; exact contDiff_one_eucPartial hc2 i).continuous
    have hlap : Continuous (eucLaplacian (ouForwardDensity μ₀ t)) := by
      rw [show eucLaplacian (ouForwardDensity μ₀ t) =
          fun x ↦ ∑ i : Fin d, eucHessian i i (ouForwardDensity μ₀ t) x from
        funext (eucLaplacian_apply _)]
      exact continuous_sum_fin fun i ↦ continuous_eucPartial (contDiff_one_eucPartial hc2 i) i
    rw [show ouFokkerPlanckOp (ouForwardDensity μ₀ t) = fun x ↦
        (d : ℝ) * ouForwardDensity μ₀ t x + ⟪eucGrad (ouForwardDensity μ₀ t) x, x⟫ +
          eucLaplacian (ouForwardDensity μ₀ t) x from funext fun x ↦
      ouFokkerPlanckOp_eq ((hc2.contDiffAt (x := x)).differentiableAt (by norm_num))]
    exact ((continuous_const.mul (continuous_ouForwardDensity μ₀ ht)).add
      (hgp.inner continuous_id)).add hlap
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x ↦ φ x * ouForwardDensity μ₀ s x)
    (F' := fun s x ↦ φ x * ouFokkerPlanckOp (ouForwardDensity μ₀ s) x)
    hmem (.of_forall hmeas_s)
    ((hφ.continuous.mul (continuous_ouForwardDensity μ₀ ht)).integrable_of_hasCompactSupport
      hφc.mul_right)
    hF'_meas
    (.of_forall fun x s hs ↦ by
      by_cases hx : x ∈ tsupport φ
      · have hrx : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
        have hs_pos : 0 < s := ht₁.trans hs.1
        have hfp : |ouFokkerPlanckOp (ouForwardDensity μ₀ s) x| ≤ μ₀.real Set.univ * C := by
          rw [ouFokkerPlanckOp_ouForwardDensity μ₀ hs_pos x]
          have hint_fp : Integrable (fun y ↦ |ouFokkerPlanckOp (ouTransitionDensity s y) x|) μ₀ :=
            by
              refine (integrable_const _).mono' ?_ (.of_forall fun y ↦ by
                rw [Real.norm_of_nonneg (abs_nonneg _)]
                exact abs_ouFokkerPlanckOp_ouTransitionDensity_le ht₁ hs.1.le y x)
              rw [show (fun y ↦ |ouFokkerPlanckOp (ouTransitionDensity s y) x|) = fun y ↦
                  |ouTransitionDensity s y x *
                    ((d : ℝ) - ⟪x - Real.exp (-s) • y, x⟫ / ouVariance s +
                      ‖x - Real.exp (-s) • y‖ ^ 2 / ouVariance s ^ 2 - (d : ℝ) / ouVariance s)|
                from funext fun y ↦ congrArg abs (ouFokkerPlanckOp_ouTransitionDensity hs_pos y x)]
              have hc_sub : Continuous (fun y : Euc(d) ↦ x - Real.exp (-s) • y) :=
                continuous_const.sub (continuous_const_smul (Real.exp (-s)))
              exact (((continuous_ouTransitionDensity_left hs_pos x).mul
                (((continuous_const.sub ((hc_sub.inner continuous_const).div_const _)).add
                  ((hc_sub.norm.pow 2).div_const _)).sub
                    continuous_const)).abs).aestronglyMeasurable
          refine abs_integral_le_integral_abs.trans ?_
          have hle_pt : ∀ y, |ouFokkerPlanckOp (ouTransitionDensity s y) x| ≤ C := fun y ↦ by
            refine (abs_ouFokkerPlanckOp_ouTransitionDensity_le ht₁ hs.1.le y x).trans ?_
            exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
              (div_le_div_of_nonneg_right hrx (Real.sqrt_nonneg _))) le_rfl)
              (Real.rpow_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)
                (ouVariance_pos ht₁).le) _)
          calc ∫ y, |ouFokkerPlanckOp (ouTransitionDensity s y) x| ∂μ₀
              ≤ ∫ _, C ∂μ₀ := integral_mono hint_fp (integrable_const C) hle_pt
            _ = μ₀.real Set.univ * C := by simp [smul_eq_mul, mul_comm]
        rw [Real.norm_eq_abs, abs_mul]
        dsimp only [bound]
        rw [Set.indicator_of_mem hx]
        calc |φ x| * |ouFokkerPlanckOp (ouForwardDensity μ₀ s) x|
            ≤ M₀ * (μ₀.real Set.univ * C) :=
              mul_le_mul (hM₀ x hx) hfp (abs_nonneg _)
                (le_trans (abs_nonneg (φ x)) (hM₀ x hx))
          _ = M₀ * μ₀.real Set.univ * C := by ring
      · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [bound, hx, h0])
    hbound_int
    (.of_forall fun x s hs ↦
      (hasDerivAt_ouForwardDensity μ₀ (ht₁.trans hs.1) x).const_mul (φ x))
  have hev : (fun s ↦ ∫ x, φ x * ouForwardDensity μ₀ s x ∂volume) =ᶠ[𝓝 t]
      fun s ↦ ouWeightedIntegral μ₀ s φ := by
    filter_upwards [hmem] with s hs
    exact (ouWeightedIntegral_eq_integral_density μ₀ (ht₁.trans hs.1) φ).symm
  have hderiv := hres.2.congr_of_eventuallyEq hev.symm
  rwa [integral_mul_ouFokkerPlanckOp_eq (contDiff_two_ouForwardDensity μ₀ ht) hφ hφc,
    ← ouWeightedIntegral_eq_integral_density μ₀ ht (ouGenerator φ)] at hderiv

private lemma multivariateGaussian_smul_one_eq_map_stdGaussian {d : ℕ} (m : Euc(d)) {v : ℝ}
    (hv : 0 ≤ v) :
    multivariateGaussian m (v • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (stdGaussian (Euc(d))).map (fun z ↦ m + Real.sqrt v • z) := by
  have hS : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hv
  apply Measure.ext_of_charFun (E := Euc(d))
  ext ξ
  rw [charFun_multivariateGaussian hS, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun z : Euc(d) ↦ Complex.exp ((⟪m + Real.sqrt v • z, ξ⟫ : ℂ) * Complex.I)) =
      fun z ↦ Complex.exp ((⟪m, ξ⟫ : ℂ) * Complex.I) *
        Complex.exp ((⟪z, Real.sqrt v • ξ⟫ : ℂ) * Complex.I) := by
    ext z
    rw [← Complex.exp_add, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    congr 1
    have hcomm : ⟪z, Real.sqrt v • ξ⟫ = Real.sqrt v * ⟪z, ξ⟫ := by rw [inner_smul_right]
    rw [hcomm]; push_cast; ring
  rw [heq, integral_const_mul]
  have hch : (∫ z : Euc(d), Complex.exp ((⟪z, Real.sqrt v • ξ⟫ : ℂ) * Complex.I)
      ∂(stdGaussian (Euc(d)))) =
      charFun (stdGaussian (Euc(d))) (Real.sqrt v • ξ) := rfl
  rw [hch, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have hnorm : ‖Real.sqrt v • ξ‖ ^ 2 = v * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hv]
  have hnorm_c : (‖Real.sqrt v • ξ‖ : ℂ) ^ 2 = (v : ℂ) * (‖ξ‖ : ℂ) ^ 2 := by
    exact_mod_cast hnorm
  have hquad : ξ ⬝ᵥ (v • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ ξ = v * ‖ξ‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      EuclideanSpace.real_norm_sq_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  rw [hnorm_c, hquad, real_inner_comm m ξ]
  push_cast; ring

/-- Initial convergence in expectation as $t \to 0^+$: for any bounded continuous test function
`φ` and finite initial measure `μ₀`,
$\int \varphi\,\mathrm{d}\mu_t \to \int \varphi\,\mathrm{d}\mu_0$. -/
theorem tendsto_integral_ouForwardMeasure_zero {d : ℕ} (μ₀ : Measure (Euc(d)))
    [IsFiniteMeasure μ₀] {φ : Euc(d) → ℝ} (hφ : Continuous φ) {M : ℝ} (hbdd : ∀ x, |φ x| ≤ M) :
    Filter.Tendsto (fun t ↦ ∫ x : Euc(d), φ x ∂(ouForwardMeasure μ₀ t))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y : Euc(d), φ y ∂μ₀)) := by
  let P := μ₀.prod (stdGaussian (Euc(d)))
  have heq_t : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫ x : Euc(d), φ x ∂(ouForwardMeasure μ₀ t)) =
        ∫ p : Euc(d) × Euc(d),
          φ (Real.exp (-t) • p.1 + Real.sqrt (ouVariance t) • p.2) ∂P := fun t ht ↦ by
    have ht_nn : 0 ≤ t := le_of_lt ht
    have hker (y : Euc(d)) : ouTransitionKernel t y =
        (stdGaussian (Euc(d))).map
          (fun z ↦ Real.exp (-t) • y + Real.sqrt (ouVariance t) • z) := by
      rw [ouTransitionKernel_of_nonneg ht_nn,
        ouEuclideanKernelMeasure_eq_multivariateGaussian ht_nn,
        multivariateGaussian_smul_one_eq_map_stdGaussian _ (ouVariance_nonneg ht_nn)]
    have hjoint_int : Integrable (fun q : Euc(d) × Euc(d) ↦ φ q.2) (μ₀ ⊗ₘ ouTransitionKernel t) :=
      Integrable.of_bound (hφ.comp continuous_snd).aestronglyMeasurable M (.of_forall fun q ↦ by
        simpa [Real.norm_eq_abs] using hbdd q.2)
    have hprod_int : Integrable (fun p : Euc(d) × Euc(d) ↦
        φ (Real.exp (-t) • p.1 + Real.sqrt (ouVariance t) • p.2)) P :=
      Integrable.of_bound (hφ.comp (((continuous_const_smul (Real.exp (-t))).comp
        continuous_fst).add ((continuous_const_smul (Real.sqrt (ouVariance t))).comp
          continuous_snd))).aestronglyMeasurable M (.of_forall fun p ↦ by
        simpa [Real.norm_eq_abs] using hbdd _)
    have hsnd : ∫ x : Euc(d), φ x ∂(ouForwardMeasure μ₀ t) =
        ∫ q : Euc(d) × Euc(d), φ q.2 ∂(μ₀ ⊗ₘ ouTransitionKernel t) := by
      rw [ouForwardMeasure_def, ← Measure.snd_compProd μ₀ (ouTransitionKernel t),
        Measure.snd, integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable]
    rw [hsnd, Measure.integral_compProd hjoint_int, MeasureTheory.integral_prod _ hprod_int]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hm_z : Measurable (fun z : Euc(d) ↦ Real.exp (-t) • y + Real.sqrt (ouVariance t) • z) :=
      by fun_prop
    rw [hker y, integral_map hm_z.aemeasurable hφ.aestronglyMeasurable]
  have htend_prod : Filter.Tendsto (fun t ↦ ∫ p : Euc(d) × Euc(d),
      φ (Real.exp (-t) • p.1 + Real.sqrt (ouVariance t) • p.2) ∂P)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ p : Euc(d) × Euc(d), φ p.1 ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ M)
      (Eventually.of_forall fun t ↦ (hφ.comp (((continuous_const_smul (Real.exp (-t))).comp
        continuous_fst).add ((continuous_const_smul (Real.sqrt (ouVariance t))).comp
          continuous_snd))).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ .of_forall fun p ↦ by
        simpa [Real.norm_eq_abs] using hbdd _)
      (integrable_const M) (.of_forall fun p ↦ ?_)
    have hv0 : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (ouVariance t)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ Real.sqrt (ouVariance t)) := by
        simp only [ouVariance_apply]; fun_prop
      have ht0 : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (ouVariance t)) (𝓝 0) (𝓝 0) := by
        simpa [ouVariance_zero] using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    have he0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (-t)) := Real.continuous_exp.comp continuous_neg
      have ht0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝 0) (𝓝 1) := by
        simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    have hpt : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t) • p.1 + Real.sqrt (ouVariance t) • p.2)
        (𝓝[>] 0) (𝓝 p.1) := by
      simpa using (he0.smul_const p.1).add (hv0.smul_const p.2)
    exact hφ.continuousAt.tendsto.comp hpt
  have hrhs : (∫ p : Euc(d) × Euc(d), φ p.1 ∂P) = ∫ y : Euc(d), φ y ∂μ₀ := by
    have hint_fst : Integrable (fun p : Euc(d) × Euc(d) ↦ φ p.1) P :=
      Integrable.of_bound (hφ.comp continuous_fst).aestronglyMeasurable M (.of_forall fun p ↦ by
        simpa [Real.norm_eq_abs] using hbdd _)
    rw [MeasureTheory.integral_prod _ hint_fst]
    simp [integral_const]
  rw [hrhs] at htend_prod
  exact htend_prod.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (heq_t t ht).symm)

/-- Pointwise initial convergence of `ouForwardDensity` as $t \to 0^+$: if $\mu_0$ has bounded
nonnegative density $\rho_0$ continuous at $x$, then $\rho(x, t) \to \rho_0(x)$ as $t \to 0^+$. -/
theorem tendsto_ouForwardDensity_zero {d : ℕ} {ρ₀ : Euc(d) → ℝ} (hρ₀_m : Measurable ρ₀)
    (hρ₀_nn : ∀ y, 0 ≤ ρ₀ y) {M : ℝ} (hρ₀_le : ∀ y, ρ₀ y ≤ M)
    {x : Euc(d)} (hcont : ContinuousAt ρ₀ x) :
    Filter.Tendsto (fun t ↦ ouForwardDensity
        (volume.withDensity fun y ↦ ENNReal.ofReal (ρ₀ y)) t x)
      (𝓝[>] (0 : ℝ)) (𝓝 (ρ₀ x)) := by
  let μ₀ := volume.withDensity fun y : Euc(d) ↦ ENNReal.ofReal (ρ₀ y)
  have heq_t : ∀ t ∈ Set.Ioi (0 : ℝ),
      ouForwardDensity μ₀ t x =
        Real.exp ((d : ℝ) * t) *
          ∫ z : Euc(d), ρ₀ (Real.exp t • x + Real.sqrt (Real.exp (2 * t) - 1) • z)
            ∂(stdGaussian (Euc(d))) := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hv2 : 0 < Real.exp (2 * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    have hS : ((Real.exp (2 * t) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      Matrix.PosDef.one.smul hv2
    have hpdf (y : Euc(d)) : ouTransitionDensity t y x = Real.exp ((d : ℝ) * t) *
        TauCeti.Probability.multivariateGaussianPDFReal (Real.exp t • x)
          ((Real.exp (2 * t) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)) y := by
      set S := (Real.exp (2 * t) - 1) • (1 : Matrix (Fin d) (Fin d) ℝ)
      have hdet : S.det = (Real.exp (2 * t) - 1) ^ d := by simp [S]
      have hinv : S⁻¹ = (Real.exp (2 * t) - 1)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
        refine Matrix.inv_eq_right_inv ?_
        simp only [S, smul_mul_smul, one_mul]; rw [mul_inv_cancel₀ hv2.ne', one_smul]
      have hveq : Real.exp (2 * t) - 1 = Real.exp (2 * t) * ouVariance t := by
        rw [ouVariance_apply, mul_sub, mul_one, ← Real.exp_add]; simp
      have hpref : Real.exp ((d : ℝ) * t) *
          ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) =
          (2 * Real.pi * ouVariance t) ^ (-(d : ℝ) / 2) := by
        rw [Fintype.card_fin, hdet, ← Real.rpow_natCast, ← Real.rpow_mul hv2.le, hveq,
          Real.mul_rpow (Real.exp_pos _).le (ouVariance_pos ht_pos).le]
        have hexp1 : (Real.exp (2 * t)) ^ ((d : ℝ) * (-(1 : ℝ) / 2)) = Real.exp (-(d : ℝ) * t) := by
          rw [← Real.exp_mul]; congr 1; ring
        have hexp2 : Real.exp ((d : ℝ) * t) * Real.exp (-(d : ℝ) * t) = 1 := by
          rw [← Real.exp_add]; simp
        have hmr2 := Real.mul_rpow (mul_nonneg zero_le_two Real.pi_pos.le)
          (ouVariance_pos ht_pos).le (z := -(d : ℝ) / 2)
        rw [show (d : ℝ) * (-(1 : ℝ) / 2) = -(d : ℝ) / 2 by ring] at hexp1 ⊢
        rw [hexp1, hmr2]
        calc Real.exp ((d : ℝ) * t) *
              ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
                (Real.exp (-(d : ℝ) * t) * ouVariance t ^ (-(d : ℝ) / 2)))
            = (Real.exp ((d : ℝ) * t) * Real.exp (-(d : ℝ) * t)) *
                ((2 * Real.pi) ^ (-(d : ℝ) / 2) * ouVariance t ^ (-(d : ℝ) / 2)) := by ring
          _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * ouVariance t ^ (-(d : ℝ) / 2) := by
              rw [hexp2, one_mul]
      have hquad : -⟪y - Real.exp t • x, S⁻¹.toEuclideanLin (y - Real.exp t • x)⟫ / 2 =
          -‖x - Real.exp (-t) • y‖ ^ 2 / (2 * ouVariance t) := by
        have hlin : S⁻¹.toEuclideanLin (y - Real.exp t • x) =
            (Real.exp (2 * t) - 1)⁻¹ • (y - Real.exp t • x) := by
          rw [hinv]; simp [Matrix.toEuclideanLin, map_smul, Matrix.toLpLin_one]
        rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq, hveq]
        have hny : ‖y - Real.exp t • x‖ ^ 2 =
            Real.exp (2 * t) * ‖x - Real.exp (-t) • y‖ ^ 2 := by
          have hvec : y - Real.exp t • x = -(Real.exp t • (x - Real.exp (-t) • y)) := by
            rw [smul_sub, smul_smul, ← Real.exp_add]; simp
          rw [hvec, norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
            ← Real.exp_nat_mul]
          norm_num
        rw [hny]; field_simp [(Real.exp_pos (2 * t)).ne', (ouVariance_pos ht_pos).ne']
      rw [ouTransitionDensity_of_pos ht_pos, TauCeti.Probability.multivariateGaussianPDFReal_def]
      dsimp only
      rw [← hpref, hquad]; ring
    have heq_dens : ouForwardDensity μ₀ t x =
        ∫ y : Euc(d), ouTransitionDensity t y x * ρ₀ y ∂volume := by
      rw [ouForwardDensity_apply, integral_withDensity_eq_integral_toReal_smul
        hρ₀_m.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (hρ₀_nn y), smul_eq_mul, mul_comm]
    have hgauss := TauCeti.Probability.multivariateGaussian_eq_withDensity hS
    have hmap := multivariateGaussian_smul_one_eq_map_stdGaussian (Real.exp t • x) hv2.le
    rw [heq_dens]
    simp_rw [hpdf, mul_assoc, integral_const_mul]
    congr 1
    have hcongr : (∫ y : Euc(d),
        TauCeti.Probability.multivariateGaussianPDFReal (Real.exp t • x)
          ((Real.exp (2 * t) - 1) • 1) y * ρ₀ y ∂volume) =
        ∫ y : Euc(d), ρ₀ y ∂(volume.withDensity fun y ↦ ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal (Real.exp t • x)
            ((Real.exp (2 * t) - 1) • 1) y)) := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal _ _).ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _),
        smul_eq_mul]
    rw [hcongr]
    have hpdf_def : (volume.withDensity fun y ↦ ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal (Real.exp t • x)
          ((Real.exp (2 * t) - 1) • 1) y)) =
        volume.withDensity (TauCeti.Probability.multivariateGaussianPDF (Real.exp t • x)
          ((Real.exp (2 * t) - 1) • 1)) := by
      refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
      rw [TauCeti.Probability.multivariateGaussianPDF_def]
    have hm_z : Measurable (fun z : Euc(d) ↦
        Real.exp t • x + Real.sqrt (Real.exp (2 * t) - 1) • z) := by fun_prop
    rw [hpdf_def, ← hgauss, hmap, integral_map hm_z.aemeasurable hρ₀_m.aestronglyMeasurable]
  have htend_int : Filter.Tendsto (fun t ↦ ∫ z : Euc(d),
      ρ₀ (Real.exp t • x + Real.sqrt (Real.exp (2 * t) - 1) • z) ∂(stdGaussian (Euc(d))))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : Euc(d), ρ₀ x ∂(stdGaussian (Euc(d))))) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ ↦ max M 0)
      (Eventually.of_forall fun t ↦ (hρ₀_m.comp (measurable_const.add
        (measurable_const_smul _))).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ .of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (hρ₀_nn _)]
        exact (hρ₀_le _).trans (le_max_left _ _))
      (integrable_const (max M 0)) (.of_forall fun z ↦ ?_)
    have he1 : Filter.Tendsto (fun t : ℝ ↦ Real.exp t) (𝓝[>] 0) (𝓝 1) := by
      have ht0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp t) (𝓝 0) (𝓝 1) := by
        simpa using Real.continuous_exp.continuousAt (x := (0 : ℝ)) |>.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    have hv0 : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (Real.exp (2 * t) - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ Real.sqrt (Real.exp (2 * t) - 1)) :=
        Real.continuous_sqrt.comp ((Real.continuous_exp.comp (continuous_const.mul
          continuous_id)).sub continuous_const)
      have ht0 : Filter.Tendsto (fun t : ℝ ↦ Real.sqrt (Real.exp (2 * t) - 1)) (𝓝 0) (𝓝 0) := by
        simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    have hpt : Filter.Tendsto (fun t : ℝ ↦ Real.exp t • x + Real.sqrt (Real.exp (2 * t) - 1) • z)
        (𝓝[>] 0) (𝓝 x) := by
      simpa using (he1.smul_const x).add (hv0.smul_const z)
    exact hcont.tendsto.comp hpt
  have hexp_t : Filter.Tendsto (fun t : ℝ ↦ Real.exp ((d : ℝ) * t)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ Real.exp ((d : ℝ) * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp ((d : ℝ) * t)) (𝓝 0) (𝓝 1) := by
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
    exact ht0.mono_left nhdsWithin_le_nhds
  have hprod_t := hexp_t.mul htend_int
  simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_mul] at hprod_t
  exact hprod_t.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (heq_t t ht).symm)

end ForwardFokkerPlanck

end Papers.arxiv_2501_17054

end
