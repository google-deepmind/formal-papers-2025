module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew J. Penn, Neil Scheidwasser, Mark P.
   Khurana, Christl A. Donnelly, David A. Duchêne, Samir Bhatt, "Generalised Bayesian
   distance-based phylogenetics for the genomics era", arXiv:2502.04067 (v1),
   https://arxiv.org/abs/2502.04067. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04067.Defs
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
public import TauCeti.Probability.Renewal.Equation
public import TauCeti.Probability.Distributions.Exponential.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Branching Process Entropic Distance, Laplace Transform, and Erratum 1

Formalization of the phylogenetic branching-process renewal equation (`eq:renewal_eq`), repaired
forward Laplace transform and uniqueness (`lem:branchgen`), and a counterexample to the source
formula conflation from Penn, Scheidwasser, Khurana, Donnelly, Duchêne, and Bhatt
(`arXiv:2502.04067v1`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_04067

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval

/-! ### 1. Renewal equation for branching entropic distance (`eq:renewal_eq`) -/

/-- Forcing term `(1 - F(τ)) S(τ) + ∫_{[0, τ]} S(t) dμ(t)` in `eq:renewal_eq`. -/
noncomputable def branchingRenewalForcing (S : ℝ → ℝ) (μ : Measure ℝ≥0) (τ : ℝ≥0) : ℝ :=
  (1 - μ.real (Set.Iic τ)) * S (τ : ℝ) + ∫ t in Set.Iic τ, S (t : ℝ) ∂μ

/-- Definitional expansion of `branchingRenewalForcing`. -/
theorem branchingRenewalForcing_def (S : ℝ → ℝ) (μ : Measure ℝ≥0) :
    branchingRenewalForcing S μ = fun τ ↦
      (1 - μ.real (Set.Iic τ)) * S (τ : ℝ) + ∫ t in Set.Iic τ, S (t : ℝ) ∂μ := by rfl

/-- Applied expansion of `branchingRenewalForcing`. -/
theorem branchingRenewalForcing_apply (S : ℝ → ℝ) (μ : Measure ℝ≥0) (τ : ℝ≥0) :
    branchingRenewalForcing S μ τ =
      (1 - μ.real (Set.Iic τ)) * S (τ : ℝ) + ∫ t in Set.Iic τ, S (t : ℝ) ∂μ := by rfl

/-- Subtree expected entropic distance `h(τ)` solving the renewal equation (`eq:renewal_eq`). -/
noncomputable def branchingSubtreeEntropicDist (S : ℝ → ℝ) (μ : Measure ℝ≥0) (τ : ℝ≥0) : ℝ :=
  TauCeti.Probability.renewalConv (branchingRenewalForcing S μ) μ.renewalMeasure τ

/-- Definitional expansion of `branchingSubtreeEntropicDist`. -/
theorem branchingSubtreeEntropicDist_def (S : ℝ → ℝ) (μ : Measure ℝ≥0) :
    branchingSubtreeEntropicDist S μ =
      fun τ ↦ TauCeti.Probability.renewalConv (branchingRenewalForcing S μ) μ.renewalMeasure τ := by
  rfl

/-- Applied expansion of `branchingSubtreeEntropicDist`. -/
theorem branchingSubtreeEntropicDist_apply (S : ℝ → ℝ) (μ : Measure ℝ≥0) (τ : ℝ≥0) :
    branchingSubtreeEntropicDist S μ τ =
      TauCeti.Probability.renewalConv (branchingRenewalForcing S μ) μ.renewalMeasure τ := by rfl

/-- Expected pairwise entropic distance `E(D^S_{ij}(d)) = 2 h(d / 2)` (`eq:renewal_eq`). -/
noncomputable def branchingPairEntropicDist (S : ℝ → ℝ) (μ : Measure ℝ≥0) (d : ℝ≥0) : ℝ :=
  2 * branchingSubtreeEntropicDist S μ (d / 2)

/-- Definitional expansion of `branchingPairEntropicDist`. -/
theorem branchingPairEntropicDist_def (S : ℝ → ℝ) (μ : Measure ℝ≥0) :
    branchingPairEntropicDist S μ = fun d ↦ 2 * branchingSubtreeEntropicDist S μ (d / 2) := by rfl

/-- Applied expansion of `branchingPairEntropicDist`. -/
@[simp] theorem branchingPairEntropicDist_apply (S : ℝ → ℝ) (μ : Measure ℝ≥0) (d : ℝ≥0) :
    branchingPairEntropicDist S μ d = 2 * branchingSubtreeEntropicDist S μ (d / 2) := by rfl

private theorem measurable_branchingRenewalForcing {S : ℝ → ℝ} (hS : Measurable S)
    (μ : Measure ℝ≥0) [IsLocallyFiniteMeasure μ] :
    Measurable (branchingRenewalForcing S μ) := by
  have hm1 : Measurable fun τ : ℝ≥0 ↦ μ.real (Set.Iic τ) := Monotone.measurable fun _ _ h ↦
    measureReal_mono (Set.Iic_subset_Iic.mpr h) (measure_Iic_lt_top.ne)
  have hmS : Measurable fun t : ℝ≥0 ↦ S (t : ℝ) := hS.comp measurable_coe_nnreal_real
  have hker : StronglyMeasurable (Function.uncurry fun τ t : ℝ≥0 ↦
      (Set.Iic τ).indicator (fun t : ℝ≥0 ↦ S (t : ℝ)) t) := by
    have heq : (Function.uncurry fun τ t : ℝ≥0 ↦
        (Set.Iic τ).indicator (fun t : ℝ≥0 ↦ S (t : ℝ)) t) =
        {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1}.indicator fun p ↦ S (p.2 : ℝ) := by
      ext p; simp [Set.indicator_apply, Function.uncurry]
    rw [heq]
    exact ((hS.comp (measurable_coe_nnreal_real.comp measurable_snd)).indicator
      (measurableSet_le measurable_snd measurable_fst)).stronglyMeasurable
  have hm2 : Measurable fun τ : ℝ≥0 ↦ ∫ t in Set.Iic τ, S (t : ℝ) ∂μ := by
    simpa only [integral_indicator measurableSet_Iic] using
      (hker.integral_prod_right (ν := μ)).measurable
  rw [branchingRenewalForcing_def]; fun_prop

private theorem abs_branchingRenewalForcing_le {S : ℝ → ℝ} (μ : Measure ℝ≥0)
    [IsProbabilityMeasure μ] {T : ℝ≥0} {C : ℝ} (hC : ∀ t ≤ T, |S (t : ℝ)| ≤ C) :
    ∀ τ ≤ T, |branchingRenewalForcing S μ τ| ≤ 2 * C := by
  intro τ hτ
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 zero_le)
  have hm1 : μ.real (Set.Iic τ) ≤ 1 := measureReal_le_one
  have hint : |∫ t in Set.Iic τ, S (t : ℝ) ∂μ| ≤ C * μ.real (Set.Iic τ) := by
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) fun t ht ↦ ?_
    rw [Real.norm_eq_abs]; exact hC t (ht.trans hτ)
  rw [branchingRenewalForcing_apply]
  calc |(1 - μ.real (Set.Iic τ)) * S (τ : ℝ) + ∫ t in Set.Iic τ, S (t : ℝ) ∂μ|
      ≤ (1 - μ.real (Set.Iic τ)) * |S (τ : ℝ)| + |∫ t in Set.Iic τ, S (t : ℝ) ∂μ| := by
        refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hm1)]
    _ ≤ (1 - μ.real (Set.Iic τ)) * C + C * μ.real (Set.Iic τ) := by have := hC τ hτ; gcongr
    _ ≤ 2 * C := by linarith

/-- `branchingSubtreeEntropicDist S μ` solves the renewal equation `eq:renewal_eq`. -/
theorem branchingSubtreeEntropicDist_eq_add {S : ℝ → ℝ} (hS : Measurable S)
    (hSb : ∀ T : ℝ≥0, ∃ C, ∀ t ≤ T, |S (t : ℝ)| ≤ C) {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (hμ : μ {0} < 1) (τ : ℝ≥0) :
    branchingSubtreeEntropicDist S μ τ = branchingRenewalForcing S μ τ +
      TauCeti.Probability.renewalConv (branchingSubtreeEntropicDist S μ) μ τ := by
  have : IsLocallyFiniteMeasure μ.renewalMeasure :=
    Measure.isLocallyFiniteMeasure_renewalMeasure μ hμ
  obtain ⟨C, hC⟩ := hSb τ
  simpa only [branchingSubtreeEntropicDist_def] using
    TauCeti.Probability.renewalConv_renewalMeasure_eq_add
      (measurable_branchingRenewalForcing hS μ) (abs_branchingRenewalForcing_le μ hC)

/-- Uniqueness for `eq:renewal_eq` among measurable locally-bounded functions on `ℝ≥0`. -/
theorem eq_branchingSubtreeEntropicDist_of_renewal {S : ℝ → ℝ} (hS : Measurable S)
    (hSb : ∀ T : ℝ≥0, ∃ C, ∀ t ≤ T, |S (t : ℝ)| ≤ C) {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]
    (hμ : μ {0} < 1) {h : ℝ≥0 → ℝ} (hh : Measurable h)
    (hhb : ∀ T : ℝ≥0, ∃ C, ∀ t ≤ T, |h t| ≤ C)
    (heq : h = branchingRenewalForcing S μ + TauCeti.Probability.renewalConv h μ) :
    h = branchingSubtreeEntropicDist S μ := by
  have : IsLocallyFiniteMeasure μ.renewalMeasure :=
    Measure.isLocallyFiniteMeasure_renewalMeasure μ hμ
  refine TauCeti.Probability.eq_renewalConv_renewalMeasure
    (measurable_branchingRenewalForcing hS μ) (fun T ↦ ?_) hh hhb heq
  obtain ⟨C, hC⟩ := hSb T; exact ⟨2 * C, abs_branchingRenewalForcing_le μ hC⟩

/-- Continuity of `M.branchEntropy` on `ℝ` for every reversible substitution CTMC. -/
theorem continuous_branchEntropy {α : Type*} [Fintype α] (M : ReversibleSubstitutionCTMC α) :
    Continuous M.branchEntropy := by
  rw [show M.branchEntropy = fun t ↦ ∑ a, ∑ b, M.π a * Real.negMulLog (M.transitionProb t a b)
    from funext M.branchEntropy_eq_sum_negMulLog]
  have hterm : ∀ a b : α, Continuous fun t ↦ M.π a * Real.negMulLog (M.transitionProb t a b) :=
    fun a b ↦
      continuous_const.mul (Real.continuous_negMulLog.comp (M.continuous_transitionProb a b))
  fun_prop

/-- Measure on `ℝ≥0` induced by a nonnegative density `f` on `(0, ∞)`. -/
noncomputable def nnrealDensityMeasure (f : ℝ → ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun x : ℝ ↦ ENNReal.ofReal (f x)).map
    Real.toNNReal

/-- Definitional expansion of `nnrealDensityMeasure`. -/
theorem nnrealDensityMeasure_def (f : ℝ → ℝ) : nnrealDensityMeasure f =
    ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun x : ℝ ↦ ENNReal.ofReal (f x)).map
      Real.toNNReal := by rfl

/-- `nnrealDensityMeasure f` assigns zero mass to `{0}`. -/
@[simp] theorem nnrealDensityMeasure_singleton_zero (f : ℝ → ℝ) :
    nnrealDensityMeasure f {0} = 0 := by
  rw [nnrealDensityMeasure_def,
    Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0)]
  have hpre : Real.toNNReal ⁻¹' ({0} : Set ℝ≥0) = Set.Iic (0 : ℝ) := by
    ext x; simp [Real.toNNReal_eq_zero]
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ioi 0 = ∅ := by ext x; simp
  rw [hpre, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    hinter, Measure.restrict_empty, lintegral_zero_measure]

/-- `nnrealDensityMeasure f` is finite when `f ≥ 0` is integrable on `(0, ∞)`. -/
theorem isFiniteMeasure_nnrealDensityMeasure {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Ioi 0)) : IsFiniteMeasure (nnrealDensityMeasure f) := by
  refine ⟨?_⟩
  rw [nnrealDensityMeasure_def, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx ↦ hf_nn x hx.out.le))]
  exact ENNReal.ofReal_lt_top

/-- `nnrealDensityMeasure f` is a probability measure when `f ≥ 0` integrates to `1` on `(0, ∞)`. -/
theorem isProbabilityMeasure_nnrealDensityMeasure {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t) (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf_one : ∫ t in Set.Ioi (0 : ℝ), f t = 1) :
    IsProbabilityMeasure (nnrealDensityMeasure f) := by
  refine ⟨?_⟩
  rw [nnrealDensityMeasure_def, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx ↦ hf_nn x hx.out.le)),
    hf_one, ENNReal.ofReal_one]

private theorem setIntegral_Iic_nnrealDensityMeasure_fn {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t) (hf_int : IntegrableOn f (Set.Ioi 0))
    {g : ℝ≥0 → ℝ} (hg : Measurable g) (τ : ℝ≥0) :
    ∫ t in Set.Iic τ, g t ∂(nnrealDensityMeasure f) =
      ∫ t in (0 : ℝ)..(τ : ℝ), g t.toNNReal * f t := by
  have hpre : Real.toNNReal ⁻¹' Set.Iic τ = Set.Iic (τ : ℝ) := by
    ext x; simp [Real.toNNReal_le_iff_le_coe]
  have hinter : Set.Iic (τ : ℝ) ∩ Set.Ioi 0 = Set.Ioc 0 (τ : ℝ) := by ext x; simp [and_comm]
  rw [nnrealDensityMeasure_def, setIntegral_map measurableSet_Iic
    hg.aestronglyMeasurable measurable_real_toNNReal.aemeasurable, hpre,
    restrict_withDensity measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hinter]
  let fPos : ℝ → ℝ≥0 := fun x ↦ Real.toNNReal (f x)
  have hfm : AEMeasurable fPos (volume.restrict (Set.Ioc 0 (τ : ℝ))) :=
    measurable_real_toNNReal.comp_aemeasurable
      (hf_int.mono_set Set.Ioc_subset_Ioi_self).aemeasurable
  have hdens : (fun x : ℝ ↦ ENNReal.ofReal (f x)) = fun x ↦ (fPos x : ℝ≥0∞) := rfl
  rw [hdens, integral_withDensity_eq_integral_smul₀ hfm,
    intervalIntegral.integral_of_le τ.coe_nonneg]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  dsimp only [fPos]
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hf_nn x hx.1.le), mul_comm]

private theorem integral_nnrealDensityMeasure {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t) (hf_int : IntegrableOn f (Set.Ioi 0))
    {g : ℝ≥0 → ℝ} (hg : Measurable g) :
    ∫ t : ℝ≥0, g t ∂(nnrealDensityMeasure f) = ∫ t in Set.Ioi (0 : ℝ), g t.toNNReal * f t := by
  rw [nnrealDensityMeasure_def, integral_map measurable_real_toNNReal.aemeasurable
    hg.aestronglyMeasurable]
  let fPos : ℝ → ℝ≥0 := fun x ↦ Real.toNNReal (f x)
  have hfm : AEMeasurable fPos (volume.restrict (Set.Ioi (0 : ℝ))) :=
    measurable_real_toNNReal.comp_aemeasurable hf_int.aemeasurable
  have hdens : (fun x : ℝ ↦ ENNReal.ofReal (f x)) = fun x ↦ (fPos x : ℝ≥0∞) := rfl
  rw [hdens, integral_withDensity_eq_integral_smul₀ hfm]
  refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun x hx ↦ ?_))
  dsimp only [fPos]
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hf_nn x hx.out.le), mul_comm]

/-- CDF of `nnrealDensityMeasure f` equals `∫ t in 0..τ, f t`. -/
theorem nnrealDensityMeasure_real_Iic {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (τ : ℝ≥0) :
    (nnrealDensityMeasure f).real (Set.Iic τ) = ∫ t in (0 : ℝ)..(τ : ℝ), f t := by
  simpa using setIntegral_Iic_nnrealDensityMeasure_fn hf_nn hf_int
    (g := fun _ ↦ (1 : ℝ)) measurable_const τ

/-- Integral of `S` on `[0, τ]` against `nnrealDensityMeasure f` equals `∫ t in 0..τ, S t * f t`. -/
theorem setIntegral_Iic_nnrealDensityMeasure {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Ioi 0)) {S : ℝ → ℝ} (hS : Measurable S) (τ : ℝ≥0) :
    ∫ t in Set.Iic τ, S (t : ℝ) ∂(nnrealDensityMeasure f) =
      ∫ t in (0 : ℝ)..(τ : ℝ), S t * f t := by
  have h := setIntegral_Iic_nnrealDensityMeasure_fn hf_nn hf_int
    (g := fun t : ℝ≥0 ↦ S (t : ℝ)) (hS.comp measurable_coe_nnreal_real) τ
  exact h.trans <| intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
    rw [Set.uIoc_of_le τ.coe_nonneg] at ht; simp [Real.coe_toNNReal t ht.1.le])

/-- Interval-integral formula for `branchingRenewalForcing S (nnrealDensityMeasure f)`. -/
theorem branchingRenewalForcing_nnrealDensityMeasure {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Ioi 0)) {S : ℝ → ℝ} (hS : Measurable S) (τ : ℝ≥0) :
    branchingRenewalForcing S (nnrealDensityMeasure f) τ =
      (1 - ∫ t in (0 : ℝ)..(τ : ℝ), f t) * S (τ : ℝ) +
        ∫ t in (0 : ℝ)..(τ : ℝ), S t * f t := by
  rw [branchingRenewalForcing_apply, nnrealDensityMeasure_real_Iic hf_nn hf_int τ,
    setIntegral_Iic_nnrealDensityMeasure hf_nn hf_int hS τ]

/-- Interval-integral formula for `renewalConv h (nnrealDensityMeasure f)`. -/
theorem renewalConv_nnrealDensityMeasure {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Ioi 0)) {h : ℝ≥0 → ℝ} (hh : Measurable h) (τ : ℝ≥0) :
    TauCeti.Probability.renewalConv h (nnrealDensityMeasure f) τ =
      ∫ t in (0 : ℝ)..(τ : ℝ), h (Real.toNNReal ((τ : ℝ) - t)) * f t := by
  have hg : Measurable fun s : ℝ≥0 ↦ h (τ - s) := hh.comp (measurable_const.sub measurable_id)
  rw [TauCeti.Probability.renewalConv_def,
    setIntegral_Iic_nnrealDensityMeasure_fn hf_nn hf_int hg τ]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
  rw [Set.uIoc_of_le τ.coe_nonneg] at ht; congr 2; ext
  rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr ht.2), Real.coe_toNNReal _ ht.1.le,
    Real.coe_toNNReal _ (sub_nonneg.mpr ht.2)]

/-! ### 2. Repaired Laplace transform (`lem:branchgen`), uniqueness, and Erratum 1 -/

/-- One-sided Laplace transform `L[φ](p) = ∫_0^∞ φ(t) e^{-pt} dt`. -/
noncomputable def laplaceOf (φ : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), φ t * Real.exp (-p * t)

/-- Definitional expansion of `laplaceOf`. -/
theorem laplaceOf_def (φ : ℝ → ℝ) :
    laplaceOf φ = fun p ↦ ∫ t in Set.Ioi (0 : ℝ), φ t * Real.exp (-p * t) := by rfl

/-- Applied expansion of `laplaceOf`. -/
theorem laplaceOf_apply (φ : ℝ → ℝ) (p : ℝ) :
    laplaceOf φ p = ∫ t in Set.Ioi (0 : ℝ), φ t * Real.exp (-p * t) := by rfl

/-- Integrability of `t ↦ exp (-a * t) * exp (-p * t)` on `(0, ∞)` for `0 < a + p`. -/
theorem integrableOn_exp_neg_mul {a p : ℝ} (hap : 0 < a + p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * Real.exp (-p * t)) (Set.Ioi 0) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hap
  have hi := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hap
    (fun _ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
  refine (hi.const_mul (a + p)⁻¹).congr (ae_of_all _ fun t ↦ ?_)
  simp only [smul_eq_mul, mul_one, ← Real.exp_add]
  field_simp [hap.ne']; congr 1; ring

private theorem integrableOn_exp_neg {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-p * t)) (Set.Ioi 0) :=
  (integrableOn_exp_neg_mul (a := 0) (by linarith)).congr (ae_of_all _ fun t ↦ by simp)

/-- Laplace transform of `t ↦ exp (-a * t)` at `p` equals `1 / (a + p)` for `0 < a + p`. -/
theorem laplaceOf_exp_neg_mul {a p : ℝ} (hap : 0 < a + p) :
    laplaceOf (fun t ↦ Real.exp (-a * t)) p = 1 / (a + p) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hap
  have h1 : (1 : ℝ) = ∫ x in Set.Ioi (0 : ℝ), (a + p) * Real.exp (-(a + p) * x) := by
    have hi : ∫ _ : ℝ, (1 : ℝ) ∂ProbabilityTheory.expMeasure (a + p) = 1 := by simp
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hap] at hi
    simp only [smul_eq_mul, mul_one] at hi
    refine hi.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_)
    congr 2; ring
  rw [integral_const_mul] at h1
  rw [laplaceOf_apply, show ∫ t in Set.Ioi (0 : ℝ), Real.exp (-a * t) * Real.exp (-p * t) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(a + p) * t) from
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [← Real.exp_add]; congr 1; ring]
  exact eq_one_div_of_mul_eq_one_right h1.symm

/-- Integrability of `φ(t) e^{-pt}` on `(0, ∞)` for measurable bounded `φ` and `p > 0`. -/
theorem integrableOn_exp_neg_mul_of_bounded {φ : ℝ → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hbd : ∀ t, 0 ≤ t → |φ t| ≤ C) {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t ↦ φ t * Real.exp (-p * t)) (Set.Ioi 0) := by
  refine ((integrableOn_exp_neg hp).const_mul (max C 0)).mono'
    (hφ.mul (by fun_prop)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right ((hbd t ht.out.le).trans (le_max_left _ _)) (Real.exp_pos _).le

/-- Nonnegativity and strict bound `laplaceOf f p < 1` for a probability density `f` and `p > 0`. -/
theorem laplaceOf_lt_one_of_probDensity {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Ioi 0)) (hf_one : ∫ t in Set.Ioi (0 : ℝ), f t = 1)
    {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t ↦ f t * Real.exp (-p * t)) (Set.Ioi 0) ∧
      0 ≤ laplaceOf f p ∧ laplaceOf f p < 1 := by
  have hint : IntegrableOn (fun t ↦ f t * Real.exp (-p * t)) (Set.Ioi 0) := by
    refine hf_int.mono' (hf_int.aestronglyMeasurable.mul (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t ht.out.le),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (hf_nn t ht.out.le)
      (Real.exp_le_one_iff.mpr (by nlinarith [ht.out]))
  refine ⟨hint, setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (hf_nn t ht.out.le) (Real.exp_pos _).le, ?_⟩
  have hdiff_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), 0 ≤ f t - f t * Real.exp (-p * t) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ sub_nonneg.mpr
      (mul_le_of_le_one_right (hf_nn t ht.out.le)
        (Real.exp_le_one_iff.mpr (by nlinarith [ht.out]))))
  have heq : ∫ t in Set.Ioi (0 : ℝ), (f t - f t * Real.exp (-p * t)) = 1 - laplaceOf f p := by
    rw [integral_sub hf_int hint, hf_one, laplaceOf_apply]
  have hge : 0 ≤ 1 - laplaceOf f p := heq ▸ integral_nonneg_of_ae hdiff_nn
  have hne : 1 - laplaceOf f p ≠ 0 := by
    intro h0
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hdiff_nn (hf_int.sub hint)).mp (heq.trans h0)
    have hfae : f =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
      filter_upwards [hae, (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ ht)]
        with t ht0 htm
      simp only [Pi.zero_apply] at ht0
      have hpos : 0 < 1 - Real.exp (-p * t) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [htm.out]))
      exact (mul_eq_zero.mp (by linarith)).resolve_right hpos.ne'
    have h1 : (1 : ℝ) = 0 := by rw [← hf_one, integral_congr_ae hfae]; simp
    norm_num at h1
  linarith [lt_of_le_of_ne hge hne.symm]

private theorem setLIntegral_Ioi_add_right (g : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ τ in Set.Ioi t, g (τ - t) = ∫⁻ u in Set.Ioi (0 : ℝ), g u := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_right_eq_self _ t]
  refine lintegral_congr_ae (.of_forall fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp [Set.indicator_of_mem, hu, show t < u + t by linarith]
  · simp [Set.indicator_of_notMem, hu, show ¬ t < u + t by linarith]

private theorem setIntegral_Ioi_add_right (g : ℝ → ℝ) (t : ℝ) :
    ∫ τ in Set.Ioi t, g (τ - t) = ∫ u in Set.Ioi (0 : ℝ), g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self _ t]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp [Set.indicator_of_mem, hu, show t < u + t by linarith]
  · simp [Set.indicator_of_notMem, hu, show ¬ t < u + t by linarith]

private theorem setIntegral_Ioi_conv {G F : ℝ → ℝ} (hG_m : Measurable G)
    (hG_i : IntegrableOn G (Set.Ioi 0)) (hF_i : IntegrableOn F (Set.Ioi 0)) :
    IntegrableOn (fun τ ↦ ∫ t in Set.Ioc 0 τ, G (τ - t) * F t) (Set.Ioi 0) ∧
      ∫ τ in Set.Ioi (0 : ℝ), (∫ t in Set.Ioc 0 τ, G (τ - t) * F t) =
        (∫ u in Set.Ioi (0 : ℝ), G u) * (∫ t in Set.Ioi (0 : ℝ), F t) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let K : ℝ → ℝ → ℝ := fun t τ ↦ if t < τ then G (τ - t) * F t else 0
  have hK_asm : AEStronglyMeasurable (Function.uncurry K) (μ₀.prod μ₀) := by
    have heq : Function.uncurry K = {z : ℝ × ℝ | z.1 < z.2}.indicator
        fun z ↦ G (z.2 - z.1) * F z.1 := by ext z; simp [Function.uncurry, K, Set.indicator_apply]
    rw [heq]
    exact ((hG_m.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable.mul
      (hF_i.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  have hK_fin : ∫⁻ z, ‖Function.uncurry K z‖ₑ ∂(μ₀.prod μ₀) < ∞ := by
    rw [lintegral_prod _ hK_asm.aemeasurable.eNorm]
    have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
        (∫⁻ τ, ‖K t τ‖ₑ ∂μ₀) = (∫⁻ u in Set.Ioi (0 : ℝ), ‖G u‖ₑ) * ‖F t‖ₑ := by
      intro t ht
      have hsub : ∫⁻ τ in Set.Ioi (0 : ℝ), ‖K t τ‖ₑ =
          ∫⁻ τ in Set.Ioi t, ‖G (τ - t)‖ₑ * ‖F t‖ₑ := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr_ae (.of_forall fun τ ↦ ?_)
        by_cases hτ : t < τ
        · simp [K, hτ, Set.indicator_of_mem, ht.out.trans hτ, eNorm_mul]
        · simp [K, hτ, Set.indicator_of_notMem]
      change ∫⁻ τ in Set.Ioi (0 : ℝ), ‖K t τ‖ₑ = _
      rw [hsub, setLIntegral_Ioi_add_right (fun u ↦ ‖G u‖ₑ * ‖F t‖ₑ) t,
        lintegral_mul_const' _ _ eNorm_ne_top]
    change (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ τ, ‖K t τ‖ₑ ∂μ₀) < ∞
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_const_mul' _ _ hG_i.2.ne]
    exact ENNReal.mul_lt_top hG_i.2 hF_i.2
  have hK_int : Integrable (Function.uncurry K) (μ₀.prod μ₀) := ⟨hK_asm, hK_fin⟩
  have hcongr_τ : ∀ τ ∈ Set.Ioi (0 : ℝ),
      (∫ t, Function.uncurry K (t, τ) ∂μ₀) = ∫ t in Set.Ioc 0 τ, G (τ - t) * F t := by
    intro τ _
    have h1 : (∫ t in Set.Ioi (0 : ℝ), K t τ) = ∫ t in Set.Ioo 0 τ, G (τ - t) * F t := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      by_cases h0 : 0 < t <;> by_cases hτ : t < τ <;> simp [K, h0, hτ]
    change ∫ t in Set.Ioi (0 : ℝ), K t τ = _; rw [h1]; exact setIntegral_congr_set Ioo_ae_eq_Ioc
  refine ⟨hK_int.integral_prod_right.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
    (.of_forall fun τ hτ ↦ hcongr_τ τ hτ)), ?_⟩
  have hswap := integral_integral_swap hK_int
  change (∫ t in Set.Ioi (0 : ℝ), ∫ τ, Function.uncurry K (t, τ) ∂μ₀) =
      ∫ τ in Set.Ioi (0 : ℝ), ∫ t, Function.uncurry K (t, τ) ∂μ₀ at hswap
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_τ] at hswap
  rw [← hswap]
  have hleft : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∫ τ, Function.uncurry K (t, τ) ∂μ₀) = (∫ u in Set.Ioi (0 : ℝ), G u) * F t := by
    intro t ht
    have h1 : (∫ τ in Set.Ioi (0 : ℝ), K t τ) = ∫ τ in Set.Ioi t, G (τ - t) * F t := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (.of_forall fun τ ↦ ?_)
      by_cases hτ : t < τ
      · simp [K, hτ, ht.out.trans hτ]
      · simp [K, hτ]
    change ∫ τ in Set.Ioi (0 : ℝ), K t τ = _
    rw [h1, setIntegral_Ioi_add_right (fun u ↦ G u * F t) t, integral_mul_const]
  rw [setIntegral_congr_fun measurableSet_Ioi hleft, integral_const_mul]

/-- Laplace transform of a causal convolution on `(0, ∞)` (`lem:branchgen`). -/
theorem laplaceOf_conv_Ioi {g f : ℝ → ℝ} (hg_m : Measurable g) {p : ℝ}
    (hg_i : IntegrableOn (fun t ↦ g t * Real.exp (-p * t)) (Set.Ioi 0))
    (hf_i : IntegrableOn (fun t ↦ f t * Real.exp (-p * t)) (Set.Ioi 0)) :
    IntegrableOn (fun τ ↦ (∫ t in (0 : ℝ)..τ, g (τ - t) * f t) * Real.exp (-p * τ)) (Set.Ioi 0) ∧
      laplaceOf (fun τ ↦ ∫ t in (0 : ℝ)..τ, g (τ - t) * f t) p =
        laplaceOf g p * laplaceOf f p := by
  obtain ⟨hi, heq⟩ := setIntegral_Ioi_conv
    (G := fun t ↦ g t * Real.exp (-p * t)) (F := fun t ↦ f t * Real.exp (-p * t))
    (hg_m.mul (by fun_prop)) hg_i hf_i
  have hcongr : ∀ τ ∈ Set.Ioi (0 : ℝ),
      (∫ t in Set.Ioc 0 τ, (g (τ - t) * Real.exp (-p * (τ - t))) * (f t * Real.exp (-p * t))) =
        (∫ t in (0 : ℝ)..τ, g (τ - t) * f t) * Real.exp (-p * τ) := by
    intro τ hτ
    rw [intervalIntegral.integral_of_le hτ.out.le, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  refine ⟨hi.congr ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall hcongr)), ?_⟩
  rw [laplaceOf_apply, ← setIntegral_congr_fun measurableSet_Ioi hcongr]
  simpa only [laplaceOf_apply] using heq

/-- Laplace transform of the antiderivative `τ ↦ ∫ t in 0..τ, φ t` (`Appendix.tex:199`). -/
theorem laplaceOf_primitive_Ioi {φ : ℝ → ℝ} {p : ℝ} (hp : 0 < p)
    (hφ_i : IntegrableOn (fun t ↦ φ t * Real.exp (-p * t)) (Set.Ioi 0)) :
    IntegrableOn (fun τ ↦ (∫ t in (0 : ℝ)..τ, φ t) * Real.exp (-p * τ)) (Set.Ioi 0) ∧
      laplaceOf (fun τ ↦ ∫ t in (0 : ℝ)..τ, φ t) p = (1 / p) * laplaceOf φ p := by
  have hexp : IntegrableOn (fun t : ℝ ↦ (1 : ℝ) * Real.exp (-p * t)) (Set.Ioi 0) :=
    (integrableOn_exp_neg hp).congr (ae_of_all _ fun t ↦ by simp)
  have h1 := laplaceOf_conv_Ioi (g := fun _ ↦ (1 : ℝ)) measurable_const hexp hφ_i
  have hl : laplaceOf (fun _ : ℝ ↦ (1 : ℝ)) p = 1 / p := by
    simpa using laplaceOf_exp_neg_mul (a := 0) (by linarith)
  simpa [hl] using h1

/-- Integrability of `h(τ) e^{-pτ}` for any locally bounded solution of `eq:renewal_eq`. -/
theorem integrableOn_laplace_of_renewal {S f h : ℝ → ℝ} (hS_m : Measurable S)
    {C_S : ℝ} (hS_bd : ∀ t, 0 ≤ t → |S t| ≤ C_S)
    (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t) (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf_one : ∫ t in Set.Ioi (0 : ℝ), f t = 1)
    (hh_m : Measurable h) (hh_bd : ∀ T, 0 ≤ T → ∃ C, ∀ t ∈ Set.Icc 0 T, |h t| ≤ C)
    (heq : ∀ τ, 0 ≤ τ →
      h τ = (1 - ∫ s in (0 : ℝ)..τ, f s) * S τ + ∫ t in (0 : ℝ)..τ, (h (τ - t) + S t) * f t)
    {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun τ ↦ h τ * Real.exp (-p * τ)) (Set.Ioi 0) := by
  obtain ⟨hf_l_int, _, hr_lt⟩ := laplaceOf_lt_one_of_probDensity hf_nn hf_int hf_one hp
  let r : ℝ := laplaceOf f p
  let C₀ : ℝ := max C_S 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hw_int_on : ∀ R : ℝ, 0 ≤ R →
      IntegrableOn (fun τ ↦ |h τ| * Real.exp (-p * τ)) (Set.Ioc 0 R) := by
    intro R hR
    obtain ⟨B, hB⟩ := hh_bd R hR
    refine (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)).mono'
      ((continuous_abs.measurable.comp hh_m).mul (by fun_prop)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun τ hτ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hτ.1]))).trans (hB τ ⟨hτ.1.le, hτ.2⟩)
  have hbound : ∀ R : ℝ, 0 < R →
      ∫ τ in (0 : ℝ)..R, ‖h τ * Real.exp (-p * τ)‖ ≤ (2 * C₀ / p) / (1 - r) := by
    intro R hR
    obtain ⟨B, hB⟩ := hh_bd R hR.le
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hR.le⟩)
    let w : ℝ → ℝ := fun τ ↦ |h τ| * Real.exp (-p * τ)
    have hw_m : Measurable w := (continuous_abs.measurable.comp hh_m).mul (by fun_prop)
    have hw_int : IntegrableOn w (Set.Ioc 0 R) := hw_int_on R hR.le
    let μR : Measure ℝ := volume.restrict (Set.Ioc 0 R)
    let K : ℝ → ℝ → ℝ := fun t τ ↦
      if t < τ then w (τ - t) * (f t * Real.exp (-p * t)) else 0
    have hK_m : AEStronglyMeasurable (Function.uncurry K) (μR.prod μR) := by
      have heqK : Function.uncurry K = {z : ℝ × ℝ | z.1 < z.2}.indicator
          fun z ↦ w (z.2 - z.1) * (f z.1 * Real.exp (-p * z.1)) := by
        ext z; simp [Function.uncurry, K, Set.indicator_apply]
      rw [heqK]
      exact ((hw_m.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable.mul
        (((hf_int.mono_set Set.Ioc_subset_Ioi_self).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul (by fun_prop))).indicator
        (measurableSet_lt measurable_fst measurable_snd)
    have hK_int : Integrable (Function.uncurry K) (μR.prod μR) := by
      have hfR : IntegrableOn (fun t ↦ B * f t) (Set.Ioc 0 R) :=
        (hf_int.mono_set Set.Ioc_subset_Ioi_self).const_mul B
      refine (hfR.mul_prod (integrableOn_const (C := (1 : ℝ))
        (hs := measure_Ioc_lt_top.ne))).mono' hK_m ?_
      rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
      refine .of_forall fun z hz ↦ ?_
      simp only [Real.norm_eq_abs, mul_one, Function.uncurry]
      by_cases hlt : z.1 < z.2
      · simp only [K, hlt, ↓reduceIte]
        have hdiff : z.2 - z.1 ∈ Set.Icc 0 R :=
          ⟨sub_nonneg.mpr hlt.le, by linarith [hz.1.1, hz.2.2]⟩
        have hwle : w (z.2 - z.1) ≤ B := (mul_le_of_le_one_right (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hdiff.1]))).trans (hB _ hdiff)
        have hfle : f z.1 * Real.exp (-p * z.1) ≤ f z.1 :=
          mul_le_of_le_one_right (hf_nn _ hz.1.1.le)
            (Real.exp_le_one_iff.mpr (by nlinarith [hz.1.1]))
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          (mul_nonneg (hf_nn _ hz.1.1.le) (Real.exp_pos _).le))]
        exact mul_le_mul hwle hfle (mul_nonneg (hf_nn _ hz.1.1.le) (Real.exp_pos _).le) hB0
      · simp only [K, hlt, ↓reduceIte, abs_zero]; exact mul_nonneg hB0 (hf_nn _ hz.1.1.le)
    have hpt : ∀ τ ∈ Set.Ioc 0 R, w τ ≤ 2 * C₀ * Real.exp (-p * τ) + ∫ t, K t τ ∂μR := by
      intro τ hτ
      have hτ0 : 0 ≤ τ := hτ.1.le
      have hF1 : ∫ s in (0 : ℝ)..τ, f s ≤ 1 := by
        rw [intervalIntegral.integral_of_le hτ0, ← hf_one]
        exact setIntegral_mono_set hf_int ((ae_restrict_iff' measurableSet_Ioi).mpr
          (.of_forall fun s hs ↦ hf_nn s hs.out.le)) Set.Ioc_subset_Ioi_self.eventuallySubset
      have hfτ : IntegrableOn f (Set.Ioc 0 τ) := hf_int.mono_set Set.Ioc_subset_Ioi_self
      have hS_int : IntegrableOn (fun t ↦ S t * f t) (Set.Ioc 0 τ) :=
        (hfτ.const_mul C₀).mono' (hS_m.aestronglyMeasurable.mul hfτ.aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t ht.1.le)]
            exact mul_le_mul_of_nonneg_right ((hS_bd t ht.1.le).trans (le_max_left _ _))
              (hf_nn t ht.1.le)))
      have hh_int : IntegrableOn (fun t ↦ h (τ - t) * f t) (Set.Ioc 0 τ) :=
        (hfτ.const_mul B).mono'
          ((hh_m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            hfτ.aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t ht.1.le)]
            exact mul_le_mul_of_nonneg_right
              (hB (τ - t) ⟨sub_nonneg.mpr ht.2, by linarith [ht.1, hτ.2]⟩)
              (hf_nn t ht.1.le)))
      have hsplit : ∫ t in (0 : ℝ)..τ, (h (τ - t) + S t) * f t =
          (∫ t in Set.Ioc 0 τ, h (τ - t) * f t) + ∫ t in Set.Ioc 0 τ, S t * f t := by
        rw [intervalIntegral.integral_of_le hτ0, ← integral_add hh_int hS_int]
        exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
      have habs : |h τ| ≤ 2 * C₀ + ∫ t in Set.Ioc 0 τ, |h (τ - t)| * f t := by
        rw [heq τ hτ0, hsplit]
        have h1 : |(1 - ∫ s in (0 : ℝ)..τ, f s) * S τ| ≤ C₀ := by
          have hF0 : 0 ≤ ∫ s in (0 : ℝ)..τ, f s :=
            intervalIntegral.integral_nonneg hτ0 fun s hs ↦ hf_nn s hs.1
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hF1)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
            ((hS_bd τ hτ0).trans (le_max_left _ _))
        have h2 : |∫ t in Set.Ioc 0 τ, h (τ - t) * f t| ≤
            ∫ t in Set.Ioc 0 τ, |h (τ - t)| * f t := by
          rw [← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans_eq ?_
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t ht.1.le)]
        have h3 : |∫ t in Set.Ioc 0 τ, S t * f t| ≤ C₀ := by
          rw [← Real.norm_eq_abs]
          calc ‖∫ t in Set.Ioc 0 τ, S t * f t‖ ≤ ∫ t in Set.Ioc 0 τ, C₀ * f t := by
                refine (norm_integral_le_integral_norm _).trans
                  (integral_mono_ae hS_int.norm (hfτ.const_mul C₀) ?_)
                refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ ?_)
                dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t ht.1.le)]
                exact mul_le_mul_of_nonneg_right ((hS_bd t ht.1.le).trans (le_max_left _ _))
                  (hf_nn t ht.1.le)
            _ = C₀ * ∫ t in Set.Ioc 0 τ, f t := integral_const_mul _ _
            _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left
                (by rw [← intervalIntegral.integral_of_le hτ0]; exact hF1) hC₀
            _ = C₀ := mul_one _
        linarith [abs_add_le ((1 - ∫ s in (0 : ℝ)..τ, f s) * S τ)
          ((∫ t in Set.Ioc 0 τ, h (τ - t) * f t) + ∫ t in Set.Ioc 0 τ, S t * f t),
          abs_add_le (∫ t in Set.Ioc 0 τ, h (τ - t) * f t) (∫ t in Set.Ioc 0 τ, S t * f t)]
      have hKτ : (∫ t in Set.Ioc 0 τ, w (τ - t) * (f t * Real.exp (-p * t))) = ∫ t, K t τ ∂μR := by
        have h1 : (∫ t in Set.Ioc 0 R, K t τ) =
            ∫ t in Set.Ioo 0 τ, w (τ - t) * (f t * Real.exp (-p * t)) := by
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          by_cases h0 : 0 < t <;> by_cases hlt : t < τ
          · have : t ≤ R := hlt.le.trans hτ.2; simp [K, h0, hlt, this]
          · simp [K, h0, hlt]
          · simp [K, h0, hlt]
          · simp [K, h0, hlt]
        rw [show (∫ t, K t τ ∂μR) = ∫ t in Set.Ioc 0 R, K t τ from rfl, h1]
        exact (setIntegral_congr_set Ioo_ae_eq_Ioc).symm
      have hmul := mul_le_mul_of_nonneg_right habs (Real.exp_pos (-p * τ)).le
      rw [add_mul, ← integral_mul_const] at hmul
      refine hmul.trans_eq ?_; rw [← hKτ]; congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      dsimp only [w]; rw [mul_assoc, mul_assoc]; congr 1; rw [mul_left_comm, ← Real.exp_add]
      congr 1; ring
    have hexpR : IntegrableOn (fun τ ↦ 2 * C₀ * Real.exp (-p * τ)) (Set.Ioc 0 R) :=
      ((integrableOn_exp_neg hp).mono_set Set.Ioc_subset_Ioi_self).const_mul (2 * C₀)
    have hI_le : ∫ τ in Set.Ioc 0 R, w τ ≤
        (∫ τ in Set.Ioc 0 R, 2 * C₀ * Real.exp (-p * τ)) + ∫ τ, (∫ t, K t τ ∂μR) ∂μR := by
      refine (integral_mono_ae hw_int (hexpR.add hK_int.integral_prod_right)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hpt))).trans_eq ?_
      exact integral_add hexpR hK_int.integral_prod_right
    have hterm1 : ∫ τ in Set.Ioc 0 R, 2 * C₀ * Real.exp (-p * τ) ≤ 2 * C₀ / p := by
      rw [integral_const_mul]
      calc 2 * C₀ * ∫ τ in Set.Ioc 0 R, Real.exp (-p * τ)
          ≤ 2 * C₀ * ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-p * τ) := mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (integrableOn_exp_neg hp) (.of_forall fun _ ↦ (Real.exp_pos _).le)
              Set.Ioc_subset_Ioi_self.eventuallySubset) (by positivity)
        _ = 2 * C₀ / p := by
            have hl := laplaceOf_exp_neg_mul (a := 0) (p := p) (by linarith)
            simp only [laplaceOf_apply, neg_zero, zero_mul, Real.exp_zero, one_mul, one_div] at hl
            rw [hl]; ring
    have hI_nn : 0 ≤ ∫ τ in Set.Ioc 0 R, w τ :=
      setIntegral_nonneg measurableSet_Ioc fun τ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hterm2 : ∫ τ, (∫ t, K t τ ∂μR) ∂μR ≤ (∫ τ in Set.Ioc 0 R, w τ) * r := by
      rw [(integral_integral_swap hK_int).symm]
      have hKt : ∀ t ∈ Set.Ioc 0 R,
          (∫ τ, K t τ ∂μR) ≤ (∫ u in Set.Ioc 0 R, w u) * (f t * Real.exp (-p * t)) := by
        intro t ht
        have h1 : (∫ τ in Set.Ioc 0 R, K t τ) =
            (∫ τ in Set.Ioc t R, w (τ - t)) * (f t * Real.exp (-p * t)) := by
          rw [← integral_mul_const, ← integral_indicator measurableSet_Ioc,
            ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (.of_forall fun τ ↦ ?_)
          by_cases h0 : 0 < τ <;> by_cases hRτ : τ ≤ R <;> by_cases htτ : t < τ
          · simp [K, h0, hRτ, htτ]
          · simp [K, h0, hRτ, htτ]
          · simp [K, h0, hRτ, htτ]
          · simp [K, h0, hRτ, htτ]
          · exact absurd (ht.1.trans htτ) h0
          · simp [K, h0, hRτ, htτ]
          · simp [K, h0, hRτ, htτ]
          · simp [K, h0, hRτ, htτ]
        have hsub : ∫ τ in Set.Ioc t R, w (τ - t) ≤ ∫ u in Set.Ioc 0 R, w u := by
          rw [← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_comp_sub_right w t,
            sub_self, ← intervalIntegral.integral_of_le hR.le]
          exact intervalIntegral.integral_mono_interval le_rfl (sub_nonneg.mpr ht.2)
            (by linarith [ht.1])
            ((ae_restrict_iff' measurableSet_Ioc).mpr
              (.of_forall fun _ _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le))
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hw_int)
        change ∫ τ in Set.Ioc 0 R, K t τ ∂volume ≤ _; rw [h1]
        exact mul_le_mul_of_nonneg_right hsub (mul_nonneg (hf_nn t ht.1.le) (Real.exp_pos _).le)
      calc ∫ t, (∫ τ, K t τ ∂μR) ∂μR
          ≤ ∫ t in Set.Ioc 0 R, (∫ u in Set.Ioc 0 R, w u) * (f t * Real.exp (-p * t)) :=
            integral_mono_ae hK_int.integral_prod_left
              ((hf_l_int.mono_set Set.Ioc_subset_Ioi_self).const_mul _)
              ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall hKt))
        _ = (∫ u in Set.Ioc 0 R, w u) * ∫ t in Set.Ioc 0 R, f t * Real.exp (-p * t) :=
            integral_const_mul _ _
        _ ≤ (∫ u in Set.Ioc 0 R, w u) * r := mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hf_l_int ((ae_restrict_iff' measurableSet_Ioi).mpr
              (.of_forall fun t ht ↦ mul_nonneg (hf_nn t ht.out.le) (Real.exp_pos _).le))
              Set.Ioc_subset_Ioi_self.eventuallySubset) hI_nn
    have hnorm : ∫ τ in (0 : ℝ)..R, ‖h τ * Real.exp (-p * τ)‖ = ∫ τ in Set.Ioc 0 R, w τ := by
      rw [intervalIntegral.integral_of_le hR.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [hnorm]; exact (le_div_iff₀ (sub_pos.mpr hr_lt)).mpr (by linarith)
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((2 * C₀ / p) / (1 - r)) 0
    (fun R ↦ ?_) tendsto_id ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ hbound R hR)
  by_cases hR0 : 0 ≤ R
  · refine (hw_int_on R hR0).mono' ((hh_m.mul (by fun_prop)).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun τ _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  · rw [id_eq, Set.Ioc_eq_empty (not_lt.mpr (le_of_not_ge hR0))]; exact integrableOn_empty

private theorem measurable_indicator_primitive {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hf_int : IntegrableOn f (Set.Ioi 0)) :
    Measurable fun t : ℝ ↦ if 0 ≤ t then ∫ s in (0 : ℝ)..t, f s else 0 := by
  refine Monotone.measurable fun a b hab ↦ ?_
  by_cases hb : 0 ≤ b
  · by_cases ha : 0 ≤ a
    · simp only [ha, hb, ↓reduceIte]
      exact intervalIntegral.integral_mono_interval le_rfl ha hab
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (.of_forall fun s hs ↦ hf_nn s hs.1.le))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
          (hf_int.mono_set Set.Ioc_subset_Ioi_self))
    · simp only [ha, hb, ↓reduceIte]
      exact intervalIntegral.integral_nonneg hb fun s hs ↦ hf_nn s hs.1
  · have ha : ¬ 0 ≤ a := fun h ↦ hb (h.trans hab)
    simp [ha, hb]

/-- Repaired forward Laplace transform identity for `eq:renewal_eq` (`lem:branchgen`). -/
theorem lem_branchgen_repaired {S f h : ℝ → ℝ} (hS_m : Measurable S)
    {C_S : ℝ} (hS_bd : ∀ t, 0 ≤ t → |S t| ≤ C_S)
    (hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t) (hf_int : IntegrableOn f (Set.Ioi 0))
    (hf_one : ∫ t in Set.Ioi (0 : ℝ), f t = 1)
    (hh_m : Measurable h) (hh_bd : ∀ T, 0 ≤ T → ∃ C, ∀ t ∈ Set.Icc 0 T, |h t| ≤ C)
    (heq : ∀ τ, 0 ≤ τ →
      h τ = (1 - ∫ s in (0 : ℝ)..τ, f s) * S τ + ∫ t in (0 : ℝ)..τ, (h (τ - t) + S t) * f t)
    {p : ℝ} (hp : 0 < p) :
    laplaceOf h p =
      (laplaceOf S p - laplaceOf (fun t ↦ S t * ∫ s in (0 : ℝ)..t, f s) p +
        (1 / p) * laplaceOf (fun t ↦ S t * f t) p) / (1 - laplaceOf f p) := by
  let F : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, f s
  let F₀ : ℝ → ℝ := fun τ ↦ if 0 ≤ τ then F τ else 0
  have hF0 : ∀ τ, 0 ≤ τ → 0 ≤ F τ ∧ F τ ≤ 1 := fun τ hτ ↦ by
    refine ⟨intervalIntegral.integral_nonneg hτ fun s hs ↦ hf_nn s hs.1, ?_⟩
    dsimp only [F]; rw [intervalIntegral.integral_of_le hτ, ← hf_one]
    exact setIntegral_mono_set hf_int ((ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun s hs ↦ hf_nn s hs.out.le)) Set.Ioc_subset_Ioi_self.eventuallySubset
  obtain ⟨hf_l_int, _, hr_lt⟩ := laplaceOf_lt_one_of_probDensity hf_nn hf_int hf_one hp
  have hS_l_int : IntegrableOn (fun t ↦ S t * Real.exp (-p * t)) (Set.Ioi 0) :=
    integrableOn_exp_neg_mul_of_bounded hS_m hS_bd hp
  have hSF₀_l_int : IntegrableOn (fun t ↦ S t * F₀ t * Real.exp (-p * t)) (Set.Ioi 0) := by
    have hSF₀_m : Measurable fun t ↦ S t * F₀ t :=
      hS_m.mul (measurable_indicator_primitive hf_nn hf_int)
    refine integrableOn_exp_neg_mul_of_bounded hSF₀_m (C := max C_S 0) (fun t ht ↦ ?_) hp
    rw [abs_mul, show F₀ t = F t by simp [F₀, ht], abs_of_nonneg (hF0 t ht).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hF0 t ht).2).trans
      ((hS_bd t ht).trans (le_max_left _ _))
  have hSF_l_int : IntegrableOn (fun t ↦ S t * F t * Real.exp (-p * t)) (Set.Ioi 0) :=
    hSF₀_l_int.congr ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ by
      simp [F₀, ht.out.le]))
  have hSf_l_int : IntegrableOn (fun t ↦ S t * f t * Real.exp (-p * t)) (Set.Ioi 0) := by
    refine (hf_l_int.const_mul (max C_S 0)).mono'
      ((hS_m.aestronglyMeasurable.mul hf_int.aestronglyMeasurable).mul (by fun_prop)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf_nn t ht.out.le),
      abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hS_bd t ht.out.le).trans (le_max_left _ _))
      (mul_nonneg (hf_nn t ht.out.le) (Real.exp_pos _).le)
  have hh_l_int := integrableOn_laplace_of_renewal hS_m hS_bd hf_nn hf_int hf_one hh_m hh_bd heq hp
  obtain ⟨hconv_int, hconv_lap⟩ := laplaceOf_conv_Ioi hh_m hh_l_int hf_l_int
  obtain ⟨hprim_int, hprim_lap⟩ := laplaceOf_primitive_Ioi hp hSf_l_int
  have hsplit : (fun τ ↦ h τ * Real.exp (-p * τ)) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun τ ↦ (S τ * Real.exp (-p * τ) - S τ * F τ * Real.exp (-p * τ)) +
        ((∫ t in (0 : ℝ)..τ, h (τ - t) * f t) * Real.exp (-p * τ) +
          (∫ t in (0 : ℝ)..τ, S t * f t) * Real.exp (-p * τ)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun τ hτ ↦ ?_)
    have hτ0 : 0 ≤ τ := hτ.out.le
    have hfτ : IntegrableOn f (Set.Ioc 0 τ) := hf_int.mono_set Set.Ioc_subset_Ioi_self
    obtain ⟨B, hB⟩ := hh_bd τ hτ0
    have hS_τ : IntegrableOn (fun t ↦ S t * f t) (Set.Ioc 0 τ) :=
      (hfτ.const_mul (max C_S 0)).mono' (hS_m.aestronglyMeasurable.mul hfτ.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t ht.1.le)]
          exact mul_le_mul_of_nonneg_right ((hS_bd t ht.1.le).trans (le_max_left _ _))
            (hf_nn t ht.1.le)))
    have hh_τ : IntegrableOn (fun t ↦ h (τ - t) * f t) (Set.Ioc 0 τ) :=
      (hfτ.const_mul (max B 0)).mono'
        ((hh_m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          hfτ.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t ht.1.le)]
          exact mul_le_mul_of_nonneg_right
            ((hB (τ - t) ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩).trans (le_max_left _ _))
            (hf_nn t ht.1.le)))
    have hint_eq : ∫ t in (0 : ℝ)..τ, (h (τ - t) + S t) * f t =
        (∫ t in (0 : ℝ)..τ, h (τ - t) * f t) + ∫ t in (0 : ℝ)..τ, S t * f t := by
      rw [intervalIntegral.integral_of_le hτ0, intervalIntegral.integral_of_le hτ0,
        intervalIntegral.integral_of_le hτ0, ← integral_add hh_τ hS_τ]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
    dsimp only; rw [heq τ hτ0, hint_eq]; ring
  have hLHS : laplaceOf h p = laplaceOf S p - laplaceOf (fun t ↦ S t * F t) p +
      (laplaceOf h p * laplaceOf f p + (1 / p) * laplaceOf (fun t ↦ S t * f t) p) := by
    have h1 := integral_add (hS_l_int.sub hSF_l_int) (hconv_int.add hprim_int)
    have h2 := integral_sub hS_l_int hSF_l_int
    have h3 := integral_add hconv_int hprim_int
    simp only [Pi.add_apply, Pi.sub_apply] at h1 h2 h3
    calc laplaceOf h p
        = ∫ τ in Set.Ioi (0 : ℝ), (S τ * Real.exp (-p * τ) - S τ * F τ * Real.exp (-p * τ)) +
            ((∫ t in (0 : ℝ)..τ, h (τ - t) * f t) * Real.exp (-p * τ) +
              (∫ t in (0 : ℝ)..τ, S t * f t) * Real.exp (-p * τ)) := by
          rw [laplaceOf_apply, integral_congr_ae hsplit]
      _ = laplaceOf S p - laplaceOf (fun t ↦ S t * F t) p +
            (laplaceOf h p * laplaceOf f p + (1 / p) * laplaceOf (fun t ↦ S t * f t) p) := by
          rw [h1, h2, h3, ← laplaceOf_apply S p, ← laplaceOf_apply (fun t ↦ S t * F t) p,
            ← laplaceOf_apply _ p, hconv_lap, ← laplaceOf_apply _ p, hprim_lap]
  exact eq_div_of_mul_eq (sub_pos.mpr hr_lt).ne' (by linarith)

/-- Uniqueness of the one-sided Laplace transform for continuous functions on `[0, ∞)`. -/
theorem eqOn_Ici_of_laplaceOf_eq {h₁ h₂ : ℝ → ℝ}
    (hc₁ : ContinuousOn h₁ (Set.Ici 0)) (hc₂ : ContinuousOn h₂ (Set.Ici 0))
    {p₀ : ℝ}
    (hi₁ : IntegrableOn (fun t ↦ h₁ t * Real.exp (-p₀ * t)) (Set.Ioi 0))
    (hi₂ : IntegrableOn (fun t ↦ h₂ t * Real.exp (-p₀ * t)) (Set.Ioi 0))
    (hlap : ∀ p, p₀ ≤ p → laplaceOf h₁ p = laplaceOf h₂ p) :
    Set.EqOn h₁ h₂ (Set.Ici 0) := by
  let d : ℝ → ℝ := fun t ↦ h₁ t * Real.exp (-p₀ * t) - h₂ t * Real.exp (-p₀ * t)
  have hd_int : IntegrableOn d (Set.Ioi 0) := hi₁.sub hi₂
  let g₁ : ℝ → ℝ := fun t ↦ max (d t) 0
  let g₂ : ℝ → ℝ := fun t ↦ max (-d t) 0
  have hg₁_int : IntegrableOn g₁ (Set.Ioi 0) := hd_int.norm.mono'
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable hd_int.aestronglyMeasurable)
    (.of_forall fun t ↦ by
      simp only [Real.norm_eq_abs]; rw [abs_of_nonneg (le_max_right (d t) 0)]
      exact max_le (le_abs_self (d t)) (abs_nonneg (d t)))
  have hg₂_int : IntegrableOn g₂ (Set.Ioi 0) := hd_int.neg.norm.mono'
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable hd_int.neg.aestronglyMeasurable)
    (.of_forall fun t ↦ by
      simp only [Real.norm_eq_abs]; rw [abs_of_nonneg (le_max_right (-d t) 0)]
      exact max_le (le_abs_self (-d t)) (abs_nonneg (-d t)))
  let μ₁ := nnrealDensityMeasure g₁
  let μ₂ := nnrealDensityMeasure g₂
  have hfin₁ : IsFiniteMeasure μ₁ := isFiniteMeasure_nnrealDensityMeasure
    (fun _ _ ↦ le_max_right _ _) hg₁_int
  have hfin₂ : IsFiniteMeasure μ₂ := isFiniteMeasure_nnrealDensityMeasure
    (fun _ _ ↦ le_max_right _ _) hg₂_int
  have hmom : ∀ n : ℕ,
      ∫ x : ℝ≥0, Real.exp (-(n : ℝ) * (x : ℝ)) ∂μ₁ =
        ∫ x : ℝ≥0, Real.exp (-(n : ℝ) * (x : ℝ)) ∂μ₂ := by
    intro n
    have hm : Measurable fun x : ℝ≥0 ↦ Real.exp (-(n : ℝ) * (x : ℝ)) := by fun_prop
    rw [integral_nnrealDensityMeasure (fun _ _ ↦ le_max_right _ _) hg₁_int hm,
      integral_nnrealDensityMeasure (fun _ _ ↦ le_max_right _ _) hg₂_int hm]
    have hexp_int : ∀ a : ℝ → ℝ, IntegrableOn (fun t ↦ a t * Real.exp (-p₀ * t)) (Set.Ioi 0) →
        IntegrableOn (fun t ↦ a t * Real.exp (-(p₀ + n) * t)) (Set.Ioi 0) := by
      intro a ha
      have hmn : Measurable fun t : ℝ ↦ Real.exp (-(n : ℝ) * t) := by fun_prop
      refine ha.norm.mono' ((ha.aestronglyMeasurable.mul hmn.aestronglyMeasurable).congr
        ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t _ ↦ by
          dsimp only [Pi.mul_apply]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring))) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ ?_)
      simp only [Real.norm_eq_abs]
      rw [show -(p₀ + n) * t = -p₀ * t + -(n : ℝ) * t by ring,
        Real.exp_add, ← mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr ?_)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) ht.out.le
    have hi₁n := hexp_int h₁ hi₁
    have hi₂n := hexp_int h₂ hi₂
    have hm_t : Measurable fun t : ℝ ↦ Real.exp (-(n : ℝ) * (t.toNNReal : ℝ)) := by fun_prop
    have hdiff_i : IntegrableOn (fun t ↦ Real.exp (-(n : ℝ) * t.toNNReal) * g₁ t) (Set.Ioi 0) ∧
        IntegrableOn (fun t ↦ Real.exp (-(n : ℝ) * t.toNNReal) * g₂ t) (Set.Ioi 0) := by
      refine ⟨hg₁_int.mono' (hm_t.aestronglyMeasurable.mul hg₁_int.aestronglyMeasurable) ?_,
        hg₂_int.mono' (hm_t.aestronglyMeasurable.mul hg₂_int.aestronglyMeasurable) ?_⟩ <;>
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t _ ↦ ?_)
        simp only [Real.norm_eq_abs]
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (le_max_right _ _)]
        refine mul_le_of_le_one_left (le_max_right _ _) (Real.exp_le_one_iff.mpr ?_)
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
          (NNReal.coe_nonneg _)
    have hsub : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t.toNNReal) * g₁ t) -
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(n : ℝ) * t.toNNReal) * g₂ t = 0 := by
      have his := integral_sub hdiff_i.1 hdiff_i.2
      rw [← his]
      have hcongr : (fun t ↦ Real.exp (-(n : ℝ) * t.toNNReal) * g₁ t -
            Real.exp (-(n : ℝ) * t.toNNReal) * g₂ t) =ᵐ[volume.restrict (Set.Ioi 0)]
          fun t ↦ h₁ t * Real.exp (-(p₀ + n) * t) - h₂ t * Real.exp (-(p₀ + n) * t) := by
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ ?_)
        have hsplit : g₁ t - g₂ t = d t := by
          dsimp only [g₁, g₂]; rcases le_total (d t) 0 with h | h <;> simp [h]
        dsimp only
        rw [← mul_sub, hsplit, Real.coe_toNNReal t ht.out.le]
        dsimp only [d]
        rw [show Real.exp (-(p₀ + n) * t) = Real.exp (-p₀ * t) * Real.exp (-(n : ℝ) * t) from by
          rw [← Real.exp_add]; congr 1; ring]
        ring
      rw [integral_congr_ae hcongr, integral_sub hi₁n hi₂n, ← laplaceOf_apply, ← laplaceOf_apply,
        hlap (p₀ + n) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]), sub_self]
    exact sub_eq_zero.mp hsub
  have hμ : μ₁ = μ₂ := TauCeti.Measure.ext_of_forall_integral_exp_neg_natCast_mul_eq hmom
  have hIoi : Set.EqOn h₁ h₂ (Set.Ioi 0) := by
    intro t₀ ht₀
    by_contra hne
    have hcont : ContinuousAt (fun t ↦ h₁ t - h₂ t) t₀ :=
      (hc₁.sub hc₂).continuousAt (Ici_mem_nhds ht₀)
    have hbranch : ∀ (gpos gzero : ℝ → ℝ),
        nnrealDensityMeasure gpos = nnrealDensityMeasure gzero →
        IntegrableOn gpos (Set.Ioi 0) → (∀ t, 0 ≤ gpos t) →
        (∃ δ > 0, δ < t₀ ∧ (∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), 0 < gpos t ∧ gzero t = 0)) →
        False := by
      intro gpos gzero hmeq hgp_int hgp_nn ⟨δ, hδ0, hδt, hdom⟩
      let s : Set ℝ := Set.Ioo (t₀ - δ) (t₀ + δ)
      let U : Set ℝ≥0 := ((↑) : ℝ≥0 → ℝ) ⁻¹' s
      have hU_m : MeasurableSet U := measurableSet_Ioo.preimage measurable_coe_nnreal_real
      have hpre : Real.toNNReal ⁻¹' U = s := by
        ext t; refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
        · have ht0 : 0 ≤ t := by
            by_contra hlt
            simp only [U, Set.mem_preimage, s, Set.mem_Ioo,
              Real.toNNReal_of_nonpos (not_le.mp hlt).le, NNReal.coe_zero] at ht
            linarith
          simpa [U, Real.coe_toNNReal _ ht0] using ht
        · simpa [U, Real.coe_toNNReal _ (by linarith [ht.1] : 0 ≤ t)] using ht
      have hs_sub : s ⊆ Set.Ioi 0 := fun t ht ↦ lt_trans (sub_pos.mpr hδt) ht.1
      have hzero : nnrealDensityMeasure gzero U = 0 := by
        rw [nnrealDensityMeasure_def, Measure.map_apply measurable_real_toNNReal hU_m, hpre,
          withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr hs_sub]
        exact (setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
          simp [(hdom t ht).2]).trans lintegral_zero
      have hpos_int : 0 < ∫ t in s, gpos t := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall hgp_nn) (hgp_int.mono_set hs_sub)]
        have hsupp : Function.support gpos ∩ s = s :=
          Set.inter_eq_right.mpr fun t ht ↦ (hdom t ht).1.ne'
        rw [hsupp, Real.volume_Ioo]; simp [hδ0]
      have hpos_meas : 0 < nnrealDensityMeasure gpos U := by
        rw [nnrealDensityMeasure_def, Measure.map_apply measurable_real_toNNReal hU_m, hpre,
          withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          Set.inter_eq_left.mpr hs_sub,
          ← ofReal_integral_eq_lintegral_ofReal (hgp_int.mono_set hs_sub) (.of_forall hgp_nn)]
        exact ENNReal.ofReal_pos.mpr hpos_int
      rw [hmeq, hzero] at hpos_meas; exact lt_irrefl 0 hpos_meas
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
    · obtain ⟨ε, hε0, hε⟩ := Metric.continuousAt_iff.mp hcont (-(h₁ t₀ - h₂ t₀) / 2) (by linarith)
      let δ : ℝ := min ε (t₀ / 2)
      refine hbranch g₂ g₁ hμ.symm hg₂_int (fun _ ↦ le_max_right _ _)
        ⟨δ, lt_min hε0 (half_pos ht₀), (min_le_right _ _).trans_lt (half_lt_self ht₀),
          fun t ht ↦ ?_⟩
      have hdiff : h₁ t - h₂ t < 0 := by
        have := hε (lt_of_lt_of_le (Real.dist_eq t t₀ ▸ abs_sub_lt_iff.mpr
          ⟨by linarith [ht.2], by linarith [ht.1]⟩) (min_le_left _ _))
        rw [Real.dist_eq] at this; linarith [abs_lt.mp this]
      have hd_neg : d t < 0 := by
        dsimp only [d]; rw [← sub_mul]; exact mul_neg_of_neg_of_pos hdiff (Real.exp_pos (-p₀ * t))
      exact ⟨lt_max_of_lt_left (neg_pos.mpr hd_neg), max_eq_right hd_neg.le⟩
    · obtain ⟨ε, hε0, hε⟩ := Metric.continuousAt_iff.mp hcont ((h₁ t₀ - h₂ t₀) / 2) (by linarith)
      let δ : ℝ := min ε (t₀ / 2)
      refine hbranch g₁ g₂ hμ hg₁_int (fun _ ↦ le_max_right _ _)
        ⟨δ, lt_min hε0 (half_pos ht₀), (min_le_right _ _).trans_lt (half_lt_self ht₀),
          fun t ht ↦ ?_⟩
      have hdiff : 0 < h₁ t - h₂ t := by
        have := hε (lt_of_lt_of_le (Real.dist_eq t t₀ ▸ abs_sub_lt_iff.mpr
          ⟨by linarith [ht.2], by linarith [ht.1]⟩) (min_le_left _ _))
        rw [Real.dist_eq] at this; linarith [abs_lt.mp this]
      have hd_pos : 0 < d t := by
        dsimp only [d]; rw [← sub_mul]; exact mul_pos hdiff (Real.exp_pos (-p₀ * t))
      exact ⟨lt_max_of_lt_left hd_pos, max_eq_right (neg_nonpos.mpr hd_pos.le)⟩
  exact hIoi.of_subset_closure hc₁ hc₂ Set.Ioi_subset_Ici_self (by rw [closure_Ioi])

private theorem jukesCantorTwo_branchEntropy_ge {t : ℝ} (ht : 1 ≤ t) :
    (1 / 4 : ℝ) * Real.log 2 ≤ (jukesCantorModel Bool (1 / 2) (by norm_num)).branchEntropy t := by
  let M := jukesCantorModel Bool (1 / 2) (by norm_num)
  have ht0 : 0 ≤ t := by linarith
  have hPne : ∀ {a b : Bool}, a ≠ b → M.transitionProb t a b = (1 - Real.exp (-t)) / 2 := by
    intro a b hab
    rw [jukesCantorModel_transitionProb_of_ne Bool (1 / 2) (by norm_num) t hab]
    simp [Fintype.card_bool]
  have hexp_le : Real.exp (-t) ≤ 1 / 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans Real.exp_neg_one_lt_half.le
  have hnegMulLog_ge : ∀ x : ℝ, 1 / 4 ≤ x → x ≤ 1 / 2 →
      (1 / 4 : ℝ) * Real.log 2 ≤ Real.negMulLog x := by
    intro x hx1 hx2
    have hx0 : 0 < x := by linarith
    have hlog : Real.log 2 ≤ -Real.log x := by
      rw [← Real.log_inv]
      exact Real.log_le_log (by positivity) (le_inv_of_le_inv₀ (by positivity) (by linarith))
    rw [Real.negMulLog, neg_mul, ← mul_neg]
    exact mul_le_mul hx1 hlog (Real.log_nonneg (by norm_num)) (by positivity)
  have htf_lo : (1 / 4 : ℝ) ≤ M.transitionProb t true false := by rw [hPne (by decide)]; linarith
  have htf_hi : M.transitionProb t true false ≤ 1 / 2 := by
    rw [hPne (by decide)]; linarith [Real.exp_pos (-t)]
  have hft_lo : (1 / 4 : ℝ) ≤ M.transitionProb t false true := by rw [hPne (by decide)]; linarith
  have hft_hi : M.transitionProb t false true ≤ 1 / 2 := by
    rw [hPne (by decide)]; linarith [Real.exp_pos (-t)]
  have hnn (a b : Bool) : 0 ≤ (1 / 2 : ℝ) * Real.negMulLog (M.transitionProb t a b) :=
    mul_nonneg (by norm_num) (Real.negMulLog_nonneg (M.transitionProb_nonneg ht0 a b)
      (M.transitionProb_le_one ht0 a b))
  have h1 := mul_le_mul_of_nonneg_left (hnegMulLog_ge _ htf_lo htf_hi)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h2 := mul_le_mul_of_nonneg_left (hnegMulLog_ge _ hft_lo hft_hi)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hπ : ∀ a : Bool, M.π a = 1 / 2 := fun a ↦ by
    dsimp only [M]; rw [jukesCantorModel_π]; simp [Fintype.card_bool]
  change (1 / 4 : ℝ) * Real.log 2 ≤ M.branchEntropy t
  rw [M.branchEntropy_eq_sum_negMulLog, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    hπ true, hπ false]
  linarith [hnn true true, hnn false false]

private theorem exp_one_pdf_eq (t : ℝ) :
    ProbabilityTheory.exponentialPDFReal 1 t = if 0 ≤ t then Real.exp (-t) else 0 := by
  rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal]
  simp [Real.Gamma_one]

private theorem integral_exp_one_pdf {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, ProbabilityTheory.exponentialPDFReal 1 s = 1 - Real.exp (-t) := by
  have hcongr : ∫ s in (0 : ℝ)..t, ProbabilityTheory.exponentialPDFReal 1 s =
      ∫ s in (0 : ℝ)..t, Real.exp (-s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs
    simp [exp_one_pdf_eq, hs.1]
  rw [hcongr]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-s)) s := fun s _ ↦ by
    simpa using (((hasDerivAt_id s).neg).exp).fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t)]
  simp; ring

private theorem integrableOn_Ioi_exp_one_pdf :
    IntegrableOn (ProbabilityTheory.exponentialPDFReal 1) (Set.Ioi 0) := by
  refine (integrableOn_exp_neg (p := 1) zero_lt_one).congr ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ ?_)
  simp [exp_one_pdf_eq, ht.out.le]

private theorem setIntegral_Ioi_exp_one_pdf :
    ∫ t in Set.Ioi (0 : ℝ), ProbabilityTheory.exponentialPDFReal 1 t = 1 := by
  have hl := laplaceOf_exp_neg_mul (a := 0) (p := 1) (by norm_num)
  rw [laplaceOf_apply] at hl
  have heq : ∫ t in Set.Ioi (0 : ℝ), ProbabilityTheory.exponentialPDFReal 1 t =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [exp_one_pdf_eq, ht.out.le]
  rw [heq]; simpa using hl

/-- **Erratum 1 Counterexample (`lem:branchgen`, `Appendix.tex:181-183, 203-207`,
`main.tex:264-266`)**: on the 2-state Jukes–Cantor model `jukesCantorModel Bool (1/2)` with
unit-rate exponential branch lengths, the true renewal solution `branchingSubtreeEntropicDist`
satisfies `lem_branchgen_repaired` and strictly violates all four source Laplace-transform
formula variants arising from `(p - 1)` vs `(1/p - 1)` and conflating `L[S * F]` with
`L[S * f]`. -/
theorem lem_branchgen_erratum1_counterexample :
    let M := jukesCantorModel Bool (1 / 2) (by norm_num)
    let S := M.branchEntropy
    let f := ProbabilityTheory.exponentialPDFReal 1
    let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
    let h : ℝ → ℝ := fun τ ↦ branchingSubtreeEntropicDist S (nnrealDensityMeasure f) τ.toNNReal
    (∀ p, 0 < p → laplaceOf h p =
      (laplaceOf S p - laplaceOf (fun t ↦ S t * F t) p +
        (1 / p) * laplaceOf (fun t ↦ S t * f t) p) / (1 - laplaceOf f p)) ∧
    laplaceOf h (1 / 1000) ≠
      (laplaceOf S (1 / 1000) + ((1 / 1000 : ℝ) - 1) *
        laplaceOf (fun t ↦ S t * F t) (1 / 1000)) / (1 - laplaceOf f (1 / 1000)) ∧
    laplaceOf h (1 / 1000) ≠
      (laplaceOf S (1 / 1000) + (1 / (1 / 1000 : ℝ) - 1) *
        laplaceOf (fun t ↦ S t * f t) (1 / 1000)) / (1 - laplaceOf f (1 / 1000)) ∧
    laplaceOf h (1 / 1000) ≠
      (laplaceOf S (1 / 1000) + (1 / (1 / 1000 : ℝ) - 1) *
        laplaceOf (fun t ↦ S t * F t) (1 / 1000)) / (1 - laplaceOf f (1 / 1000)) ∧
    laplaceOf h 2 ≠
      (laplaceOf S 2 + ((2 : ℝ) - 1) * laplaceOf (fun t ↦ S t * f t) 2) /
        (1 - laplaceOf f 2) := by
  intro M S f F h
  let μ := nnrealDensityMeasure f
  have hS_m : Measurable S := (continuous_branchEntropy M).measurable
  have hS_nn : ∀ t, 0 ≤ t → 0 ≤ S t := fun t ht ↦ M.branchEntropy_nonneg ht
  have hS_bd : ∀ t, 0 ≤ t → |S t| ≤ Real.log 2 := fun t ht ↦ by
    rw [abs_of_nonneg (hS_nn t ht)]
    simpa [Fintype.card_bool] using M.branchEntropy_le_log_card ht
  have hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht ↦ by
    dsimp only [f]; simp only [exp_one_pdf_eq, ht, ↓reduceIte]; positivity
  have hf_int : IntegrableOn f (Set.Ioi 0) := integrableOn_Ioi_exp_one_pdf
  have hf_one : ∫ t in Set.Ioi (0 : ℝ), f t = 1 := setIntegral_Ioi_exp_one_pdf
  have : IsProbabilityMeasure μ := isProbabilityMeasure_nnrealDensityMeasure hf_nn hf_int hf_one
  have hμ0 : μ {0} < 1 := by simp [μ]
  have : IsLocallyFiniteMeasure μ.renewalMeasure :=
    Measure.isLocallyFiniteMeasure_renewalMeasure μ hμ0
  have hh_m : Measurable h :=
    (TauCeti.Probability.measurable_renewalConv (measurable_branchingRenewalForcing hS_m μ)
      μ.renewalMeasure).comp measurable_real_toNNReal
  have hh_bd : ∀ T, 0 ≤ T → ∃ C, ∀ t ∈ Set.Icc 0 T, |h t| ≤ C := fun T _ ↦ by
    refine ⟨(2 * Real.log 2) * μ.renewalMeasure.real (Set.Iic T.toNNReal), fun t ht ↦ ?_⟩
    have hle : t.toNNReal ≤ T.toNNReal := Real.toNNReal_le_toNNReal ht.2
    exact TauCeti.Probability.abs_renewalConv_le
      (abs_branchingRenewalForcing_le μ fun t _ ↦ hS_bd t t.coe_nonneg)
      measure_Iic_lt_top.ne hle
  have heq : ∀ τ, 0 ≤ τ →
      h τ = (1 - F τ) * S τ + ∫ t in (0 : ℝ)..τ, (h (τ - t) + S t) * f t := fun τ hτ ↦ by
    have hren := branchingSubtreeEntropicDist_eq_add hS_m (fun T ↦ ⟨Real.log 2, fun t _ ↦
      hS_bd t t.coe_nonneg⟩) hμ0 τ.toNNReal
    dsimp only [μ] at hren
    have hh_nn_m : Measurable (branchingSubtreeEntropicDist S (nnrealDensityMeasure f)) := by
      rw [branchingSubtreeEntropicDist_def]
      exact TauCeti.Probability.measurable_renewalConv
        (measurable_branchingRenewalForcing hS_m (nnrealDensityMeasure f))
        (nnrealDensityMeasure f).renewalMeasure
    rw [branchingRenewalForcing_nnrealDensityMeasure hf_nn hf_int hS_m,
      renewalConv_nnrealDensityMeasure hf_nn hf_int hh_nn_m,
      Real.coe_toNNReal τ hτ] at hren
    refine hren.trans ?_
    have hint_eq : ∫ t in (0 : ℝ)..τ, (h (τ - t) + S t) * f t =
        (∫ t in (0 : ℝ)..τ, h (τ - t) * f t) + ∫ t in (0 : ℝ)..τ, S t * f t := by
      have hfτ : IntegrableOn f (Set.Ioc 0 τ) := hf_int.mono_set Set.Ioc_subset_Ioi_self
      obtain ⟨B, hB⟩ := hh_bd τ hτ
      have hhτ : IntegrableOn (fun t ↦ h (τ - t) * f t) (Set.Ioc 0 τ) :=
        (hfτ.const_mul (max B 0)).mono'
          ((hh_m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            hfτ.aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t ht.1.le)]
            exact mul_le_mul_of_nonneg_right ((hB (τ - t)
              ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩).trans (le_max_left _ _))
              (hf_nn t ht.1.le)))
      have hSτ : IntegrableOn (fun t ↦ S t * f t) (Set.Ioc 0 τ) :=
        (hfτ.const_mul (max (Real.log 2) 0)).mono'
          (hS_m.aestronglyMeasurable.mul hfτ.aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn t ht.1.le)]
            exact mul_le_mul_of_nonneg_right ((hS_bd t ht.1.le).trans (le_max_left _ _))
              (hf_nn t ht.1.le)))
      rw [intervalIntegral.integral_of_le hτ, intervalIntegral.integral_of_le hτ,
        intervalIntegral.integral_of_le hτ, ← integral_add hhτ hSτ]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
    change _ = (1 - ∫ s in (0 : ℝ)..τ, f s) * S τ + _
    rw [hint_eq]; ring
  have hrep : ∀ p, 0 < p → laplaceOf h p =
      (laplaceOf S p - laplaceOf (fun t ↦ S t * F t) p +
        (1 / p) * laplaceOf (fun t ↦ S t * f t) p) / (1 - laplaceOf f p) := fun p hp ↦
    lem_branchgen_repaired hS_m hS_bd hf_nn hf_int hf_one hh_m hh_bd heq hp
  have hF_bd : ∀ t, 0 ≤ t → 0 ≤ F t ∧ F t ≤ 1 := fun t ht ↦ by
    dsimp only [F]; rw [integral_exp_one_pdf ht]
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), by linarith [Real.exp_pos (-t)]⟩
  have hf_bd : ∀ t, 0 ≤ t → 0 ≤ f t ∧ f t ≤ 1 := fun t ht ↦ by
    refine ⟨hf_nn t ht, ?_⟩
    dsimp only [f]; simp only [exp_one_pdf_eq, ht, ↓reduceIte]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hSf_int : ∀ {p : ℝ}, 0 < p →
      IntegrableOn (fun t ↦ S t * f t * Real.exp (-p * t)) (Set.Ioi 0) := by
    intro p hp
    have hSf_m : Measurable fun t ↦ S t * f t :=
      hS_m.mul (ProbabilityTheory.measurable_exponentialPDFReal 1)
    refine integrableOn_exp_neg_mul_of_bounded hSf_m (C := Real.log 2) (fun t ht ↦ ?_) hp
    rw [abs_mul, abs_of_nonneg (hS_nn t ht), abs_of_nonneg (hf_nn t ht)]
    exact (mul_le_of_le_one_right (hS_nn t ht) (hf_bd t ht).2).trans
      (by simpa [abs_of_nonneg (hS_nn t ht)] using hS_bd t ht)
  have hSF_int : ∀ {p : ℝ}, 0 < p →
      IntegrableOn (fun t ↦ S t * F t * Real.exp (-p * t)) (Set.Ioi 0) := by
    intro p hp
    have hSF₀_m : Measurable fun t ↦ S t * if 0 ≤ t then F t else 0 :=
      hS_m.mul (measurable_indicator_primitive hf_nn hf_int)
    refine (integrableOn_exp_neg_mul_of_bounded hSF₀_m (C := Real.log 2) (fun t ht ↦ ?_) hp).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ by simp [F, ht.out.le]))
    simp only [ht, ↓reduceIte]
    rw [abs_mul, abs_of_nonneg (hS_nn t ht), abs_of_nonneg (hF_bd t ht).1]
    exact (mul_le_of_le_one_right (hS_nn t ht) (hF_bd t ht).2).trans
      (by simpa [abs_of_nonneg (hS_nn t ht)] using hS_bd t ht)
  have hp_SF_le : ∀ {p : ℝ}, 0 < p → p * laplaceOf (fun t ↦ S t * F t) p ≤ Real.log 2 := by
    intro p hp
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hle : laplaceOf (fun t ↦ S t * F t) p ≤ Real.log 2 * laplaceOf (fun _ ↦ (1 : ℝ)) p := by
      rw [laplaceOf_apply, laplaceOf_apply, ← integral_const_mul]
      simp only [one_mul]
      refine setIntegral_mono_on (hSF_int hp) ((integrableOn_exp_neg hp).const_mul (Real.log 2))
        measurableSet_Ioi fun t ht ↦ ?_
      have h1 : S t * F t ≤ Real.log 2 := by
        calc S t * F t ≤ S t * 1 := mul_le_mul_of_nonneg_left (hF_bd t ht.out.le).2
              (hS_nn t ht.out.le)
          _ = S t := mul_one _
          _ ≤ Real.log 2 := by simpa [abs_of_nonneg (hS_nn t ht.out.le)] using hS_bd t ht.out.le
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-p * t)).le
    have h1p : laplaceOf (fun _ : ℝ ↦ (1 : ℝ)) p = 1 / p := by
      simpa using laplaceOf_exp_neg_mul (a := 0) (p := p) (by linarith)
    rw [h1p] at hle
    calc p * laplaceOf (fun t ↦ S t * F t) p ≤ p * (Real.log 2 * (1 / p)) :=
          mul_le_mul_of_nonneg_left hle hp.le
      _ = Real.log 2 := by field_simp [hp.ne']
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSf_lo_p : (1 / 108 : ℝ) * Real.log 2 ≤ laplaceOf (fun t ↦ S t * f t) (1 / 1000) := by
    have hp : (0 : ℝ) < 1 / 1000 := by norm_num
    have hexp3 : (1 / 27 : ℝ) ≤ Real.exp (-3) := by
      have h3 : Real.exp 3 < 27 := by
        calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          _ < 3 ^ 3 := by gcongr; exact Real.exp_one_lt_three
          _ = 27 := by norm_num
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 3) h3.le
    have hsub : ∫ t in Set.Ioc (1 : ℝ) 2, (1 / 108 : ℝ) * Real.log 2 ≤
        ∫ t in Set.Ioc (1 : ℝ) 2, S t * f t * Real.exp (-(1 / 1000 : ℝ) * t) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((hSf_int hp).mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one)))
        measurableSet_Ioc fun t ht ↦ ?_
      have hS_t := jukesCantorTwo_branchEntropy_ge ht.1.le
      have hf_t : f t = Real.exp (-t) := by
        dsimp only [f]; simp [exp_one_pdf_eq, (by linarith [ht.1] : 0 ≤ t)]
      have hexp_t : (1 / 27 : ℝ) ≤ Real.exp (-t) * Real.exp (-(1 / 1000 : ℝ) * t) := by
        rw [← Real.exp_add]
        exact hexp3.trans (Real.exp_le_exp.mpr (by linarith [ht.2]))
      calc (1 / 108 : ℝ) * Real.log 2 = ((1 / 4 : ℝ) * Real.log 2) * (1 / 27 : ℝ) := by ring
        _ ≤ S t * (f t * Real.exp (-(1 / 1000 : ℝ) * t)) := by
            rw [hf_t]; exact mul_le_mul hS_t hexp_t (by positivity) (hS_nn t (by linarith [ht.1]))
        _ = S t * f t * Real.exp (-(1 / 1000 : ℝ) * t) := by ring
    have hmono := setIntegral_mono_set (hSf_int hp) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun t ht ↦ mul_nonneg (mul_nonneg (hS_nn t ht.out.le) (hf_nn t ht.out.le))
        (Real.exp_pos _).le))
      (show Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 from
        Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one)).eventuallySubset
    have hc : ∫ _ in Set.Ioc (1 : ℝ) 2, (1 / 108 : ℝ) * Real.log 2 =
        (1 / 108 : ℝ) * Real.log 2 := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
    rw [laplaceOf_apply]; linarith
  have hSf_hi_p : laplaceOf (fun t ↦ S t * f t) (1 / 1000) ≤ Real.log 2 := by
    have hp : (0 : ℝ) < 1 / 1000 := by norm_num
    have hle : laplaceOf (fun t ↦ S t * f t) (1 / 1000) ≤
        Real.log 2 * laplaceOf (fun t ↦ Real.exp (-t)) (1 / 1000) := by
      rw [laplaceOf_apply, laplaceOf_apply, ← integral_const_mul]
      refine setIntegral_mono_on (hSf_int hp)
        ((integrableOn_exp_neg_mul (a := 1) (p := 1 / 1000) (by norm_num)).congr
          (.of_forall fun t ↦ by simp) |>.const_mul (Real.log 2))
        measurableSet_Ioi fun t ht ↦ ?_
      dsimp only [f]; simp only [exp_one_pdf_eq, ht.out.le, ↓reduceIte]
      have hS_le : S t ≤ Real.log 2 := by
        simpa [abs_of_nonneg (hS_nn t ht.out.le)] using hS_bd t ht.out.le
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hS_le (Real.exp_pos (-t)).le)
        (Real.exp_pos (-(1 / 1000 : ℝ) * t)).le).trans_eq (by ring)
    have hl := laplaceOf_exp_neg_mul (a := 1) (p := 1 / 1000) (by norm_num)
    simp only [neg_one_mul] at hl
    rw [hl] at hle
    exact hle.trans (mul_le_of_le_one_right hlog2_pos.le (by norm_num))
  have hSF_lo_p : 124 * Real.log 2 ≤ laplaceOf (fun t ↦ S t * F t) (1 / 1000) := by
    have hp : (0 : ℝ) < 1 / 1000 := by norm_num
    have hexp_int : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(1 / 1000 : ℝ) * t) =
        Real.exp (-(1 / 1000 : ℝ)) * 1000 := by
      have hshift := setIntegral_Ioi_add_right
        (fun u ↦ Real.exp (-(1 / 1000 : ℝ) * (u + 1))) 1
      have hcongr1 : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(1 / 1000 : ℝ) * ((t - 1) + 1)) =
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(1 / 1000 : ℝ) * t) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
      have hcongr2 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 1000 : ℝ) * (u + 1)) =
          Real.exp (-(1 / 1000 : ℝ)) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 1000 : ℝ) * u) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
          rw [← Real.exp_add]; congr 1; ring
      have hl : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 1000 : ℝ) * u) = 1000 := by
        have h := laplaceOf_exp_neg_mul (a := 0) (p := 1 / 1000) (by norm_num)
        simp only [laplaceOf_apply, neg_zero, zero_mul, Real.exp_zero, one_mul] at h
        rw [h]; norm_num
      rw [← hcongr1, hshift, hcongr2, hl]
    have hlow_tail : (1 / 8 : ℝ) * Real.log 2 * (Real.exp (-(1 / 1000 : ℝ)) * 1000) ≤
        ∫ t in Set.Ioi (1 : ℝ), S t * F t * Real.exp (-(1 / 1000 : ℝ) * t) := by
      rw [← hexp_int, ← integral_const_mul]
      refine setIntegral_mono_on
        (((integrableOn_exp_neg hp).mono_set (Set.Ioi_subset_Ioi zero_le_one)).const_mul _)
        ((hSF_int hp).mono_set (Set.Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun t ht ↦ ?_
      have hS_t := jukesCantorTwo_branchEntropy_ge ht.out.le
      have hF_t : (1 / 2 : ℝ) ≤ F t := by
        dsimp only [F]; rw [integral_exp_one_pdf (by linarith [ht.out])]
        have hexp : Real.exp (-t) ≤ 1 / 2 :=
          (Real.exp_le_exp.mpr (by linarith [ht.out])).trans Real.exp_neg_one_lt_half.le
        linarith
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul hS_t hF_t (by norm_num)
        (hS_nn t (by linarith [ht.out]))) (Real.exp_pos (-(1 / 1000 : ℝ) * t)).le
      linarith [show (1 / 8 : ℝ) * Real.log 2 * Real.exp (-(1 / 1000 : ℝ) * t) =
        (1 / 4 : ℝ) * Real.log 2 * (1 / 2) * Real.exp (-(1 / 1000 : ℝ) * t) by ring]
    have hmono := setIntegral_mono_set (hSF_int hp) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun t ht ↦ mul_nonneg (mul_nonneg (hS_nn t ht.out.le) (hF_bd t ht.out.le).1)
        (Real.exp_pos _).le)) (Set.Ioi_subset_Ioi zero_le_one).eventuallySubset
    have hexp_ge : (999 / 1000 : ℝ) ≤ Real.exp (-(1 / 1000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 1000 : ℝ))]
    have hnum :
        124 * Real.log 2 ≤ (1 / 8 : ℝ) * Real.log 2 * (Real.exp (-(1 / 1000 : ℝ)) * 1000) := by
      nlinarith [hlog2_pos]
    rw [laplaceOf_apply]; linarith
  have hSf_2_pos : 0 < laplaceOf (fun t ↦ S t * f t) 2 := by
    have hp : (0 : ℝ) < 2 := by norm_num
    have hc_pos : 0 < (1 / 4 : ℝ) * Real.log 2 * Real.exp (-6) := by positivity
    have hsub : ∫ _ in Set.Ioc (1 : ℝ) 2, (1 / 4 : ℝ) * Real.log 2 * Real.exp (-6) ≤
        ∫ t in Set.Ioc (1 : ℝ) 2, S t * f t * Real.exp (-2 * t) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((hSf_int hp).mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one)))
        measurableSet_Ioc fun t ht ↦ ?_
      have hS_t := jukesCantorTwo_branchEntropy_ge ht.1.le
      have hf_t : f t = Real.exp (-t) := by
        dsimp only [f]; simp [exp_one_pdf_eq, (by linarith [ht.1] : 0 ≤ t)]
      have hexp_t : Real.exp (-6) ≤ Real.exp (-t) * Real.exp (-2 * t) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [ht.2])
      have hmul := mul_le_mul hS_t hexp_t (Real.exp_pos _).le (hS_nn t (by linarith [ht.1]))
      rw [hf_t] at *; linarith [show (1 / 4 : ℝ) * Real.log 2 * Real.exp (-6) =
        ((1 / 4 : ℝ) * Real.log 2) * Real.exp (-6) by ring,
        show S t * Real.exp (-t) * Real.exp (-2 * t) =
        S t * (Real.exp (-t) * Real.exp (-2 * t)) by ring]
    have hmono := setIntegral_mono_set (hSf_int hp) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun t ht ↦ mul_nonneg (mul_nonneg (hS_nn t ht.out.le) (hf_nn t ht.out.le))
        (Real.exp_pos _).le))
      (show Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 from
        Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one)).eventuallySubset
    have hc : ∫ _ in Set.Ioc (1 : ℝ) 2, (1 / 4 : ℝ) * Real.log 2 * Real.exp (-6) =
        (1 / 4 : ℝ) * Real.log 2 * Real.exp (-6) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
    rw [laplaceOf_apply]; linarith
  have hSF_2_pos : 0 < laplaceOf (fun t ↦ S t * F t) 2 := by
    have hp : (0 : ℝ) < 2 := by norm_num
    have hc_pos : 0 < (1 / 8 : ℝ) * Real.log 2 * Real.exp (-4) := by positivity
    have hsub : ∫ _ in Set.Ioc (1 : ℝ) 2, (1 / 8 : ℝ) * Real.log 2 * Real.exp (-4) ≤
        ∫ t in Set.Ioc (1 : ℝ) 2, S t * F t * Real.exp (-2 * t) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((hSF_int hp).mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one)))
        measurableSet_Ioc fun t ht ↦ ?_
      have hS_t := jukesCantorTwo_branchEntropy_ge ht.1.le
      have hF_t : (1 / 2 : ℝ) ≤ F t := by
        dsimp only [F]; rw [integral_exp_one_pdf (by linarith [ht.1])]
        have hexp : Real.exp (-t) ≤ 1 / 2 :=
          (Real.exp_le_exp.mpr (by linarith [ht.1])).trans Real.exp_neg_one_lt_half.le
        linarith
      have hexp_t : Real.exp (-4) ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith [ht.2])
      have hmul := mul_le_mul (mul_le_mul hS_t hF_t (by norm_num) (hS_nn t (by linarith [ht.1])))
        hexp_t (Real.exp_pos _).le
        (mul_nonneg (hS_nn t (by linarith [ht.1])) (hF_bd t (by linarith [ht.1])).1)
      linarith [show (1 / 8 : ℝ) * Real.log 2 * Real.exp (-4) =
        (1 / 4 : ℝ) * Real.log 2 * (1 / 2) * Real.exp (-4) by ring]
    have hmono := setIntegral_mono_set (hSF_int hp) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (.of_forall fun t ht ↦ mul_nonneg (mul_nonneg (hS_nn t ht.out.le) (hF_bd t ht.out.le).1)
        (Real.exp_pos _).le))
      (show Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 from
        Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one)).eventuallySubset
    have hc : ∫ _ in Set.Ioc (1 : ℝ) 2, (1 / 8 : ℝ) * Real.log 2 * Real.exp (-4) =
        (1 / 8 : ℝ) * Real.log 2 * Real.exp (-4) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
    rw [laplaceOf_apply]; linarith
  have hden_p : 0 < 1 - laplaceOf f (1 / 1000) :=
    sub_pos.mpr (laplaceOf_lt_one_of_probDensity hf_nn hf_int hf_one (by norm_num)).2.2
  have hden_2 : 0 < 1 - laplaceOf f 2 :=
    sub_pos.mpr (laplaceOf_lt_one_of_probDensity hf_nn hf_int hf_one (by norm_num)).2.2
  have hA : (laplaceOf S (1 / 1000) + ((1 / 1000 : ℝ) - 1) *
      laplaceOf (fun t ↦ S t * F t) (1 / 1000)) <
      (laplaceOf S (1 / 1000) - laplaceOf (fun t ↦ S t * F t) (1 / 1000) +
        (1 / (1 / 1000 : ℝ)) * laplaceOf (fun t ↦ S t * f t) (1 / 1000)) := by
    have h1 := hp_SF_le (p := 1 / 1000) (by norm_num)
    linarith [hSf_lo_p, hlog2_pos]
  have hB : (laplaceOf S (1 / 1000) - laplaceOf (fun t ↦ S t * F t) (1 / 1000) +
        (1 / (1 / 1000 : ℝ)) * laplaceOf (fun t ↦ S t * f t) (1 / 1000)) <
      (laplaceOf S (1 / 1000) + (1 / (1 / 1000 : ℝ) - 1) *
        laplaceOf (fun t ↦ S t * f t) (1 / 1000)) := by
    linarith [hSf_hi_p, hSF_lo_p, hlog2_pos]
  have hC : (laplaceOf S (1 / 1000) - laplaceOf (fun t ↦ S t * F t) (1 / 1000) +
        (1 / (1 / 1000 : ℝ)) * laplaceOf (fun t ↦ S t * f t) (1 / 1000)) <
      (laplaceOf S (1 / 1000) + (1 / (1 / 1000 : ℝ) - 1) *
        laplaceOf (fun t ↦ S t * F t) (1 / 1000)) := by
    linarith [hSf_hi_p, hSF_lo_p, hlog2_pos]
  have hD : (laplaceOf S 2 - laplaceOf (fun t ↦ S t * F t) 2 +
        (1 / (2 : ℝ)) * laplaceOf (fun t ↦ S t * f t) 2) <
      (laplaceOf S 2 + ((2 : ℝ) - 1) * laplaceOf (fun t ↦ S t * f t) 2) := by
    linarith [hSf_2_pos, hSF_2_pos]
  refine ⟨hrep, ?_, ?_, ?_, ?_⟩
  · rw [hrep (1 / 1000) (by norm_num)]
    exact (div_lt_div_iff_of_pos_right hden_p).mpr hA |>.ne'
  · rw [hrep (1 / 1000) (by norm_num)]
    exact (div_lt_div_iff_of_pos_right hden_p).mpr hB |>.ne
  · rw [hrep (1 / 1000) (by norm_num)]
    exact (div_lt_div_iff_of_pos_right hden_p).mpr hC |>.ne
  · rw [hrep 2 (by norm_num)]
    exact (div_lt_div_iff_of_pos_right hden_2).mpr hD |>.ne

end Papers.arxiv_2502_04067
