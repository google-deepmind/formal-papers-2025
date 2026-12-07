module

/- Source paper attribution (adapted work):
   Title: Generative Models for Parameter Space Reduction applied to Reduced Order Modelling
   Creators: Guglielmo Padula, Gianluigi Rozza
   Source: arXiv:2506.09721 (v1, 2025-06-11), https://arxiv.org/abs/2506.09721
   Copyright: Copyright © 2025 Guglielmo Padula, Gianluigi Rozza
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied. -/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Probability Divergences, ELBO/MELBO, and GAN Lower Bounds

Formalization of Section 1.1 of Guglielmo Padula and Gianluigi Rozza, *Generative Models for
Parameter Space Reduction applied to Reduced Order Modelling* (`arXiv:2506.09721v1`), in Lean with
standard axioms.

## Main declarations

- `InformationTheory.IsFiniteFirstMomentProb`, `InformationTheory.ProbEuclid`,
  `InformationTheory.IsProbDivergence`, `InformationTheory.standardGaussianProbEuclid`:
  $\mathrm{Prob}(\mathbb{R}^n)$ (finite first moment), divergences, and Gaussian witness.
- `InformationTheory.eq_of_setLIntegral_unitInterval_eq`,
  `InformationTheory.errata_radonNikodym_unitInterval_codomain_false`,
  `InformationTheory.exists_nonneg_rnDeriv_prob`,
  `InformationTheory.ae_eq_of_setLIntegral_ofReal_eq`: $[0, 1]$-density rigidity, Gaussian
  counterexample, and sharp $[0, \infty)$-valued Radon–Nikodym theorem.
- `InformationTheory.toReal_klDiv_eq_integral_log_rnDeriv`,
  `InformationTheory.isProbabilityMeasure_withDensity_ofReal`,
  `InformationTheory.klDiv_withDensity_ne_top`,
  `InformationTheory.toReal_klDiv_withDensity_eq_integral_mul_log_div`,
  `InformationTheory.exists_probEuclid_klDiv_ne_symm`,
  `InformationTheory.toReal_klDiv_withDensity_le_iff_neg_crossEntropy_le`,
  `InformationTheory.densityKL_le_iff_neg_crossEntropy_le`: KL formulas, asymmetry, and MLE.
- `InformationTheory.klDiv_compProd_condKernel_eq_add`,
  `InformationTheory.klDiv_fst_le_compProd_condKernel`, `InformationTheory.marginalFstDensity`,
  `InformationTheory.marginalSndDensity`, `InformationTheory.condFstGivenSndDensity`,
  `InformationTheory.condSndGivenFstDensity`, `InformationTheory.densityELBO`,
  `InformationTheory.densityMELBO`, `InformationTheory.densityELBO_eq_log_marginal_sub_klDiv`,
  `InformationTheory.densityELBO_le_log_marginal`,
  `InformationTheory.densityMELBO_eq_neg_klDiv_sub_integral`,
  `InformationTheory.densityMELBO_le_neg_klDiv`, `InformationTheory.stdNormalEuclid1Density`,
  `InformationTheory.linearGaussianJointDensity`, `InformationTheory.prodStdNormalJointDensity`,
  `InformationTheory.gaussian_elbo_melbo_example`: ELBO/MELBO and Gaussian instantiation.
- `InformationTheory.unhalvedJensenShannonDiv`,
  `InformationTheory.unhalvedJensenShannonDiv_eq_two_mul_jensenShannonDiv`,
  `InformationTheory.unhalvedJensenShannonDivReal`,
  `InformationTheory.isProbDivergence_unhalvedJensenShannonDivReal`,
  `InformationTheory.erealLog2Integral`,
  `InformationTheory.ereal_gan_lower_bound_le_two_mul_unhalvedJensenShannonDiv`,
  `InformationTheory.gan_lower_bound_log_le_unhalvedJensenShannonDiv`,
  `InformationTheory.gan_lower_bound_logb_two_le_two_mul_unhalvedJensenShannonDiv`,
  `InformationTheory.gan_lower_bound_log_eq_unhalvedJensenShannonDiv_optimal`: unhalved JS,
  GAN lower bounds, Goodfellow's bound, and attainment.

## Source correspondence & errata (`authorsample.tex`, lines 50–120)

- `lines 53–54`: `IsFiniteFirstMomentProb`, `ProbEuclid`, `IsProbDivergence` (`ProbEuclid` uses the
  canonical Borel σ-algebra rather than Lebesgue σ-algebra; see `README.md`).
- `lines 56–62`: `errata_radonNikodym_unitInterval_codomain_false`, `exists_nonneg_rnDeriv_prob`,
  `ae_eq_of_setLIntegral_ofReal_eq` (erratum: line 57 prints $f : \mathbb{R}^n \to [0, 1]$ instead
  of $[0, \infty)$, forcing $P_1 = P_2$ via `eq_of_setLIntegral_unitInterval_eq`).
- `lines 65–79`: `toReal_klDiv_eq_integral_log_rnDeriv`,
  `toReal_klDiv_withDensity_eq_integral_mul_log_div`, `exists_probEuclid_klDiv_ne_symm`,
  `densityKL_le_iff_neg_crossEntropy_le`.
- `Proposition 2` (`lines 88–103`): `klDiv_compProd_condKernel_eq_add`,
  `klDiv_fst_le_compProd_condKernel`, `densityELBO_le_log_marginal`, `densityMELBO_le_neg_klDiv`
  (erratum: line 101 prints a stray `da` after `MELBO(P_{1},P_{2},P_{3})`).
- `Proposition 3` (`lines 107–118`): `unhalvedJensenShannonDiv`,
  `isProbDivergence_unhalvedJensenShannonDivReal`,
  `ereal_gan_lower_bound_le_two_mul_unhalvedJensenShannonDiv`,
  `gan_lower_bound_logb_two_le_two_mul_unhalvedJensenShannonDiv`,
  `gan_lower_bound_log_le_unhalvedJensenShannonDiv`,
  `gan_lower_bound_log_eq_unhalvedJensenShannonDiv_optimal`.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_09721

/-! ### 1. Probability space `Prob(ℝ^n)` and divergences -/

section ProbEuclid

/-- Borel probability measures on `EuclideanSpace ℝ (Fin n)` with finite first absolute moment. -/
def IsFiniteFirstMomentProb {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 1 μ

/-- Definitional unfolding of `IsFiniteFirstMomentProb`. -/
theorem isFiniteFirstMomentProb_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsFiniteFirstMomentProb μ = (IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 1 μ) := by rfl

/-- Characterization of `IsFiniteFirstMomentProb`. -/
@[grind =] theorem isFiniteFirstMomentProb_iff {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsFiniteFirstMomentProb μ ↔ IsProbabilityMeasure μ ∧ TauCeti.HasFiniteMoment 1 μ := Iff.rfl

/-- `Prob(ℝ^n)`: Borel probability measures on `EuclideanSpace ℝ (Fin n)` with finite first moment.
-/
def ProbEuclid (n : ℕ) : Type :=
  {μ : Measure (EuclideanSpace ℝ (Fin n)) // IsFiniteFirstMomentProb μ}

namespace ProbEuclid

/-- Construct an element of `ProbEuclid n` from a measure satisfying `IsFiniteFirstMomentProb`. -/
def mk {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) (hμ : IsFiniteFirstMomentProb μ) :
    ProbEuclid n := ⟨μ, hμ⟩

/-- Underlying Borel measure of an element of `ProbEuclid n`. -/
@[coe] def toMeasure {n : ℕ} (P : ProbEuclid n) : Measure (EuclideanSpace ℝ (Fin n)) := P.1

instance instCoeOutMeasure (n : ℕ) : CoeOut (ProbEuclid n) (Measure (EuclideanSpace ℝ (Fin n))) :=
  ⟨toMeasure⟩

/-- The coercion from `ProbEuclid n` to `Measure (EuclideanSpace ℝ (Fin n))` is injective. -/
theorem toMeasure_injective {n : ℕ} :
    Function.Injective (toMeasure : ProbEuclid n → Measure (EuclideanSpace ℝ (Fin n))) :=
  fun _ _ h ↦ Subtype.ext h

/-- Two elements of `ProbEuclid n` are equal iff their underlying measures are equal. -/
@[ext] theorem ext {n : ℕ} {P Q : ProbEuclid n}
    (h : (P : Measure (EuclideanSpace ℝ (Fin n))) = (Q : Measure (EuclideanSpace ℝ (Fin n)))) :
    P = Q := toMeasure_injective h

@[simp] theorem coe_mk {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (hμ : IsFiniteFirstMomentProb μ) :
    ((mk μ hμ : ProbEuclid n) : Measure (EuclideanSpace ℝ (Fin n))) = μ := by rfl

/-- Every element of `ProbEuclid n` satisfies `IsFiniteFirstMomentProb`. -/
theorem isFiniteFirstMomentProb {n : ℕ} (P : ProbEuclid n) :
    IsFiniteFirstMomentProb (P : Measure (EuclideanSpace ℝ (Fin n))) := P.2

@[simp] theorem mk_coe {n : ℕ} (P : ProbEuclid n) :
    mk (P : Measure (EuclideanSpace ℝ (Fin n))) P.isFiniteFirstMomentProb = P := by rfl

instance instIsProbabilityMeasure {n : ℕ} (P : ProbEuclid n) :
    IsProbabilityMeasure (P : Measure (EuclideanSpace ℝ (Fin n))) := P.2.1

instance instIsFiniteMeasure {n : ℕ} (P : ProbEuclid n) :
    IsFiniteMeasure (P : Measure (EuclideanSpace ℝ (Fin n))) := inferInstance

instance instSigmaFinite {n : ℕ} (P : ProbEuclid n) :
    SigmaFinite (P : Measure (EuclideanSpace ℝ (Fin n))) := inferInstance

/-- Every element of `ProbEuclid n` has finite first moment. -/
theorem hasFiniteMoment_one {n : ℕ} (P : ProbEuclid n) :
    TauCeti.HasFiniteMoment 1 (P : Measure (EuclideanSpace ℝ (Fin n))) := P.2.2

end ProbEuclid

/-- Every multivariate Gaussian measure on `EuclideanSpace ℝ (Fin n)` has finite first moment. -/
theorem isFiniteFirstMomentProb_multivariateGaussian {n : ℕ}
    (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) :
    IsFiniteFirstMomentProb (multivariateGaussian m S) := by
  refine ⟨inferInstance, ?_⟩
  rw [TauCeti.hasFiniteMoment_def]
  refine ⟨0, (memLp_dist_iff_memLp_edist).mp ?_⟩
  simpa only [dist_zero_right, id_eq] using
    ((IsGaussian.memLp_two_id (μ := multivariateGaussian m S)).mono_exponent one_le_two).norm

/-- The standard Gaussian probability measure as an element of `ProbEuclid n`. -/
def standardGaussianProbEuclid (n : ℕ) : ProbEuclid n :=
  ProbEuclid.mk (multivariateGaussian 0 1) (isFiniteFirstMomentProb_multivariateGaussian 0 1)

/-- Non-vacuity of `ProbEuclid n` for every dimension `n : ℕ`. -/
instance instNonemptyProbEuclid (n : ℕ) : Nonempty (ProbEuclid n) := ⟨standardGaussianProbEuclid n⟩

/-- Predicate characterizing a divergence `D : ProbEuclid n → ProbEuclid n → ℝ`. -/
def IsProbDivergence {n : ℕ} (D : ProbEuclid n → ProbEuclid n → ℝ) : Prop :=
  (∀ P₁ P₂, 0 ≤ D P₁ P₂) ∧ (∀ P₁ P₂, D P₁ P₂ = 0 ↔ P₁ = P₂)

/-- Definitional unfolding of `IsProbDivergence`. -/
theorem isProbDivergence_def {n : ℕ} (D : ProbEuclid n → ProbEuclid n → ℝ) :
    IsProbDivergence D = ((∀ P₁ P₂, 0 ≤ D P₁ P₂) ∧ (∀ P₁ P₂, D P₁ P₂ = 0 ↔ P₁ = P₂)) := by rfl

/-- Characterization of `IsProbDivergence`. -/
@[grind =] theorem isProbDivergence_iff {n : ℕ} (D : ProbEuclid n → ProbEuclid n → ℝ) :
    IsProbDivergence D ↔ (∀ P₁ P₂, 0 ≤ D P₁ P₂) ∧ (∀ P₁ P₂, D P₁ P₂ = 0 ↔ P₁ = P₂) := Iff.rfl

end ProbEuclid

/-! ### 2. Radon–Nikodym proposition, unit-interval obstruction, and sharp repair -/

section RadonNikodym

/-- **Rigidity for `[0, 1]`-valued Radon–Nikodym densities**: if two probability measures `P₁, P₂`
satisfy `P₁ B = ∫⁻ x in B, ENNReal.ofReal (f x) ∂P₂` with `f x ∈ [0, 1]`, then `P₁ = P₂`. -/
theorem eq_of_setLIntegral_unitInterval_eq {X : Type*} [MeasurableSpace X]
    {P₁ P₂ : Measure X} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : X → ℝ} (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hrep : ∀ B, MeasurableSet B → P₁ B = ∫⁻ x in B, ENNReal.ofReal (f x) ∂P₂) : P₁ = P₂ := by
  ext B hB
  have hle (A : Set X) (hA : MeasurableSet A) : P₁ A ≤ P₂ A := by
    rw [hrep A hA]
    calc ∫⁻ x in A, ENNReal.ofReal (f x) ∂P₂
        ≤ ∫⁻ _ in A, (1 : ℝ≥0∞) ∂P₂ := lintegral_mono fun x ↦ ENNReal.ofReal_le_one.2 (hf_mem x).2
      _ = P₂ A := by simp
  have hBc_le := hle Bᶜ hB.compl
  rw [measure_compl hB (measure_ne_top P₁ B), measure_compl hB (measure_ne_top P₂ B),
    measure_univ, measure_univ] at hBc_le
  exact le_antisymm (hle B hB)
    ((ENNReal.sub_le_sub_iff_left prob_le_one ENNReal.one_ne_top).1 hBc_le)

/-- **Refutation of the `[0, 1]`-codomain Radon–Nikodym claim**: in every positive dimension `n`,
`N(0, (1/4) I)` and `N(0, I)` satisfy `P₁ ≪ P₂` and `P₁ ≠ P₂`, so no `f : ℝ^n → [0, 1]` can
represent `P₁` as a Radon–Nikodym density with respect to `P₂`. -/
theorem errata_radonNikodym_unitInterval_codomain_false (n : ℕ) [NeZero n] :
    ∃ P₁ P₂ : ProbEuclid n,
      (P₁ : Measure (EuclideanSpace ℝ (Fin n))) ≪ (P₂ : Measure (EuclideanSpace ℝ (Fin n))) ∧
      P₁ ≠ P₂ ∧ ¬ ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, (∀ x, f x ∈ Set.Icc 0 1) ∧
        ∀ B, MeasurableSet B → (P₁ : Measure (EuclideanSpace ℝ (Fin n))) B =
          ∫⁻ x in B, ENNReal.ofReal (f x) ∂(P₂ : Measure (EuclideanSpace ℝ (Fin n))) := by
  let S₁ : Matrix (Fin n) (Fin n) ℝ := (1 / 4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let S₂ : Matrix (Fin n) (Fin n) ℝ := 1
  have hS₁ : S₁.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 4)
  have hS₂ : S₂.PosDef := Matrix.PosDef.one
  let P₁ := ProbEuclid.mk (multivariateGaussian 0 S₁)
    (isFiniteFirstMomentProb_multivariateGaussian 0 S₁)
  let P₂ := ProbEuclid.mk (multivariateGaussian 0 S₂)
    (isFiniteFirstMomentProb_multivariateGaussian 0 S₂)
  have hne : P₁ ≠ P₂ := by
    intro heq
    have hcov := congrArg TauCeti.covMatrix (congrArg ProbEuclid.toMeasure heq)
    simp only [P₁, P₂, ProbEuclid.coe_mk,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₁.posSemidef,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 hS₂.posSemidef] at hcov
    have h00 := congrFun (congrFun hcov 0) 0; simp [S₁, S₂] at h00
  refine ⟨P₁, P₂, multivariateGaussian_absolutelyContinuous_multivariateGaussian 0 0 hS₁ hS₂,
    hne, fun ⟨f, hf_mem, hrep⟩ ↦
      hne (ProbEuclid.ext (eq_of_setLIntegral_unitInterval_eq hf_mem hrep))⟩

/-- **Sharp repaired Radon–Nikodym existence**: if `P₁, P₂ ∈ Prob(ℝ^n)` satisfy `P₁ ≪ P₂`,
there exists a measurable nonnegative density `f : ℝ^n → [0, ∞)` representing `P₁` w.r.t. `P₂`. -/
theorem exists_nonneg_rnDeriv_prob {n : ℕ} (P₁ P₂ : ProbEuclid n)
    (hac : (P₁ : Measure (EuclideanSpace ℝ (Fin n))) ≪
      (P₂ : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      ∀ B, MeasurableSet B → (P₁ : Measure (EuclideanSpace ℝ (Fin n))) B =
        ∫⁻ x in B, ENNReal.ofReal (f x) ∂(P₂ : Measure (EuclideanSpace ℝ (Fin n))) := by
  let μ := (P₁ : Measure (EuclideanSpace ℝ (Fin n)))
  let ν := (P₂ : Measure (EuclideanSpace ℝ (Fin n)))
  have : Measure.HaveLebesgueDecomposition μ ν :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  refine ⟨fun x ↦ (μ.rnDeriv ν x).toReal, (Measure.measurable_rnDeriv μ ν).ennreal_toReal,
    fun _ ↦ ENNReal.toReal_nonneg, fun B hB ↦ ?_⟩
  rw [← Measure.setLIntegral_rnDeriv hac B]
  refine setLIntegral_congr_fun_ae hB ?_
  filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx _
  exact (ENNReal.ofReal_toReal hx.ne).symm

/-- **Radon–Nikodym uniqueness**: two measurable nonnegative densities representing the same
measure `μ` with respect to a `σ`-finite measure `ν` agree `ν`-almost everywhere. -/
theorem ae_eq_of_setLIntegral_ofReal_eq {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [SigmaFinite ν] {f₁ f₂ : X → ℝ}
    (hf₁m : Measurable f₁) (hf₂m : Measurable f₂) (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x)
    (h₁ : ∀ B, MeasurableSet B → μ B = ∫⁻ x in B, ENNReal.ofReal (f₁ x) ∂ν)
    (h₂ : ∀ B, MeasurableSet B → μ B = ∫⁻ x in B, ENNReal.ofReal (f₂ x) ∂ν) :
    f₁ =ᵐ[ν] f₂ := by
  have hae : (fun x ↦ ENNReal.ofReal (f₁ x)) =ᵐ[ν] fun x ↦ ENNReal.ofReal (f₂ x) :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf₁m.ennreal_ofReal hf₂m.ennreal_ofReal
      fun B hB _ ↦ by rw [← h₁ B hB, ← h₂ B hB]
  filter_upwards [hae] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (hf₁ x) (hf₂ x)).1 hx

end RadonNikodym

/-! ### 3. Kullback–Leibler divergence, density formula, asymmetry, and MLE -/

section KullbackLeibler

/-- For probability measures `P₁ ≪ P₂` with `klDiv P₁ P₂ ≠ ⊤`, `(klDiv P₁ P₂).toReal` equals
`∫ a, Real.log ((P₁.rnDeriv P₂ a).toReal) ∂P₁`. -/
theorem toReal_klDiv_eq_integral_log_rnDeriv {X : Type*} [MeasurableSpace X]
    {P₁ P₂ : Measure X} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hac : P₁ ≪ P₂) (hfin : klDiv P₁ P₂ ≠ ⊤) :
    (klDiv P₁ P₂).toReal = ∫ a, Real.log ((P₁.rnDeriv P₂ a).toReal) ∂P₁ := by
  have hint : Integrable (llr P₁ P₂) P₁ := (klDiv_ne_top_iff.1 hfin).2
  rw [toReal_klDiv hac hint, probReal_univ, probReal_univ, add_sub_cancel_right]
  simp_rw [llr_def]

/-- A nonnegative `μ`-integrable real function with integral `1` defines a probability measure via
`μ.withDensity (fun a ↦ ENNReal.ofReal (p a))`. -/
theorem isProbabilityMeasure_withDensity_ofReal {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : X → ℝ} (hp_int : Integrable p μ) (hp_nonneg : ∀ a, 0 ≤ p a)
    (hp_one : ∫ a, p a ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun a ↦ ENNReal.ofReal (p a)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nonneg), hp_one,
    ENNReal.ofReal_one]

private lemma klDiv_withDensity_ofReal_ne_top_and_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {p₁ p₂ : X → ℝ}
    (hp₁m : Measurable p₁) (hp₂m : Measurable p₂)
    (hp₁_pos : ∀ a, 0 < p₁ a) (hp₂_pos : ∀ a, 0 < p₂ a)
    (hp₁_prob : IsProbabilityMeasure (μ.withDensity fun a ↦ ENNReal.ofReal (p₁ a)))
    (hp₂_prob : IsProbabilityMeasure (μ.withDensity fun a ↦ ENNReal.ofReal (p₂ a)))
    (hint : Integrable (fun a ↦ p₁ a * Real.log (p₁ a / p₂ a)) μ) :
    let P₁ := μ.withDensity fun a ↦ ENNReal.ofReal (p₁ a)
    let P₂ := μ.withDensity fun a ↦ ENNReal.ofReal (p₂ a)
    klDiv P₁ P₂ ≠ ⊤ ∧ (klDiv P₁ P₂).toReal = ∫ a, p₁ a * Real.log (p₁ a / p₂ a) ∂μ := by
  intro P₁ P₂
  have hac : P₁ ≪ P₂ := (withDensity_absolutelyContinuous _ _).trans
    (absolutelyContinuous_withDensity_ofReal hp₂m.aemeasurable (.of_forall hp₂_pos))
  have hllr_μ : llr P₁ P₂ =ᵐ[μ] fun a ↦ Real.log (p₁ a / p₂ a) := by
    filter_upwards [Measure.rnDeriv_withDensity μ hp₁m.ennreal_ofReal,
      Measure.rnDeriv_withDensity_right P₁ μ hp₂m.aemeasurable.ennreal_ofReal
        (.of_forall fun a ↦ (ENNReal.ofReal_pos.2 (hp₂_pos a)).ne')
        (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)] with a ha₁ ha₂
    change P₁.rnDeriv μ a = _ at ha₁; change P₁.rnDeriv P₂ a = _ at ha₂
    simp only [llr_def, ha₂, ha₁, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hp₁_pos a).le, ENNReal.toReal_ofReal (hp₂_pos a).le, inv_mul_eq_div]
  have hllr_P₁ : llr P₁ P₂ =ᵐ[P₁] fun a ↦ Real.log (p₁ a / p₂ a) :=
    (withDensity_absolutelyContinuous _ _).ae_le hllr_μ
  have hllr_int : Integrable (llr P₁ P₂) P₁ := (integrable_congr hllr_P₁).mpr <| by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hp₁m.aemeasurable
      (.of_forall fun a ↦ (hp₁_pos a).le)]; simpa only [smul_eq_mul] using hint
  refine ⟨klDiv_ne_top hac hllr_int, ?_⟩
  rw [toReal_klDiv hac hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr_P₁, TauCeti.Probability.integral_withDensity_ofReal hp₁m.aemeasurable
      (.of_forall fun a ↦ (hp₁_pos a).le)]
  simp only [smul_eq_mul]

/-- Finiteness of `klDiv` between two strictly positive integrable probability densities on
`EuclideanSpace ℝ (Fin n)` with integrable `p₁ * log (p₁ / p₂)`. -/
theorem klDiv_withDensity_ne_top {n : ℕ} {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₁m : Measurable p₁) (hp₂m : Measurable p₂)
    (hp₁_pos : ∀ a, 0 < p₁ a) (hp₂_pos : ∀ a, 0 < p₂ a)
    (hp₁_int : Integrable p₁) (hp₂_int : Integrable p₂)
    (hp₁_one : ∫ a, p₁ a = 1) (hp₂_one : ∫ a, p₂ a = 1)
    (hint : Integrable (fun a ↦ p₁ a * Real.log (p₁ a / p₂ a))) :
    klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (p₁ a))
      (volume.withDensity fun a ↦ ENNReal.ofReal (p₂ a)) ≠ ⊤ :=
  (klDiv_withDensity_ofReal_ne_top_and_eq hp₁m hp₂m hp₁_pos hp₂_pos
    (isProbabilityMeasure_withDensity_ofReal hp₁_int (fun a ↦ (hp₁_pos a).le) hp₁_one)
    (isProbabilityMeasure_withDensity_ofReal hp₂_int (fun a ↦ (hp₂_pos a).le) hp₂_one) hint).1

/-- **Lebesgue density formula for Kullback–Leibler divergence**: for strictly positive integrable
probability densities `p₁, p₂ : ℝ^n → (0, ∞)` with integrable `p₁ * log (p₁ / p₂)`,
`(klDiv P₁ P₂).toReal = ∫ a, p₁ a * Real.log (p₁ a / p₂ a)`. -/
theorem toReal_klDiv_withDensity_eq_integral_mul_log_div {n : ℕ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hp₁m : Measurable p₁) (hp₂m : Measurable p₂)
    (hp₁_pos : ∀ a, 0 < p₁ a) (hp₂_pos : ∀ a, 0 < p₂ a)
    (hp₁_int : Integrable p₁) (hp₂_int : Integrable p₂)
    (hp₁_one : ∫ a, p₁ a = 1) (hp₂_one : ∫ a, p₂ a = 1)
    (hint : Integrable (fun a ↦ p₁ a * Real.log (p₁ a / p₂ a))) :
    (klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (p₁ a))
        (volume.withDensity fun a ↦ ENNReal.ofReal (p₂ a))).toReal =
      ∫ a, p₁ a * Real.log (p₁ a / p₂ a) :=
  (klDiv_withDensity_ofReal_ne_top_and_eq hp₁m hp₂m hp₁_pos hp₂_pos
    (isProbabilityMeasure_withDensity_ofReal hp₁_int (fun a ↦ (hp₁_pos a).le) hp₁_one)
    (isProbabilityMeasure_withDensity_ofReal hp₂_int (fun a ↦ (hp₂_pos a).le) hp₂_one) hint).2

/-- **Asymmetry of Kullback–Leibler divergence**: in every positive dimension `n`, there exist
`P₁, P₂ ∈ ProbEuclid n` with `klDiv P₁ P₂ ≠ klDiv P₂ P₁`. -/
theorem exists_probEuclid_klDiv_ne_symm (n : ℕ) [NeZero n] :
    ∃ P₁ P₂ : ProbEuclid n,
      klDiv (P₁ : Measure (EuclideanSpace ℝ (Fin n))) (P₂ : Measure (EuclideanSpace ℝ (Fin n))) ≠
        klDiv (P₂ : Measure (EuclideanSpace ℝ (Fin n)))
          (P₁ : Measure (EuclideanSpace ℝ (Fin n))) := by
  let S₁ : Matrix (Fin n) (Fin n) ℝ := 1
  let S₂ : Matrix (Fin n) (Fin n) ℝ := (1 / 4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hS₁ : S₁.PosDef := Matrix.PosDef.one
  have hS₂ : S₂.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 4)
  let P₁ := ProbEuclid.mk (multivariateGaussian 0 S₁)
    (isFiniteFirstMomentProb_multivariateGaussian 0 S₁)
  let P₂ := ProbEuclid.mk (multivariateGaussian 0 S₂)
    (isFiniteFirstMomentProb_multivariateGaussian 0 S₂)
  refine ⟨P₁, P₂, fun heq ↦ ?_⟩
  have htoReal := congrArg ENNReal.toReal heq
  have hdet₂ : S₂.det = (1 / 4 : ℝ) ^ n := by simp [S₂, Fintype.card_fin]
  have hinv₂ : S₂⁻¹ = (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; simp [S₂, smul_smul]
  have htr₂ : (S₂⁻¹ * S₁).trace = 4 * (n : ℝ) := by
    rw [hinv₂, show S₁ = 1 from rfl, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
  have htr₁ : (S₁⁻¹ * S₂).trace = (1 / 4 : ℝ) * (n : ℝ) := by
    simp [S₁, S₂, Matrix.trace_smul, Fintype.card_fin]
  have hlog14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, Real.log_four_eq]
  have h12 : (klDiv (P₁ : Measure (EuclideanSpace ℝ (Fin n)))
      (P₂ : Measure (EuclideanSpace ℝ (Fin n)))).toReal =
      2⁻¹ * ((n : ℝ) * (-2 * Real.log 2) + 3 * (n : ℝ)) := by
    rw [ProbEuclid.coe_mk, ProbEuclid.coe_mk,
      toReal_klDiv_multivariateGaussian_same_mean 0 hS₁ hS₂, hdet₂, htr₂, Matrix.det_one,
      div_one, Fintype.card_fin, Real.log_pow, hlog14]; ring
  have h21 : (klDiv (P₂ : Measure (EuclideanSpace ℝ (Fin n)))
      (P₁ : Measure (EuclideanSpace ℝ (Fin n)))).toReal =
      2⁻¹ * ((n : ℝ) * (2 * Real.log 2) - (3 / 4 : ℝ) * (n : ℝ)) := by
    rw [ProbEuclid.coe_mk, ProbEuclid.coe_mk,
      toReal_klDiv_multivariateGaussian_same_mean 0 hS₂ hS₁, hdet₂, htr₁, Matrix.det_one,
      Fintype.card_fin, Real.log_div one_ne_zero (pow_ne_zero _ (by norm_num)),
      Real.log_one, zero_sub, Real.log_pow, hlog14]; ring
  rw [h12, h21] at htoReal
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  nlinarith

private lemma integrable_mul_log_div_of_integrable {n : ℕ} {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₁_pos : ∀ a, 0 < p₁ a) (hp₂_pos : ∀ a, 0 < p₂ a)
    (hp₁_ent : Integrable (fun a ↦ p₁ a * Real.log (p₁ a)))
    (hp₂_ce : Integrable (fun a ↦ p₁ a * Real.log (p₂ a))) :
    Integrable (fun a ↦ p₁ a * Real.log (p₁ a / p₂ a)) := by
  have hfun : (fun a ↦ p₁ a * Real.log (p₁ a / p₂ a)) =
      fun a ↦ p₁ a * Real.log (p₁ a) - p₁ a * Real.log (p₂ a) :=
    funext fun a ↦ by rw [Real.log_div (hp₁_pos a).ne' (hp₂_pos a).ne', mul_sub]
  rw [hfun]; exact hp₁_ent.sub hp₂_ce

/-- **Maximum likelihood / cross-entropy equivalence (real KL form)**: for fixed data density `p₁`
with integrable `p₁ * log p₁`, minimizing `toReal` KL divergence over parametric densities `pθ` is
equivalent to minimizing negative cross-entropy `-∫ a, p₁ a * Real.log (pθ a)`. -/
theorem toReal_klDiv_withDensity_le_iff_neg_crossEntropy_le {n : ℕ}
    {p₁ pθ pθ' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₁m : Measurable p₁) (hpθm : Measurable pθ) (hpθ'm : Measurable pθ')
    (hp₁_pos : ∀ a, 0 < p₁ a) (hpθ_pos : ∀ a, 0 < pθ a) (hpθ'_pos : ∀ a, 0 < pθ' a)
    (hp₁_int : Integrable p₁) (hpθ_int : Integrable pθ) (hpθ'_int : Integrable pθ')
    (hp₁_one : ∫ a, p₁ a = 1) (hpθ_one : ∫ a, pθ a = 1) (hpθ'_one : ∫ a, pθ' a = 1)
    (hp₁_ent : Integrable (fun a ↦ p₁ a * Real.log (p₁ a)))
    (hpθ_ce : Integrable (fun a ↦ p₁ a * Real.log (pθ a)))
    (hpθ'_ce : Integrable (fun a ↦ p₁ a * Real.log (pθ' a))) :
    (klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (p₁ a))
        (volume.withDensity fun a ↦ ENNReal.ofReal (pθ a))).toReal ≤
      (klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (p₁ a))
        (volume.withDensity fun a ↦ ENNReal.ofReal (pθ' a))).toReal ↔
      -∫ a, p₁ a * Real.log (pθ a) ≤ -∫ a, p₁ a * Real.log (pθ' a) := by
  have hid (q : EuclideanSpace ℝ (Fin n) → ℝ) (hqm : Measurable q) (hq_pos : ∀ a, 0 < q a)
      (hq_int : Integrable q) (hq_one : ∫ a, q a = 1)
      (hq_ce : Integrable (fun a ↦ p₁ a * Real.log (q a))) :
      (klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (p₁ a))
          (volume.withDensity fun a ↦ ENNReal.ofReal (q a))).toReal =
        (∫ a, p₁ a * Real.log (p₁ a)) + -∫ a, p₁ a * Real.log (q a) := by
    rw [toReal_klDiv_withDensity_eq_integral_mul_log_div hp₁m hqm hp₁_pos hq_pos hp₁_int hq_int
        hp₁_one hq_one (integrable_mul_log_div_of_integrable hp₁_pos hq_pos hp₁_ent hq_ce),
      show (fun a ↦ p₁ a * Real.log (p₁ a / q a)) =
        fun a ↦ p₁ a * Real.log (p₁ a) - p₁ a * Real.log (q a) from funext fun a ↦ by
          rw [Real.log_div (hp₁_pos a).ne' (hq_pos a).ne', mul_sub],
      integral_sub hp₁_ent hq_ce, sub_eq_add_neg]
  rw [hid pθ hpθm hpθ_pos hpθ_int hpθ_one hpθ_ce, hid pθ' hpθ'm hpθ'_pos hpθ'_int hpθ'_one hpθ'_ce]
  exact add_le_add_iff_left _

/-- **Maximum likelihood / cross-entropy equivalence (`ℝ≥0∞` KL form)**: for fixed data density
`p₁` with integrable `p₁ * log p₁`, `klDiv P₁ P_θ ≤ klDiv P₁ P_θ'` holds iff
`-∫ a, p₁ a * Real.log (pθ a) ≤ -∫ a, p₁ a * Real.log (pθ' a)`. -/
theorem densityKL_le_iff_neg_crossEntropy_le {n : ℕ}
    {p₁ pθ pθ' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hp₁m : Measurable p₁) (hpθm : Measurable pθ) (hpθ'm : Measurable pθ')
    (hp₁_pos : ∀ a, 0 < p₁ a) (hpθ_pos : ∀ a, 0 < pθ a) (hpθ'_pos : ∀ a, 0 < pθ' a)
    (hp₁_int : Integrable p₁) (hpθ_int : Integrable pθ) (hpθ'_int : Integrable pθ')
    (hp₁_one : ∫ a, p₁ a = 1) (hpθ_one : ∫ a, pθ a = 1) (hpθ'_one : ∫ a, pθ' a = 1)
    (hp₁_ent : Integrable (fun a ↦ p₁ a * Real.log (p₁ a)))
    (hpθ_ce : Integrable (fun a ↦ p₁ a * Real.log (pθ a)))
    (hpθ'_ce : Integrable (fun a ↦ p₁ a * Real.log (pθ' a))) :
    klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (p₁ a))
        (volume.withDensity fun a ↦ ENNReal.ofReal (pθ a)) ≤
      klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (p₁ a))
        (volume.withDensity fun a ↦ ENNReal.ofReal (pθ' a)) ↔
      -∫ a, p₁ a * Real.log (pθ a) ≤ -∫ a, p₁ a * Real.log (pθ' a) := by
  have hfin := klDiv_withDensity_ne_top hp₁m hpθm hp₁_pos hpθ_pos hp₁_int hpθ_int hp₁_one hpθ_one
    (integrable_mul_log_div_of_integrable hp₁_pos hpθ_pos hp₁_ent hpθ_ce)
  have hfin' := klDiv_withDensity_ne_top hp₁m hpθ'm hp₁_pos hpθ'_pos hp₁_int hpθ'_int hp₁_one
    hpθ'_one (integrable_mul_log_div_of_integrable hp₁_pos hpθ'_pos hp₁_ent hpθ'_ce)
  rw [← ENNReal.toReal_le_toReal hfin hfin']
  exact toReal_klDiv_withDensity_le_iff_neg_crossEntropy_le hp₁m hpθm hpθ'm hp₁_pos hpθ_pos
    hpθ'_pos hp₁_int hpθ_int hpθ'_int hp₁_one hpθ_one hpθ'_one hp₁_ent hpθ_ce hpθ'_ce

end KullbackLeibler

/-! ### 4. Evidence Lower Bound and Mean Evidence Lower Bound (ELBO / MELBO) -/

section ELBOAndMELBO

/-- **Conditional-kernel MELBO identity**: for probability measures `P₁` on `ℝ^n` and `P₂, P₃` on
`ℝ^n × ℝ^k`, `klDiv (P₁ ⊗ₘ P₃.condKernel) P₂` equals `klDiv P₁ P₂.fst` plus
`∫⁻ a, klDiv (P₃.condKernel a) (P₂.condKernel a) ∂P₁`. -/
theorem klDiv_compProd_condKernel_eq_add {n k : ℕ}
    (P₁ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P₁]
    (P₂ P₃ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₃] :
    klDiv P₁ P₂.fst + ∫⁻ a, klDiv (P₃.condKernel a) (P₂.condKernel a) ∂P₁ =
      klDiv (P₁ ⊗ₘ P₃.condKernel) P₂ := by
  have h := (TauCeti.klDiv_compProd_eq_add_lintegral (μ := P₁) (ν := P₂.fst)
    (κ := P₃.condKernel) (η := P₂.condKernel)).symm
  rwa [P₂.disintegrate P₂.condKernel] at h

/-- **Measure-theoretic MELBO inequality**: `klDiv P₁ P₂.fst ≤ klDiv (P₁ ⊗ₘ P₃.condKernel) P₂`
for probability measures `P₁` on `ℝ^n` and `P₂, P₃` on `ℝ^n × ℝ^k`. -/
theorem klDiv_fst_le_compProd_condKernel {n k : ℕ}
    (P₁ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P₁]
    (P₂ P₃ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure P₃] :
    klDiv P₁ P₂.fst ≤ klDiv (P₁ ⊗ₘ P₃.condKernel) P₂ := by
  rw [← klDiv_compProd_condKernel_eq_add P₁ P₂ P₃]; exact le_self_add

/-- First marginal Lebesgue density `p_A(a) = ∫ s, p (a, s)` of a joint density on `ℝ^n × ℝ^k`. -/
def marginalFstDensity {n k : ℕ} (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : ℝ := ∫ s, p (a, s)

/-- Definitional unfolding of `marginalFstDensity`. -/
theorem marginalFstDensity_def {n k : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : marginalFstDensity p a = ∫ s, p (a, s) := by rfl

/-- Second marginal Lebesgue density `p_S(s) = ∫ a, p (a, s)` of a joint density on `ℝ^n × ℝ^k`. -/
def marginalSndDensity {n k : ℕ} (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ)
    (s : EuclideanSpace ℝ (Fin k)) : ℝ := ∫ a, p (a, s)

/-- Definitional unfolding of `marginalSndDensity`. -/
theorem marginalSndDensity_def {n k : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ)
    (s : EuclideanSpace ℝ (Fin k)) : marginalSndDensity p s = ∫ a, p (a, s) := by rfl

/-- Conditional density of the first coordinate given the second: `p(a | s) = p(a, s) / p_S(s)`. -/
def condFstGivenSndDensity {n k : ℕ} (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin k)) : ℝ :=
  p (a, s) / marginalSndDensity p s

/-- Definitional unfolding of `condFstGivenSndDensity`. -/
theorem condFstGivenSndDensity_def {n k : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin k)) :
    condFstGivenSndDensity p a s = p (a, s) / marginalSndDensity p s := by rfl

/-- Conditional density of the second coordinate given the first: `p(s | a) = p(a, s) / p_A(a)`. -/
def condSndGivenFstDensity {n k : ℕ} (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin k)) : ℝ :=
  p (a, s) / marginalFstDensity p a

/-- Definitional unfolding of `condSndGivenFstDensity`. -/
theorem condSndGivenFstDensity_def {n k : ℕ}
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin k)) :
    condSndGivenFstDensity p a s = p (a, s) / marginalFstDensity p a := by rfl

/-- **Evidence Lower Bound (`ELBO`)** at `a ∈ ℝ^n` for joint densities `p₂, p₃` on `ℝ^n × ℝ^k`. -/
def densityELBO {n k : ℕ} (p₂ p₃ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∫ s, Real.log (condFstGivenSndDensity p₂ a s) * condSndGivenFstDensity p₃ a s) -
    (klDiv (volume.withDensity fun s ↦ ENNReal.ofReal (condSndGivenFstDensity p₃ a s))
      (volume.withDensity fun s ↦ ENNReal.ofReal (marginalSndDensity p₂ s))).toReal

/-- Definitional unfolding of `densityELBO`. -/
theorem densityELBO_def {n k : ℕ} (p₂ p₃ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    densityELBO p₂ p₃ a =
      (∫ s, Real.log (condFstGivenSndDensity p₂ a s) * condSndGivenFstDensity p₃ a s) -
        (klDiv (volume.withDensity fun s ↦ ENNReal.ofReal (condSndGivenFstDensity p₃ a s))
          (volume.withDensity fun s ↦ ENNReal.ofReal (marginalSndDensity p₂ s))).toReal := by rfl

/-- **Mean Evidence Lower Bound (`MELBO`)** for `p₁` on `ℝ^n` and `p₂, p₃` on `ℝ^n × ℝ^k`. -/
def densityMELBO {n k : ℕ} (p₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₂ p₃ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  ∫ a, (-Real.log (p₁ a) + densityELBO p₂ p₃ a) * p₁ a

/-- Definitional unfolding of `densityMELBO`. -/
theorem densityMELBO_def {n k : ℕ} (p₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (p₂ p₃ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ) :
    densityMELBO p₁ p₂ p₃ = ∫ a, (-Real.log (p₁ a) + densityELBO p₂ p₃ a) * p₁ a := by rfl

private lemma integral_pos_of_pos {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : ∀ x, 0 < f x) (hf_int : Integrable f) : 0 < ∫ x, f x := by
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hf_pos x).le) hf_int,
    show Function.support f = Set.univ from by ext x; simp [(hf_pos x).ne']]
  exact isOpen_univ.measure_pos volume ⟨0, Set.mem_univ _⟩

private lemma condSndGivenFstDensity_props {n k : ℕ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ}
    (hp_m : Measurable p) (hp_pos : ∀ z, 0 < p z) {a : EuclideanSpace ℝ (Fin n)}
    (hp_slice : Integrable (fun s ↦ p (a, s))) :
    0 < marginalFstDensity p a ∧ Measurable (condSndGivenFstDensity p a) ∧
      (∀ s, 0 < condSndGivenFstDensity p a s) ∧ Integrable (condSndGivenFstDensity p a) ∧
      ∫ s, condSndGivenFstDensity p a s = 1 := by
  have hm_pos : 0 < marginalFstDensity p a :=
    marginalFstDensity_def p a ▸ integral_pos_of_pos (fun s ↦ hp_pos (a, s)) hp_slice
  have hfun : condSndGivenFstDensity p a = fun s ↦ p (a, s) / marginalFstDensity p a := rfl
  exact ⟨hm_pos, hfun ▸ (hp_m.comp measurable_prodMk_left).div_const _,
    fun s ↦ div_pos (hp_pos (a, s)) hm_pos, hfun ▸ hp_slice.div_const _, by
      simp_rw [condSndGivenFstDensity_def, integral_div, ← marginalFstDensity_def,
        div_self hm_pos.ne']⟩

private lemma marginalFstDensity_props {n k : ℕ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ}
    (hp_m : Measurable p) (hp_pos : ∀ z, 0 < p z) (hp_int : Integrable p)
    (hp_one : ∫ z, p z = 1) (hp_slice : ∀ a, Integrable (fun s ↦ p (a, s))) :
    Measurable (marginalFstDensity p) ∧ (∀ a, 0 < marginalFstDensity p a) ∧
      Integrable (marginalFstDensity p) ∧ ∫ a, marginalFstDensity p a = 1 := by
  rw [Measure.volume_eq_prod] at hp_int hp_one
  exact ⟨hp_m.stronglyMeasurable.integral_prod_right'.measurable,
    fun a ↦ integral_pos_of_pos (fun s ↦ hp_pos (a, s)) (hp_slice a), hp_int.integral_prod_left,
    by simp_rw [marginalFstDensity_def]; rw [← integral_prod _ hp_int, hp_one]⟩

private lemma marginalSndDensity_props {n k : ℕ}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ}
    (hp_m : Measurable p) (hp_pos : ∀ z, 0 < p z) (hp_int : Integrable p)
    (hp_one : ∫ z, p z = 1) (hp_slice : ∀ s, Integrable (fun a ↦ p (a, s))) :
    Measurable (marginalSndDensity p) ∧ (∀ s, 0 < marginalSndDensity p s) ∧
      Integrable (marginalSndDensity p) ∧ ∫ s, marginalSndDensity p s = 1 := by
  rw [Measure.volume_eq_prod] at hp_int hp_one
  exact ⟨hp_m.stronglyMeasurable.integral_prod_left'.measurable,
    fun s ↦ integral_pos_of_pos (fun a ↦ hp_pos (a, s)) (hp_slice s),
    hp_int.integral_prod_right,
    by simp_rw [marginalSndDensity_def]; rw [← integral_prod_symm _ hp_int, hp_one]⟩

/-- **Exact ELBO identity**: at `a ∈ ℝ^n`, `densityELBO p₂ p₃ a` equals
`Real.log (marginalFstDensity p₂ a)` minus the posterior KL divergence
`klDiv P₃(· | a) P₂(· | a)`. -/
theorem densityELBO_eq_log_marginal_sub_klDiv {n k : ℕ}
    {p₂ p₃ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ}
    (hp₂m : Measurable p₂) (hp₃m : Measurable p₃)
    (hp₂_pos : ∀ z, 0 < p₂ z) (hp₃_pos : ∀ z, 0 < p₃ z)
    (hp₂_int : Integrable p₂) (hp₂_one : ∫ z, p₂ z = 1)
    {a : EuclideanSpace ℝ (Fin n)} (hp₂_slice_a : Integrable (fun s ↦ p₂ (a, s)))
    (hp₂_slice_s : ∀ s, Integrable (fun a' ↦ p₂ (a', s)))
    (hp₃_slice_a : Integrable (fun s ↦ p₃ (a, s)))
    (hlog_p₂_int : Integrable (fun s ↦
      Real.log (condFstGivenSndDensity p₂ a s) * condSndGivenFstDensity p₃ a s))
    (hkl_int : Integrable (fun s ↦ condSndGivenFstDensity p₃ a s *
      Real.log (condSndGivenFstDensity p₃ a s / marginalSndDensity p₂ s))) :
    densityELBO p₂ p₃ a = Real.log (marginalFstDensity p₂ a) -
      (klDiv (volume.withDensity fun s ↦ ENNReal.ofReal (condSndGivenFstDensity p₃ a s))
        (volume.withDensity fun s ↦ ENNReal.ofReal (condSndGivenFstDensity p₂ a s))).toReal := by
  obtain ⟨hp₂A_pos, hp₂c_m, hp₂c_pos, hp₂c_int, hp₂c_one⟩ :=
    condSndGivenFstDensity_props hp₂m hp₂_pos hp₂_slice_a
  obtain ⟨_, hp₃c_m, hp₃c_pos, hp₃c_int, hp₃c_one⟩ :=
    condSndGivenFstDensity_props hp₃m hp₃_pos hp₃_slice_a
  obtain ⟨hp₂S_m, hp₂S_pos, hp₂S_int, hp₂S_one⟩ :=
    marginalSndDensity_props hp₂m hp₂_pos hp₂_int hp₂_one hp₂_slice_s
  have hsplit : (fun s ↦ condSndGivenFstDensity p₃ a s *
      Real.log (condSndGivenFstDensity p₃ a s / condSndGivenFstDensity p₂ a s)) =
      fun s ↦ (condSndGivenFstDensity p₃ a s * Real.log (marginalFstDensity p₂ a) +
        condSndGivenFstDensity p₃ a s *
          Real.log (condSndGivenFstDensity p₃ a s / marginalSndDensity p₂ s)) -
        Real.log (condFstGivenSndDensity p₂ a s) *
          condSndGivenFstDensity p₃ a s := funext fun s ↦ by
    rw [condSndGivenFstDensity_def p₂ a s, condFstGivenSndDensity_def p₂ a s,
      Real.log_div (hp₃c_pos s).ne' (div_pos (hp₂_pos (a, s)) hp₂A_pos).ne',
      Real.log_div (hp₂_pos (a, s)).ne' hp₂A_pos.ne',
      Real.log_div (hp₃c_pos s).ne' (hp₂S_pos s).ne',
      Real.log_div (hp₂_pos (a, s)).ne' (hp₂S_pos s).ne']; ring
  have h1 : Integrable (fun s ↦
      condSndGivenFstDensity p₃ a s * Real.log (marginalFstDensity p₂ a)) := hp₃c_int.mul_const _
  have h12 : Integrable (fun s ↦
      condSndGivenFstDensity p₃ a s * Real.log (marginalFstDensity p₂ a) +
        condSndGivenFstDensity p₃ a s *
          Real.log (condSndGivenFstDensity p₃ a s / marginalSndDensity p₂ s)) := h1.add hkl_int
  have hkl_prior := toReal_klDiv_withDensity_eq_integral_mul_log_div hp₃c_m hp₂S_m hp₃c_pos
    hp₂S_pos hp₃c_int hp₂S_int hp₃c_one hp₂S_one hkl_int
  have hkl_post := toReal_klDiv_withDensity_eq_integral_mul_log_div hp₃c_m hp₂c_m hp₃c_pos
    hp₂c_pos hp₃c_int hp₂c_int hp₃c_one hp₂c_one (hsplit ▸ h12.sub hlog_p₂_int)
  rw [densityELBO_def, hkl_prior, hkl_post, hsplit, integral_sub h12 hlog_p₂_int,
    integral_add h1 hkl_int, integral_mul_const, hp₃c_one, one_mul]; ring

/-- **Evidence Lower Bound (`ELBO`) inequality**: under positivity and slice integrability,
`densityELBO p₂ p₃ a ≤ Real.log (marginalFstDensity p₂ a)`. -/
theorem densityELBO_le_log_marginal {n k : ℕ}
    {p₂ p₃ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ}
    (hp₂m : Measurable p₂) (hp₃m : Measurable p₃)
    (hp₂_pos : ∀ z, 0 < p₂ z) (hp₃_pos : ∀ z, 0 < p₃ z)
    (hp₂_int : Integrable p₂) (hp₂_one : ∫ z, p₂ z = 1)
    {a : EuclideanSpace ℝ (Fin n)} (hp₂_slice_a : Integrable (fun s ↦ p₂ (a, s)))
    (hp₂_slice_s : ∀ s, Integrable (fun a' ↦ p₂ (a', s)))
    (hp₃_slice_a : Integrable (fun s ↦ p₃ (a, s)))
    (hlog_p₂_int : Integrable (fun s ↦
      Real.log (condFstGivenSndDensity p₂ a s) * condSndGivenFstDensity p₃ a s))
    (hkl_int : Integrable (fun s ↦ condSndGivenFstDensity p₃ a s *
      Real.log (condSndGivenFstDensity p₃ a s / marginalSndDensity p₂ s))) :
    densityELBO p₂ p₃ a ≤ Real.log (marginalFstDensity p₂ a) := by
  rw [densityELBO_eq_log_marginal_sub_klDiv hp₂m hp₃m hp₂_pos hp₃_pos hp₂_int hp₂_one
    hp₂_slice_a hp₂_slice_s hp₃_slice_a hlog_p₂_int hkl_int]
  exact sub_le_self _ ENNReal.toReal_nonneg

/-- **Exact MELBO identity**: for strictly positive integrable densities `p₁` on `ℝ^n` and
`p₂, p₃` on `ℝ^n × ℝ^k`, `densityMELBO p₁ p₂ p₃` equals `-(klDiv P₁ P₂_A).toReal` minus the
`p₁`-weighted integral of posterior KL divergences. -/
theorem densityMELBO_eq_neg_klDiv_sub_integral {n k : ℕ} {p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p₂ p₃ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ}
    (hp₁m : Measurable p₁) (hp₂m : Measurable p₂) (hp₃m : Measurable p₃)
    (hp₁_pos : ∀ a, 0 < p₁ a) (hp₂_pos : ∀ z, 0 < p₂ z) (hp₃_pos : ∀ z, 0 < p₃ z)
    (hp₁_int : Integrable p₁) (hp₁_one : ∫ a, p₁ a = 1)
    (hp₂_int : Integrable p₂) (hp₂_one : ∫ z, p₂ z = 1)
    (hp₂_slice_a : ∀ a, Integrable (fun s ↦ p₂ (a, s)))
    (hp₂_slice_s : ∀ s, Integrable (fun a ↦ p₂ (a, s)))
    (hp₃_slice_a : ∀ a, Integrable (fun s ↦ p₃ (a, s)))
    (hlog_p₂_int : ∀ a, Integrable (fun s ↦
      Real.log (condFstGivenSndDensity p₂ a s) * condSndGivenFstDensity p₃ a s))
    (hkl_int : ∀ a, Integrable (fun s ↦ condSndGivenFstDensity p₃ a s *
      Real.log (condSndGivenFstDensity p₃ a s / marginalSndDensity p₂ s)))
    (hkl_marg_int : Integrable (fun a ↦ p₁ a * Real.log (p₁ a / marginalFstDensity p₂ a)))
    (hmelbo_int : Integrable (fun a ↦ (-Real.log (p₁ a) + densityELBO p₂ p₃ a) * p₁ a)) :
    densityMELBO p₁ p₂ p₃ =
      -(klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (p₁ a))
        (volume.withDensity fun a ↦ ENNReal.ofReal (marginalFstDensity p₂ a))).toReal -
      ∫ a, p₁ a *
        (klDiv (volume.withDensity fun s ↦ ENNReal.ofReal (condSndGivenFstDensity p₃ a s))
          (volume.withDensity fun s ↦ ENNReal.ofReal (condSndGivenFstDensity p₂ a s))).toReal := by
  obtain ⟨hp₂A_m, hp₂A_pos, hp₂A_int, hp₂A_one⟩ :=
    marginalFstDensity_props hp₂m hp₂_pos hp₂_int hp₂_one hp₂_slice_a
  have hkl_marg := toReal_klDiv_withDensity_eq_integral_mul_log_div hp₁m hp₂A_m hp₁_pos hp₂A_pos
    hp₁_int hp₂A_int hp₁_one hp₂A_one hkl_marg_int
  have hpt : ∀ a, (-Real.log (p₁ a) + densityELBO p₂ p₃ a) * p₁ a =
      -(p₁ a * Real.log (p₁ a / marginalFstDensity p₂ a)) - p₁ a *
        (klDiv (volume.withDensity fun s ↦ ENNReal.ofReal (condSndGivenFstDensity p₃ a s))
          (volume.withDensity fun s ↦ ENNReal.ofReal (condSndGivenFstDensity p₂ a s))).toReal :=
    fun a ↦ by
      rw [densityELBO_eq_log_marginal_sub_klDiv hp₂m hp₃m hp₂_pos hp₃_pos hp₂_int hp₂_one
        (hp₂_slice_a a) hp₂_slice_s (hp₃_slice_a a) (hlog_p₂_int a) (hkl_int a),
        Real.log_div (hp₁_pos a).ne' (hp₂A_pos a).ne']; ring
  have hneg : Integrable (fun a ↦ -(p₁ a * Real.log (p₁ a / marginalFstDensity p₂ a))) :=
    hkl_marg_int.neg
  have hgap_int : Integrable (fun a ↦ p₁ a *
      (klDiv (volume.withDensity fun s ↦ ENNReal.ofReal (condSndGivenFstDensity p₃ a s))
        (volume.withDensity fun s ↦ ENNReal.ofReal (condSndGivenFstDensity p₂ a s))).toReal) := by
    rw [show (fun a ↦ p₁ a *
        (klDiv (volume.withDensity fun s ↦ ENNReal.ofReal (condSndGivenFstDensity p₃ a s))
          (volume.withDensity fun s ↦ ENNReal.ofReal (condSndGivenFstDensity p₂ a s))).toReal) =
        fun a ↦ -(p₁ a * Real.log (p₁ a / marginalFstDensity p₂ a)) -
          (-Real.log (p₁ a) + densityELBO p₂ p₃ a) * p₁ a from funext fun a ↦ by linarith [hpt a]]
    exact hneg.sub hmelbo_int
  rw [densityMELBO_def, hkl_marg, ← integral_neg, integral_congr_ae (.of_forall hpt),
    integral_sub hneg hgap_int]

/-- **Proposition (Mean Evidence Lower Bound)**: for strictly positive integrable probability
densities `p₁` on `ℝ^n` and `p₂, p₃` on `ℝ^n × ℝ^k`,
`densityMELBO p₁ p₂ p₃ ≤ -(klDiv P₁ P₂_A).toReal`. -/
theorem densityMELBO_le_neg_klDiv {n k : ℕ} {p₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {p₂ p₃ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k) → ℝ}
    (hp₁m : Measurable p₁) (hp₂m : Measurable p₂) (hp₃m : Measurable p₃)
    (hp₁_pos : ∀ a, 0 < p₁ a) (hp₂_pos : ∀ z, 0 < p₂ z) (hp₃_pos : ∀ z, 0 < p₃ z)
    (hp₁_int : Integrable p₁) (hp₁_one : ∫ a, p₁ a = 1)
    (hp₂_int : Integrable p₂) (hp₂_one : ∫ z, p₂ z = 1)
    (hp₂_slice_a : ∀ a, Integrable (fun s ↦ p₂ (a, s)))
    (hp₂_slice_s : ∀ s, Integrable (fun a ↦ p₂ (a, s)))
    (hp₃_slice_a : ∀ a, Integrable (fun s ↦ p₃ (a, s)))
    (hlog_p₂_int : ∀ a, Integrable (fun s ↦
      Real.log (condFstGivenSndDensity p₂ a s) * condSndGivenFstDensity p₃ a s))
    (hkl_int : ∀ a, Integrable (fun s ↦ condSndGivenFstDensity p₃ a s *
      Real.log (condSndGivenFstDensity p₃ a s / marginalSndDensity p₂ s)))
    (hkl_marg_int : Integrable (fun a ↦ p₁ a * Real.log (p₁ a / marginalFstDensity p₂ a)))
    (hmelbo_int : Integrable (fun a ↦ (-Real.log (p₁ a) + densityELBO p₂ p₃ a) * p₁ a)) :
    densityMELBO p₁ p₂ p₃ ≤
      -(klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (p₁ a))
        (volume.withDensity fun a ↦ ENNReal.ofReal (marginalFstDensity p₂ a))).toReal := by
  rw [densityMELBO_eq_neg_klDiv_sub_integral hp₁m hp₂m hp₃m hp₁_pos hp₂_pos hp₃_pos hp₁_int hp₁_one
    hp₂_int hp₂_one hp₂_slice_a hp₂_slice_s hp₃_slice_a hlog_p₂_int hkl_int hkl_marg_int hmelbo_int]
  refine sub_le_self _ (integral_nonneg fun a ↦ mul_nonneg (hp₁_pos a).le ENNReal.toReal_nonneg)

/-! #### Concrete Gaussian ELBO / MELBO instantiation -/

section GaussianELBOExample

/-- Standard univariate normal density on `EuclideanSpace ℝ (Fin 1)`. -/
def stdNormalEuclid1Density (a : EuclideanSpace ℝ (Fin 1)) : ℝ := gaussianPDFReal 0 1 (a 0)

/-- Joint density of the linear-Gaussian latent model `s ~ N(0, 1)`, `a | s ~ N(s, 1)`. -/
def linearGaussianJointDensity (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  gaussianPDFReal 0 1 (z.2 0) * gaussianPDFReal (z.2 0) 1 (z.1 0)

/-- Independent standard normal joint variational density on `EuclideanSpace ℝ (Fin 1)^2`. -/
def prodStdNormalJointDensity (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  gaussianPDFReal 0 1 (z.1 0) * gaussianPDFReal 0 1 (z.2 0)

private def coord0Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_coord0Equiv : MeasurePreserving coord0Equiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma integral_eval0 (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 1), f (x 0) = ∫ t : ℝ, f t := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) = fun x ↦ f (coord0Equiv x) from rfl]
  exact measurePreserving_coord0Equiv.integral_comp' f

private lemma integrable_eval0 {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) :=
  measurePreserving_coord0Equiv.integrable_comp_of_integrable hf

private lemma integrable_gaussianPDFReal_mul_poly {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (c₀ c₁ c₂ : ℝ) :
    Integrable (fun t : ℝ ↦ gaussianPDFReal m v t * (c₀ + c₁ * t + c₂ * t ^ 2)) := by
  have hlin : Integrable (fun t : ℝ ↦ c₀ + c₁ * t + c₂ * t ^ 2) (gaussianReal m v) :=
    ((integrable_const c₀).add
      (((memLp_id_gaussianReal' (μ := m) (v := v) 1 (by simp)).integrable le_rfl).const_mul c₁)).add
      ((memLp_id_gaussianReal' (μ := m) (v := v) 2 (by simp)).integrable_sq.const_mul c₂)
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv] at hlin
  simpa only [smul_eq_mul] using hlin

private lemma log_gaussianPDFReal_unitVar (m x : ℝ) :
    Real.log (gaussianPDFReal m 1 x) = -2⁻¹ * Real.log (2 * π) - 2⁻¹ * (x - m) ^ 2 := by
  rw [gaussianPDFReal_def]; dsimp only
  rw [NNReal.coe_one, mul_one,
    Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]; ring

private lemma log_gaussianPDFReal_zero_two (x : ℝ) :
    Real.log (gaussianPDFReal 0 2 x) =
      -2⁻¹ * Real.log (2 * π) - 2⁻¹ * Real.log 2 - (1 / 4 : ℝ) * x ^ 2 := by
  rw [gaussianPDFReal_def]; dsimp only
  rw [NNReal.coe_ofNat, sub_zero,
    Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp,
    show (2 : ℝ) * π * 2 = 2 * (2 * π) by ring, Real.log_mul two_ne_zero (by positivity)]; ring

private lemma linearGaussian_factor_identity (u v : ℝ) :
    gaussianPDFReal 0 1 u * gaussianPDFReal u 1 v =
      gaussianPDFReal 0 2 v * gaussianPDFReal (v / 2) (2⁻¹ : ℝ≥0) u := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_inv, sub_zero,
    mul_one]
  have hsqrt : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (√(4 * π))⁻¹ * (√π)⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; ring
  have hexp : rexp (-u ^ 2 / 2) * rexp (-(v - u) ^ 2 / 2) =
      rexp (-v ^ 2 / (2 * 2)) * rexp (-(u - v / 2) ^ 2 / (2 * 2⁻¹)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [show (2 : ℝ) * π * 2 = 4 * π by ring, show (2 : ℝ) * π * 2⁻¹ = π by ring]
  linear_combination (rexp (-u ^ 2 / 2) * rexp (-(v - u) ^ 2 / 2)) * hsqrt +
    ((√(4 * π))⁻¹ * (√π)⁻¹) * hexp

private lemma linearGaussian_marginalFst (a : EuclideanSpace ℝ (Fin 1)) :
    marginalFstDensity linearGaussianJointDensity a = gaussianPDFReal 0 2 (a 0) := by
  rw [marginalFstDensity_def, show (fun s : EuclideanSpace ℝ (Fin 1) ↦
      linearGaussianJointDensity (a, s)) = fun s ↦ gaussianPDFReal 0 2 (a 0) *
        gaussianPDFReal (a 0 / 2) (2⁻¹ : ℝ≥0) (s 0) from
      funext fun s ↦ linearGaussian_factor_identity (s 0) (a 0),
    integral_const_mul, integral_eval0,
    integral_gaussianPDFReal_eq_one _ (by norm_num : (2⁻¹ : ℝ≥0) ≠ 0), mul_one]

private lemma linearGaussian_marginalSnd (s : EuclideanSpace ℝ (Fin 1)) :
    marginalSndDensity linearGaussianJointDensity s = gaussianPDFReal 0 1 (s 0) := by
  rw [marginalSndDensity_def]
  change (∫ a : EuclideanSpace ℝ (Fin 1),
    gaussianPDFReal 0 1 (s 0) * gaussianPDFReal (s 0) 1 (a 0)) = _
  rw [integral_const_mul, integral_eval0, integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]

private lemma prodStdNormal_marginalFst (a : EuclideanSpace ℝ (Fin 1)) :
    marginalFstDensity prodStdNormalJointDensity a = gaussianPDFReal 0 1 (a 0) := by
  rw [marginalFstDensity_def]
  change (∫ s : EuclideanSpace ℝ (Fin 1),
    gaussianPDFReal 0 1 (a 0) * gaussianPDFReal 0 1 (s 0)) = _
  rw [integral_const_mul, integral_eval0, integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one]

private lemma linearGaussian_ELBO_eval (a : EuclideanSpace ℝ (Fin 1)) :
    densityELBO linearGaussianJointDensity prodStdNormalJointDensity a =
      -2⁻¹ * Real.log (2 * π) - 2⁻¹ * ((a 0) ^ 2 + 1) := by
  have hcond2 : condFstGivenSndDensity linearGaussianJointDensity a =
      fun s ↦ gaussianPDFReal (s 0) 1 (a 0) := funext fun s ↦ by
    rw [condFstGivenSndDensity_def, linearGaussian_marginalSnd]
    exact mul_div_cancel_left₀ _ (gaussianPDFReal_pos 0 1 (s 0) one_ne_zero).ne'
  have hcond3 : condSndGivenFstDensity prodStdNormalJointDensity a =
      fun s ↦ gaussianPDFReal 0 1 (s 0) := funext fun s ↦ by
    rw [condSndGivenFstDensity_def, prodStdNormal_marginalFst]
    exact mul_div_cancel_left₀ _ (gaussianPDFReal_pos 0 1 (a 0) one_ne_zero).ne'
  have hkl0 : klDiv (volume.withDensity fun s ↦
      ENNReal.ofReal (condSndGivenFstDensity prodStdNormalJointDensity a s))
      (volume.withDensity fun s ↦
        ENNReal.ofReal (marginalSndDensity linearGaussianJointDensity s)) = 0 := by
    rw [hcond3, show marginalSndDensity linearGaussianJointDensity =
      fun s ↦ gaussianPDFReal 0 1 (s 0) from funext linearGaussian_marginalSnd]; exact klDiv_self _
  have hm0 : ∫ t : ℝ, gaussianPDFReal 0 1 t * (-2⁻¹ * Real.log (2 * π) - 2⁻¹ * (a 0) ^ 2) =
      -2⁻¹ * Real.log (2 * π) - 2⁻¹ * (a 0) ^ 2 := by
    rw [integral_mul_const, integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]
  have hm1 : ∫ t : ℝ, gaussianPDFReal 0 1 t * ((a 0) * t) = 0 := by
    have h := integral_id_gaussianReal (μ := 0) (v := 1)
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
    rw [show (fun t : ℝ ↦ gaussianPDFReal 0 1 t * ((a 0) * t)) =
      fun t ↦ (a 0) * (gaussianPDFReal 0 1 t • t) from funext fun t ↦ by
        simp [smul_eq_mul]; ring, integral_const_mul, h, mul_zero]
  have hm2 : ∫ t : ℝ, gaussianPDFReal 0 1 t * ((-2⁻¹) * t ^ 2) = -2⁻¹ := by
    have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 1
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
    rw [show (fun t : ℝ ↦ gaussianPDFReal 0 1 t * ((-2⁻¹) * t ^ 2)) =
      fun t ↦ (-2⁻¹ : ℝ) * (gaussianPDFReal 0 1 t • (t - 0) ^ (2 * 1)) from funext fun t ↦ by
        simp [smul_eq_mul]; ring, integral_const_mul, h]; norm_num
  have hi0 := integrable_gaussianPDFReal_mul_poly (m := 0) one_ne_zero
    (-2⁻¹ * Real.log (2 * π) - 2⁻¹ * (a 0) ^ 2) 0 0
  have hi1 := integrable_gaussianPDFReal_mul_poly (m := 0) one_ne_zero 0 (a 0) 0
  have hi2 := integrable_gaussianPDFReal_mul_poly (m := 0) one_ne_zero 0 0 (-2⁻¹)
  simp only [zero_mul, add_zero, zero_add] at hi0 hi1 hi2
  have h12 : Integrable (fun t : ℝ ↦ gaussianPDFReal 0 1 t *
      (-2⁻¹ * Real.log (2 * π) - 2⁻¹ * (a 0) ^ 2) + gaussianPDFReal 0 1 t * ((a 0) * t)) :=
    hi0.add hi1
  have hdecomp : (fun s : EuclideanSpace ℝ (Fin 1) ↦
      Real.log (condFstGivenSndDensity linearGaussianJointDensity a s) *
        condSndGivenFstDensity prodStdNormalJointDensity a s) =
      fun s ↦ (gaussianPDFReal 0 1 (s 0) * (-2⁻¹ * Real.log (2 * π) - 2⁻¹ * (a 0) ^ 2) +
        gaussianPDFReal 0 1 (s 0) * ((a 0) * (s 0))) +
        gaussianPDFReal 0 1 (s 0) * ((-2⁻¹) * (s 0) ^ 2) := funext fun s ↦ by
    rw [hcond2, hcond3, log_gaussianPDFReal_unitVar]; ring
  rw [densityELBO_def, hkl0, ENNReal.toReal_zero, sub_zero, hdecomp, integral_eval0 (f := fun t ↦
    (gaussianPDFReal 0 1 t * (-2⁻¹ * Real.log (2 * π) - 2⁻¹ * (a 0) ^ 2) +
      gaussianPDFReal 0 1 t * ((a 0) * t)) + gaussianPDFReal 0 1 t * ((-2⁻¹) * t ^ 2)),
    integral_add h12 hi2, integral_add hi0 hi1, hm0, hm1, hm2]; ring

/-- **Concrete Gaussian instantiation of ELBO and MELBO**: for `s ~ N(0, 1)`, `a | s ~ N(s, 1)`
with mean-field encoder `q(s | a) = N(0, 1)` and data `P₁ = N(0, 1)`, `densityELBO < log p₂_A`,
`densityMELBO = -1/2 < 1/4 - 2⁻¹ * log 2 = -(klDiv P₁ P₂_A).toReal`. -/
theorem gaussian_elbo_melbo_example :
    (∀ a, densityELBO linearGaussianJointDensity prodStdNormalJointDensity a <
      Real.log (marginalFstDensity linearGaussianJointDensity a)) ∧
    densityMELBO stdNormalEuclid1Density linearGaussianJointDensity prodStdNormalJointDensity =
      -2⁻¹ ∧
    -(klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (stdNormalEuclid1Density a))
        (volume.withDensity fun a ↦
          ENNReal.ofReal (marginalFstDensity linearGaussianJointDensity a))).toReal =
      1 / 4 - 2⁻¹ * Real.log 2 ∧
    densityMELBO stdNormalEuclid1Density linearGaussianJointDensity prodStdNormalJointDensity <
      -(klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (stdNormalEuclid1Density a))
        (volume.withDensity fun a ↦
          ENNReal.ofReal (marginalFstDensity linearGaussianJointDensity a))).toReal := by
  have hp₁_int : Integrable stdNormalEuclid1Density :=
    integrable_eval0 (integrable_gaussianPDFReal 0 1)
  have hp₁_one : ∫ a, stdNormalEuclid1Density a = 1 := by
    rw [show stdNormalEuclid1Density = fun a ↦ gaussianPDFReal 0 1 (a 0) from rfl,
      integral_eval0, integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  have hp₂A_m : Measurable (marginalFstDensity linearGaussianJointDensity) :=
    funext linearGaussian_marginalFst ▸ (measurable_gaussianPDFReal 0 2).comp coord0Equiv.measurable
  have hp₁_m : Measurable stdNormalEuclid1Density :=
    (measurable_gaussianPDFReal 0 1).comp coord0Equiv.measurable
  have hp₁_pos : ∀ a, 0 < stdNormalEuclid1Density a :=
    fun a ↦ gaussianPDFReal_pos 0 1 (a 0) one_ne_zero
  have hp₂A_pos : ∀ a, 0 < marginalFstDensity linearGaussianJointDensity a := fun a ↦ by
    rw [linearGaussian_marginalFst]; exact gaussianPDFReal_pos 0 2 (a 0) (by norm_num)
  have hp₂A_int : Integrable (marginalFstDensity linearGaussianJointDensity) :=
    funext linearGaussian_marginalFst ▸ integrable_eval0 (integrable_gaussianPDFReal 0 2)
  have hp₂A_one : ∫ a, marginalFstDensity linearGaussianJointDensity a = 1 := by
    rw [funext linearGaussian_marginalFst, integral_eval0,
      integral_gaussianPDFReal_eq_one 0 (by norm_num)]
  have hi0 := integrable_gaussianPDFReal_mul_poly (m := 0) one_ne_zero (2⁻¹ * Real.log 2) 0 0
  have hi2 := integrable_gaussianPDFReal_mul_poly (m := 0) one_ne_zero 0 0 (-(1 / 4))
  simp only [zero_mul, add_zero, zero_add] at hi0 hi2
  have hfun_kl : (fun a ↦ stdNormalEuclid1Density a *
      Real.log (stdNormalEuclid1Density a / marginalFstDensity linearGaussianJointDensity a)) =
      fun a ↦ gaussianPDFReal 0 1 (a 0) * (2⁻¹ * Real.log 2) +
        gaussianPDFReal 0 1 (a 0) * (-(1 / 4 : ℝ) * (a 0) ^ 2) := funext fun a ↦ by
    rw [linearGaussian_marginalFst, stdNormalEuclid1Density, Real.log_div
      (gaussianPDFReal_pos 0 1 (a 0) one_ne_zero).ne'
      (gaussianPDFReal_pos 0 2 (a 0) (by norm_num)).ne',
      log_gaussianPDFReal_unitVar, log_gaussianPDFReal_zero_two]; ring
  have hkl_val : (klDiv (volume.withDensity fun a ↦ ENNReal.ofReal (stdNormalEuclid1Density a))
      (volume.withDensity fun a ↦
        ENNReal.ofReal (marginalFstDensity linearGaussianJointDensity a))).toReal =
      2⁻¹ * Real.log 2 - 1 / 4 := by
    rw [toReal_klDiv_withDensity_eq_integral_mul_log_div hp₁_m hp₂A_m hp₁_pos hp₂A_pos hp₁_int
      hp₂A_int hp₁_one hp₂A_one (hfun_kl ▸ integrable_eval0 (hi0.add hi2)), hfun_kl,
      integral_eval0 (f := fun t ↦ gaussianPDFReal 0 1 t * (2⁻¹ * Real.log 2) +
        gaussianPDFReal 0 1 t * (-(1 / 4 : ℝ) * t ^ 2)), integral_add hi0 hi2,
      integral_mul_const, integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]
    have hm := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 1
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hm
    rw [show (fun t : ℝ ↦ gaussianPDFReal 0 1 t * (-(1 / 4 : ℝ) * t ^ 2)) =
      fun t ↦ -(1 / 4 : ℝ) * (gaussianPDFReal 0 1 t • (t - 0) ^ (2 * 1)) from funext fun t ↦ by
        simp [smul_eq_mul]; ring, integral_const_mul, hm]; norm_num; ring
  have hmelbo_val : densityMELBO stdNormalEuclid1Density linearGaussianJointDensity
      prodStdNormalJointDensity = -2⁻¹ := by
    rw [densityMELBO_def, show (fun a ↦ (-Real.log (stdNormalEuclid1Density a) +
        densityELBO linearGaussianJointDensity prodStdNormalJointDensity a) *
        stdNormalEuclid1Density a) = fun a ↦ gaussianPDFReal 0 1 (a 0) * (-2⁻¹) from
      funext fun a ↦ by
        rw [linearGaussian_ELBO_eval, stdNormalEuclid1Density, log_gaussianPDFReal_unitVar]; ring,
      integral_eval0 (f := fun t ↦ gaussianPDFReal 0 1 t * (-2⁻¹)), integral_mul_const,
      integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  refine ⟨fun a ↦ ?_, hmelbo_val, by rw [hkl_val]; ring, by rw [hmelbo_val, hkl_val]; linarith⟩
  rw [linearGaussian_ELBO_eval, linearGaussian_marginalFst, log_gaussianPDFReal_zero_two]
  nlinarith [sq_nonneg (a 0)]

end GaussianELBOExample

end ELBOAndMELBO

/-! ### 5. Jensen–Shannon divergence and GAN variational lower bound -/

section JensenShannonAndGAN

/-- Unhalved Jensen–Shannon divergence matching Padula–Rozza:
`D_JS(P₁ ‖ P₂) = D_KL(P₁ ‖ (1/2) P₁ + (1/2) P₂) + D_KL(P₂ ‖ (1/2) P₁ + (1/2) P₂)`. -/
def unhalvedJensenShannonDiv {X : Type*} [MeasurableSpace X] (P₁ P₂ : Measure X) : ℝ≥0∞ :=
  klDiv P₁ ((2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₂) +
    klDiv P₂ ((2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₂)

/-- Definitional unfolding of `unhalvedJensenShannonDiv`. -/
theorem unhalvedJensenShannonDiv_def {X : Type*} [MeasurableSpace X] (P₁ P₂ : Measure X) :
    unhalvedJensenShannonDiv P₁ P₂ =
      klDiv P₁ ((2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₂) +
        klDiv P₂ ((2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₂) := by rfl

/-- `unhalvedJensenShannonDiv P₁ P₂ = 2 * jensenShannonDiv P₁ P₂`. -/
@[simp, grind =] theorem unhalvedJensenShannonDiv_eq_two_mul_jensenShannonDiv
    {X : Type*} [MeasurableSpace X] (P₁ P₂ : Measure X) :
    unhalvedJensenShannonDiv P₁ P₂ = 2 * jensenShannonDiv P₁ P₂ := by
  rw [unhalvedJensenShannonDiv_def, jensenShannonDiv_def, mul_add, ← mul_assoc, ← mul_assoc]
  have h2 : (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.coe_one]
  rw [h2, one_mul, one_mul]

/-- Symmetry of `unhalvedJensenShannonDiv`. -/
theorem unhalvedJensenShannonDiv_comm {X : Type*} [MeasurableSpace X] (P₁ P₂ : Measure X) :
    unhalvedJensenShannonDiv P₁ P₂ = unhalvedJensenShannonDiv P₂ P₁ := by
  simp [jensenShannonDiv_comm]

/-- Universal finiteness of `unhalvedJensenShannonDiv` for finite measures. -/
theorem unhalvedJensenShannonDiv_ne_top {X : Type*} [MeasurableSpace X] (P₁ P₂ : Measure X)
    [IsFiniteMeasure P₁] [IsFiniteMeasure P₂] : unhalvedJensenShannonDiv P₁ P₂ ≠ ⊤ := by
  rw [unhalvedJensenShannonDiv_eq_two_mul_jensenShannonDiv]
  exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top jensenShannonDiv_ne_top

/-- Sharp `2 * log 2` upper bound on `unhalvedJensenShannonDiv` for probability measures. -/
theorem unhalvedJensenShannonDiv_le_ofReal_two_mul_log_two {X : Type*} [MeasurableSpace X]
    (P₁ P₂ : Measure X) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    unhalvedJensenShannonDiv P₁ P₂ ≤ ENNReal.ofReal (2 * Real.log 2) := by
  rw [unhalvedJensenShannonDiv_eq_two_mul_jensenShannonDiv,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right jensenShannonDiv_le_ofReal_log_two _

/-- Real-valued unhalved Jensen–Shannon divergence on `ProbEuclid n`. -/
def unhalvedJensenShannonDivReal {n : ℕ} (P₁ P₂ : ProbEuclid n) : ℝ :=
  (unhalvedJensenShannonDiv (P₁ : Measure (EuclideanSpace ℝ (Fin n)))
    (P₂ : Measure (EuclideanSpace ℝ (Fin n)))).toReal

/-- Definitional unfolding of `unhalvedJensenShannonDivReal`. -/
theorem unhalvedJensenShannonDivReal_def {n : ℕ} (P₁ P₂ : ProbEuclid n) :
    unhalvedJensenShannonDivReal P₁ P₂ =
      (unhalvedJensenShannonDiv (P₁ : Measure (EuclideanSpace ℝ (Fin n)))
        (P₂ : Measure (EuclideanSpace ℝ (Fin n)))).toReal := by rfl

/-- Symmetry of `unhalvedJensenShannonDivReal`. -/
theorem unhalvedJensenShannonDivReal_comm {n : ℕ} (P₁ P₂ : ProbEuclid n) :
    unhalvedJensenShannonDivReal P₁ P₂ = unhalvedJensenShannonDivReal P₂ P₁ := by
  simp only [unhalvedJensenShannonDivReal_def, unhalvedJensenShannonDiv_comm]

/-- Sharp `2 * log 2` upper bound on `unhalvedJensenShannonDivReal`. -/
theorem unhalvedJensenShannonDivReal_le_two_mul_log_two {n : ℕ} (P₁ P₂ : ProbEuclid n) :
    unhalvedJensenShannonDivReal P₁ P₂ ≤ 2 * Real.log 2 :=
  ENNReal.toReal_le_of_le_ofReal (by positivity)
    (unhalvedJensenShannonDiv_le_ofReal_two_mul_log_two _ _)

/-- The unhalved Jensen–Shannon divergence satisfies `IsProbDivergence` on `ProbEuclid n`. -/
theorem isProbDivergence_unhalvedJensenShannonDivReal (n : ℕ) :
    IsProbDivergence (unhalvedJensenShannonDivReal (n := n)) := by
  refine ⟨fun P₁ P₂ ↦ ENNReal.toReal_nonneg, fun P₁ P₂ ↦ ?_⟩
  rw [unhalvedJensenShannonDivReal_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (unhalvedJensenShannonDiv_ne_top _ _),
    unhalvedJensenShannonDiv_eq_two_mul_jensenShannonDiv, mul_eq_zero, or_iff_right two_ne_zero,
    jensenShannonDiv_eq_zero_iff]
  exact ⟨fun h ↦ ProbEuclid.ext h, fun h ↦ congrArg ProbEuclid.toMeasure h⟩

/-- Extended-real base-2 logarithmic integral of `h : ℝ^n → ℝ` against `μ`. -/
def erealLog2Integral {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : EReal :=
  -((∫⁻ a, if 0 < h a then ENNReal.ofReal (-Real.logb 2 (h a)) else ⊤ ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `erealLog2Integral`. -/
theorem erealLog2Integral_def {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : erealLog2Integral h μ =
      -((∫⁻ a, if 0 < h a then ENNReal.ofReal (-Real.logb 2 (h a)) else ⊤ ∂μ : ℝ≥0∞) : EReal) := by
  rfl

/-- `erealLog2Integral h μ` is always nonpositive (in particular never `⊤`). -/
theorem erealLog2Integral_nonpos {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : erealLog2Integral h μ ≤ 0 := by
  rw [erealLog2Integral_def]; exact EReal.neg_le_zero.2 (EReal.coe_ennreal_nonneg _)

/-- When `h a ∈ (0, 1]` `μ`-a.e. and `logb 2 ∘ h` is `μ`-integrable, `erealLog2Integral h μ`
equals the Bochner integral `(∫ a, Real.logb 2 (h a) ∂μ : EReal)`. -/
theorem erealLog2Integral_eq_coe_integral_of_pos_of_integrable {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hpos : ∀ᵐ a ∂μ, 0 < h a ∧ h a ≤ 1) (hint : Integrable (fun a ↦ Real.logb 2 (h a)) μ) :
    erealLog2Integral h μ = ((∫ a, Real.logb 2 (h a) ∂μ : ℝ) : EReal) := by
  have hae : (fun a ↦ if 0 < h a then ENNReal.ofReal (-Real.logb 2 (h a)) else ⊤) =ᵐ[μ]
      fun a ↦ ENNReal.ofReal (-Real.logb 2 (h a)) := hpos.mono fun a ⟨ha0, _⟩ ↦ by simp [ha0]
  have hnonneg : 0 ≤ᵐ[μ] fun a ↦ -Real.logb 2 (h a) :=
    hpos.mono fun a ⟨ha0, ha1⟩ ↦ neg_nonneg.2 ((Real.logb_nonpos_iff one_lt_two ha0).2 ha1)
  have hint_neg : Integrable (fun a ↦ -Real.logb 2 (h a)) μ := hint.neg
  rw [erealLog2Integral_def, lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint_neg hnonneg, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae hnonneg), integral_neg, EReal.coe_neg, neg_neg]

/-- When `h` is measurable and fails to be positive `μ`-a.e., `erealLog2Integral h μ = ⊥`. -/
theorem erealLog2Integral_eq_bot_of_not_ae_pos {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hm : Measurable h) (hnot : ¬ ∀ᵐ a ∂μ, 0 < h a) : erealLog2Integral h μ = ⊥ := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun a ↦ if 0 < h a then ENNReal.ofReal (-Real.logb 2 (h a)) else ⊤
  have hf : Measurable f := Measurable.ite (measurableSet_lt measurable_const hm)
    (((Real.measurable_log.comp hm).div_const (Real.log 2)).neg.ennreal_ofReal) measurable_const
  have htop : μ {a | f a = ⊤} ≠ 0 := fun h0 ↦ hnot <| ae_iff.2 <| measure_mono_null
    (fun a (ha : ¬ 0 < h a) ↦ by simp only [f, mem_ofPred_eq, ha, ↓reduceIte]) h0
  rw [erealLog2Integral_def, lintegral_eq_top_of_measure_eq_top_ne_zero hf.aemeasurable htop,
    EReal.coe_ennreal_top, EReal.neg_top]

private lemma pointwise_gan_log_ineq {u v g : ℝ} (hu : 0 < u) (hv : 0 < v)
    (huv : u + v = 2) (hg0 : 0 < g) (hg1 : 0 < 1 - g) :
    2 * Real.log 2 ≤ klFun u + klFun v + u * (-Real.log g) + v * (-Real.log (1 - g)) := by
  have h1m := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos two_pos hg0) hu)) hu.le
  have h2m := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos two_pos hg1) hv)) hv.le
  rw [Real.log_div (mul_pos two_pos hg0).ne' hu.ne', Real.log_mul two_ne_zero hg0.ne',
    mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hu.ne'] at h1m
  rw [Real.log_div (mul_pos two_pos hg1).ne' hv.ne', Real.log_mul two_ne_zero hg1.ne',
    mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hv.ne'] at h2m
  have hlog2 : u * Real.log 2 + v * Real.log 2 = 2 * Real.log 2 := by rw [← add_mul, huv]
  rw [klFun_apply, klFun_apply]; linarith

private lemma real_gan_logb2_scale {D s : ℝ} (hD : 0 ≤ D) (hs : 2 * Real.log 2 - s ≤ D) :
    2 * Real.log 2 - (Real.log 2)⁻¹ * s ≤ 2 * D := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hlog2_pos.le)
  rw [mul_sub, ← mul_assoc, mul_comm (Real.log 2)⁻¹ 2, mul_assoc, inv_mul_cancel₀ hlog2_pos.ne',
    mul_one] at h2
  have hinv_le : (Real.log 2)⁻¹ ≤ 2 :=
    (inv_le_comm₀ hlog2_pos two_pos).2 (by linarith [Real.log_two_gt_d9])
  have hlog2_one : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  nlinarith

private lemma lintegral_ite_neg_log_scale {n : ℕ} (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) :
    (∫⁻ a, (if 0 < h a then ENNReal.ofReal (-Real.logb 2 (h a)) else ⊤) ∂ν) =
      ENNReal.ofReal (Real.log 2)⁻¹ *
        ∫⁻ a, (if 0 < h a then ENNReal.ofReal (-Real.log (h a)) else ⊤) ∂ν := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : 0 < h a
  · simp only [ha, ↓reduceIte, Real.logb, div_eq_inv_mul, neg_mul_eq_mul_neg]
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hlog2_pos.le)]
  · simp [ha, ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 hlog2_pos)).ne']

private lemma ofReal_two_mul_log_two_le_unhalvedJS_add_lintegral {n : ℕ}
    (P₁ P₂ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P₁]
    [IsProbabilityMeasure P₂] {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEMeasurable g ((2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₂))
    (hg_mem : ∀ a, g a ∈ Set.Icc 0 1) (hg₁ : ∀ᵐ a ∂P₁, 0 < g a) (hg₂ : ∀ᵐ a ∂P₂, 0 < 1 - g a) :
    ENNReal.ofReal (2 * Real.log 2) ≤ unhalvedJensenShannonDiv P₁ P₂ +
      (∫⁻ a, (if 0 < g a then ENNReal.ofReal (-Real.log (g a)) else ⊤) ∂P₁) +
      (∫⁻ a, (if 0 < 1 - g a then ENNReal.ofReal (-Real.log (1 - g a)) else ⊤) ∂P₂) := by
  let M : Measure (EuclideanSpace ℝ (Fin n)) := (2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₂
  have hM_prob : IsProbabilityMeasure M :=
    ⟨by simp [M, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]⟩
  have hM_fin : IsFiniteMeasure M := ⟨by simp [hM_prob.measure_univ]⟩
  have : Measure.HaveLebesgueDecomposition P₁ M :=
    @Measure.haveLebesgueDecomposition_of_finiteMeasure _ _ P₁ M inferInstance hM_fin
  have : Measure.HaveLebesgueDecomposition P₂ M :=
    @Measure.haveLebesgueDecomposition_of_finiteMeasure _ _ P₂ M inferInstance hM_fin
  have hhalf_ne : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (by norm_num)
  have hP₁M : P₁ ≪ M := (Measure.absolutelyContinuous_smul hhalf_ne).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by
      simp only [M, add_apply, Measure.coe_nnreal_smul]; exact le_self_add)
  have hP₂M : P₂ ≪ M := (Measure.absolutelyContinuous_smul hhalf_ne).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by
      simp only [M, add_apply, Measure.coe_nnreal_smul]; exact le_add_self)
  let F₁ := fun a ↦ if 0 < g a then ENNReal.ofReal (-Real.log (g a)) else ⊤
  let F₂ := fun a ↦ if 0 < 1 - g a then ENNReal.ofReal (-Real.log (1 - g a)) else ⊤
  have hF₁m : AEMeasurable F₁ M := (Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_log.neg.ennreal_ofReal) measurable_const).comp_aemeasurable hg_meas
  have hF₂m : AEMeasurable F₂ M := (Measurable.ite
    (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
    ((measurable_log.comp (measurable_const.sub measurable_id)).neg.ennreal_ofReal)
    measurable_const).comp_aemeasurable hg_meas
  have hL₁ : ∫⁻ a, F₁ a ∂P₁ = ∫⁻ a, P₁.rnDeriv M a * F₁ a ∂M := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P₁ M hP₁M]
    exact lintegral_withDensity_eq_lintegral_mul₀
      (Measure.measurable_rnDeriv P₁ M).aemeasurable hF₁m
  have hL₂ : ∫⁻ a, F₂ a ∂P₂ = ∫⁻ a, P₂.rnDeriv M a * F₂ a ∂M := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P₂ M hP₂M]
    exact lintegral_withDensity_eq_lintegral_mul₀
      (Measure.measurable_rnDeriv P₂ M).aemeasurable hF₂m
  have hrn_sum : ∀ᵐ a ∂M, (P₁.rnDeriv M a).toReal + (P₂.rnDeriv M a).toReal = 2 := by
    filter_upwards [Measure.rnDeriv_add' ((2⁻¹ : ℝ≥0) • P₁) ((2⁻¹ : ℝ≥0) • P₂) M,
      Measure.rnDeriv_smul_left' P₁ M 2⁻¹, Measure.rnDeriv_smul_left' P₂ M 2⁻¹, M.rnDeriv_self,
      Measure.rnDeriv_lt_top P₁ M, Measure.rnDeriv_lt_top P₂ M] with
      a hadd h1 h2 hself hlt1 hlt2
    have hsum1 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * P₁.rnDeriv M a +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * P₂.rnDeriv M a = 1 := by
      have ha1 : ((2⁻¹ : ℝ≥0) • P₁).rnDeriv M a = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * P₁.rnDeriv M a := by
        simpa [ENNReal.smul_def, smul_eq_mul] using h1
      have ha2 : ((2⁻¹ : ℝ≥0) • P₂).rnDeriv M a = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * P₂.rnDeriv M a := by
        simpa [ENNReal.smul_def, smul_eq_mul] using h2
      have hadd' : (((2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₂).rnDeriv M a) =
          ((2⁻¹ : ℝ≥0) • P₁).rnDeriv M a + ((2⁻¹ : ℝ≥0) • P₂).rnDeriv M a := hadd
      rw [← ha1, ← ha2, ← hadd']; simpa [M] using hself
    have hsumr := congrArg ENNReal.toReal hsum1
    simp only [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt1.ne)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt2.ne),
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_one] at hsumr
    push_cast at hsumr; linarith
  have hg₁_M : ∀ᵐ a ∂M, P₁.rnDeriv M a ≠ 0 → 0 < g a :=
    (ae_withDensity_iff (Measure.measurable_rnDeriv P₁ M)).1
      ((Measure.withDensity_rnDeriv_eq P₁ M hP₁M).symm ▸ hg₁)
  have hg₂_M : ∀ᵐ a ∂M, P₂.rnDeriv M a ≠ 0 → 0 < 1 - g a :=
    (ae_withDensity_iff (Measure.measurable_rnDeriv P₂ M)).1
      ((Measure.withDensity_rnDeriv_eq P₂ M hP₂M).symm ▸ hg₂)
  have hpt : ∀ᵐ a ∂M, ENNReal.ofReal (2 * Real.log 2) ≤
      ENNReal.ofReal (klFun (P₁.rnDeriv M a).toReal) +
        ENNReal.ofReal (klFun (P₂.rnDeriv M a).toReal) +
        P₁.rnDeriv M a * F₁ a + P₂.rnDeriv M a * F₂ a := by
    filter_upwards [hrn_sum, Measure.rnDeriv_lt_top P₁ M, Measure.rnDeriv_lt_top P₂ M,
      hg₁_M, hg₂_M] with a hsum hlt1 hlt2 ha1 ha2
    set u := (P₁.rnDeriv M a).toReal; set v := (P₂.rnDeriv M a).toReal
    have hku : 0 ≤ klFun u := klFun_nonneg ENNReal.toReal_nonneg
    have hkv : 0 ≤ klFun v := klFun_nonneg ENNReal.toReal_nonneg
    have hzero {x y : ℝ} (hx0 : x = 0) (hy2 : y = 2) (hkx : 0 ≤ klFun x) (hky : 0 ≤ klFun y) :
        ENNReal.ofReal (2 * Real.log 2) ≤ ENNReal.ofReal (klFun x) + ENNReal.ofReal (klFun y) := by
      rw [← ENNReal.ofReal_add hkx hky, hx0, hy2, klFun_zero, klFun_apply]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    rcases eq_or_ne (P₁.rnDeriv M a) 0 with hr1 | hr1
    · exact (hzero (by simp [u, hr1]) (by simp [u, hr1] at hsum; linarith) hku hkv).trans
        (le_self_add.trans le_self_add)
    · rcases eq_or_ne (P₂.rnDeriv M a) 0 with hr2 | hr2
      · calc ENNReal.ofReal (2 * Real.log 2)
            ≤ ENNReal.ofReal (klFun v) + ENNReal.ofReal (klFun u) :=
              hzero (by simp [v, hr2]) (by simp [v, hr2] at hsum; linarith) hkv hku
          _ = ENNReal.ofReal (klFun u) + ENNReal.ofReal (klFun v) := add_comm _ _
          _ ≤ _ := le_self_add.trans le_self_add
      · have hu_pos := ENNReal.toReal_pos hr1 hlt1.ne
        have hv_pos := ENNReal.toReal_pos hr2 hlt2.ne
        have hg0 := ha1 hr1; have hg1 := ha2 hr2
        have hlog1 : 0 ≤ -Real.log (g a) := neg_nonneg.2 (Real.log_nonpos hg0.le (hg_mem a).2)
        have hlog2 : 0 ≤ -Real.log (1 - g a) :=
          neg_nonneg.2 (Real.log_nonpos hg1.le (by linarith [(hg_mem a).1]))
        rw [show F₁ a = ENNReal.ofReal (-Real.log (g a)) by simp [F₁, hg0],
          show F₂ a = ENNReal.ofReal (-Real.log (1 - g a)) by simp [F₂, sub_pos.1 hg1],
          ← ENNReal.ofReal_toReal hlt1.ne, ← ENNReal.ofReal_toReal hlt2.ne]
        change ENNReal.ofReal (2 * Real.log 2) ≤
          ENNReal.ofReal (klFun u) + ENNReal.ofReal (klFun v) +
            ENNReal.ofReal u * ENNReal.ofReal (-Real.log (g a)) +
            ENNReal.ofReal v * ENNReal.ofReal (-Real.log (1 - g a))
        rw [← ENNReal.ofReal_mul hu_pos.le, ← ENNReal.ofReal_mul hv_pos.le,
          ← ENNReal.ofReal_add hku hkv,
          ← ENNReal.ofReal_add (add_nonneg hku hkv) (mul_nonneg hu_pos.le hlog1),
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hku hkv) (mul_nonneg hu_pos.le hlog1))
            (mul_nonneg hv_pos.le hlog2)]
        exact ENNReal.ofReal_le_ofReal (pointwise_gan_log_ineq hu_pos hv_pos hsum hg0 hg1)
  have hint_const : ENNReal.ofReal (2 * Real.log 2) = ∫⁻ _, ENNReal.ofReal (2 * Real.log 2) ∂M := by
    simp [lintegral_const, @measure_univ _ _ M hM_prob]
  have hm_klF1 : AEMeasurable (fun a ↦ (ENNReal.ofReal (klFun (P₁.rnDeriv M a).toReal) +
      ENNReal.ofReal (klFun (P₂.rnDeriv M a).toReal)) + P₁.rnDeriv M a * F₁ a) M :=
    (Measurable.aemeasurable (by fun_prop)).add
      ((Measure.measurable_rnDeriv P₁ M).aemeasurable.mul hF₁m)
  rw [unhalvedJensenShannonDiv_def, klDiv_eq_lintegral_klFun_of_ac hP₁M,
    klDiv_eq_lintegral_klFun_of_ac hP₂M, hL₁, hL₂, ← lintegral_add_left (by fun_prop),
    ← lintegral_add_left' (Measurable.aemeasurable (by fun_prop)), ← lintegral_add_left' hm_klF1]
  exact hint_const.symm ▸ lintegral_mono_ae hpt

/-- **Proposition 3 (extended-real 1-to-1 binder version)**: for any
`P₁, P₂ ∈ Prob(ℝ^n)` and continuous `g : ℝ^n → [0, 1]`,
`2 * Real.log 2 + erealLog2Integral g P₁ + erealLog2Integral (1 - g) P₂ ≤ 2 * D_JS(P₁ ‖ P₂)`. -/
theorem ereal_gan_lower_bound_le_two_mul_unhalvedJensenShannonDiv {n : ℕ}
    (P₁ P₂ : ProbEuclid n) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_mem : ∀ a, g a ∈ Set.Icc 0 1) :
    ((2 * Real.log 2 : ℝ) : EReal) +
        erealLog2Integral g (P₁ : Measure (EuclideanSpace ℝ (Fin n))) +
        erealLog2Integral (fun a ↦ 1 - g a) (P₂ : Measure (EuclideanSpace ℝ (Fin n))) ≤
      (2 * unhalvedJensenShannonDivReal P₁ P₂ : ℝ) := by
  let μ₁ := (P₁ : Measure (EuclideanSpace ℝ (Fin n)))
  let μ₂ := (P₂ : Measure (EuclideanSpace ℝ (Fin n)))
  by_cases hg₁ : ∀ᵐ a ∂μ₁, 0 < g a
  swap
  · rw [show erealLog2Integral g (P₁ : Measure _) = ⊥ from
      erealLog2Integral_eq_bot_of_not_ae_pos hg_cont.measurable hg₁]; simp
  by_cases hg₂ : ∀ᵐ a ∂μ₂, 0 < 1 - g a
  swap
  · rw [show erealLog2Integral (fun a ↦ 1 - g a) (P₂ : Measure _) = ⊥ from
      erealLog2Integral_eq_bot_of_not_ae_pos (measurable_const.sub hg_cont.measurable) hg₂]; simp
  have hlog_bound := ofReal_two_mul_log_two_le_unhalvedJS_add_lintegral μ₁ μ₂
    hg_cont.measurable.aemeasurable hg_mem hg₁ hg₂
  let L₁ := ∫⁻ a, (if 0 < g a then ENNReal.ofReal (-Real.log (g a)) else ⊤) ∂μ₁
  let L₂ := ∫⁻ a, (if 0 < 1 - g a then ENNReal.ofReal (-Real.log (1 - g a)) else ⊤) ∂μ₂
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE_bot (h : EuclideanSpace ℝ (Fin n) → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n)))
      (hL : ∫⁻ a, (if 0 < h a then ENNReal.ofReal (-Real.log (h a)) else ⊤) ∂ν = ⊤) :
      erealLog2Integral h ν = ⊥ := by
    rw [erealLog2Integral_def, lintegral_ite_neg_log_scale h ν, hL,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 hlog2_pos)).ne',
      EReal.coe_ennreal_top, EReal.neg_top]
  by_cases hL₁ : L₁ = ⊤
  · rw [show erealLog2Integral g (P₁ : Measure _) = ⊥ from hE_bot g μ₁ hL₁]; simp
  by_cases hL₂ : L₂ = ⊤
  · rw [show erealLog2Integral (fun a ↦ 1 - g a) (P₂ : Measure _) = ⊥ from
      hE_bot (fun a ↦ 1 - g a) μ₂ hL₂]; simp
  have hD_nn : 0 ≤ (unhalvedJensenShannonDiv μ₁ μ₂).toReal := ENNReal.toReal_nonneg
  have h1_nn : 0 ≤ L₁.toReal := ENNReal.toReal_nonneg
  have h2_nn : 0 ≤ L₂.toReal := ENNReal.toReal_nonneg
  have hreal_sum : 2 * Real.log 2 ≤ unhalvedJensenShannonDivReal P₁ P₂ + L₁.toReal + L₂.toReal := by
    rw [unhalvedJensenShannonDivReal_def]
    refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hD_nn h1_nn) h2_nn)).1 ?_
    rw [ENNReal.ofReal_add (add_nonneg hD_nn h1_nn) h2_nn, ENNReal.ofReal_add hD_nn h1_nn,
      ENNReal.ofReal_toReal (unhalvedJensenShannonDiv_ne_top μ₁ μ₂),
      ENNReal.ofReal_toReal hL₁, ENNReal.ofReal_toReal hL₂]
    exact hlog_bound
  have hJ_coe (h : EuclideanSpace ℝ (Fin n) → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n)))
      (L : ℝ≥0∞) (hL_eq : L = ∫⁻ a, (if 0 < h a then ENNReal.ofReal (-Real.log (h a)) else ⊤) ∂ν)
      (hL_ne : L ≠ ⊤) : erealLog2Integral h ν = ((-(Real.log 2)⁻¹ * L.toReal : ℝ) : EReal) := by
    rw [erealLog2Integral_def, show (∫⁻ a, (if 0 < h a then ENNReal.ofReal (-Real.logb 2 (h a))
        else ⊤) ∂ν) = ENNReal.ofReal ((Real.log 2)⁻¹ * L.toReal) by
      rw [lintegral_ite_neg_log_scale h ν, ← hL_eq, ENNReal.ofReal_mul (inv_nonneg.2 hlog2_pos.le),
        ENNReal.ofReal_toReal hL_ne], EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg (inv_nonneg.2 hlog2_pos.le) ENNReal.toReal_nonneg), ← EReal.coe_neg]
    congr 1; ring
  change ((2 * Real.log 2 : ℝ) : EReal) + erealLog2Integral g μ₁ +
    erealLog2Integral (fun a ↦ 1 - g a) μ₂ ≤ _
  rw [hJ_coe g μ₁ L₁ rfl hL₁, hJ_coe (fun a ↦ 1 - g a) μ₂ L₂ rfl hL₂,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsc := real_gan_logb2_scale (D := unhalvedJensenShannonDivReal P₁ P₂)
    (s := L₁.toReal + L₂.toReal) ENNReal.toReal_nonneg (by linarith)
  linarith

/-- **Goodfellow's sharp natural-log GAN variational lower bound**:
`2 * Real.log 2 + (∫ a, Real.log (g a) ∂P₁) + (∫ a, Real.log (1 - g a) ∂P₂) ≤ D_JS(P₁ ‖ P₂)`. -/
theorem gan_lower_bound_log_le_unhalvedJensenShannonDiv {n : ℕ}
    (P₁ P₂ : ProbEuclid n) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_mem : ∀ a, g a ∈ Set.Ioo 0 1)
    (hint₁ : Integrable (fun a ↦ Real.log (g a)) (P₁ : Measure (EuclideanSpace ℝ (Fin n))))
    (hint₂ : Integrable (fun a ↦ Real.log (1 - g a))
      (P₂ : Measure (EuclideanSpace ℝ (Fin n)))) :
    2 * Real.log 2 + (∫ a, Real.log (g a) ∂(P₁ : Measure (EuclideanSpace ℝ (Fin n)))) +
        (∫ a, Real.log (1 - g a) ∂(P₂ : Measure (EuclideanSpace ℝ (Fin n)))) ≤
      unhalvedJensenShannonDivReal P₁ P₂ := by
  let μ₁ := (P₁ : Measure (EuclideanSpace ℝ (Fin n)))
  let μ₂ := (P₂ : Measure (EuclideanSpace ℝ (Fin n)))
  have hg_aem₁ : AEMeasurable g μ₁ := by
    rw [← funext fun a ↦ Real.exp_log (hg_mem a).1]
    exact Real.continuous_exp.measurable.comp_aemeasurable hint₁.aestronglyMeasurable.aemeasurable
  have hg_aem₂ : AEMeasurable g μ₂ := by
    rw [← funext fun a ↦ show 1 - Real.exp (Real.log (1 - g a)) = g a by
      rw [Real.exp_log (sub_pos.2 (hg_mem a).2)]; ring]
    exact (measurable_const.sub Real.continuous_exp.measurable).comp_aemeasurable
      hint₂.aestronglyMeasurable.aemeasurable
  have hlog_bound := ofReal_two_mul_log_two_le_unhalvedJS_add_lintegral μ₁ μ₂
    ((hg_aem₁.smul_measure _).add_measure (hg_aem₂.smul_measure _))
    (fun a ↦ Set.Ioo_subset_Icc_self (hg_mem a))
    (.of_forall fun a ↦ (hg_mem a).1) (.of_forall fun a ↦ sub_pos.2 (hg_mem a).2)
  have hL_eq (h : EuclideanSpace ℝ (Fin n) → ℝ) (ν : Measure (EuclideanSpace ℝ (Fin n)))
      (hpos : ∀ a, h a ∈ Set.Ioo 0 1) (hint : Integrable (fun a ↦ Real.log (h a)) ν) :
      (∫⁻ a, (if 0 < h a then ENNReal.ofReal (-Real.log (h a)) else ⊤) ∂ν) =
        ENNReal.ofReal (-∫ a, Real.log (h a) ∂ν) := by
    have hcongr : (fun a ↦ if 0 < h a then ENNReal.ofReal (-Real.log (h a)) else ⊤) =
        fun a ↦ ENNReal.ofReal (-Real.log (h a)) := funext fun a ↦ by simp [(hpos a).1]
    have hint_neg : Integrable (fun a ↦ -Real.log (h a)) ν := hint.neg
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_neg
      (.of_forall fun a ↦ neg_nonneg.2 (Real.log_nonpos (hpos a).1.le (hpos a).2.le)),
      integral_neg]
  have hD_nn : 0 ≤ (unhalvedJensenShannonDiv μ₁ μ₂).toReal := ENNReal.toReal_nonneg
  have h1_nn : 0 ≤ -∫ a, Real.log (g a) ∂μ₁ := neg_nonneg.2 (integral_nonpos_of_ae
    (.of_forall fun a ↦ Real.log_nonpos (hg_mem a).1.le (hg_mem a).2.le))
  have h2_nn : 0 ≤ -∫ a, Real.log (1 - g a) ∂μ₂ := neg_nonneg.2 (integral_nonpos_of_ae
    (.of_forall fun a ↦ Real.log_nonpos (sub_pos.2 (hg_mem a).2).le (by linarith [(hg_mem a).1])))
  rw [hL_eq g μ₁ hg_mem hint₁,
    hL_eq (fun a ↦ 1 - g a) μ₂ (fun a ↦ ⟨sub_pos.2 (hg_mem a).2, by linarith [(hg_mem a).1]⟩) hint₂,
    ← ENNReal.ofReal_toReal (unhalvedJensenShannonDiv_ne_top μ₁ μ₂),
    ← ENNReal.ofReal_add hD_nn h1_nn, ← ENNReal.ofReal_add (add_nonneg hD_nn h1_nn) h2_nn,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hD_nn h1_nn) h2_nn)] at hlog_bound
  rw [unhalvedJensenShannonDivReal_def]; linarith

/-- **Proposition 3 (Bochner-integral specialization)**: for `P₁, P₂ ∈ Prob(ℝ^n)`
and `g : ℝ^n → (0, 1)` with integrable `log_2 ∘ g` under `P₁` and `log_2 ∘ (1 - g)` under `P₂`,
`2 * log 2 + ∫ log_2(g) dP₁ + ∫ log_2(1 - g) dP₂ ≤ 2 * D_JS(P₁ ‖ P₂)`. -/
theorem gan_lower_bound_logb_two_le_two_mul_unhalvedJensenShannonDiv {n : ℕ}
    (P₁ P₂ : ProbEuclid n) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_mem : ∀ a, g a ∈ Set.Ioo 0 1)
    (hint₁ : Integrable (fun a ↦ Real.logb 2 (g a)) (P₁ : Measure (EuclideanSpace ℝ (Fin n))))
    (hint₂ : Integrable (fun a ↦ Real.logb 2 (1 - g a))
      (P₂ : Measure (EuclideanSpace ℝ (Fin n)))) :
    2 * Real.log 2 + (∫ a, Real.logb 2 (g a) ∂(P₁ : Measure (EuclideanSpace ℝ (Fin n)))) +
        (∫ a, Real.logb 2 (1 - g a) ∂(P₂ : Measure (EuclideanSpace ℝ (Fin n)))) ≤
      2 * unhalvedJensenShannonDivReal P₁ P₂ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq (h : EuclideanSpace ℝ (Fin n) → ℝ) :
      (fun a ↦ Real.log (h a)) = fun a ↦ Real.log 2 * Real.logb 2 (h a) :=
    funext fun a ↦ by rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
  have hlog_bound := gan_lower_bound_log_le_unhalvedJensenShannonDiv P₁ P₂ hg_mem
    (hlog_eq g ▸ hint₁.const_mul _) (hlog_eq (fun a ↦ 1 - g a) ▸ hint₂.const_mul _)
  have hsc := real_gan_logb2_scale (D := unhalvedJensenShannonDivReal P₁ P₂)
    (s := -(∫ a, Real.log (g a) ∂(P₁ : Measure _)) +
      -(∫ a, Real.log (1 - g a) ∂(P₂ : Measure _))) ENNReal.toReal_nonneg (by linarith)
  simp_rw [Real.logb, div_eq_inv_mul, integral_const_mul] at *; linarith

private lemma abs_mul_log_le_one_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t * |Real.log t| ≤ 1 := by
  rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1.le), ← Real.log_inv]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 ht0)) ht0.le
  rw [mul_sub, mul_inv_cancel₀ ht0.ne', mul_one] at h; linarith

private lemma integrable_mul_log_ratio_optimal {n : ℕ}
    {p q : EuclideanSpace ℝ (Fin n) → ℝ} (hpm : Measurable p) (hqm : Measurable q)
    (hp_pos : ∀ a, 0 < p a) (hq_pos : ∀ a, 0 < q a)
    (hp_int : Integrable p) (hq_int : Integrable q) :
    Integrable (fun a ↦ p a * Real.log (p a / (p a + q a))) := by
  refine (hp_int.add hq_int).mono'
    ((hpm.mul (Real.measurable_log.comp (hpm.div (hpm.add hqm)))).aestronglyMeasurable)
    (.of_forall fun a ↦ ?_)
  have hsum : 0 < p a + q a := add_pos (hp_pos a) (hq_pos a)
  have hmem : p a / (p a + q a) ∈ Set.Ioo 0 1 :=
    ⟨div_pos (hp_pos a) hsum, (div_lt_one hsum).2 (lt_add_of_pos_right _ (hq_pos a))⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp_pos a)]
  calc p a * |Real.log (p a / (p a + q a))|
      = (p a + q a) * (p a / (p a + q a) * |Real.log (p a / (p a + q a))|) := by
        field_simp [hsum.ne']
    _ ≤ (p a + q a) * 1 := mul_le_mul_of_nonneg_left
        (abs_mul_log_le_one_of_mem_Ioo hmem.1 hmem.2) hsum.le
    _ = (p + q) a := mul_one _

/-- **Exact attainment in Goodfellow's natural-log GAN lower bound**: for strictly positive
integrable probability densities `p₁, p₂` on `ℝ^n`, `g*(a) = p₁(a) / (p₁(a) + p₂(a))` attains
`2 * log 2 + ∫ log(g*) dP₁ + ∫ log(1 - g*) dP₂ = (unhalvedJensenShannonDiv P₁ P₂).toReal`. -/
theorem gan_lower_bound_log_eq_unhalvedJensenShannonDiv_optimal {n : ℕ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hp₁m : Measurable p₁) (hp₂m : Measurable p₂)
    (hp₁_pos : ∀ a, 0 < p₁ a) (hp₂_pos : ∀ a, 0 < p₂ a)
    (hp₁_int : Integrable p₁) (hp₂_int : Integrable p₂)
    (hp₁_one : ∫ a, p₁ a = 1) (hp₂_one : ∫ a, p₂ a = 1) :
    let P₁ := volume.withDensity fun a ↦ ENNReal.ofReal (p₁ a)
    let P₂ := volume.withDensity fun a ↦ ENNReal.ofReal (p₂ a)
    let gOpt : EuclideanSpace ℝ (Fin n) → ℝ := fun a ↦ p₁ a / (p₁ a + p₂ a)
    Integrable (fun a ↦ Real.log (gOpt a)) P₁ ∧ Integrable (fun a ↦ Real.log (1 - gOpt a)) P₂ ∧
      2 * Real.log 2 + (∫ a, Real.log (gOpt a) ∂P₁) + (∫ a, Real.log (1 - gOpt a) ∂P₂) =
        (unhalvedJensenShannonDiv P₁ P₂).toReal := by
  intro P₁ P₂ gOpt
  have hg_compl : ∀ a, 1 - gOpt a = p₂ a / (p₁ a + p₂ a) := fun a ↦ by
    dsimp [gOpt]; field_simp [(add_pos (hp₁_pos a) (hp₂_pos a)).ne']; ring
  have hint_g1 := integrable_mul_log_ratio_optimal hp₁m hp₂m hp₁_pos hp₂_pos hp₁_int hp₂_int
  have hint_g2 : Integrable (fun a ↦ p₂ a * Real.log (1 - gOpt a)) := by
    rw [show (fun a ↦ p₂ a * Real.log (1 - gOpt a)) = fun a ↦ p₂ a * Real.log (p₂ a / (p₂ a + p₁ a))
      from funext fun a ↦ by rw [hg_compl, add_comm (p₂ a)]]
    exact integrable_mul_log_ratio_optimal hp₂m hp₁m hp₂_pos hp₁_pos hp₂_int hp₁_int
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hp₁m.aemeasurable
      (.of_forall fun a ↦ (hp₁_pos a).le)]; simpa only [smul_eq_mul] using hint_g1
  · rw [TauCeti.Probability.integrable_withDensity_ofReal_iff hp₂m.aemeasurable
      (.of_forall fun a ↦ (hp₂_pos a).le)]; simpa only [smul_eq_mul] using hint_g2
  let pm : EuclideanSpace ℝ (Fin n) → ℝ := fun a ↦ 2⁻¹ * (p₁ a + p₂ a)
  have hpm_m : Measurable pm := (hp₁m.add hp₂m).const_mul _
  have hpm_pos : ∀ a, 0 < pm a := fun a ↦ mul_pos (by norm_num) (add_pos (hp₁_pos a) (hp₂_pos a))
  have hpm_int : Integrable pm := (hp₁_int.add hp₂_int).const_mul _
  have hpm_one : ∫ a, pm a = 1 := by
    rw [show pm = fun a ↦ 2⁻¹ * (p₁ a + p₂ a) from rfl, integral_const_mul,
      integral_add hp₁_int hp₂_int, hp₁_one, hp₂_one]; norm_num
  have hM_eq : (2⁻¹ : ℝ≥0) • P₁ + (2⁻¹ : ℝ≥0) • P₂ =
      volume.withDensity (fun a ↦ ENNReal.ofReal (pm a)) := by
    have hsmul (p : EuclideanSpace ℝ (Fin n) → ℝ) :
        (2⁻¹ : ℝ≥0) • volume.withDensity (fun a ↦ ENNReal.ofReal (p a)) =
          volume.withDensity (fun a ↦ ENNReal.ofReal (2⁻¹ * p a)) := by
      rw [← Measure.coe_nnreal_smul, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
      congr 1; ext a; rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul NNReal.zero_le_coe]; push_cast; rfl
    rw [hsmul p₁, hsmul p₂, ← withDensity_add_left (hp₁m.const_mul _).ennreal_ofReal]
    congr 1; ext a; rw [Pi.add_apply, ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (hp₁_pos a).le)
      (mul_nonneg (by norm_num) (hp₂_pos a).le)]; congr 1; dsimp [pm]; ring
  have hkl_part (p q : EuclideanSpace ℝ (Fin n) → ℝ) (hpm' : Measurable p)
      (hp_pos' : ∀ a, 0 < p a) (hp_int' : Integrable p) (hp_one' : ∫ a, p a = 1)
      (hint_pq : Integrable (fun a ↦ p a * Real.log (p a / (p a + q a))))
      (hpm_eq : ∀ a, pm a = 2⁻¹ * (p a + q a)) :
      let P := volume.withDensity fun a ↦ ENNReal.ofReal (p a)
      let M := volume.withDensity fun a ↦ ENNReal.ofReal (pm a)
      klDiv P M ≠ ⊤ ∧
        (klDiv P M).toReal = (∫ a, p a * Real.log (p a / (p a + q a))) + Real.log 2 := by
    intro P M
    have hfn : (fun a ↦ p a * Real.log (p a / pm a)) =
        fun a ↦ p a * Real.log (p a / (p a + q a)) + Real.log 2 * p a := funext fun a ↦ by
      rw [show p a / pm a = 2 * (p a / (p a + q a)) by rw [hpm_eq a]; field_simp,
        Real.log_mul two_ne_zero (div_pos (hp_pos' a) (by
          have := hpm_pos a; rw [hpm_eq a] at this; linarith)).ne']; ring
    have hkl := klDiv_withDensity_ofReal_ne_top_and_eq hpm' hpm_m hp_pos' hpm_pos
      (isProbabilityMeasure_withDensity_ofReal hp_int' (fun a ↦ (hp_pos' a).le) hp_one')
      (isProbabilityMeasure_withDensity_ofReal hpm_int (fun a ↦ (hpm_pos a).le) hpm_one)
      (hfn ▸ hint_pq.add (hp_int'.const_mul _))
    exact ⟨hkl.1, by rw [hkl.2, hfn, integral_add hint_pq (hp_int'.const_mul _),
      integral_const_mul, hp_one', mul_one]⟩
  have h1 := hkl_part p₁ p₂ hp₁m hp₁_pos hp₁_int hp₁_one hint_g1 fun _ ↦ rfl
  have h2 := hkl_part p₂ p₁ hp₂m hp₂_pos hp₂_int hp₂_one
    (by simpa only [hg_compl, add_comm (p₂ _)] using hint_g2) fun a ↦ by dsimp [pm]; ring
  rw [unhalvedJensenShannonDiv_def, hM_eq, ENNReal.toReal_add h1.1 h2.1, h1.2, h2.2,
    TauCeti.Probability.integral_withDensity_ofReal hp₁m.aemeasurable
      (.of_forall fun a ↦ (hp₁_pos a).le),
    TauCeti.Probability.integral_withDensity_ofReal hp₂m.aemeasurable
      (.of_forall fun a ↦ (hp₂_pos a).le)]
  simp_rw [smul_eq_mul, hg_compl]; simp only [gOpt, add_comm (p₁ _)]; ring

end JensenShannonAndGAN
end Papers.arxiv_2506_09721
