module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémy Degenne, David Ledvinka, Etienne
   Marion, Peter Pfaffelhuber, "Formalization of Brownian motion in Lean", arXiv:2511.20118v2,
   https://arxiv.org/abs/2511.20118. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2511_20118.CaratheodoryKolmogorov
public import Papers.arxiv_2511_20118.GaussianProcessLaw

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Projective-Limit Pre-Brownian Motion, Characterizations, Scaling, Markov Shift, and Blumenthal

This module formalizes the projective-limit construction of pre-Brownian motion on `ℝ≥0 → ℝ`,
all-order double-factorial Kolmogorov moment identities, multivariate Gaussian tuple
characterizations, covariance and independent-increment criteria, scaling and weak Markov
invariance, and Blumenthal's zero-one law from Sections 1, 4.3, and 5 of Rémy Degenne, David
Ledvinka, Etienne Marion, and Peter Pfaffelhuber, *"Formalization of Brownian motion in Lean"*
(`arXiv:2511.20118v2`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.20118».gaussianLimit`, `canonicalProcess`,
  `isProjectiveLimit_gaussianLimit`, `isPreBrownianReal_canonicalProcess`: Projective limit
  probability measure on `ℝ≥0 → ℝ` of `BrownianReal.projectiveFamily` and the canonical
  coordinate process.
* `Papers.«arxiv-2511.20118».integral_pow_two_mul_stdNormal`,
  `lintegral_edist_pow_two_mul_of_isPreBrownianReal`,
  `isKolmogorovProcess_of_isPreBrownianReal`, `isAEKolmogorovProcess_of_isPreBrownianReal`,
  `isKolmogorovProcess_canonicalProcess`: Standard normal even moments `(2 * n - 1)‼` and the
  `(2 * n, n)` Kolmogorov moment condition for pre-Brownian processes.
* `Papers.«arxiv-2511.20118».isPreBrownianReal_iff_multivariateGaussian`,
  `isBrownianReal_iff_multivariateGaussian`: Equivalence with centered multivariate Gaussian
  finite-dimensional tuple laws of covariance `min (t i) (t j)`.
* `Papers.«arxiv-2511.20118».isBrownianReal_of_covariance`,
  `isBrownianReal_of_indepIncrements`, `isBrownianReal_scaling`,
  `isBrownianReal_shift_and_indep`: Covariance and independent-increment characterizations,
  diffusive scaling `B (c * t) / √c`, and the weak Markov property.
* `Papers.«arxiv-2511.20118».indep_iSup_comap_of_bcf`, `blumenthal_zero_one_law`:
  Bounded-continuous-function independence criterion for processes against a sub-`σ`-algebra and
  Blumenthal's zero-one law for the germ `σ`-algebra `⨅ t > 0, ℱ t` of the natural filtration.

## Source correspondence

* Section 1 (`\label{def:IsBrownian_preview}`, `main.tex` L102–L104) and Section 5
  (`\label{def:IsBrownian}`, `main.tex` L1044–L1046):
  `isPreBrownianReal_iff_multivariateGaussian`, `isBrownianReal_iff_multivariateGaussian`.
* Section 4.3 (`main.tex` L658–L661) and Section 5 (`main.tex` L1029–L1035): `gaussianLimit`,
  `isProjectiveLimit_gaussianLimit`, `canonicalProcess`, `measurable_canonicalProcess`,
  `isPreBrownianReal_canonicalProcess`, `integral_pow_two_mul_stdNormal`,
  `integral_sub_pow_two_mul_of_isPreBrownianReal`,
  `lintegral_edist_pow_two_mul_of_isPreBrownianReal`,
  `isKolmogorovProcess_of_isPreBrownianReal`, `isAEKolmogorovProcess_of_isPreBrownianReal`,
  `isKolmogorovProcess_canonicalProcess`.
* Section 5 (`\label{prop:isBrownianOfCov}`, `\label{prop:isBrownianOfIndep}`, `main.tex`
  L1053–L1063, L1086–L1088): `isPreBrownianReal_of_covariance`, `isBrownianReal_of_covariance`,
  `isBrownianReal_of_indepIncrements`, `isBrownianReal_scaling`, `isBrownianReal_shift_and_indep`.
* Section 5 (`main.tex` L1104–L1109): `indep_iSup_comap_of_bcf`, `blumenthal_zero_one_law`,
  `blumenthal_zero_one_law_rightCont`.
-/

public section

namespace Papers.arxiv_2511_20118

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace WithLp
open scoped ENNReal InnerProductSpace NNReal Nat Real Topology

/-! ### Projective limit `gaussianLimit`, canonical process, and `(2n - 1)‼` Kolmogorov moments -/

section ProjectiveLimitAndMoments

/-- Projective limit probability measure on `ℝ≥0 → ℝ` extending the centered Gaussian
finite-dimensional distributions `BrownianReal.projectiveFamily`. -/
noncomputable def gaussianLimit : Measure (ℝ≥0 → ℝ) :=
  projectiveLimitPseudoEMetric BrownianReal.projectiveFamily
    isProjectiveMeasureFamily_brownianProjectiveFamily

/-- Definitional unfolding of `gaussianLimit` via `projectiveLimitPseudoEMetric`. -/
theorem gaussianLimit_def :
    gaussianLimit = projectiveLimitPseudoEMetric BrownianReal.projectiveFamily
      isProjectiveMeasureFamily_brownianProjectiveFamily := by rfl

/-- `gaussianLimit` is a probability measure on the path space `ℝ≥0 → ℝ`. -/
instance isProbabilityMeasure_gaussianLimit : IsProbabilityMeasure gaussianLimit := by
  rw [gaussianLimit_def]; infer_instance

/-- `gaussianLimit` is the projective limit of `BrownianReal.projectiveFamily`. -/
theorem isProjectiveLimit_gaussianLimit :
    IsProjectiveLimit gaussianLimit BrownianReal.projectiveFamily := by
  rw [gaussianLimit_def]
  exact isProjectiveLimit_projectiveLimitPseudoEMetric (E := fun _ : ℝ≥0 ↦ ℝ)
    BrownianReal.projectiveFamily isProjectiveMeasureFamily_brownianProjectiveFamily

/-- Evaluation of `gaussianLimit` on a measurable finite-dimensional cylinder. -/
@[simp, grind =]
theorem gaussianLimit_cylinder (I : Finset ℝ≥0) {S : Set (I → ℝ)} (hS : MeasurableSet S) :
    gaussianLimit (cylinder I S) = BrownianReal.projectiveFamily I S :=
  isProjectiveLimit_gaussianLimit.measure_cylinder I hS

/-- Canonical coordinate process `(t, ω) ↦ ω t` on the sample path space `ℝ≥0 → ℝ`. -/
def canonicalProcess (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : ℝ := ω t

/-- Unapplied definitional equality for `canonicalProcess`. -/
theorem canonicalProcess_def : canonicalProcess = fun t ω ↦ ω t := by rfl

/-- Pointwise evaluation of `canonicalProcess`. -/
@[simp, grind =]
theorem canonicalProcess_apply (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : canonicalProcess t ω = ω t := by rfl

/-- Every coordinate projection `canonicalProcess t` is measurable with respect to the product
`σ`-algebra on `ℝ≥0 → ℝ`. -/
theorem measurable_canonicalProcess (t : ℝ≥0) : Measurable (canonicalProcess t) := by
  rw [canonicalProcess_def]; exact measurable_pi_apply t

/-- Under `gaussianLimit`, the canonical coordinate process `canonicalProcess` on `ℝ≥0 → ℝ` is a
pre-Brownian motion (`IsPreBrownianReal`). -/
theorem isPreBrownianReal_canonicalProcess :
    IsPreBrownianReal canonicalProcess gaussianLimit where
  hasLaw I := by
    have hrest : (fun ω : ℝ≥0 → ℝ ↦ I.restrict (canonicalProcess · ω)) = I.restrict := by
      ext ω s; simp
    rw [hrest]
    exact ⟨(Finset.measurable_restrict I).aemeasurable, isProjectiveLimit_gaussianLimit I⟩

private lemma abs_rpow_two_mul_eq_pow (x : ℝ) (n : ℕ) : |x| ^ (2 * (n : ℝ)) = x ^ (2 * n) := by
  rw [show (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast,
    pow_mul, pow_mul, sq_abs]

/-- Even moments of the standard normal distribution `gaussianReal 0 1` equal the odd double
factorial `(2 * n - 1)‼` for all `n : ℕ`. -/
theorem integral_pow_two_mul_stdNormal (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n) ∂gaussianReal 0 1 = ((2 * n - 1)‼ : ℝ) := by
  have heq : (fun x : ℝ ↦ x ^ (2 * n)) = fun x : ℝ ↦ |x| ^ (2 * (n : ℝ)) :=
    funext fun x ↦ (abs_rpow_two_mul_eq_pow x n).symm
  have hp : (-1 : ℝ) < 2 * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [heq, ← stdGaussianAbsMoment_def, stdGaussianAbsMoment_eq_gamma hp,
    show 2 * (n : ℝ) / 2 = (n : ℝ) by ring,
    show (2 * (n : ℝ) + 1) / 2 = (n : ℝ) + 1 / 2 by ring,
    Real.rpow_natCast, Real.Gamma_nat_add_half n]
  have hpi : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have htwo : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [hpi, htwo]

private lemma stdGaussianAbsMoment_two_mul (n : ℕ) :
    stdGaussianAbsMoment (2 * (n : ℝ)) = ((2 * n - 1)‼ : ℝ) := by
  rw [stdGaussianAbsMoment_def, funext (fun x ↦ abs_rpow_two_mul_eq_pow x n),
    integral_pow_two_mul_stdNormal]

private lemma stdGaussianAbsMoment_two_mul_toNNReal (n : ℕ) :
    (stdGaussianAbsMoment (2 * n : ℝ)).toNNReal = ((2 * n - 1)‼ : ℝ≥0) := by
  rw [stdGaussianAbsMoment_two_mul n, Real.toNNReal_natCast]

/-- Even increment moments of a pre-Brownian motion: for every `n : ℕ` and `s, t : ℝ≥0`,
`∫ ω, (X t ω - X s ω) ^ (2 * n) ∂P = ((2 * n - 1)‼ : ℝ) * dist s t ^ n`. -/
theorem integral_sub_pow_two_mul_of_isPreBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (n : ℕ) (s t : ℝ≥0) :
    ∫ ω, (X t ω - X s ω) ^ (2 * n) ∂P = ((2 * n - 1)‼ : ℝ) * dist s t ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have _ : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
    simp
  · have hp : (0 : ℝ) < 2 * (n : ℝ) := by
      exact_mod_cast Nat.mul_pos two_pos (Nat.pos_of_ne_zero hn0)
    have heq : (fun ω ↦ (X t ω - X s ω) ^ (2 * n)) =
        fun ω ↦ |X t ω - X s ω| ^ (2 * (n : ℝ)) :=
      funext fun ω ↦ (abs_rpow_two_mul_eq_pow _ n).symm
    rw [heq, hX.integral_abs_sub_rpow hp s t, stdGaussianAbsMoment_two_mul n,
      show 2 * (n : ℝ) / 2 = (n : ℝ) by ring, Real.rpow_natCast]

/-- Exact `lintegral` `(2 * n)`-th increment moment identity for any pre-Brownian motion `X`
with `1 ≤ n`. -/
theorem lintegral_edist_pow_two_mul_of_isPreBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) (n : ℕ) (hn : 1 ≤ n)
    (s t : ℝ≥0) :
    ∫⁻ ω, edist (X s ω) (X t ω) ^ (2 * n : ℝ) ∂P =
      ((2 * n - 1)‼ : ℝ≥0∞) * edist s t ^ (n : ℝ) := by
  have hp : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast Nat.mul_pos two_pos hn
  rw [hX.lintegral_edist_rpow hp s t, stdGaussianAbsMoment_two_mul_toNNReal n,
    ENNReal.coe_natCast, show 2 * (n : ℝ) / 2 = (n : ℝ) by ring]

/-- Every measurable pre-Brownian motion satisfies the Kolmogorov moment condition with
exponents `(2 * n, n)` and double-factorial constant `(2 * n - 1)‼` for all `1 ≤ n`. -/
theorem isKolmogorovProcess_of_isPreBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P)
    (hmeas : ∀ t, Measurable (X t)) {n : ℕ} (hn : 1 ≤ n) :
    IsKolmogorovProcess X P (2 * n : ℝ) (n : ℝ) ((2 * n - 1)‼ : ℝ≥0) := by
  have hp : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast Nat.mul_pos two_pos hn
  have h := hX.isKolmogorovProcess hmeas hp
  rwa [stdGaussianAbsMoment_two_mul_toNNReal n, show 2 * (n : ℝ) / 2 = (n : ℝ) by ring] at h

/-- Every pre-Brownian motion satisfies the almost-everywhere Kolmogorov moment condition with
exponents `(2 * n, n)` and double-factorial constant `(2 * n - 1)‼` for all `1 ≤ n`. -/
theorem isAEKolmogorovProcess_of_isPreBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P) {n : ℕ} (hn : 1 ≤ n) :
    IsAEKolmogorovProcess X P (2 * n : ℝ) (n : ℝ) ((2 * n - 1)‼ : ℝ≥0) := by
  have hp : (0 : ℝ) < 2 * (n : ℝ) := by exact_mod_cast Nat.mul_pos two_pos hn
  have h := hX.isAEKolmogorovProcess hp
  rwa [stdGaussianAbsMoment_two_mul_toNNReal n, show 2 * (n : ℝ) / 2 = (n : ℝ) by ring] at h

/-- The canonical coordinate process on `(ℝ≥0 → ℝ, gaussianLimit)` satisfies the Kolmogorov
moment condition with exponents `(2 * n, n)` and constant `(2 * n - 1)‼` for every `1 ≤ n`. -/
theorem isKolmogorovProcess_canonicalProcess {n : ℕ} (hn : 1 ≤ n) :
    IsKolmogorovProcess canonicalProcess gaussianLimit (2 * n : ℝ) (n : ℝ)
      ((2 * n - 1)‼ : ℝ≥0) :=
  isKolmogorovProcess_of_isPreBrownianReal isPreBrownianReal_canonicalProcess
    measurable_canonicalProcess hn

end ProjectiveLimitAndMoments

/-! ### Multivariate Gaussian tuple characterization of pre-Brownian and Brownian motion -/

section MultivariateGaussianCharacterization

private lemma posSemidef_min_tuple {n : ℕ} (t : Fin n → ℝ≥0) :
    (Matrix.of fun i j : Fin n ↦ min (t i : ℝ) (t j : ℝ)).PosSemidef := by
  let v : Fin n → Lp ℝ 2 (volume : Measure ℝ) := fun i ↦
    indicatorConstLp 2 (μ := (volume : Measure ℝ)) (s := Set.Icc (0 : ℝ) (t i : ℝ))
      measurableSet_Icc isCompact_Icc.measure_ne_top (1 : ℝ)
  have hgram : (Matrix.of fun i j : Fin n ↦ min (t i : ℝ) (t j : ℝ)) =
      Matrix.of fun i j : Fin n ↦ ⟪v i, v j⟫_ℝ := by
    ext i j; rw [Matrix.of_apply, Matrix.of_apply, ← inner_indicatorLp_Icc_eq_min (t i) (t j)]
  exact hgram ▸ posSemidef_gramMatrix v

/-- A real process `X : ℝ≥0 → Ω → ℝ` is pre-Brownian under `P` if and only if for every `n : ℕ`
and every tuple `t : Fin n → ℝ≥0`, the vector `(X (t 0), …, X (t (n - 1)))` in
`EuclideanSpace ℝ (Fin n)` has centered multivariate Gaussian law with covariance matrix
`(i, j) ↦ min (t i) (t j)`. -/
theorem isPreBrownianReal_iff_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} :
    IsPreBrownianReal X P ↔
      ∀ (n : ℕ) (t : Fin n → ℝ≥0),
        HasLaw (fun ω ↦ toLp 2 (fun i ↦ X (t i) ω))
          (multivariateGaussian 0 (Matrix.of fun i j ↦ min (t i : ℝ) (t j : ℝ))) P := by
  constructor
  · intro hX n t
    classical
    let I : Finset ℝ≥0 := Finset.univ.image t
    let f : Fin n → I := fun i ↦ ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
    have hY : HasLaw (fun ω ↦ toLp 2 (I.restrict (X · ω)))
        (multivariateGaussian 0 (BrownianReal.covMatrix I)) P :=
      (BrownianReal.measurePreserving_toLp_projectiveFamily I).hasLaw.comp (hX.hasLaw I)
    let g : EuclideanSpace ℝ I → EuclideanSpace ℝ (Fin n) := fun x ↦ toLp 2 (fun i ↦ x (f i))
    have hg_meas : Measurable g := by fun_prop
    have hg_map : (multivariateGaussian 0 (BrownianReal.covMatrix I)).map g =
        multivariateGaussian 0 (Matrix.of fun i j ↦ min (t i : ℝ) (t j : ℝ)) := by
      rw [TauCeti.Probability.map_comp_multivariateGaussian 0
        (BrownianReal.posSemidef_covMatrix I) f]
      exact congrArg₂ multivariateGaussian (by ext i; simp) (by ext i j; rfl)
    have hg_law : HasLaw g
        (multivariateGaussian 0 (Matrix.of fun i j ↦ min (t i : ℝ) (t j : ℝ)))
        (multivariateGaussian 0 (BrownianReal.covMatrix I)) := ⟨hg_meas.aemeasurable, hg_map⟩
    exact hg_law.comp hY
  · intro htuple
    refine ⟨fun I ↦ ?_⟩
    classical
    let n := Fintype.card I
    let e : Fin n ≃ I := (Fintype.equivFin I).symm
    let t : Fin n → ℝ≥0 := fun i ↦ (e i : ℝ≥0)
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ min (t i : ℝ) (t j : ℝ)
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ I :=
      fun x ↦ toLp 2 (fun s : I ↦ x (e.symm s))
    have hg_meas : Measurable g := by fun_prop
    have hg_map : (multivariateGaussian 0 M).map g =
        multivariateGaussian 0 (BrownianReal.covMatrix I) := by
      rw [TauCeti.Probability.map_comp_multivariateGaussian 0 (posSemidef_min_tuple t) e.symm]
      exact congrArg₂ multivariateGaussian (by ext s; simp)
        (by ext s r; simp [t, BrownianReal.covMatrix_apply])
    have hg_law : HasLaw g (multivariateGaussian 0 (BrownianReal.covMatrix I))
        (multivariateGaussian 0 M) := ⟨hg_meas.aemeasurable, hg_map⟩
    have hproj : HasLaw (ofLp ∘ g) (BrownianReal.projectiveFamily I)
        (multivariateGaussian 0 M) :=
      (BrownianReal.measurePreserving_ofLp_multivariateGaussian I).hasLaw.comp hg_law
    have hcomp : (ofLp ∘ g) ∘ (fun ω ↦ toLp 2 (fun i ↦ X (t i) ω)) =
        fun ω ↦ I.restrict (X · ω) := by ext ω s; simp [g, t]
    simpa only [hcomp] using hproj.comp (htuple n t)

/-- Characterization of standard real Brownian motion: `IsBrownianReal X P` holds if and only if
`X` has `P`-almost surely continuous sample paths and all finite tuples
`(X (t 0), …, X (t (n - 1)))` have centered multivariate Gaussian law with covariance
`min (t i) (t j)`. -/
theorem isBrownianReal_iff_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} :
    IsBrownianReal X P ↔
      (∀ᵐ ω ∂P, Continuous (X · ω)) ∧
        ∀ (n : ℕ) (t : Fin n → ℝ≥0),
          HasLaw (fun ω ↦ toLp 2 (fun i ↦ X (t i) ω))
            (multivariateGaussian 0 (Matrix.of fun i j ↦ min (t i : ℝ) (t j : ℝ))) P :=
  ⟨fun h ↦ ⟨h.cont, isPreBrownianReal_iff_multivariateGaussian.mp h.toIsPreBrownianReal⟩,
    fun ⟨hcont, hlaw⟩ ↦
      { toIsPreBrownianReal := isPreBrownianReal_iff_multivariateGaussian.mpr hlaw
        cont := hcont }⟩

end MultivariateGaussianCharacterization

/-! ### Covariance and independent-increment characterizations, scaling, and weak Markov shift -/

section CharacterizationsAndInvariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A centered Gaussian process `X : ℝ≥0 → Ω → ℝ` satisfying `cov[X s, X t; P] = s` whenever
`s ≤ t` is a pre-Brownian motion. -/
theorem isPreBrownianReal_of_covariance {X : ℝ≥0 → Ω → ℝ}
    (h1 : IsGaussianProcess X P) (h2 : ∀ t, P[X t] = 0)
    (h3 : ∀ s t, s ≤ t → cov[X s, X t; P] = s) :
    IsPreBrownianReal X P := by
  have hcov_min : ∀ s t : ℝ≥0, cov[X s, X t; P] = min (s : ℝ) (t : ℝ) := fun s t ↦ by
    rcases le_total s t with hst | hts
    · rw [min_eq_left (NNReal.coe_le_coe.mpr hst), h3 s t hst]
    · rw [covariance_comm, min_eq_right (NNReal.coe_le_coe.mpr hts), h3 t s hts]
  rw [isPreBrownianReal_iff_multivariateGaussian]
  intro n t
  have htuple : HasGaussianLaw (fun ω (i : Fin n) ↦ X (t i) ω) P :=
    isGaussianProcess_iff_forall_tuple.mp h1 n t
  let L : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).symm
  have hZ_gauss : HasGaussianLaw (fun ω ↦ toLp 2 (fun i ↦ X (t i) ω)) P :=
    htuple.map L.toContinuousLinearMap
  refine ⟨hZ_gauss.aemeasurable, ?_⟩
  have _ : IsGaussian (P.map (fun ω ↦ toLp 2 (fun i ↦ X (t i) ω))) := hZ_gauss.isGaussian_map
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [integral_id_multivariateGaussian, integral_map hZ_gauss.aemeasurable (by fun_prop)]
    change (∫ ω, L (fun i ↦ X (t i) ω) ∂P) = 0
    rw [L.integral_comp_comm]
    have hint_zero : (∫ ω, (fun i : Fin n ↦ X (t i) ω) ∂P) = 0 := by
      ext i; rw [eval_integral (fun j ↦ (h1.hasGaussianLaw_eval (t j)).integrable)]; exact h2 (t i)
    rw [hint_zero, map_zero]
  · ext u v
    rw [covarianceBilin_multivariateGaussian (posSemidef_min_tuple t) u v,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map (by fun_prop) (by fun_prop) hZ_gauss.aemeasurable]
    have hinner : ∀ (w : EuclideanSpace ℝ (Fin n)) (ω : Ω),
        ⟪w, toLp 2 (fun i ↦ X (t i) ω)⟫_ℝ = ∑ i : Fin n, w i * X (t i) ω := fun w ω ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simp only [Function.comp_def, hinner]
    have hmem : ∀ i : Fin n, MemLp (fun ω ↦ u i * X (t i) ω) 2 P :=
      fun i ↦ ((h1.hasGaussianLaw_eval (t i)).memLp_two).const_mul (u i)
    have hmem' : ∀ j : Fin n, MemLp (fun ω ↦ v j * X (t j) ω) 2 P :=
      fun j ↦ ((h1.hasGaussianLaw_eval (t j)).memLp_two).const_mul (v j)
    have _ : IsProbabilityMeasure P := h1.isProbabilityMeasure
    rw [covariance_fun_sum_fun_sum hmem hmem']
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov_min (t i) (t j)]
    simp only [Matrix.of_apply]; ring

/-- A centered Gaussian process `X : ℝ≥0 → Ω → ℝ` with `P`-almost surely continuous paths such
that `cov[X s, X t; P] = s` whenever `s ≤ t` is a standard real Brownian motion. -/
theorem isBrownianReal_of_covariance {X : ℝ≥0 → Ω → ℝ}
    (h1 : IsGaussianProcess X P) (h2 : ∀ t, P[X t] = 0)
    (h3 : ∀ s t, s ≤ t → cov[X s, X t; P] = s) (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    IsBrownianReal X P :=
  { toIsPreBrownianReal := isPreBrownianReal_of_covariance h1 h2 h3, cont := hcont }

/-- An `ℝ`-valued stochastic process `X : ℝ≥0 → Ω → ℝ` with `P`-almost surely continuous paths,
independent increments, and marginal laws `X t ~ gaussianReal 0 t` is a standard real Brownian
motion. -/
theorem isBrownianReal_of_indepIncrements {X : ℝ≥0 → Ω → ℝ}
    (hlaw : ∀ t, HasLaw (X t) (gaussianReal 0 t) P)
    (hincr : HasIndepIncrements X P) (hcont : ∀ᵐ ω ∂P, Continuous (X · ω)) :
    IsBrownianReal X P := by
  have _ : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have h0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by
    have hlaw0 := hlaw 0; rw [gaussianReal_zero_var] at hlaw0; exact hlaw0.ae_eq_of_dirac
  have hgauss : IsGaussianProcess X P :=
    hasIndepIncrements_isGaussianProcess (fun t ↦ (hlaw t).hasGaussianLaw) h0 hincr
  have hmean : ∀ t, P[X t] = 0 := fun t ↦ by rw [(hlaw t).integral_eq, integral_id_gaussianReal]
  refine isBrownianReal_of_covariance hgauss hmean (fun s t hst ↦ ?_) hcont
  have hindep := hincr.indepFun_eval_sub (zero_le : 0 ≤ s) hst h0
  have hms : MemLp (X s) 2 P := (hlaw s).hasGaussianLaw.memLp_two
  have hmt : MemLp (X t) 2 P := (hlaw t).hasGaussianLaw.memLp_two
  rw [show X t = X t - X s + X s by simp, covariance_add_right hms (hmt.sub hms) hms,
    hindep.covariance_eq_zero hms (hmt.sub hms), zero_add,
    covariance_self (hlaw s).aemeasurable, (hlaw s).variance_eq, variance_id_gaussianReal]

/-- Diffusive scaling invariance of Brownian motion: if `B` is a Brownian motion and `0 < c`,
then `(t, ω) ↦ B (c * t) ω / √c` is a Brownian motion. -/
theorem isBrownianReal_scaling {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {c : ℝ≥0} (hc : 0 < c) :
    IsBrownianReal (fun t ω ↦ B (c * t) ω / √(c : ℝ)) P := by
  have hc_real : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  have hsqrt_ne : √(c : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hc_real
  have hgauss : IsGaussianProcess (fun t ω ↦ B (c * t) ω / √(c : ℝ)) P :=
    isGaussianProcess_of_clm hB.isGaussianProcess fun t ↦
      ⟨{c * t}, { toFun := fun x ↦ x ⟨c * t, Finset.mem_singleton_self _⟩ / √(c : ℝ)
                  map_add' := fun x y ↦ by simp [add_div]
                  map_smul' := fun a x ↦ by simp [mul_div_assoc]
                  cont := by fun_prop }, fun _ ↦ rfl⟩
  refine isBrownianReal_of_covariance hgauss (fun t ↦ ?_) (fun s t hst ↦ ?_) ?_
  · simp only [div_eq_inv_mul]; rw [integral_const_mul, hB.integral_eval, mul_zero]
  · simp only [div_eq_inv_mul]
    rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval,
      min_eq_left (mul_le_mul_of_nonneg_left hst (zero_le : 0 ≤ c))]
    push_cast; field_simp [hsqrt_ne]; rw [Real.sq_sqrt hc_real.le]
  · filter_upwards [hB.cont] with ω hω; fun_prop

/-- **Weak Markov property of Brownian motion**: for any `t₀ : ℝ≥0`, the shifted increment
process `(t, ω) ↦ B (t₀ + t) ω - B t₀ ω` is a Brownian motion independent of the past
`ω ↦ (B t ω)_{t ≤ t₀}`. -/
theorem isBrownianReal_shift_and_indep {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (t₀ : ℝ≥0) :
    IsBrownianReal (fun t ω ↦ B (t₀ + t) ω - B t₀ ω) P ∧
      IndepFun (fun ω t ↦ B (t₀ + t) ω - B t₀ ω) (fun ω (t : Set.Iic t₀) ↦ B t ω) P := by
  have _ : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hm : ∀ r, MemLp (B r) 2 P :=
    fun r ↦ (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
  classical
  have hshift_gauss : IsGaussianProcess (fun t ω ↦ B (t₀ + t) ω - B t₀ ω) P :=
    isGaussianProcess_of_clm hB.isGaussianProcess fun t ↦
      ⟨{t₀, t₀ + t}, { toFun := fun x ↦ x ⟨t₀ + t, by simp⟩ - x ⟨t₀, by simp⟩
                       map_add' := fun x y ↦ by simp; abel
                       map_smul' := fun c x ↦ by simp; ring
                       cont := by fun_prop }, fun _ ↦ rfl⟩
  have hshift_bm : IsBrownianReal (fun t ω ↦ B (t₀ + t) ω - B t₀ ω) P := by
    refine isBrownianReal_of_covariance hshift_gauss (fun t ↦ ?_) (fun s t hst ↦ ?_) ?_
    · rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
        hB.integral_eval, hB.integral_eval, sub_zero]
    · have hmsub : MemLp (fun ω ↦ B (t₀ + t) ω - B t₀ ω) 2 P := (hm (t₀ + t)).sub (hm t₀)
      rw [covariance_fun_sub_left (hm (t₀ + s)) (hm t₀) hmsub,
        covariance_fun_sub_right (hm (t₀ + s)) (hm (t₀ + t)) (hm t₀),
        covariance_fun_sub_right (hm t₀) (hm (t₀ + t)) (hm t₀),
        hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, hB.covariance_eval,
        min_eq_left (by gcongr : t₀ + s ≤ t₀ + t), min_eq_right (le_self_add : t₀ ≤ t₀ + s),
        min_eq_left (le_self_add : t₀ ≤ t₀ + t), min_self]
      push_cast; ring
    · filter_upwards [hB.cont] with ω hω; fun_prop
  refine ⟨hshift_bm, ?_⟩
  have hjoint_gauss : IsGaussianProcess
      (Sum.elim (fun t ω ↦ B (t₀ + t) ω - B t₀ ω) (fun (t : Set.Iic t₀) ω ↦ B t ω)) P :=
    isGaussianProcess_of_clm hB.isGaussianProcess fun idx ↦ match idx with
      | .inl t =>
        ⟨{t₀, t₀ + t}, { toFun := fun x ↦ x ⟨t₀ + t, by simp⟩ - x ⟨t₀, by simp⟩
                         map_add' := fun x y ↦ by simp; abel
                         map_smul' := fun c x ↦ by simp; ring
                         cont := by fun_prop }, fun _ ↦ rfl⟩
      | .inr ⟨t, _⟩ =>
        ⟨{t}, { toFun := fun x ↦ x ⟨t, by simp⟩
                map_add' := fun x y ↦ by simp
                map_smul' := fun c x ↦ by simp
                cont := by fun_prop }, fun _ ↦ rfl⟩
  refine isGaussianProcess_indepFun_of_cov_real hjoint_gauss ?_
  rintro s ⟨t, ht : t ≤ t₀⟩
  change cov[fun ω ↦ B (t₀ + s) ω - B t₀ ω, B t; P] = 0
  rw [covariance_fun_sub_left (hm _) (hm _) (hm _), hB.covariance_eval, hB.covariance_eval,
    min_eq_right (ht.trans le_self_add), min_eq_right ht, sub_self]

end CharacterizationsAndInvariance

/-! ### Bounded-continuous-function independence criterion and Blumenthal's zero-one law -/

section BlumenthalZeroOneLaw

/-- **Bounded-continuous-function criterion for independence of a process from a `σ`-algebra**:
if `X : T → Ω → ℝ` has measurable marginals under a probability measure `P` and `m ≤ mΩ` is a
sub-`σ`-algebra such that `∫ ω in A, f (X (t ·) ω) ∂P = P.real A * ∫ ω, f (X (t ·) ω) ∂P` for
every finite tuple `t : Fin n → T`, bounded continuous function `f : (Fin n → ℝ) →ᵇ ℝ`, and
`m`-measurable event `A`, then `m` is independent of `⨆ t, MeasurableSpace.comap (X t) _`. -/
theorem indep_iSup_comap_of_bcf {T Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : T → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hbcf : ∀ (n : ℕ) (t : Fin n → T) (f : BoundedContinuousFunction (Fin n → ℝ) ℝ) (A : Set Ω),
      MeasurableSet[m] A →
        ∫ ω in A, f (fun i ↦ X (t i) ω) ∂P = P.real A * ∫ ω, f (fun i ↦ X (t i) ω) ∂P) :
    Indep m (⨆ t, MeasurableSpace.comap (X t) inferInstance) P := by
  let p₁ : Set (Set Ω) := {A | MeasurableSet[m] A}
  let p₂ : Set (Set Ω) := {B | ∃ (n : ℕ) (t : Fin n → T) (S : Set (Fin n → ℝ)),
    MeasurableSet S ∧ B = (fun ω i ↦ X (t i) ω) ⁻¹' S}
  have hp₁ : IsPiSystem p₁ := fun A hA B hB _ ↦ hA.inter hB
  have hp₂ : IsPiSystem p₂ := by
    rintro B₁ ⟨n₁, t₁, S₁, hS₁, rfl⟩ B₂ ⟨n₂, t₂, S₂, hS₂, rfl⟩ _
    let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
    let t : Fin (n₁ + n₂) → T := Sum.elim t₁ t₂ ∘ e.symm
    let q₁ : (Fin (n₁ + n₂) → ℝ) → Fin n₁ → ℝ := fun y i ↦ y (e (.inl i))
    let q₂ : (Fin (n₁ + n₂) → ℝ) → Fin n₂ → ℝ := fun y j ↦ y (e (.inr j))
    have hq₁ : Measurable q₁ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hq₂ : Measurable q₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    refine ⟨n₁ + n₂, t, q₁ ⁻¹' S₁ ∩ q₂ ⁻¹' S₂, (hS₁.preimage hq₁).inter (hS₂.preimage hq₂), ?_⟩
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, q₁, q₂, t, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  have hgen₁ : m = MeasurableSpace.generateFrom p₁ :=
    MeasurableSpace.generateFrom_measurableSet.symm
  have hgen₂ : (⨆ t, MeasurableSpace.comap (X t) inferInstance) =
      MeasurableSpace.generateFrom p₂ := by
    refine le_antisymm (iSup_le fun t₀ E ⟨U, hU, hEU⟩ ↦ hEU ▸
        MeasurableSpace.measurableSet_generateFrom
          ⟨1, fun _ ↦ t₀, (fun y : Fin 1 → ℝ ↦ y 0) ⁻¹' U,
            hU.preimage (measurable_pi_apply 0), rfl⟩)
      (MeasurableSpace.generateFrom_le ?_)
    rintro B ⟨n, t, S, hS, rfl⟩
    exact (@measurable_pi_iff Ω (Fin n) (fun _ ↦ ℝ)
      (⨆ s, MeasurableSpace.comap (X s) inferInstance) _ _ |>.mpr fun i ↦
        (comap_measurable (X (t i))).mono
          (le_iSup (fun s ↦ MeasurableSpace.comap (X s) inferInstance) (t i)) le_rfl) hS
  refine IndepSets.indep hm (iSup_le fun t ↦ (hX t).comap_le) hp₁ hp₂ hgen₁ hgen₂ ?_
  rw [IndepSets_iff]
  rintro A B hAm ⟨n, t, S, hS, rfl⟩
  let _ : MeasurableSpace Ω := mΩ
  let Φ : Ω → Fin n → ℝ := fun ω i ↦ X (t i) ω
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i ↦ hX (t i)
  let μ₁ : Measure (Fin n → ℝ) := (P.restrict A).map Φ
  let μ₂ : Measure (Fin n → ℝ) := (P A).toNNReal • P.map Φ
  have hμ_eq : μ₁ = μ₂ := ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ by
    have hf_meas : Measurable f := f.continuous.measurable
    rw [integral_map hΦ.aemeasurable hf_meas.aestronglyMeasurable,
      integral_smul_nnreal_measure, integral_map hΦ.aemeasurable hf_meas.aestronglyMeasurable,
      NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal, ← Measure.real,
      hbcf n t f A hAm]
  have heval := congrArg (fun ν : Measure (Fin n → ℝ) ↦ ν S) hμ_eq
  dsimp only [μ₁, μ₂] at heval
  rwa [Measure.map_apply hΦ hS, Measure.restrict_apply (hΦ hS), Set.inter_comm,
    smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal (measure_ne_top P A),
    Measure.map_apply hΦ hS] at heval

private lemma bcf_integral_inter_germ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) (n : ℕ) (t : Fin n → ℝ≥0)
    (f : BoundedContinuousFunction (Fin n → ℝ) ℝ) (E : Set Ω)
    (hEm : MeasurableSet[⨅ (s : ℝ≥0) (_ : 0 < s), Filtration.natural B hmeas s] E) :
    ∫ ω in E, f (fun i ↦ B (t i) ω) ∂P = P.real E * ∫ ω, f (fun i ↦ B (t i) ω) ∂P := by
  have hB_meas : ∀ s, Measurable (B s) := fun s ↦ (hmeas s).measurable
  have hm_le : (⨅ (s : ℝ≥0) (_ : 0 < s), Filtration.natural B hmeas s) ≤ mΩ :=
    (iInf₂_le (1 : ℝ≥0) zero_lt_one).trans ((Filtration.natural B hmeas).le 1)
  have hE : MeasurableSet E := hm_le E hEm
  let ε : ℕ → ℝ≥0 := fun k ↦ 1 / ((k : ℝ≥0) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ div_pos zero_lt_one (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]; simpa [ε] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let g : ℕ → Ω → Fin n → ℝ := fun k ω i ↦ if t i = 0 then 0 else B (t i) ω - B (ε k) ω
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ measurable_pi_iff.mpr fun i ↦ by
    dsimp only [g]; split_ifs; · exact measurable_const
    · exact (hB_meas (t i)).sub (hB_meas (ε k))
  have hk_large : ∀ᶠ k in atTop, ∀ i : Fin n, t i ≠ 0 → ε k ≤ t i :=
    Filter.eventually_all.mpr fun i ↦ by
      by_cases hti : t i = 0
      · exact Filter.Eventually.of_forall fun _ h ↦ (h hti).elim
      · exact (hε_lim.eventually (Iio_mem_nhds (pos_iff_ne_zero.mpr hti))).mono fun _ hk _ ↦ hk.le
  have hstep : ∀ᶠ k in atTop, ∫ ω in E, f (g k ω) ∂P = P.real E * ∫ ω, f (g k ω) ∂P := by
    refine hk_large.mono fun k hk ↦ ?_
    let ψ : (ℝ≥0 → ℝ) → Fin n → ℝ := fun y i ↦ if t i = 0 then 0 else y (t i - ε k)
    have hψ_meas : Measurable ψ := measurable_pi_iff.mpr fun i ↦ by
      dsimp only [ψ]
      split_ifs
      · exact measurable_const
      · exact measurable_pi_apply _
    have hle_fk : (⨅ (s : ℝ≥0) (_ : 0 < s), Filtration.natural B hmeas s) ≤
        Filtration.natural B hmeas (ε k) := iInf₂_le (ε k) (hε_pos k)
    have hE_fk : MeasurableSet[Filtration.natural B hmeas (ε k)] E := hle_fk E hEm
    rw [Filtration.natural_eq_comap B hmeas (ε k)] at hE_fk
    obtain ⟨S, hS_meas, hS_pre⟩ := hE_fk
    have hindep_fn : IndepFun ((f ∘ ψ) ∘ fun ω r ↦ B (ε k + r) ω - B (ε k) ω)
        (S.indicator (1 : (Set.Iic (ε k) → ℝ) → ℝ) ∘ fun ω (s : Set.Iic (ε k)) ↦ B s ω) P :=
      (isBrownianReal_shift_and_indep hB (ε k)).2.comp
        (f.continuous.measurable.comp hψ_meas) (measurable_const.indicator hS_meas)
    have hcomp_left : ((f ∘ ψ) ∘ fun ω r ↦ B (ε k + r) ω - B (ε k) ω) = fun ω ↦ f (g k ω) := by
      ext ω; refine congrArg f (funext fun i ↦ ?_)
      dsimp only [ψ, g]
      split_ifs with hti
      · rfl
      · rw [add_tsub_cancel_of_le (hk i hti)]
    have hcomp_right :
        (S.indicator (1 : (Set.Iic (ε k) → ℝ) → ℝ) ∘ fun ω (s : Set.Iic (ε k)) ↦ B s ω) =
          E.indicator 1 := by rw [← hS_pre]; rfl
    rw [hcomp_left, hcomp_right] at hindep_fn
    have hmul := hindep_fn.symm.integral_fun_mul_eq_mul_integral
      (measurable_const.indicator hE).aestronglyMeasurable
      (f.continuous.measurable.comp (hg_meas k)).aestronglyMeasurable
    have hprod_eq : (fun ω ↦ E.indicator (1 : Ω → ℝ) ω * f (g k ω)) =
        E.indicator (fun ω ↦ f (g k ω)) := by ext ω; by_cases hω : ω ∈ E <;> simp [hω]
    rwa [hprod_eq, integral_indicator hE, integral_indicator_one hE] at hmul
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ f (g k ω)) atTop (𝓝 (f (fun i ↦ B (t i) ω))) := by
    filter_upwards [hB.tendsto_nhds_zero, hB.eval_zero_ae_eq_zero] with ω hlim h0
    refine (f.continuous.tendsto _).comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
    dsimp only [g]
    by_cases hti : t i = 0
    · simp only [hti, ↓reduceIte, h0]; exact tendsto_const_nhds
    · simp only [hti, ↓reduceIte]; simpa using tendsto_const_nhds.sub (hlim.comp hε_lim)
  have hbdd : ∀ k, ∀ᵐ ω ∂P, ‖f (g k ω)‖ ≤ ‖f‖ :=
    fun k ↦ Filter.Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (g k ω)
  have hbdd_E : ∀ k, ∀ᵐ ω ∂P.restrict E, ‖f (g k ω)‖ ≤ ‖f‖ :=
    fun k ↦ Filter.Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (g k ω)
  have hlim_full := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun k ↦ (f.continuous.measurable.comp (hg_meas k)).aestronglyMeasurable)
    (integrable_const ‖f‖) hbdd hae_lim
  have hlim_rest := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun k ↦ (f.continuous.measurable.comp (hg_meas k)).aestronglyMeasurable)
    (integrable_const ‖f‖) hbdd_E (ae_restrict_of_ae hae_lim)
  exact tendsto_nhds_unique hlim_rest
    ((hlim_full.const_mul (P.real E)).congr' (hstep.mono fun _ hk ↦ hk.symm))

/-- **Blumenthal's zero-one law**: for a real Brownian motion `B : ℝ≥0 → Ω → ℝ` with strongly
measurable marginals and natural filtration `ℱ := Filtration.natural B hmeas`, every event `A`
measurable with respect to `⨅ (t : ℝ≥0) (_ : 0 < t), ℱ t` satisfies `P A = 0 ∨ P A = 1`. -/
theorem blumenthal_zero_one_law {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hmeas : ∀ t, StronglyMeasurable (B t))
    {A : Set Ω}
    (hA : MeasurableSet[⨅ (t : ℝ≥0) (_ : 0 < t), Filtration.natural B hmeas t] A) :
    P A = 0 ∨ P A = 1 := by
  let _ : MeasurableSpace Ω := mΩ
  have _ : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hm_le : (⨅ (t : ℝ≥0) (_ : 0 < t), Filtration.natural B hmeas t) ≤ mΩ :=
    (iInf₂_le (1 : ℝ≥0) zero_lt_one).trans ((Filtration.natural B hmeas).le 1)
  have hindep : Indep (⨅ (t : ℝ≥0) (_ : 0 < t), Filtration.natural B hmeas t)
      (⨆ t, MeasurableSpace.comap (B t) inferInstance) P :=
    indep_iSup_comap_of_bcf (fun t ↦ (hmeas t).measurable) hm_le
      (bcf_integral_inter_germ hB hmeas)
  have hm_le_sup : (⨅ (t : ℝ≥0) (_ : 0 < t), Filtration.natural B hmeas t) ≤
      (⨆ t, MeasurableSpace.comap (B t) inferInstance) := by
    refine (iInf₂_le (1 : ℝ≥0) zero_lt_one).trans ?_
    rw [Filtration.natural_eq_comap B hmeas 1]
    exact Measurable.comap_le <| @measurable_pi_iff Ω (Set.Iic (1 : ℝ≥0)) (fun _ ↦ ℝ)
      (⨆ t, MeasurableSpace.comap (B t) inferInstance) _ _ |>.mpr fun s ↦
        (comap_measurable (B s.1)).mono
          (le_iSup (fun t ↦ MeasurableSpace.comap (B t) inferInstance) s.1) le_rfl
  have hindep_self : Indep (⨅ (t : ℝ≥0) (_ : 0 < t), Filtration.natural B hmeas t)
      (⨅ (t : ℝ≥0) (_ : 0 < t), Filtration.natural B hmeas t) P :=
    indep_of_indep_of_le_right hindep hm_le_sup
  have hsq : P A = P A * P A := by
    have hinter := (Indep_iff _ _ P).mp hindep_self A A hA hA
    rwa [Set.inter_self] at hinter
  by_cases hPA : P A = 0
  · exact Or.inl hPA
  · refine Or.inr ?_
    have hmul : P A * 1 = P A * P A := by rw [mul_one, ← hsq]
    exact ((ENNReal.mul_right_inj hPA (measure_ne_top P A)).mp hmul).symm

/-- Right-continuous filtration formulation of Blumenthal's zero-one law at `t = 0`: every event
in `(Filtration.natural B hmeas).rightCont 0` has probability `0` or `1`. -/
theorem blumenthal_zero_one_law_rightCont {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hmeas : ∀ t, StronglyMeasurable (B t))
    {A : Set Ω} (hA : MeasurableSet[(Filtration.natural B hmeas).rightCont 0] A) :
    P A = 0 ∨ P A = 1 := by
  rw [Filtration.rightCont_eq] at hA
  exact blumenthal_zero_one_law hB hmeas hA

end BlumenthalZeroOneLaw

end Papers.arxiv_2511_20118
