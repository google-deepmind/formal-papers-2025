module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezequiel Smucler, Ludovico Lanni, David
   Masip, "A note on the properties of the confidence set for the local average treatment effect
   obtained by inverting the score test", arXiv:2506.10449v1, https://arxiv.org/abs/2506.10449v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.InstrumentalVariable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Setup, Nonparametric Influence Function, and LATE Identification

This module formalizes Section 2 of Ezequiel Smucler, Ludovico Lanni, and
David Masip, *"A note on the properties of the confidence set for the local average treatment
effect obtained by inverting the score test"* (`arXiv:2506.10449`):

* Observable data carrier `Obs 𝒳 := ℝ × Bool × Bool × 𝒳` representing `O = (Y, A, Z, X)` with
  scalar outcome `Y`, binary treatment `A`, binary instrument `Z`, and covariates `X : 𝒳`.
* Covariate and covariate-instrument sub-$\sigma$-algebras `covarSigma` and `covarInstSigma`,
  true conditional-expectation nuisance predicate `IsTrueNuisance`, local average treatment
  effect (LATE) target functional `lateFunctional`, unnormalized influence components `psiB` and
  `psiA`, and the nonparametric influence function `nonparamInfluenceFn`.
* Unbiasedness identities `integral_psiB_true_eq`, `integral_psiA_true_eq`,
  `lateFunctional_eq_div_integral_psi`, `integral_nonparamInfluenceFn_eq_zero`,
  covariate-conditional causal identification `lateFunctional_eq_localAvgTreatmentEffect` via
  `CondIndepFun` and principal stratification, and nontrivial witnesses
  `exists_trueNuisance_witness` and `exists_lateIdentification_witness` on `Obs Bool`.

## Main declarations

* `Papers.arxiv_2506_10449.Obs`, `Papers.arxiv_2506_10449.outcome`,
  `Papers.arxiv_2506_10449.treatment`, `Papers.arxiv_2506_10449.instrument`,
  `Papers.arxiv_2506_10449.instrumentSign`, `Papers.arxiv_2506_10449.covariate`.
* `Papers.arxiv_2506_10449.covarSigma`, `Papers.arxiv_2506_10449.covarInstSigma`,
  `Papers.arxiv_2506_10449.IsTrueNuisance`.
* `Papers.arxiv_2506_10449.lateFunctional`, `Papers.arxiv_2506_10449.psiB`,
  `Papers.arxiv_2506_10449.psiA`, `Papers.arxiv_2506_10449.nonparamInfluenceFn`.
* `Papers.arxiv_2506_10449.integral_psiB_true_eq`,
  `Papers.arxiv_2506_10449.integral_psiA_true_eq`,
  `Papers.arxiv_2506_10449.lateFunctional_eq_div_integral_psi`,
  `Papers.arxiv_2506_10449.integral_nonparamInfluenceFn_eq_zero`,
  `Papers.arxiv_2506_10449.lateFunctional_eq_localAvgTreatmentEffect`,
  `Papers.arxiv_2506_10449.exists_trueNuisance_witness`,
  `Papers.arxiv_2506_10449.exists_lateIdentification_witness`.

## Source correspondence

* `scoreconfidence.tex` (`arXiv:2506.10449`):
  * Line 69 (`\varphi(P)`): `lateFunctional`.
  * Lines 80–82 (Imbens–Angrist LATE identification): `lateFunctional_eq_localAvgTreatmentEffect`.
  * Lines 87–92 (`\eta_P = (m_P, r_P, g_P)`): `IsTrueNuisance`.
  * Equation (1) (line 96) and line 101: `psiB`, `psiA`, `nonparamInfluenceFn`.
  * Line 105 (`\varphi(P) = E_P\{\psi_{b,\eta_P}\} / E_P\{\psi_{a,\eta_P}\}`):
    `lateFunctional_eq_div_integral_psi`.

## Formalization notes

* On line 81 of `scoreconfidence.tex`, the exclusion restriction
  is printed as $Y(z,a) = Y(z)$ rather than $Y(z,a) = Y(a)$;
  `lateFunctional_eq_localAvgTreatmentEffect` formalizes the standard Imbens–Angrist exclusion
  restriction $Y(z,a) = Y(a)$ via potential outcomes `Y₀, Y₁`.
* See `Papers/arxiv_2506_10449/README.md` for Section 5 asymptotic denominator sign notes.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2506_10449

/-! ### Observable Carrier and Projections -/

section ObservationCarrier

/-- Observation space `O = (Y, A, Z, X)` with scalar outcome `Y : ℝ`, binary treatment
`A : Bool`, binary instrument `Z : Bool`, and covariates `X : 𝒳`. -/
abbrev Obs (𝒳 : Type*) := ℝ × Bool × Bool × 𝒳

variable {𝒳 : Type*}

/-- Scalar outcome `Y` of an observation `o = (Y, A, Z, X)`. -/
def outcome (o : Obs 𝒳) : ℝ := o.1

/-- Definitional equality for `outcome`. -/
theorem outcome_def (o : Obs 𝒳) : outcome o = o.1 := by rfl

/-- Evaluation of `outcome` on a tuple `(y, a, z, x)`. -/
@[simp, grind =]
theorem outcome_mk (y : ℝ) (a z : Bool) (x : 𝒳) : outcome (y, a, z, x) = y := by rfl

/-- Binary treatment indicator `A ∈ {0, 1}` of an observation `o = (Y, A, Z, X)`. -/
def treatment (o : Obs 𝒳) : ℝ := if o.2.1 then 1 else 0

/-- Definitional equality for `treatment`. -/
theorem treatment_def (o : Obs 𝒳) : treatment o = if o.2.1 then 1 else 0 := by rfl

/-- Evaluation of `treatment` on a treated observation (`a = true`). -/
@[simp, grind =]
theorem treatment_true (y : ℝ) (z : Bool) (x : 𝒳) : treatment (y, true, z, x) = 1 := by rfl

/-- Evaluation of `treatment` on an untreated observation (`a = false`). -/
@[simp, grind =]
theorem treatment_false (y : ℝ) (z : Bool) (x : 𝒳) : treatment (y, false, z, x) = 0 := by rfl

/-- Binary instrument indicator `Z ∈ {0, 1}` of an observation `o = (Y, A, Z, X)`. -/
def instrument (o : Obs 𝒳) : ℝ := if o.2.2.1 then 1 else 0

/-- Definitional equality for `instrument`. -/
theorem instrument_def (o : Obs 𝒳) : instrument o = if o.2.2.1 then 1 else 0 := by rfl

/-- Evaluation of `instrument` when `z = true`. -/
@[simp, grind =]
theorem instrument_true (y : ℝ) (a : Bool) (x : 𝒳) : instrument (y, a, true, x) = 1 := by rfl

/-- Evaluation of `instrument` when `z = false`. -/
@[simp, grind =]
theorem instrument_false (y : ℝ) (a : Bool) (x : 𝒳) : instrument (y, a, false, x) = 0 := by rfl

/-- Signed instrument indicator `2Z - 1 ∈ {-1, 1}` of an observation `o = (Y, A, Z, X)`. -/
def instrumentSign (o : Obs 𝒳) : ℝ := if o.2.2.1 then 1 else -1

/-- Definitional equality for `instrumentSign`. -/
theorem instrumentSign_def (o : Obs 𝒳) : instrumentSign o = if o.2.2.1 then 1 else -1 := by rfl

/-- Evaluation of `instrumentSign` when `z = true`. -/
@[simp, grind =]
theorem instrumentSign_true (y : ℝ) (a : Bool) (x : 𝒳) :
    instrumentSign (y, a, true, x) = 1 := by rfl

/-- Evaluation of `instrumentSign` when `z = false`. -/
@[simp, grind =]
theorem instrumentSign_false (y : ℝ) (a : Bool) (x : 𝒳) :
    instrumentSign (y, a, false, x) = -1 := by rfl

/-- Identity `instrumentSign o = 2 * instrument o - 1`. -/
theorem instrumentSign_eq_two_mul_sub_one (o : Obs 𝒳) :
    instrumentSign o = 2 * instrument o - 1 := by
  rcases o with ⟨y, a, z, x⟩; cases z <;> norm_num

/-- Covariate vector `X` of an observation `o = (Y, A, Z, X)`. -/
def covariate (o : Obs 𝒳) : 𝒳 := o.2.2.2

/-- Definitional equality for `covariate`. -/
theorem covariate_def (o : Obs 𝒳) : covariate o = o.2.2.2 := by rfl

/-- Evaluation of `covariate` on a tuple `(y, a, z, x)`. -/
@[simp, grind =]
theorem covariate_mk (y : ℝ) (a z : Bool) (x : 𝒳) : covariate (y, a, z, x) = x := by rfl

end ObservationCarrier

/-! ### Sub-$\sigma$-Algebras, Nuisance Functions, and Influence Function -/

section InfluenceFunctionDefs

/-- The covariate sub-$\sigma$-algebra $\sigma(X)$ on `Obs 𝒳`. -/
@[expose, instance_reducible]
def covarSigma (𝒳 : Type*) [m𝒳 : MeasurableSpace 𝒳] : MeasurableSpace (Obs 𝒳) :=
  m𝒳.comap covariate

/-- Definitional equality for `covarSigma`. -/
theorem covarSigma_def (𝒳 : Type*) [m𝒳 : MeasurableSpace 𝒳] :
    covarSigma 𝒳 = m𝒳.comap covariate := by rfl

/-- The covariate-instrument sub-$\sigma$-algebra $\sigma(Z, X)$ on `Obs 𝒳`. -/
@[expose, instance_reducible]
def covarInstSigma (𝒳 : Type*) [MeasurableSpace 𝒳] : MeasurableSpace (Obs 𝒳) :=
  MeasurableSpace.comap (fun o : Obs 𝒳 ↦ (o.2.2.1, o.2.2.2)) inferInstance

/-- Definitional equality for `covarInstSigma`. -/
theorem covarInstSigma_def (𝒳 : Type*) [MeasurableSpace 𝒳] :
    covarInstSigma 𝒳 =
      MeasurableSpace.comap (fun o : Obs 𝒳 ↦ (o.2.2.1, o.2.2.2)) inferInstance := by rfl

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Inclusion of sub-$\sigma$-algebras $\sigma(X) \le \sigma(Z, X)$. -/
theorem covarSigma_le_covarInstSigma : covarSigma 𝒳 ≤ covarInstSigma 𝒳 := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨Prod.snd ⁻¹' s, measurable_snd hs, rfl⟩

/-- Inclusion of $\sigma(Z, X)$ in the ambient product $\sigma$-algebra on `Obs 𝒳`. -/
theorem covarInstSigma_le : covarInstSigma 𝒳 ≤ (inferInstance : MeasurableSpace (Obs 𝒳)) :=
  Measurable.comap_le ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
    (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- Inclusion of $\sigma(X)$ in the ambient product $\sigma$-algebra on `Obs 𝒳`. -/
theorem covarSigma_le : covarSigma 𝒳 ≤ (inferInstance : MeasurableSpace (Obs 𝒳)) :=
  covarSigma_le_covarInstSigma.trans covarInstSigma_le

/-- True conditional-expectation nuisance specification $\eta_P = (m_P, r_P, g_P)$ under `P`:
`m z x = P(Z = z | X = x)`, `r z x = E_P[A | Z = z, X = x]`, and `g z x = E_P[Y | Z = z, X = x]`. -/
def IsTrueNuisance (P : Measure (Obs 𝒳)) (m r g : Bool → 𝒳 → ℝ) : Prop :=
  (∀ z, Measurable (m z)) ∧ (∀ z, Measurable (r z)) ∧ (∀ z, Measurable (g z)) ∧
  (∀ x, m true x + m false x = 1) ∧
  (P[instrument | covarSigma 𝒳] =ᵐ[P] fun o ↦ m true (covariate o)) ∧
  (P[treatment | covarInstSigma 𝒳] =ᵐ[P] fun o ↦ r o.2.2.1 (covariate o)) ∧
  (P[outcome | covarInstSigma 𝒳] =ᵐ[P] fun o ↦ g o.2.2.1 (covariate o))

/-- Definitional equality for `IsTrueNuisance`. -/
theorem isTrueNuisance_def (P : Measure (Obs 𝒳)) (m r g : Bool → 𝒳 → ℝ) :
    IsTrueNuisance P m r g =
      ((∀ z, Measurable (m z)) ∧ (∀ z, Measurable (r z)) ∧ (∀ z, Measurable (g z)) ∧
      (∀ x, m true x + m false x = 1) ∧
      (P[instrument | covarSigma 𝒳] =ᵐ[P] fun o ↦ m true (covariate o)) ∧
      (P[treatment | covarInstSigma 𝒳] =ᵐ[P] fun o ↦ r o.2.2.1 (covariate o)) ∧
      (P[outcome | covarInstSigma 𝒳] =ᵐ[P] fun o ↦ g o.2.2.1 (covariate o))) := by rfl

/-- Characterization of `IsTrueNuisance`. -/
@[grind =]
theorem isTrueNuisance_iff {P : Measure (Obs 𝒳)} {m r g : Bool → 𝒳 → ℝ} :
    IsTrueNuisance P m r g ↔
      (∀ z, Measurable (m z)) ∧ (∀ z, Measurable (r z)) ∧ (∀ z, Measurable (g z)) ∧
      (∀ x, m true x + m false x = 1) ∧
      (P[instrument | covarSigma 𝒳] =ᵐ[P] fun o ↦ m true (covariate o)) ∧
      (P[treatment | covarInstSigma 𝒳] =ᵐ[P] fun o ↦ r o.2.2.1 (covariate o)) ∧
      (P[outcome | covarInstSigma 𝒳] =ᵐ[P] fun o ↦ g o.2.2.1 (covariate o)) := by exact Iff.rfl

/-- Target LATE functional
$\varphi(P) = \frac{E_P\{g_P(1, X) - g_P(0, X)\}}{E_P\{r_P(1, X) - r_P(0, X)\}}$. -/
noncomputable def lateFunctional (P : Measure (Obs 𝒳)) (r g : Bool → 𝒳 → ℝ) : ℝ :=
  (∫ o, (g true (covariate o) - g false (covariate o)) ∂P) /
    (∫ o, (r true (covariate o) - r false (covariate o)) ∂P)

/-- Definitional equality for `lateFunctional`. -/
theorem lateFunctional_def (P : Measure (Obs 𝒳)) (r g : Bool → 𝒳 → ℝ) :
    lateFunctional P r g =
      (∫ o, (g true (covariate o) - g false (covariate o)) ∂P) /
        (∫ o, (r true (covariate o) - r false (covariate o)) ∂P) := by rfl

/-- Outcome influence component
$\psi_{b,\eta}(O) = \frac{2Z - 1}{m(Z \mid X)}(Y - g(Z, X)) + g(1, X) - g(0, X)$. -/
noncomputable def psiB (m g : Bool → 𝒳 → ℝ) (o : Obs 𝒳) : ℝ :=
  instrumentSign o / m o.2.2.1 (covariate o) * (outcome o - g o.2.2.1 (covariate o)) +
    g true (covariate o) - g false (covariate o)

omit [MeasurableSpace 𝒳] in
/-- Definitional equality for `psiB`. -/
theorem psiB_def (m g : Bool → 𝒳 → ℝ) (o : Obs 𝒳) :
    psiB m g o =
      instrumentSign o / m o.2.2.1 (covariate o) * (outcome o - g o.2.2.1 (covariate o)) +
        g true (covariate o) - g false (covariate o) := by rfl

omit [MeasurableSpace 𝒳] in
/-- Pointwise evaluation of `psiB`. -/
@[simp, grind =]
theorem psiB_apply (m g : Bool → 𝒳 → ℝ) (y : ℝ) (a z : Bool) (x : 𝒳) :
    psiB m g (y, a, z, x) =
      (if z then (1 : ℝ) else -1) / m z x * (y - g z x) + g true x - g false x := by rfl

/-- Treatment influence component
$\psi_{a,\eta}(O) = \frac{2Z - 1}{m(Z \mid X)}(A - r(Z, X)) + r(1, X) - r(0, X)$. -/
noncomputable def psiA (m r : Bool → 𝒳 → ℝ) (o : Obs 𝒳) : ℝ :=
  instrumentSign o / m o.2.2.1 (covariate o) * (treatment o - r o.2.2.1 (covariate o)) +
    r true (covariate o) - r false (covariate o)

omit [MeasurableSpace 𝒳] in
/-- Definitional equality for `psiA`. -/
theorem psiA_def (m r : Bool → 𝒳 → ℝ) (o : Obs 𝒳) :
    psiA m r o =
      instrumentSign o / m o.2.2.1 (covariate o) * (treatment o - r o.2.2.1 (covariate o)) +
        r true (covariate o) - r false (covariate o) := by rfl

omit [MeasurableSpace 𝒳] in
/-- Pointwise evaluation of `psiA`. -/
@[simp, grind =]
theorem psiA_apply (m r : Bool → 𝒳 → ℝ) (y : ℝ) (a z : Bool) (x : 𝒳) :
    psiA m r (y, a, z, x) =
      (if z then (1 : ℝ) else -1) / m z x * ((if a then (1 : ℝ) else 0) - r z x) +
        r true x - r false x := by rfl

/-- Nonparametric influence function
$\varphi^1_P(O) =
\frac{\psi_{b,\eta_P}(O) - \varphi(P)\psi_{a,\eta_P}(O)}{E_P\{r_P(1, X) - r_P(0, X)\}}$
(Equation (1), line 96). -/
noncomputable def nonparamInfluenceFn (P : Measure (Obs 𝒳)) (m r g : Bool → 𝒳 → ℝ)
    (o : Obs 𝒳) : ℝ :=
  (psiB m g o - lateFunctional P r g * psiA m r o) /
    (∫ o', (r true (covariate o') - r false (covariate o')) ∂P)

/-- Definitional equality for `nonparamInfluenceFn`. -/
theorem nonparamInfluenceFn_def (P : Measure (Obs 𝒳)) (m r g : Bool → 𝒳 → ℝ) (o : Obs 𝒳) :
    nonparamInfluenceFn P m r g o =
      (psiB m g o - lateFunctional P r g * psiA m r o) /
        (∫ o', (r true (covariate o') - r false (covariate o')) ∂P) := by rfl

end InfluenceFunctionDefs

/-! ### Unbiasedness Identities and Causal LATE Identification -/

section InfluenceFunctionIdentities

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private theorem measurable_covariate : Measurable (covariate (𝒳 := 𝒳)) :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

private theorem measurable_instrument_obs : Measurable (instrument (𝒳 := 𝒳)) :=
  Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    (MeasurableSet.singleton true)) measurable_const measurable_const

private theorem measurable_treatment_obs : Measurable (treatment (𝒳 := 𝒳)) :=
  Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true))
    measurable_const measurable_const

private theorem measurable_instrumentSign_obs : Measurable (instrumentSign (𝒳 := 𝒳)) :=
  Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    (MeasurableSet.singleton true)) measurable_const measurable_const

private theorem measurable_nuis_inst {f : Bool → 𝒳 → ℝ} (hf : ∀ z, Measurable (f z)) :
    Measurable (fun o : Obs 𝒳 ↦ f o.2.2.1 (covariate o)) := by
  have h : (fun o : Obs 𝒳 ↦ f o.2.2.1 (covariate o)) =
      fun o ↦ if o.2.2.1 then f true (covariate o) else f false (covariate o) := by
    ext ⟨y, a, z, x⟩; cases z <;> rfl
  rw [h]
  exact Measurable.ite ((measurable_fst.comp (measurable_snd.comp measurable_snd))
    (MeasurableSet.singleton true)) ((hf true).comp measurable_covariate)
    ((hf false).comp measurable_covariate)

private theorem stronglyMeasurable_covarInstSigma_nuis {f : Bool → 𝒳 → ℝ}
    (hf : ∀ z, Measurable (f z)) :
    StronglyMeasurable[covarInstSigma 𝒳] (fun o : Obs 𝒳 ↦ f o.2.2.1 (covariate o)) := by
  let h : Bool × 𝒳 → ℝ := fun p ↦ if p.1 then f true p.2 else f false p.2
  have hh : Measurable h := Measurable.ite (measurable_fst (MeasurableSet.singleton true))
    ((hf true).comp measurable_snd) ((hf false).comp measurable_snd)
  have heq : (fun o : Obs 𝒳 ↦ f o.2.2.1 (covariate o)) =
      h ∘ (fun o : Obs 𝒳 ↦ (o.2.2.1, o.2.2.2)) := by
    ext ⟨y, a, z, x⟩; cases z <;> rfl
  rw [heq]
  exact (hh.comp (comap_measurable _)).stronglyMeasurable

/-- Under `IsTrueNuisance P m r g`, almost-sure overlap `c_m ≤ m z (covariate ·)`, and
integrability of `Y` and `g z (covariate ·)`, the augmentation term of `psiB` has zero expectation
and `∫ o, psiB m g o ∂P = ∫ o, (g true (covariate o) - g false (covariate o)) ∂P`. -/
theorem integral_psiB_true_eq {P : Measure (Obs 𝒳)} [IsProbabilityMeasure P]
    {m r g : Bool → 𝒳 → ℝ} {c_m : ℝ} (hnuis : IsTrueNuisance P m r g)
    (hc_pos : 0 < c_m) (hm_pos : ∀ z, ∀ᵐ o ∂P, c_m ≤ m z (covariate o))
    (hY : Integrable outcome P)
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g z (covariate o)) P) :
    ∫ o, psiB m g o ∂P = ∫ o, (g true (covariate o) - g false (covariate o)) ∂P := by
  classical
  rcases hnuis with ⟨hm_meas, _, hg_meas, _, _, _, hg_ce⟩
  let w : Obs 𝒳 → ℝ := fun o ↦ instrumentSign o / m o.2.2.1 (covariate o)
  have hw_meas : Measurable w := measurable_instrumentSign_obs.div (measurable_nuis_inst hm_meas)
  have hw_sm : StronglyMeasurable[covarInstSigma 𝒳] w := by
    let h : Bool × 𝒳 → ℝ := fun p ↦
      (if p.1 ∈ ({true} : Set Bool) then (1 : ℝ) else -1) /
        (if p.1 ∈ ({true} : Set Bool) then m true p.2 else m false p.2)
    have hh : Measurable h :=
      (Measurable.ite (measurable_fst (MeasurableSet.singleton true))
        measurable_const measurable_const).div
        (Measurable.ite (measurable_fst (MeasurableSet.singleton true))
          ((hm_meas true).comp measurable_snd) ((hm_meas false).comp measurable_snd))
    have heq : w = h ∘ (fun o : Obs 𝒳 ↦ (o.2.2.1, o.2.2.2)) := by
      ext ⟨y, a, z, x⟩; cases z <;> simp [w, h]
    rw [heq]; exact (hh.comp (comap_measurable _)).stronglyMeasurable
  have hw_bd : ∀ᵐ o ∂P, ‖w o‖ ≤ c_m⁻¹ := by
    filter_upwards [hm_pos true, hm_pos false] with o h1 h0
    have hm_ge : c_m ≤ m o.2.2.1 (covariate o) := by
      cases o.2.2.1 with | false => exact h0 | true => exact h1
    dsimp [w]
    rw [abs_div, abs_of_pos (hc_pos.trans_le hm_ge), ← one_div]
    have h1' : |instrumentSign o| = 1 := by
      rcases o with ⟨y, a, z, x⟩; cases z <;> simp
    rw [h1']
    exact div_le_div₀ zero_le_one le_rfl hc_pos hm_ge
  have hg_obs_int : Integrable (fun o : Obs 𝒳 ↦ g o.2.2.1 (covariate o)) P := by
    let s : Set (Obs 𝒳) := (fun o : Obs 𝒳 ↦ o.2.2.1) ⁻¹' {true}
    have hs : MeasurableSet s :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd)) (MeasurableSet.singleton true)
    have heq : (fun o : Obs 𝒳 ↦ g o.2.2.1 (covariate o)) =
        s.piecewise (fun o ↦ g true (covariate o)) (fun o ↦ g false (covariate o)) := by
      ext ⟨y, a, z, x⟩; cases z <;> simp [s, Set.piecewise]
    rw [heq]
    exact Integrable.piecewise hs.nullMeasurableSet (hg_int true).integrableOn
      (hg_int false).integrableOn
  have hdiff_int : Integrable (fun o : Obs 𝒳 ↦ outcome o - g o.2.2.1 (covariate o)) P :=
    hY.sub hg_obs_int
  have hprod_int : Integrable (w * (fun o : Obs 𝒳 ↦ outcome o - g o.2.2.1 (covariate o))) P :=
    hdiff_int.bdd_mul hw_meas.aestronglyMeasurable hw_bd
  have haug_zero : ∫ o, w o * (outcome o - g o.2.2.1 (covariate o)) ∂P = 0 := by
    rw [← integral_condExp covarInstSigma_le]
    refine integral_eq_zero_of_ae ?_
    have hpull := condExp_mul_of_stronglyMeasurable_left hw_sm hprod_int hdiff_int
    have hce_diff : P[fun o : Obs 𝒳 ↦ outcome o - g o.2.2.1 (covariate o) | covarInstSigma 𝒳] =ᵐ[P]
        0 := by
      have hsub := condExp_sub hY hg_obs_int (covarInstSigma 𝒳)
      have hself := condExp_of_stronglyMeasurable covarInstSigma_le
        (stronglyMeasurable_covarInstSigma_nuis hg_meas) hg_obs_int
      filter_upwards [hsub, hg_ce] with o ho1 ho2
      change P[outcome - fun o ↦ g o.2.2.1 (covariate o) | covarInstSigma 𝒳] o = 0
      rw [ho1]
      dsimp only [Pi.sub_apply, Pi.zero_apply]
      rw [ho2, hself, sub_self]
    filter_upwards [hpull, hce_diff] with o ho1 ho2
    change P[w * (fun o : Obs 𝒳 ↦ outcome o - g o.2.2.1 (covariate o)) | covarInstSigma 𝒳] o = 0
    rw [ho1]
    dsimp only [Pi.mul_apply, Pi.zero_apply] at ho2 ⊢
    rw [ho2, mul_zero]
  have hsplit : psiB m g = fun o ↦
      w o * (outcome o - g o.2.2.1 (covariate o)) +
        (g true (covariate o) - g false (covariate o)) := by
    ext o; dsimp [psiB, w]; ring
  rw [hsplit]
  dsimp only
  rw [integral_add
    (f := fun o ↦ w o * (outcome o - g o.2.2.1 (covariate o)))
    (g := fun o ↦ g true (covariate o) - g false (covariate o))
    hprod_int ((hg_int true).sub (hg_int false))]
  exact (congrArg₂ (· + ·) haug_zero rfl).trans (zero_add _)

/-- Under `IsTrueNuisance P m r g`, almost-sure overlap `c_m ≤ m z (covariate ·)`, and
integrability of `r z (covariate ·)`, the augmentation term of `psiA` has zero expectation and
`∫ o, psiA m r o ∂P = ∫ o, (r true (covariate o) - r false (covariate o)) ∂P`. -/
theorem integral_psiA_true_eq {P : Measure (Obs 𝒳)} [IsProbabilityMeasure P]
    {m r g : Bool → 𝒳 → ℝ} {c_m : ℝ} (hnuis : IsTrueNuisance P m r g)
    (hc_pos : 0 < c_m) (hm_pos : ∀ z, ∀ᵐ o ∂P, c_m ≤ m z (covariate o))
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r z (covariate o)) P) :
    ∫ o, psiA m r o ∂P = ∫ o, (r true (covariate o) - r false (covariate o)) ∂P := by
  classical
  rcases hnuis with ⟨hm_meas, hr_meas, _, _, _, hr_ce, _⟩
  let w : Obs 𝒳 → ℝ := fun o ↦ instrumentSign o / m o.2.2.1 (covariate o)
  have hw_meas : Measurable w := measurable_instrumentSign_obs.div (measurable_nuis_inst hm_meas)
  have hw_sm : StronglyMeasurable[covarInstSigma 𝒳] w := by
    let h : Bool × 𝒳 → ℝ := fun p ↦
      (if p.1 ∈ ({true} : Set Bool) then (1 : ℝ) else -1) /
        (if p.1 ∈ ({true} : Set Bool) then m true p.2 else m false p.2)
    have hh : Measurable h :=
      (Measurable.ite (measurable_fst (MeasurableSet.singleton true))
        measurable_const measurable_const).div
        (Measurable.ite (measurable_fst (MeasurableSet.singleton true))
          ((hm_meas true).comp measurable_snd) ((hm_meas false).comp measurable_snd))
    have heq : w = h ∘ (fun o : Obs 𝒳 ↦ (o.2.2.1, o.2.2.2)) := by
      ext ⟨y, a, z, x⟩; cases z <;> simp [w, h]
    rw [heq]; exact (hh.comp (comap_measurable _)).stronglyMeasurable
  have hw_bd : ∀ᵐ o ∂P, ‖w o‖ ≤ c_m⁻¹ := by
    filter_upwards [hm_pos true, hm_pos false] with o h1 h0
    have hm_ge : c_m ≤ m o.2.2.1 (covariate o) := by
      cases o.2.2.1 with | false => exact h0 | true => exact h1
    dsimp [w]
    rw [abs_div, abs_of_pos (hc_pos.trans_le hm_ge), ← one_div]
    have h1' : |instrumentSign o| = 1 := by
      rcases o with ⟨y, a, z, x⟩; cases z <;> simp
    rw [h1']
    exact div_le_div₀ zero_le_one le_rfl hc_pos hm_ge
  have hA_int : Integrable (treatment (𝒳 := 𝒳)) P :=
    (integrable_const (1 : ℝ)).mono' measurable_treatment_obs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun o ↦ by
        rcases o with ⟨y, a, z, x⟩; cases a <;> simp)
  have hr_obs_int : Integrable (fun o : Obs 𝒳 ↦ r o.2.2.1 (covariate o)) P := by
    let s : Set (Obs 𝒳) := (fun o : Obs 𝒳 ↦ o.2.2.1) ⁻¹' {true}
    have hs : MeasurableSet s :=
      (measurable_fst.comp (measurable_snd.comp measurable_snd)) (MeasurableSet.singleton true)
    have heq : (fun o : Obs 𝒳 ↦ r o.2.2.1 (covariate o)) =
        s.piecewise (fun o ↦ r true (covariate o)) (fun o ↦ r false (covariate o)) := by
      ext ⟨y, a, z, x⟩; cases z <;> simp [s, Set.piecewise]
    rw [heq]
    exact Integrable.piecewise hs.nullMeasurableSet (hr_int true).integrableOn
      (hr_int false).integrableOn
  have hdiff_int : Integrable (fun o : Obs 𝒳 ↦ treatment o - r o.2.2.1 (covariate o)) P :=
    hA_int.sub hr_obs_int
  have hprod_int : Integrable (w * (fun o : Obs 𝒳 ↦ treatment o - r o.2.2.1 (covariate o))) P :=
    hdiff_int.bdd_mul hw_meas.aestronglyMeasurable hw_bd
  have haug_zero : ∫ o, w o * (treatment o - r o.2.2.1 (covariate o)) ∂P = 0 := by
    rw [← integral_condExp covarInstSigma_le]
    refine integral_eq_zero_of_ae ?_
    have hpull := condExp_mul_of_stronglyMeasurable_left hw_sm hprod_int hdiff_int
    have hce_diff :
        P[fun o : Obs 𝒳 ↦ treatment o - r o.2.2.1 (covariate o) | covarInstSigma 𝒳] =ᵐ[P] 0 := by
      have hsub := condExp_sub hA_int hr_obs_int (covarInstSigma 𝒳)
      have hself := condExp_of_stronglyMeasurable covarInstSigma_le
        (stronglyMeasurable_covarInstSigma_nuis hr_meas) hr_obs_int
      filter_upwards [hsub, hr_ce] with o ho1 ho2
      change P[treatment - fun o ↦ r o.2.2.1 (covariate o) | covarInstSigma 𝒳] o = 0
      rw [ho1]
      dsimp only [Pi.sub_apply, Pi.zero_apply]
      rw [ho2, hself, sub_self]
    filter_upwards [hpull, hce_diff] with o ho1 ho2
    change P[w * (fun o : Obs 𝒳 ↦ treatment o - r o.2.2.1 (covariate o)) | covarInstSigma 𝒳] o = 0
    rw [ho1]
    dsimp only [Pi.mul_apply, Pi.zero_apply] at ho2 ⊢
    rw [ho2, mul_zero]
  have hsplit : psiA m r = fun o ↦
      w o * (treatment o - r o.2.2.1 (covariate o)) +
        (r true (covariate o) - r false (covariate o)) := by
    ext o; dsimp [psiA, w]; ring
  rw [hsplit]
  dsimp only
  rw [integral_add
    (f := fun o ↦ w o * (treatment o - r o.2.2.1 (covariate o)))
    (g := fun o ↦ r true (covariate o) - r false (covariate o))
    hprod_int ((hr_int true).sub (hr_int false))]
  exact (congrArg₂ (· + ·) haug_zero rfl).trans (zero_add _)

/-- Representation $\varphi(P) = \frac{E_P\{\psi_{b,\eta_P}\}}{E_P\{\psi_{a,\eta_P}\}}$
(Equation on line 105). -/
theorem lateFunctional_eq_div_integral_psi {P : Measure (Obs 𝒳)} [IsProbabilityMeasure P]
    {m r g : Bool → 𝒳 → ℝ} {c_m : ℝ} (hnuis : IsTrueNuisance P m r g)
    (hc_pos : 0 < c_m) (hm_pos : ∀ z, ∀ᵐ o ∂P, c_m ≤ m z (covariate o))
    (hY : Integrable outcome P)
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g z (covariate o)) P)
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r z (covariate o)) P) :
    lateFunctional P r g = (∫ o, psiB m g o ∂P) / (∫ o, psiA m r o ∂P) := by
  rw [lateFunctional_def, integral_psiB_true_eq hnuis hc_pos hm_pos hY hg_int,
    integral_psiA_true_eq hnuis hc_pos hm_pos hr_int]

/-- Mean-zero property $E_P[\varphi^1_P(O)] = 0$ of the nonparametric influence function. -/
theorem integral_nonparamInfluenceFn_eq_zero {P : Measure (Obs 𝒳)} [IsProbabilityMeasure P]
    {m r g : Bool → 𝒳 → ℝ} {c_m : ℝ} (hnuis : IsTrueNuisance P m r g)
    (hc_pos : 0 < c_m) (hm_pos : ∀ z, ∀ᵐ o ∂P, c_m ≤ m z (covariate o))
    (hY : Integrable outcome P)
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g z (covariate o)) P)
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r z (covariate o)) P)
    (hpsiB_int : Integrable (psiB m g) P) (hpsiA_int : Integrable (psiA m r) P)
    (hden : ∫ o, (r true (covariate o) - r false (covariate o)) ∂P ≠ 0) :
    ∫ o, nonparamInfluenceFn P m r g o ∂P = 0 := by
  simp only [nonparamInfluenceFn_def, integral_div]
  rw [integral_sub hpsiB_int (hpsiA_int.const_mul _), integral_const_mul,
    lateFunctional_eq_div_integral_psi hnuis hc_pos hm_pos hY hg_int hr_int,
    integral_psiA_true_eq hnuis hc_pos hm_pos hr_int, div_mul_cancel₀ _ hden, sub_self, zero_div]

end InfluenceFunctionIdentities

section LateIdentification

private lemma condExp_indicator_instrument_eq {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [m𝒳 : MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Z : Ω → Bool} (hZ : Measurable Z)
    {O : Ω → Obs 𝒳} (hO : Measurable O)
    (hOZ : ∀ ω, (O ω).2.2.1 = Z ω) (hOX : ∀ ω, covariate (O ω) = X ω)
    {P : Measure (Obs 𝒳)} (hP : P = μ.map O)
    {m : Bool → 𝒳 → ℝ} (hm_meas : ∀ z, Measurable (m z))
    (hm_sum : ∀ x, m true x + m false x = 1) (hm_pos : ∀ z, ∀ᵐ ω ∂μ, 0 < m z (X ω))
    (hm_ce : P[instrument | covarSigma 𝒳] =ᵐ[P] fun o ↦ m true (covariate o)) (z : Bool) :
    μ[(Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] =ᵐ[μ] fun ω ↦ m z (X ω) := by
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [hP, Measure.map_apply hO MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hm_le : ∀ z', ∀ᵐ ω ∂μ, m z' (X ω) ≤ 1 := by
    intro z'
    filter_upwards [hm_pos true, hm_pos false] with ω h1 h0
    cases z'
    · linarith [hm_sum (X ω)]
    · linarith [hm_sum (X ω)]
  have hm_int : ∀ z', Integrable (fun ω ↦ m z' (X ω)) μ := by
    intro z'
    refine (integrable_const (1 : ℝ)).mono' ((hm_meas z').comp hX).aestronglyMeasurable ?_
    filter_upwards [hm_pos z', hm_le z'] with ω hp hl
    rw [Real.norm_eq_abs, abs_of_pos hp]
    exact hl
  have h_true : ∀ S : Set 𝒳, MeasurableSet S →
      ∫ ω in X ⁻¹' S, m true (X ω) ∂μ =
        ∫ ω in X ⁻¹' S, (Z ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    intro S hS
    have hinst_int : Integrable (instrument (𝒳 := 𝒳)) P :=
      (integrable_const (1 : ℝ)).mono' measurable_instrument_obs.aestronglyMeasurable
        (Filter.Eventually.of_forall fun o ↦ by rcases o with ⟨y, a, z', x⟩; cases z' <;> simp)
    have hS_cov : MeasurableSet[covarSigma 𝒳] (covariate ⁻¹' S) := ⟨S, hS, rfl⟩
    have h_ce_set :
        ∫ o in covariate ⁻¹' S, instrument o ∂P =
          ∫ o in covariate ⁻¹' S, m true (covariate o) ∂P := by
      rw [← setIntegral_condExp covarSigma_le hinst_int hS_cov]
      exact setIntegral_congr_ae (covarSigma_le _ hS_cov) (hm_ce.mono fun o ho _ ↦ ho)
    change ∫ o in covariate ⁻¹' S, instrument o ∂P =
      ∫ o in covariate ⁻¹' S, (m true ∘ covariate) o ∂P at h_ce_set
    rw [hP, setIntegral_map (measurable_covariate hS) measurable_instrument_obs.aestronglyMeasurable
        hO.aemeasurable,
      setIntegral_map (measurable_covariate hS)
        ((hm_meas true).comp measurable_covariate).aestronglyMeasurable hO.aemeasurable] at h_ce_set
    have hpre : O ⁻¹' (covariate ⁻¹' S) = X ⁻¹' S := by
      ext ω; simp [hOX]
    have hL : (fun ω ↦ instrument (O ω)) = (Z ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; cases hZω : Z ω <;> simp [instrument, hOZ ω, hZω]
    have hR : (fun ω ↦ (m true ∘ covariate) (O ω)) = fun ω ↦ m true (X ω) := by
      ext ω; simp [hOX]
    rw [hpre, hL, hR] at h_ce_set
    exact h_ce_set.symm
  refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le
    ((integrable_const (1 : ℝ)).indicator (hZ (MeasurableSet.singleton z)))
    (fun _ _ _ ↦ (hm_int z).integrableOn) ?_
    ((hm_meas z).comp (comap_measurable X)).stronglyMeasurable.aestronglyMeasurable).symm
  rintro _ ⟨S, hS, rfl⟩ _
  cases z
  · have hm_f : (fun ω ↦ m false (X ω)) = fun ω ↦ (1 : ℝ) - m true (X ω) := by
      ext ω; linarith [hm_sum (X ω)]
    have hZ_f : (Z ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ (1 : ℝ) - (Z ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω; cases hZω : Z ω <;> simp [hZω]
    rw [hm_f, hZ_f, integral_sub integrableOn_const (hm_int true).integrableOn,
      integral_sub integrableOn_const
        ((integrable_const (1 : ℝ)).indicator (hZ (MeasurableSet.singleton true))).integrableOn,
      h_true S hS]
  · exact h_true S hS

private lemma setIntegral_indicator_mul_eq_of_condIndepFun {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [m𝒳 : MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Z : Ω → Bool} (hZ : Measurable Z)
    {m : Bool → 𝒳 → ℝ} (hm_meas : ∀ z, Measurable (m z))
    (hm_pos : ∀ z, ∀ᵐ ω ∂μ, 0 < m z (X ω)) (hm_le : ∀ z, ∀ᵐ ω ∂μ, m z (X ω) ≤ 1)
    (hm_ind_ce : ∀ z,
      μ[(Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] =ᵐ[μ] fun ω ↦ m z (X ω))
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f μ)
    (hZf : CondIndepFun (m𝒳.comap X) hX.comap_le Z f μ)
    (z : Bool) {S : Set 𝒳} (hS : MeasurableSet S) :
    ∫ ω in X ⁻¹' S, (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω * f ω ∂μ =
      ∫ ω in X ⁻¹' S, m z (X ω) * f ω ∂μ := by
  let Iz : Ω → ℝ := (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ))
  have hm_sm : StronglyMeasurable[m𝒳.comap X] (fun ω ↦ m z (X ω)) :=
    ((hm_meas z).comp (comap_measurable X)).stronglyMeasurable
  have hm_bd : ∀ᵐ ω ∂μ, ‖m z (X ω)‖ ≤ 1 := by
    filter_upwards [hm_pos z, hm_le z] with ω hp hl
    rw [Real.norm_eq_abs, abs_of_pos hp]
    exact hl
  have hIz_bd : ∀ᵐ ω ∂μ, ‖Iz ω‖ ≤ 1 := Filter.Eventually.of_forall fun ω ↦ by
    by_cases h : ω ∈ Z ⁻¹' {z} <;> simp [Iz, h]
  have h_ind : ∀ T : Set ℝ, MeasurableSet T →
      ∫ ω in X ⁻¹' S, Iz ω * (f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ =
        ∫ ω in X ⁻¹' S, m z (X ω) * (f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
    intro T hT
    have hmul : (fun ω ↦ Iz ω * (f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω) =
        (Z ⁻¹' {z} ∩ f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases h1 : ω ∈ Z ⁻¹' {z} <;> by_cases h2 : ω ∈ f ⁻¹' T <;> simp [Iz, h1, h2]
    have h1_int : Integrable ((Z ⁻¹' {z} ∩ f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator ((hZ (MeasurableSet.singleton z)).inter (hf_meas hT))
    have hfT_int : Integrable ((f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (hf_meas hT)
    have hmfT_int :
        Integrable (fun ω ↦ m z (X ω) * (f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
      hfT_int.bdd_mul (hm_sm.mono hX.comap_le).aestronglyMeasurable hm_bd
    have hS_comap : MeasurableSet[m𝒳.comap X] (X ⁻¹' S) := ⟨S, hS, rfl⟩
    rw [show (∫ ω in X ⁻¹' S, Iz ω * (f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) =
        ∫ ω in X ⁻¹' S, (Z ⁻¹' {z} ∩ f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ by rw [hmul]]
    rw [← setIntegral_condExp hX.comap_le h1_int hS_comap,
      ← setIntegral_condExp hX.comap_le hmfT_int hS_comap]
    have hci := (condIndepFun_iff_condExp_inter_preimage_eq_mul hZ hf_meas).mp
      hZf {z} T (MeasurableSet.singleton z) hT
    have hpull := condExp_mul_of_stronglyMeasurable_left hm_sm hmfT_int hfT_int
    refine setIntegral_congr_ae (hX hS) ?_
    filter_upwards [hci, hm_ind_ce z, hpull] with ω hω1 hω2 hω3 _
    change μ[(Z ⁻¹' {z} ∩ f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] ω =
      μ[(fun ω' ↦ m z (X ω')) * (f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] ω
    rw [hω1, hω3]
    dsimp only [Pi.mul_apply]
    rw [hω2]
  have h_sf_int : ∀ (w : Ω → ℝ), Measurable w → (∀ᵐ ω ∂μ, ‖w ω‖ ≤ 1) → ∀ (φ : SimpleFunc ℝ ℝ),
      IntegrableOn (fun ω ↦ w ω * φ (f ω)) (X ⁻¹' S) μ := by
    intro w hw_meas hw_bd φ
    obtain ⟨C, hC⟩ := φ.exists_forall_norm_le
    refine ((integrable_const C).mono'
      (hw_meas.mul (φ.comp f hf_meas).measurable).aestronglyMeasurable ?_).integrableOn
    filter_upwards [hw_bd] with ω hω
    dsimp only [Pi.mul_apply, SimpleFunc.coe_comp, Function.comp_apply]
    rw [norm_mul]
    calc ‖w ω‖ * ‖φ (f ω)‖ ≤ 1 * C := mul_le_mul hω (hC (f ω)) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hIz_meas : Measurable Iz := measurable_const.indicator (hZ (MeasurableSet.singleton z))
  have hm_meas' : Measurable (fun ω ↦ m z (X ω)) := (hm_meas z).comp hX
  have h_simple : ∀ φ : SimpleFunc ℝ ℝ,
      ∫ ω in X ⁻¹' S, Iz ω * φ (f ω) ∂μ = ∫ ω in X ⁻¹' S, m z (X ω) * φ (f ω) ∂μ := by
    intro φ
    induction φ using SimpleFunc.induction with
    | @const c T hT =>
      have hL : (fun ω ↦ Iz ω *
          (SimpleFunc.piecewise T hT (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) (f ω)) =
          fun ω ↦ c * (Iz ω * (f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω) := by
        ext ω
        by_cases h : f ω ∈ T <;> simp [SimpleFunc.piecewise, h]; ring
      have hR : (fun ω ↦ m z (X ω) *
          (SimpleFunc.piecewise T hT (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0)) (f ω)) =
          fun ω ↦ c * (m z (X ω) * (f ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω) := by
        ext ω
        by_cases h : f ω ∈ T <;> simp [SimpleFunc.piecewise, h]; ring
      rw [hL, hR, integral_const_mul, integral_const_mul, h_ind T hT]
    | @add φ₁ φ₂ _ h₁ h₂ =>
      have hL_add : (fun ω ↦ Iz ω * (φ₁ + φ₂) (f ω)) =
          fun ω ↦ Iz ω * φ₁ (f ω) + Iz ω * φ₂ (f ω) := by
        ext ω; simp [mul_add]
      have hR_add : (fun ω ↦ m z (X ω) * (φ₁ + φ₂) (f ω)) =
          fun ω ↦ m z (X ω) * φ₁ (f ω) + m z (X ω) * φ₂ (f ω) := by
        ext ω; simp [mul_add]
      rw [hL_add, hR_add,
        integral_add (h_sf_int Iz hIz_meas hIz_bd φ₁) (h_sf_int Iz hIz_meas hIz_bd φ₂),
        integral_add (h_sf_int _ hm_meas' hm_bd φ₁) (h_sf_int _ hm_meas' hm_bd φ₂),
        h₁, h₂]
  let φ : ℕ → SimpleFunc ℝ ℝ := SimpleFunc.approxOn id measurable_id Set.univ 0 (Set.mem_univ 0)
  have h_dom : ∀ (w : Ω → ℝ), Measurable w → (∀ᵐ ω ∂μ, ‖w ω‖ ≤ 1) →
      Tendsto (fun n ↦ ∫ ω in X ⁻¹' S, w ω * φ n (f ω) ∂μ) atTop
        (𝓝 (∫ ω in X ⁻¹' S, w ω * f ω ∂μ)) := by
    intro w hw_meas hw_bd
    have h_ae : ∀ᵐ ω ∂μ.restrict (X ⁻¹' S), ‖w ω‖ ≤ 1 := ae_restrict_of_ae hw_bd
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * ‖f ω‖)
      (fun n ↦ (hw_meas.mul ((φ n).comp f hf_meas).measurable).aestronglyMeasurable)
      (hf_int.norm.const_mul 2).integrableOn
      (fun n ↦ by
        filter_upwards [h_ae] with ω hω
        have happrox : ‖φ n (f ω)‖ ≤ ‖f ω‖ + ‖f ω‖ :=
          SimpleFunc.norm_approxOn_zero_le hf_meas (Set.mem_univ (0 : ℝ)) ω n
        rw [norm_mul]
        calc ‖w ω‖ * ‖φ n (f ω)‖
            ≤ 1 * (‖f ω‖ + ‖f ω‖) := mul_le_mul hω happrox (norm_nonneg _) zero_le_one
          _ = 2 * ‖f ω‖ := by ring)
      (Filter.Eventually.of_forall fun ω ↦
        (SimpleFunc.tendsto_approxOn measurable_id (Set.mem_univ (0 : ℝ))
          (x := f ω) (by simp)).const_mul (w ω))
  exact tendsto_nhds_unique ((h_dom Iz hIz_meas hIz_bd).congr fun n ↦ h_simple (φ n))
    (h_dom _ hm_meas' hm_bd)

private lemma integral_nuisance_eq_integral_potential {Ω 𝒳 : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [m𝒳 : MeasurableSpace 𝒳] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → 𝒳} (hX : Measurable X) {Z : Ω → Bool} (hZ : Measurable Z)
    {O : Ω → Obs 𝒳} (hO : Measurable O)
    (hOZ : ∀ ω, (O ω).2.2.1 = Z ω) (hOX : ∀ ω, covariate (O ω) = X ω)
    {P : Measure (Obs 𝒳)} (hP : P = μ.map O)
    {m : Bool → 𝒳 → ℝ} (hm_meas : ∀ z, Measurable (m z))
    (hm_pos : ∀ z, ∀ᵐ ω ∂μ, 0 < m z (X ω)) (hm_le : ∀ z, ∀ᵐ ω ∂μ, m z (X ω) ≤ 1)
    (hm_ind_ce : ∀ z,
      μ[(Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] =ᵐ[μ] fun ω ↦ m z (X ω))
    {h_obs : Obs 𝒳 → ℝ} (hh_obs_meas : Measurable h_obs)
    {U_obs : Ω → ℝ} (hU_obs_int : Integrable U_obs μ) (h_obs_O : ∀ ω, h_obs (O ω) = U_obs ω)
    {U_pot : Bool → Ω → ℝ} (hU_pot_meas : ∀ z, Measurable (U_pot z))
    (hU_pot_int : ∀ z, Integrable (U_pot z) μ)
    (hZU : ∀ z, CondIndepFun (m𝒳.comap X) hX.comap_le Z (U_pot z) μ)
    (h_cons : ∀ z ω, Z ω = z → U_obs ω = U_pot z ω)
    {η : Bool → 𝒳 → ℝ} (hη_meas : ∀ z, Measurable (η z))
    (hη_P_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ η z (covariate o)) P)
    (hη_ce : P[h_obs | covarInstSigma 𝒳] =ᵐ[P] fun o ↦ η o.2.2.1 (covariate o))
    (z : Bool) :
    ∫ o, η z (covariate o) ∂P = ∫ ω, U_pot z ω ∂μ := by
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [hP, Measure.map_apply hO MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hh_obs_O : h_obs ∘ O = U_obs := funext h_obs_O
  have hh_obs_int : Integrable h_obs P := by
    rw [hP]
    exact (integrable_map_measure hh_obs_meas.aestronglyMeasurable hO.aemeasurable).mpr
      (hh_obs_O ▸ hU_obs_int)
  have hη_comp : (fun o : Obs 𝒳 ↦ η z (covariate o)) ∘ O = fun ω ↦ η z (X ω) := by
    ext ω; simp [hOX]
  have hη_int : Integrable (fun ω ↦ η z (X ω)) μ := by
    rw [← hη_comp]
    refine (integrable_map_measure
      ((hη_meas z).comp measurable_covariate).aestronglyMeasurable hO.aemeasurable).mp ?_
    rw [← hP]
    exact hη_P_int z
  have hm_sm : StronglyMeasurable[m𝒳.comap X] (fun ω ↦ m z (X ω)) :=
    ((hm_meas z).comp (comap_measurable X)).stronglyMeasurable
  have hm_bd : ∀ᵐ ω ∂μ, ‖m z (X ω)‖ ≤ 1 := by
    filter_upwards [hm_pos z, hm_le z] with ω hp hl
    rw [Real.norm_eq_abs, abs_of_pos hp]
    exact hl
  have hmU_int : Integrable (fun ω ↦ m z (X ω) * U_pot z ω) μ :=
    (hU_pot_int z).bdd_mul (hm_sm.mono hX.comap_le).aestronglyMeasurable hm_bd
  have hmη_int : Integrable (fun ω ↦ m z (X ω) * η z (X ω)) μ :=
    hη_int.bdd_mul (hm_sm.mono hX.comap_le).aestronglyMeasurable hm_bd
  have hmη_sm : StronglyMeasurable[m𝒳.comap X] (fun ω ↦ m z (X ω) * η z (X ω)) :=
    (((hm_meas z).mul (hη_meas z)).comp (comap_measurable X)).stronglyMeasurable
  have hce_prod :
      μ[fun ω ↦ m z (X ω) * U_pot z ω | m𝒳.comap X] =ᵐ[μ] fun ω ↦ m z (X ω) * η z (X ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hmU_int
      (fun _ _ _ ↦ hmη_int.integrableOn) ?_ hmη_sm.aestronglyMeasurable).symm
    rintro _ ⟨S, hS, rfl⟩ _
    let B : Set (Obs 𝒳) := (fun o : Obs 𝒳 ↦ (o.2.2.1, o.2.2.2)) ⁻¹' ({z} ×ˢ S)
    have hB_ci : MeasurableSet[covarInstSigma 𝒳] B :=
      ⟨{z} ×ˢ S, (MeasurableSet.singleton z).prod hS, rfl⟩
    have hB_meas : MeasurableSet B := covarInstSigma_le _ hB_ci
    have h_ceB : ∫ o in B, h_obs o ∂P = ∫ o in B, η o.2.2.1 (covariate o) ∂P := by
      rw [← setIntegral_condExp covarInstSigma_le hh_obs_int hB_ci]
      exact setIntegral_congr_ae hB_meas (hη_ce.mono fun o ho _ ↦ ho)
    have h_ceB' : ∫ o in B, h_obs o ∂P = ∫ o in B, (η z ∘ covariate) o ∂P := by
      refine h_ceB.trans (setIntegral_congr_fun hB_meas fun o ho ↦ ?_)
      simp only [B, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff] at ho
      simp [ho.1]
    rw [hP, setIntegral_map hB_meas hh_obs_meas.aestronglyMeasurable hO.aemeasurable,
      setIntegral_map hB_meas ((hη_meas z).comp measurable_covariate).aestronglyMeasurable
        hO.aemeasurable] at h_ceB'
    have hpreB : O ⁻¹' B = Z ⁻¹' {z} ∩ X ⁻¹' S := by
      ext ω
      simp only [B, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_inter_iff]
      rw [hOZ ω, ← hOX ω, covariate]
    have hobs_eq : (fun ω ↦ h_obs (O ω)) = U_obs := funext h_obs_O
    have hη_eq : (fun ω ↦ (η z ∘ covariate) (O ω)) = fun ω ↦ η z (X ω) := by
      ext ω; simp [hOX]
    rw [hpreB, hobs_eq, hη_eq] at h_ceB'
    have hU_congr :
        ∫ ω in Z ⁻¹' {z} ∩ X ⁻¹' S, U_obs ω ∂μ = ∫ ω in Z ⁻¹' {z} ∩ X ⁻¹' S, U_pot z ω ∂μ := by
      refine setIntegral_congr_fun ((hZ (MeasurableSet.singleton z)).inter (hX hS))
        fun ω hω ↦ h_cons z ω ?_
      exact hω.1
    have h_ind_rewrite : ∀ φ : Ω → ℝ,
        ∫ ω in Z ⁻¹' {z} ∩ X ⁻¹' S, φ ω ∂μ =
          ∫ ω in X ⁻¹' S, (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω * φ ω ∂μ := by
      intro φ
      rw [Set.inter_comm, ← setIntegral_indicator (hZ (MeasurableSet.singleton z))]
      refine setIntegral_congr_fun (hX hS) fun ω _ ↦ ?_
      by_cases h : ω ∈ Z ⁻¹' {z} <;> simp [h]
    rw [hU_congr, h_ind_rewrite (U_pot z), h_ind_rewrite (fun ω ↦ η z (X ω))] at h_ceB'
    have hL_ci := setIntegral_indicator_mul_eq_of_condIndepFun hX hZ hm_meas hm_pos hm_le
      hm_ind_ce (hU_pot_meas z) (hU_pot_int z) (hZU z) z hS
    have hR_ci := setIntegral_indicator_mul_eq_of_condIndepFun hX hZ hm_meas hm_pos hm_le
      hm_ind_ce ((hη_meas z).comp hX) hη_int
      (condIndepFun_of_measurable_right hZ ((hη_meas z).comp (comap_measurable X))) z hS
    change (∫ ω in X ⁻¹' S, (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω * U_pot z ω ∂μ) =
      ∫ ω in X ⁻¹' S, (Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) ω * (η z ∘ X) ω ∂μ at h_ceB'
    rw [hL_ci, hR_ci] at h_ceB'
    exact h_ceB'.symm
  have hpull := condExp_mul_of_stronglyMeasurable_left hm_sm hmU_int (hU_pot_int z)
  have hae : (fun ω ↦ η z (X ω)) =ᵐ[μ] μ[U_pot z | m𝒳.comap X] := by
    filter_upwards [hce_prod, hpull, hm_pos z] with ω h1 h2 hpos
    exact mul_left_cancel₀ hpos.ne' (h1.symm.trans h2)
  have hint_eq : ∫ o, η z (covariate o) ∂P = ∫ ω, η z (X ω) ∂μ := by
    change ∫ o, (η z ∘ covariate) o ∂P = ∫ ω, η z (X ω) ∂μ
    rw [hP, integral_map hO.aemeasurable
      ((hη_meas z).comp measurable_covariate).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp [hOX])
  rw [hint_eq, integral_congr_ae hae, integral_condExp hX.comap_le]

/-- Covariate-conditional Imbens–Angrist LATE identification (`scoreconfidence.tex`, lines 80–82):
under potential-outcome exclusion `Y(z, a) = Y(a)`, covariate-conditional instrument independence
`CondIndepFun (m𝒳.comap X) hX.comap_le Z (fun ω ↦ (D false ω, D true ω, Y₀ ω, Y₁ ω)) μ`,
instrument monotonicity `IsMonotoneInstrument D μ`, positive complier measure
`μ (complierSet D) ≠ 0`, and almost-sure propensity overlap `0 < m true (covariate o) < 1`, the
population functional `lateFunctional P r g` equals `localAvgTreatmentEffect D Y₀ Y₁ μ`. -/
theorem lateFunctional_eq_localAvgTreatmentEffect {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒳 : Type*} [m𝒳 : MeasurableSpace 𝒳] {X : Ω → 𝒳} (hX : Measurable X)
    {Z : Ω → Bool} (hZ : Measurable Z) {D : Bool → Ω → Bool}
    (hD0 : Measurable (D false)) (hD1 : Measurable (D true))
    {Y₀ Y₁ : Ω → ℝ} (hY0_meas : Measurable Y₀) (hY1_meas : Measurable Y₁)
    (hY0_int : Integrable Y₀ μ) (hY1_int : Integrable Y₁ μ)
    {P : Measure (Obs 𝒳)} {m r g : Bool → 𝒳 → ℝ}
    (hP : P = μ.map (fun ω ↦ ((if D (Z ω) ω then Y₁ ω else Y₀ ω), D (Z ω) ω, Z ω, X ω)))
    (hnuis : IsTrueNuisance P m r g)
    (hm_pos : ∀ᵐ o ∂P, 0 < m true (covariate o) ∧ m true (covariate o) < 1)
    (hg_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ g z (covariate o)) P)
    (hr_int : ∀ z, Integrable (fun o : Obs 𝒳 ↦ r z (covariate o)) P)
    (hind : CondIndepFun (m𝒳.comap X) hX.comap_le Z
      (fun ω ↦ (D false ω, D true ω, Y₀ ω, Y₁ ω)) μ)
    (hmono : IsMonotoneInstrument D μ)
    (hcomp : μ (complierSet D) ≠ 0) :
    lateFunctional P r g = localAvgTreatmentEffect D Y₀ Y₁ μ := by
  classical
  rcases hnuis with ⟨hm_meas, hr_meas, hg_meas, hm_sum, hm_ce, hr_ce, hg_ce⟩
  let D_obs : Ω → Bool := fun ω ↦ D (Z ω) ω
  let Y_obs : Ω → ℝ := fun ω ↦ if D_obs ω then Y₁ ω else Y₀ ω
  let O : Ω → Obs 𝒳 := fun ω ↦ (Y_obs ω, D_obs ω, Z ω, X ω)
  have hDZ : Measurable D_obs := by
    have heq : D_obs = fun ω ↦ if Z ω then D true ω else D false ω := by
      ext ω; cases hZω : Z ω <;> simp [D_obs, hZω]
    rw [heq]
    exact Measurable.ite (hZ (MeasurableSet.singleton true)) hD1 hD0
  have hY_obs_meas : Measurable Y_obs :=
    Measurable.ite (hDZ (MeasurableSet.singleton true)) hY1_meas hY0_meas
  have hO : Measurable O := hY_obs_meas.prodMk (hDZ.prodMk (hZ.prodMk hX))
  have hm_pos_μ : ∀ᵐ ω ∂μ, 0 < m true (X ω) ∧ m true (X ω) < 1 := by
    have hset : MeasurableSet {o : Obs 𝒳 | 0 < m true (covariate o) ∧ m true (covariate o) < 1} :=
      (measurableSet_lt measurable_const ((hm_meas true).comp measurable_covariate)).inter
        (measurableSet_lt ((hm_meas true).comp measurable_covariate) measurable_const)
    have hmap : ∀ᵐ o ∂(μ.map O), 0 < m true (covariate o) ∧ m true (covariate o) < 1 :=
      hP ▸ hm_pos
    exact ((ae_map_iff hO.aemeasurable hset).mp hmap).mono fun ω hω ↦ by
      simpa [O, covariate] using hω
  have hm_pos' : ∀ z, ∀ᵐ ω ∂μ, 0 < m z (X ω) := fun z ↦ by
    filter_upwards [hm_pos_μ] with ω ⟨h0, h1⟩
    cases z
    · linarith [hm_sum (X ω)]
    · exact h0
  have hm_le : ∀ z, ∀ᵐ ω ∂μ, m z (X ω) ≤ 1 := fun z ↦ by
    filter_upwards [hm_pos_μ] with ω ⟨h0, h1⟩
    cases z
    · linarith [hm_sum (X ω)]
    · exact h1.le
  have hm_ind_ce : ∀ z,
      μ[(Z ⁻¹' {z}).indicator (fun _ ↦ (1 : ℝ)) | m𝒳.comap X] =ᵐ[μ] fun ω ↦ m z (X ω) :=
    condExp_indicator_instrument_eq hX hZ hO (fun _ ↦ rfl) (fun _ ↦ rfl) hP
      hm_meas hm_sum hm_pos' hm_ce
  have h_ite_int : ∀ (B : Ω → Bool), Measurable B →
      Integrable (fun ω ↦ if B ω then Y₁ ω else Y₀ ω) μ := by
    intro B hB
    have heq : (fun ω ↦ if B ω then Y₁ ω else Y₀ ω) =
        {ω | B ω = true}.indicator Y₁ + {ω | B ω = false}.indicator Y₀ := by
      ext ω; cases hBω : B ω <;> simp [hBω]
    rw [heq]
    exact (hY1_int.indicator (hB (MeasurableSet.singleton true))).add
      (hY0_int.indicator (hB (MeasurableSet.singleton false)))
  have hY_obs_int : Integrable Y_obs μ := h_ite_int D_obs hDZ
  let Y_pot : Bool → Ω → ℝ := fun z ω ↦ if D z ω then Y₁ ω else Y₀ ω
  have hY_pot_meas : ∀ z, Measurable (Y_pot z) := by
    intro z; cases z
    · exact Measurable.ite (hD0 (MeasurableSet.singleton true)) hY1_meas hY0_meas
    · exact Measurable.ite (hD1 (MeasurableSet.singleton true)) hY1_meas hY0_meas
  have hY_pot_int : ∀ z, Integrable (Y_pot z) μ := by
    intro z; cases z
    · exact h_ite_int (D false) hD0
    · exact h_ite_int (D true) hD1
  have hZY : ∀ z, CondIndepFun (m𝒳.comap X) hX.comap_le Z (Y_pot z) μ := by
    intro z
    let ψ : Bool × Bool × ℝ × ℝ → ℝ :=
      fun p ↦ if (if z then p.2.1 else p.1) then p.2.2.2 else p.2.2.1
    have hψ : Measurable ψ := by
      cases z
      · exact Measurable.ite (measurable_fst (MeasurableSet.singleton true))
          (measurable_snd.comp (measurable_snd.comp measurable_snd))
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
      · exact Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true))
          (measurable_snd.comp (measurable_snd.comp measurable_snd))
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hcompY : Y_pot z = ψ ∘ (fun ω ↦ (D false ω, D true ω, Y₀ ω, Y₁ ω)) := by
      ext ω; cases z <;> rfl
    rw [hcompY]
    exact hind.comp measurable_id hψ
  have hg_eq : ∀ z, ∫ o, g z (covariate o) ∂P = ∫ ω, Y_pot z ω ∂μ :=
    integral_nuisance_eq_integral_potential hX hZ hO (fun _ ↦ rfl) (fun _ ↦ rfl) hP
      hm_meas hm_pos' hm_le hm_ind_ce measurable_fst hY_obs_int (fun _ ↦ rfl)
      hY_pot_meas hY_pot_int hZY (fun z ω hz ↦ by simp [Y_obs, D_obs, Y_pot, hz])
      hg_meas hg_int hg_ce
  let A_obs : Ω → ℝ := fun ω ↦ if D_obs ω then 1 else 0
  have hA_obs_int : Integrable A_obs μ :=
    (integrable_const (1 : ℝ)).mono'
      (Measurable.ite (hDZ (MeasurableSet.singleton true)) measurable_const
        measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by cases hDω : D_obs ω <;> simp [A_obs, hDω])
  let A_pot : Bool → Ω → ℝ := fun z ω ↦ if D z ω then 1 else 0
  have hA_pot_meas : ∀ z, Measurable (A_pot z) := by
    intro z; cases z
    · exact Measurable.ite (hD0 (MeasurableSet.singleton true)) measurable_const measurable_const
    · exact Measurable.ite (hD1 (MeasurableSet.singleton true)) measurable_const measurable_const
  have hA_pot_int : ∀ z, Integrable (A_pot z) μ := fun z ↦
    (integrable_const (1 : ℝ)).mono' (hA_pot_meas z).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by cases hDz : D z ω <;> simp [A_pot, hDz])
  have hZA : ∀ z, CondIndepFun (m𝒳.comap X) hX.comap_le Z (A_pot z) μ := by
    intro z
    let ψ : Bool × Bool × ℝ × ℝ → ℝ := fun p ↦ if (if z then p.2.1 else p.1) then 1 else 0
    have hψ : Measurable ψ := by
      cases z
      · exact Measurable.ite (measurable_fst (MeasurableSet.singleton true))
          measurable_const measurable_const
      · exact Measurable.ite ((measurable_fst.comp measurable_snd) (MeasurableSet.singleton true))
          measurable_const measurable_const
    have hcompA : A_pot z = ψ ∘ (fun ω ↦ (D false ω, D true ω, Y₀ ω, Y₁ ω)) := by
      ext ω; cases z <;> rfl
    rw [hcompA]
    exact hind.comp measurable_id hψ
  have hr_eq : ∀ z, ∫ o, r z (covariate o) ∂P = ∫ ω, A_pot z ω ∂μ :=
    integral_nuisance_eq_integral_potential hX hZ hO (fun _ ↦ rfl) (fun _ ↦ rfl) hP
      hm_meas hm_pos' hm_le hm_ind_ce measurable_treatment_obs hA_obs_int
      (fun ω ↦ by cases D_obs ω <;> rfl)
      hA_pot_meas hA_pot_int hZA (fun z ω hz ↦ by simp [A_obs, D_obs, A_pot, hz])
      hr_meas hr_int hr_ce
  have hnum_eq :
      ∫ o, (g true (covariate o) - g false (covariate o)) ∂P =
        ∫ ω in complierSet D, (Y₁ ω - Y₀ ω) ∂μ := by
    rw [integral_sub (hg_int true) (hg_int false), hg_eq true, hg_eq false,
      ← integral_sub (hY_pot_int true) (hY_pot_int false)]
    let Y_excl : Bool → Bool → Ω → ℝ := fun _ d ω ↦ if d then Y₁ ω else Y₀ ω
    have hred := integral_reducedFormOutcome_true_sub_false (Y := Y_excl)
      hD0 hD1 hY0_int hY1_int (fun _ ↦ Filter.EventuallyEq.rfl)
    simp only [reducedFormOutcome_apply, Y_excl, ↓reduceIte, Bool.false_eq_true] at hred
    have hdef_zero : (∫ ω in defierSet D, (Y₁ ω - Y₀ ω) ∂μ) = 0 := by
      simp [Measure.restrict_eq_zero.mpr
        (isMonotoneInstrument_iff_measure_defierSet_eq_zero.mp hmono)]
    change (∫ ω, (if D true ω then Y₁ ω else Y₀ ω) - (if D false ω then Y₁ ω else Y₀ ω) ∂μ) =
      ∫ ω in complierSet D, (Y₁ ω - Y₀ ω) ∂μ
    rw [hred, hdef_zero, sub_zero]
  have hden_eq :
      ∫ o, (r true (covariate o) - r false (covariate o)) ∂P = μ.real (complierSet D) := by
    rw [integral_sub (hr_int true) (hr_int false), hr_eq true, hr_eq false]
    have hA_ind : ∀ z, A_pot z = (D z ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) := by
      intro z; ext ω; cases hDz : D z ω <;> simp [A_pot, hDz]
    rw [hA_ind true, hA_ind false,
      integral_indicator_const (1 : ℝ) (hD1 (MeasurableSet.singleton true)),
      integral_indicator_const (1 : ℝ) (hD0 (MeasurableSet.singleton true)),
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    exact hmono.measureReal_setOf_apply_true_sub_false hD0 hD1
  have hcomp_pos : 0 < μ.real (complierSet D) := ENNReal.toReal_pos hcomp (measure_ne_top μ _)
  have hden_ne : (∫ o, (r true (covariate o) - r false (covariate o)) ∂P) ≠ 0 :=
    hden_eq.symm ▸ hcomp_pos.ne'
  rw [lateFunctional_def, div_eq_iff hden_ne, localAvgTreatmentEffect_def, setAverage_eq,
    smul_eq_mul, hden_eq, mul_right_comm, inv_mul_cancel₀ hcomp_pos.ne', one_mul]
  exact hnum_eq

private lemma ennreal_four_inv_sum : (4⁻¹ : ℝ≥0∞) + 4⁻¹ + 4⁻¹ + 4⁻¹ = 1 := by
  have h1 : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [add_assoc (4⁻¹ + 4⁻¹), h1, ← two_mul,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

private lemma integrable_fourPointObs (p00 p11 p01 p10 : Obs Bool) (f : Obs Bool → ℝ) :
    Integrable f
      (((4⁻¹ : ℝ≥0∞) • Measure.dirac p00 + (4⁻¹ : ℝ≥0∞) • Measure.dirac p11) +
       ((4⁻¹ : ℝ≥0∞) • Measure.dirac p01 + (4⁻¹ : ℝ≥0∞) • Measure.dirac p10)) := by
  have h4 : (4⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  exact (((integrable_dirac (by norm_num)).smul_measure h4).add_measure
    ((integrable_dirac (by norm_num)).smul_measure h4)).add_measure
    (((integrable_dirac (by norm_num)).smul_measure h4).add_measure
      ((integrable_dirac (by norm_num)).smul_measure h4))

private lemma integral_fourPointObs (p00 p11 p01 p10 : Obs Bool) (f : Obs Bool → ℝ) :
    ∫ o, f o ∂(((4⁻¹ : ℝ≥0∞) • Measure.dirac p00 + (4⁻¹ : ℝ≥0∞) • Measure.dirac p11) +
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac p01 + (4⁻¹ : ℝ≥0∞) • Measure.dirac p10)) =
      (f p00 + f p11 + f p01 + f p10) / 4 := by
  have h4 : (4⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hd (p : Obs Bool) : Integrable f ((4⁻¹ : ℝ≥0∞) • Measure.dirac p) :=
    (integrable_dirac (by norm_num)).smul_measure h4
  rw [integral_add_measure ((hd p00).add_measure (hd p11)) ((hd p01).add_measure (hd p10)),
    integral_add_measure (hd p00) (hd p11), integral_add_measure (hd p01) (hd p10)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  ring

private lemma isTrueNuisance_fourPointObs (P : Measure (Obs Bool)) [IsProbabilityMeasure P]
    (y₁ y₂ : ℝ)
    (hP : P = ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, false) +
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (y₁, true, true, false)) +
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, true) +
      (4⁻¹ : ℝ≥0∞) • Measure.dirac (y₂, true, true, true))) :
    IsTrueNuisance P (fun _ _ ↦ 1 / 2) (fun z _ ↦ if z then 1 else 0)
      (fun z x ↦ if z then (if x then y₂ else y₁) else 0) := by
  classical
  let m : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let r : Bool → Bool → ℝ := fun z _ ↦ if z then 1 else 0
  let g : Bool → Bool → ℝ := fun z x ↦ if z then (if x then y₂ else y₁) else 0
  have hint (f : Obs Bool → ℝ) : Integrable f P := hP ▸ integrable_fourPointObs _ _ _ _ f
  refine ⟨fun _ ↦ measurable_const, fun _ ↦ measurable_const,
    fun z ↦ by cases z <;> simp only [↓reduceIte] <;> fun_prop,
    fun _ ↦ by norm_num [m], ?_, ?_, ?_⟩
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      (measurable_const.stronglyMeasurable.aestronglyMeasurable)).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarSigma_le _ ⟨t, ht_meas, rfl⟩),
      hP, integral_fourPointObs, integral_fourPointObs]
    simp only [Set.indicator_apply, Set.mem_preimage, covariate_mk, instrument_false,
      instrument_true]
    by_cases hf : false ∈ t <;> by_cases ht : true ∈ t <;> simp [hf, ht] <;> norm_num
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarInstSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      ((stronglyMeasurable_covarInstSigma_nuis (f := r)
        (fun _ ↦ measurable_const)).aestronglyMeasurable)).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      hP, integral_fourPointObs, integral_fourPointObs]
    simp only [Set.indicator_apply, Set.mem_preimage, treatment_false, treatment_true, r,
      ↓reduceIte]
    by_cases h00 : (false, false) ∈ t <;> by_cases h10 : (true, false) ∈ t <;>
      by_cases h01 : (false, true) ∈ t <;> by_cases h11 : (true, true) ∈ t <;>
      simp [h00, h10, h01, h11]
  · refine (ae_eq_condExp_of_forall_setIntegral_eq covarInstSigma_le (hint _)
      (fun _ _ _ ↦ (hint _).integrableOn) ?_
      ((stronglyMeasurable_covarInstSigma_nuis (f := g)
        (fun _ ↦ by dsimp [g]; fun_prop)).aestronglyMeasurable)).symm
    rintro s ⟨t, ht_meas, rfl⟩ _
    rw [← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      ← integral_indicator (covarInstSigma_le _ ⟨t, ht_meas, rfl⟩),
      hP, integral_fourPointObs, integral_fourPointObs]
    simp only [Set.indicator_apply, Set.mem_preimage, outcome_mk, covariate_mk, g, ↓reduceIte]
    by_cases h00 : (false, false) ∈ t <;> by_cases h10 : (true, false) ∈ t <;>
      by_cases h01 : (false, true) ∈ t <;> by_cases h11 : (true, true) ∈ t <;>
      simp [h00, h10, h01, h11]

/-- Active non-vacuity witness on `Obs Bool` (`𝒳 = Bool`): constructs a discrete probability
measure `P` and true conditional-expectation nuisances `(m, r, g)` satisfying `IsTrueNuisance`
with positive propensity lower bound `1/4`, nonzero first stage `∫ psiA = 1`, and strictly
positive nonparametric influence-function variance. -/
theorem exists_trueNuisance_witness :
    Nontrivial (Obs Bool) ∧
      ∃ (P : Measure (Obs Bool)) (_ : IsProbabilityMeasure P) (m r g : Bool → Bool → ℝ),
        IsTrueNuisance P m r g ∧
        (∀ z x, (1 / 4 : ℝ) ≤ m z x) ∧
        ∫ o, psiA m r o ∂P ≠ 0 ∧
        0 < ∫ o, (psiB m g o - lateFunctional P r g * psiA m r o) ^ 2 ∂P := by
  let P_alt : Measure (Obs Bool) :=
    ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, false) +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac (4, true, true, false)) +
    ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, true) +
    (4⁻¹ : ℝ≥0∞) • Measure.dirac (0, true, true, true))
  have hP_alt_prob : IsProbabilityMeasure P_alt := ⟨by
    simp only [P_alt, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ← add_assoc]
    exact ennreal_four_inv_sum⟩
  let m : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let r : Bool → Bool → ℝ := fun z _ ↦ if z then 1 else 0
  let g : Bool → Bool → ℝ := fun z x ↦ if z then (if x then 0 else 4) else 0
  refine ⟨⟨⟨(0, false, false, false), (1, false, false, false), by simp⟩⟩,
    P_alt, hP_alt_prob, m, r, g, isTrueNuisance_fourPointObs P_alt 4 0 rfl,
    fun _ _ ↦ by norm_num [m], ?_, ?_⟩
  · rw [integral_fourPointObs]; norm_num [psiA_apply, m, r]
  · have hlate_alt : lateFunctional P_alt r g = 2 := by
      rw [lateFunctional_def, integral_fourPointObs, integral_fourPointObs]
      norm_num [r, g]
    rw [integral_fourPointObs, hlate_alt]
    norm_num [psiB_apply, psiA_apply, m, r, g]

/-- Joint non-vacuity witness for `lateFunctional_eq_localAvgTreatmentEffect` on
`Ω = Bool × Bool` and `𝒳 = Bool`: exhibits a probability space, covariates `X`, binary instrument
`Z`, monotone potential treatments `D` with full complier stratum, heterogeneous potential
outcomes `(Y₀, Y₁)`, and coupled law `P` satisfying all hypotheses of
`lateFunctional_eq_localAvgTreatmentEffect` with `lateFunctional P r g = 2` and
`localAvgTreatmentEffect D Y₀ Y₁ μ = 2`. -/
theorem exists_lateIdentification_witness :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (X : Bool × Bool → Bool) (hX : Measurable X)
      (Z : Bool × Bool → Bool) (D : Bool → Bool × Bool → Bool)
      (Y₀ Y₁ : Bool × Bool → ℝ) (m r g : Bool → Bool → ℝ),
      let P := μ.map (fun ω ↦ ((if D (Z ω) ω then Y₁ ω else Y₀ ω), D (Z ω) ω, Z ω, X ω))
      Measurable Z ∧
      Measurable (D false) ∧ Measurable (D true) ∧
      Measurable Y₀ ∧ Measurable Y₁ ∧
      Integrable Y₀ μ ∧ Integrable Y₁ μ ∧
      IsTrueNuisance P m r g ∧
      (∀ z x, (1 / 4 : ℝ) ≤ m z x) ∧
      (∀ z, Integrable (fun o : Obs Bool ↦ g z (covariate o)) P) ∧
      (∀ z, Integrable (fun o : Obs Bool ↦ r z (covariate o)) P) ∧
      CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Z
        (fun ω ↦ (D false ω, D true ω, Y₀ ω, Y₁ ω)) μ ∧
      IsMonotoneInstrument D μ ∧
      μ (complierSet D) ≠ 0 ∧
      lateFunctional P r g = 2 ∧
      localAvgTreatmentEffect D Y₀ Y₁ μ = 2 := by
  let μ : Measure (Bool × Bool) :=
    ((4⁻¹ : ℝ≥0∞) • Measure.dirac (false, false) +
     (4⁻¹ : ℝ≥0∞) • Measure.dirac (true, false)) +
    ((4⁻¹ : ℝ≥0∞) • Measure.dirac (false, true) +
     (4⁻¹ : ℝ≥0∞) • Measure.dirac (true, true))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ← add_assoc]
    exact ennreal_four_inv_sum⟩
  let X : Bool × Bool → Bool := Prod.snd
  have hX : Measurable X := measurable_snd
  let Z : Bool × Bool → Bool := Prod.fst
  let D : Bool → Bool × Bool → Bool := fun z _ ↦ z
  let Y₀ : Bool × Bool → ℝ := fun _ ↦ 0
  let Y₁ : Bool × Bool → ℝ := fun ω ↦ if ω.2 then 0 else 4
  let m : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
  let r : Bool → Bool → ℝ := fun z _ ↦ if z then 1 else 0
  let g : Bool → Bool → ℝ := fun z x ↦ if z then (if x then 0 else 4) else 0
  let O : Bool × Bool → Obs Bool :=
    fun ω ↦ ((if D (Z ω) ω then Y₁ ω else Y₀ ω), D (Z ω) ω, Z ω, X ω)
  let P : Measure (Obs Bool) := μ.map O
  have hO_meas : Measurable O := measurable_of_finite O
  have hP_eq : P =
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, false) +
       (4⁻¹ : ℝ≥0∞) • Measure.dirac (4, true, true, false)) +
      ((4⁻¹ : ℝ≥0∞) • Measure.dirac (0, false, false, true) +
       (4⁻¹ : ℝ≥0∞) • Measure.dirac (0, true, true, true)) := by
    simp only [P, μ, Measure.map_add _ _ hO_meas, Measure.map_smul _ hO_meas.aemeasurable,
      Measure.map_dirac]
    rfl
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [hP_eq]
    simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, ← add_assoc]
    exact ennreal_four_inv_sum⟩
  have hnuis : IsTrueNuisance P m r g := isTrueNuisance_fourPointObs P 4 0 hP_eq
  have hg_int : ∀ z, Integrable (fun o : Obs Bool ↦ g z (covariate o)) P :=
    fun _ ↦ hP_eq ▸ integrable_fourPointObs _ _ _ _ _
  have hr_int : ∀ z, Integrable (fun o : Obs Bool ↦ r z (covariate o)) P :=
    fun _ ↦ hP_eq ▸ integrable_fourPointObs _ _ _ _ _
  have hind : CondIndepFun (MeasurableSpace.comap X inferInstance) hX.comap_le Z
      (fun ω ↦ (D false ω, D true ω, Y₀ ω, Y₁ ω)) μ := by
    let φ : Bool → Bool × Bool × ℝ × ℝ := fun x ↦ (false, true, (0 : ℝ), if x then 0 else 4)
    have hφ : Measurable φ :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (Measurable.ite (measurable_id (MeasurableSet.singleton true))
          measurable_const measurable_const)))
    have hcomp : (fun ω ↦ (D false ω, D true ω, Y₀ ω, Y₁ ω)) = φ ∘ X := by
      ext ω <;> rfl
    rw [hcomp]
    exact condIndepFun_of_measurable_right measurable_fst (hφ.comp (comap_measurable X))
  have hmono : IsMonotoneInstrument D μ := Filter.Eventually.of_forall fun _ ↦ by decide
  have hcomp_set : complierSet D = Set.univ := by
    ext ω; simp only [mem_complierSet_iff, Set.mem_univ, and_self, D]
  have hcomp_ne : μ (complierSet D) ≠ 0 := by
    rw [hcomp_set, measure_univ]; exact one_ne_zero
  have hY1_int : Integrable Y₁ μ :=
    (integrable_const 4).mono' (measurable_of_finite Y₁).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by cases h2 : ω.2 <;> norm_num [Y₁, h2])
  have hlate : lateFunctional P r g = 2 := by
    rw [lateFunctional_def, hP_eq, integral_fourPointObs, integral_fourPointObs]
    norm_num [r, g]
  have hlte_eq : localAvgTreatmentEffect D Y₀ Y₁ μ = 2 := by
    rw [← lateFunctional_eq_localAvgTreatmentEffect hX measurable_fst
      measurable_const measurable_const measurable_const (measurable_of_finite Y₁)
      (integrable_const 0) hY1_int
      rfl hnuis (Filter.Eventually.of_forall fun _ ↦ by norm_num [m])
      hg_int hr_int hind hmono hcomp_ne]
    exact hlate
  refine ⟨μ, hμ_prob, X, hX, Z, D, Y₀, Y₁, m, r, g, measurable_fst,
    measurable_const, measurable_const, measurable_const, measurable_of_finite Y₁,
    integrable_const 0, hY1_int,
    hnuis, fun _ _ ↦ by norm_num [m], hg_int, hr_int, hind, hmono, hcomp_ne, hlate, hlte_eq⟩

end LateIdentification

end Papers.arxiv_2506_10449

end
