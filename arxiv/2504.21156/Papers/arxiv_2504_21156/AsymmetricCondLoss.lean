module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Jagadeesan, Davide Viviano,
   "Publication Design with Incentives in Mind", arXiv:2504.21156 (v2),
   https://arxiv.org/abs/2504.21156. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_21156.GaussianPrelim
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Conditional Planner Loss and Envelope Analysis under Researcher Manipulation

This module establishes the conditional loss decomposition and conditional optimization analysis
for unverifiable research designs:
1. Reuse of the conjugate Gaussian decomposition from `GaussianPrelim` to compute the conditional
   expectation of `manipPlannerLoss` given `researcherType`, integrability under planner-preferred
   best responses, and the integrated ex-ante planner loss formula.
2. Closed-form minimization, magnitude uniqueness, explicit sign-symmetry counterexample, sign
   characterization, continuity, envelope derivative, and strict monotonicity of `condLossStar`.

## Main declarations

* `Papers.arxiv_2504_21156.integral_baseline_manipCondLoss`: prior-variance evaluation of the
  baseline conditional planner loss under the Gaussian researcher-type law.
* `Papers.arxiv_2504_21156.condExp_manipPlannerLoss_strategy`,
  `Papers.arxiv_2504_21156.condExp_manipPlannerLoss_some`,
  `Papers.arxiv_2504_21156.condExp_manipPlannerLoss_some_const`,
  `Papers.arxiv_2504_21156.condExp_manipPlannerLoss_none`,
  `Papers.arxiv_2504_21156.integrable_manipPlannerLoss_of_bestResponse`,
  `Papers.arxiv_2504_21156.expectedManipLoss_eq_integral_manipCondLoss`:
  conditional and ex-ante planner loss decompositions given `researcherType`.
* `Papers.arxiv_2504_21156.condLossStar_le_of_mem`,
  `Papers.arxiv_2504_21156.optManip_mem_and_achieves`,
  `Papers.arxiv_2504_21156.optManip_unique_abs`,
  `Papers.arxiv_2504_21156.optManip_unique_nonneg`:
  attainment and uniqueness of the conditional excess-loss minimizer.
* `Papers.arxiv_2504_21156.errata_eq10_sign_symmetry_two_minimizers`:
  distinct positive- and negative-bias minimizers of `condLossStar` when `optManipBias > 0`.
* `Papers.arxiv_2504_21156.condLossStar_eq_of_le`,
  `Papers.arxiv_2504_21156.condLossStar_eq_zero_of_eq`,
  `Papers.arxiv_2504_21156.condLossStar_pos_of_lt`,
  `Papers.arxiv_2504_21156.condLossStar_neg_of_gt`,
  `Papers.arxiv_2504_21156.continuousOn_condLossStar`,
  `Papers.arxiv_2504_21156.hasDerivAt_condLossStar_of_gt`,
  `Papers.arxiv_2504_21156.hasDerivAt_condLossStar_of_eq`,
  `Papers.arxiv_2504_21156.hasDerivAt_condLossStar_of_lt`,
  `Papers.arxiv_2504_21156.strictAntiOn_condLossStar_of_gt`,
  `Papers.arxiv_2504_21156.strictMonoOn_condLossStar_of_lt`:
  closed-form low-type formula, sign, continuity, envelope derivative, and strict monotonicity of
  `condLossStar`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21156v2`):
  Lemma 6, Equation (10), Lemma 7 (parts (a) and (b)).

## Formalization notes

* Equation (10) (`main_arxiv.tex:2154`) depends on `β_Δ` only through `|β_Δ|` and
  `β_Δ^2`, so whenever `optManipBias η c_a c_m S y v > 0`, both `+optManipBias` and `-optManipBias`
  achieve `condLossStar` (`errata_eq10_sign_symmetry_two_minimizers`); uniqueness in
  Lemma 7(a) holds for `(pb.1, |pb.2|)` (equivalently on `pb.2 ≥ 0`).
* The proof display in `main_arxiv.tex:2224` omits a minus sign in `∂ℒ⋆/∂v`, whereas the statement
  in Lemma 7(b) holds with `-2 ω^2 (p̃ - v) p̃ / c_m^2 < 0`.
-/

public section

namespace Papers.arxiv_2504_21156

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Section 1: Conditional planner loss given researcher type -/

private noncomputable def posteriorResid (η : ℝ) (S : ℝ≥0) (ω : ℝ × ℝ) : ℝ :=
  ω.1 - posteriorWeight η S * researcherType ω

private noncomputable def residVar (η : ℝ) (S : ℝ≥0) : ℝ≥0 :=
  ⟨posteriorWeight η S * (S : ℝ) ^ 2,
    mul_nonneg (posteriorWeight_nonneg η S) (sq_nonneg (S : ℝ))⟩

private noncomputable def typeVar (η : ℝ) (S : ℝ≥0) : ℝ≥0 :=
  ⟨η ^ 2, sq_nonneg η⟩ + S ^ 2

private lemma posteriorWeight_pos_of_pos {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    0 < posteriorWeight η S := by
  rw [posteriorWeight_def]; positivity

private lemma posteriorWeight_le_one (η : ℝ) (S : ℝ≥0) :
    posteriorWeight η S ≤ 1 := by
  rw [posteriorWeight_def]
  rcases eq_or_ne ((S : ℝ) ^ 2 + η ^ 2) 0 with h0 | h0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne (by positivity) h0.symm)]
    linarith [sq_nonneg (S : ℝ)]

private lemma posteriorWeight_sq_mul_gammaStar_sq {η c_a : ℝ} (hη : 0 < η) (hca : 0 ≤ c_a)
    (S : ℝ≥0) :
    posteriorWeight η S ^ 2 * gammaStar η c_a S ^ 2 = c_a := by
  have hmul : posteriorWeight η S * gammaStar η c_a S = √c_a := by
    rw [posteriorWeight_def, gammaStar_def]
    have hden : (S : ℝ) ^ 2 + η ^ 2 ≠ 0 := by positivity
    have hη2 : η ^ 2 ≠ 0 := by positivity
    field_simp
  calc posteriorWeight η S ^ 2 * gammaStar η c_a S ^ 2
      = (posteriorWeight η S * gammaStar η c_a S) ^ 2 := by ring
    _ = (√c_a) ^ 2 := by rw [hmul]
    _ = c_a := Real.sq_sqrt hca

private lemma gammaStar_pos_of_pos {η c_a : ℝ} (hη : 0 < η) (hca : 0 < c_a) (S : ℝ≥0) :
    0 < gammaStar η c_a S := by
  rw [gammaStar_def]; have hrt : 0 < √c_a := Real.sqrt_pos.mpr hca; positivity

private lemma measurable_researcherType' : Measurable researcherType := by
  rw [researcherType_def]; exact measurable_fst.add measurable_snd

private lemma measurable_posteriorResid (η : ℝ) (S : ℝ≥0) :
    Measurable (posteriorResid η S) :=
  measurable_fst.sub (measurable_researcherType'.const_mul _)

private lemma map_type_resid_eq_prod {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    (noiseJointMeasure η S).map (fun ω ↦ (researcherType ω, posteriorResid η S ω)) =
      (gaussianReal 0 (typeVar η S)).prod (gaussianReal 0 (residVar η S)) := by
  have hY : Measurable researcherType := measurable_researcherType'
  have hZ : Measurable (posteriorResid η S) := measurable_posteriorResid η S
  have hZ_eq : (fun ω : ℝ × ℝ ↦ ω.1 - posteriorWeight η S * researcherType ω) =
      posteriorResid η S := rfl
  have hind : IndepFun researcherType (posteriorResid η S) (noiseJointMeasure η S) := by
    rw [← hZ_eq]; exact indepFun_researcherType_posteriorResidual hη S
  have hmapY : (noiseJointMeasure η S).map researcherType = gaussianReal 0 (typeVar η S) :=
    (hasLaw_researcherType η S).map_eq
  have hmapZ :
      (noiseJointMeasure η S).map (posteriorResid η S) = gaussianReal 0 (residVar η S) := by
    rw [← hZ_eq]; exact (hasLaw_posteriorResidual hη S).map_eq
  rw [← hmapY, ← hmapZ]
  exact (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).mp hind

private lemma integrable_sq_gaussianReal_zero (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by
  simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) 2).integrable_sq

private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v

/-- Under `gaussianReal 0 (η^2 + S^2)` (`η > 0`), the baseline conditional loss
`ω^2 y^2 + ω S^2` integrates to the prior variance `η^2`. -/
theorem integral_baseline_manipCondLoss {η : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    ∫ y, (posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2)
      ∂gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2) = η ^ 2 := by
  rw [integral_add ((integrable_sq_gaussianReal_zero _).const_mul _) (integrable_const _),
    integral_const_mul, integral_sq_gaussianReal_zero, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, posteriorWeight_def]
  change (η ^ 2 / ((S : ℝ) ^ 2 + η ^ 2)) ^ 2 * (η ^ 2 + (S : ℝ) ^ 2) +
    η ^ 2 / ((S : ℝ) ^ 2 + η ^ 2) * (S : ℝ) ^ 2 = η ^ 2
  have hden : (S : ℝ) ^ 2 + η ^ 2 ≠ 0 := by positivity
  field_simp; ring

private noncomputable def lossInYZ (η c_a : ℝ) (S : ℝ≥0) (p : ℝ → ℝ)
    (d : Option ℝ) (y z : ℝ) : ℝ :=
  match d with
  | none => (posteriorWeight η S * y + z) ^ 2
  | some b => plannerLoss η c_a S (p (y + b)) (y + b) (posteriorWeight η S * y + z)

private lemma manipPlannerLoss_eq_lossInYZ (η c_a : ℝ) (S : ℝ≥0) (p : ℝ → ℝ)
    (ω : ℝ × ℝ) (d : Option ℝ) :
    manipPlannerLoss η c_a S p ω d =
      lossInYZ η c_a S p d (researcherType ω) (posteriorResid η S ω) := by
  cases d <;> simp [lossInYZ, posteriorResid]

private lemma integral_lossInYZ_resid (η c_a : ℝ) (S : ℝ≥0) (p : ℝ → ℝ)
    (d : Option ℝ) (y : ℝ) :
    ∫ z, lossInYZ η c_a S p d y z ∂gaussianReal 0 (residVar η S) =
      manipCondLoss η c_a S p y d := by
  let μZ := gaussianReal 0 (residVar η S)
  let c₀ : ℝ := manipCondLoss η c_a S p y d - posteriorWeight η S * (S : ℝ) ^ 2
  let c₁ : ℝ := match d with
    | none => 2 * posteriorWeight η S * y
    | some b =>
        2 * posteriorWeight η S * y * (1 - p (y + b)) -
          2 * posteriorWeight η S * b * p (y + b)
  have hfun : (fun z ↦ lossInYZ η c_a S p d y z) = fun z ↦ (c₀ + c₁ * z) + z ^ 2 := by
    ext z
    cases d with
    | none => simp only [lossInYZ, c₀, c₁, manipCondLoss_none]; ring
    | some b =>
      simp only [lossInYZ, c₀, c₁, plannerLoss_def, audienceActionPublished_eq_mul_posteriorWeight,
        manipCondLoss_some]; ring
  have hint_z : Integrable (fun z : ℝ ↦ z) μZ :=
    (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := residVar η S) 1).integrable le_rfl
  have hint_01 : Integrable (fun z ↦ c₀ + c₁ * z) μZ :=
    (integrable_const c₀).add (hint_z.const_mul c₁)
  rw [hfun, integral_add hint_01 (integrable_sq_gaussianReal_zero _),
    integral_add (integrable_const c₀) (hint_z.const_mul c₁),
    integral_const, integral_const_mul, integral_id_gaussianReal, integral_sq_gaussianReal_zero]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_zero, add_zero, c₀]
  change manipCondLoss η c_a S p y d - posteriorWeight η S * (S : ℝ) ^ 2 +
      posteriorWeight η S * (S : ℝ) ^ 2 = manipCondLoss η c_a S p y d
  ring

private lemma measurable_chosenBias_comp {α : Type*} [MeasurableSpace α]
    {f : α → Option ℝ} (hf : Measurable f) : Measurable (fun x ↦ chosenBias (f x)) := by
  have h_eq : (fun x ↦ chosenBias (f x)) = fun x ↦ (f x).elim 0 id := by
    ext x; cases f x <;> simp
  rw [h_eq]; exact (Option.measurable_elim 0 measurable_id).comp hf

private lemma measurable_lossInYZ_uncurry {η c_a : ℝ} {S : ℝ≥0} {p : ℝ → ℝ}
    {σ : ℝ → Option ℝ} (hp : Measurable p) (hσ : Measurable σ) :
    Measurable (fun q : ℝ × ℝ ↦ lossInYZ η c_a S p (σ q.1) q.1 q.2) := by
  classical
  have hfst : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hsnd : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have hb_meas := measurable_chosenBias_comp (hσ.comp hfst)
  have h_eq : (fun q : ℝ × ℝ ↦ lossInYZ η c_a S p (σ q.1) q.1 q.2) =
      fun q ↦ if q ∈ (fun q : ℝ × ℝ ↦ σ q.1) ⁻¹' {none} then
        (posteriorWeight η S * q.1 + q.2) ^ 2
      else plannerLoss η c_a S (p (q.1 + chosenBias (σ q.1))) (q.1 + chosenBias (σ q.1))
        (posteriorWeight η S * q.1 + q.2) := by
    ext q
    cases h : σ q.1 <;> simp [h, lossInYZ]
  rw [h_eq]
  refine Measurable.ite (Option.measurableSet_none.preimage (hσ.comp hfst))
    ((hfst.const_mul _ |>.add hsnd).pow_const 2) ?_
  simp only [plannerLoss_def, audienceActionPublished_eq_mul_posteriorWeight]
  have hp_comp : Measurable (fun q : ℝ × ℝ ↦ p (q.1 + chosenBias (σ q.1))) :=
    hp.comp (hfst.add hb_meas)
  have hθ_meas : Measurable (fun q : ℝ × ℝ ↦ posteriorWeight η S * q.1 + q.2) :=
    (hfst.const_mul _).add hsnd
  have hx_meas : Measurable (fun q : ℝ × ℝ ↦ q.1 + chosenBias (σ q.1)) := hfst.add hb_meas
  exact ((hp_comp.mul ((hθ_meas.sub (hx_meas.const_mul _)).pow_const 2)).add
    ((measurable_const.sub hp_comp).mul (hθ_meas.pow_const 2))).add (hp_comp.const_mul c_a)

private lemma measurable_manipCondLoss_comp {η c_a : ℝ} {S : ℝ≥0} {p : ℝ → ℝ}
    {σ : ℝ → Option ℝ} (hp : Measurable p) (hσ : Measurable σ) :
    Measurable (fun y : ℝ ↦ manipCondLoss η c_a S p y (σ y)) := by
  classical
  have hb_meas := measurable_chosenBias_comp hσ
  have h_eq : (fun y ↦ manipCondLoss η c_a S p y (σ y)) =
      fun y ↦ if y ∈ σ ⁻¹' {none} then
        posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2
      else
        (posteriorWeight η S ^ 2 * (chosenBias (σ y) ^ 2 - y ^ 2) + c_a) *
          p (y + chosenBias (σ y)) +
          posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2 := by
    ext y
    cases h : σ y <;> simp [h]
  rw [h_eq]
  refine Measurable.ite (Option.measurableSet_none.preimage hσ) (by fun_prop) ?_
  have hp_comp : Measurable (fun y ↦ p (y + chosenBias (σ y))) :=
    hp.comp (measurable_id.add hb_meas)
  exact (((((hb_meas.pow_const 2).sub (measurable_id.pow_const 2)).const_mul _).add
    measurable_const).mul hp_comp |>.add ((measurable_id.pow_const 2).const_mul _)).add
    measurable_const

/-- Conditional expectation of `manipPlannerLoss` given `researcherType` for any measurable
strategy `σ : ℝ → Option ℝ` under which `manipPlannerLoss` is integrable. -/
theorem condExp_manipPlannerLoss_strategy {η c_a : ℝ} (hη : 0 < η) (S : ℝ≥0)
    {p : ℝ → ℝ} (hp : Measurable p) {σ : ℝ → Option ℝ} (hσ : Measurable σ)
    (hint : Integrable (fun ω ↦ manipPlannerLoss η c_a S p ω (σ (researcherType ω)))
      (noiseJointMeasure η S)) :
    (noiseJointMeasure η S)[fun ω ↦ manipPlannerLoss η c_a S p ω (σ (researcherType ω)) |
        MeasurableSpace.comap researcherType inferInstance] =ᵐ[noiseJointMeasure η S]
      fun ω ↦ manipCondLoss η c_a S p (researcherType ω) (σ (researcherType ω)) := by
  let P := noiseJointMeasure η S
  have hY_meas : Measurable researcherType := measurable_researcherType'
  have hmY : MeasurableSpace.comap researcherType inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × ℝ)) := hY_meas.comap_le
  have : IsFiniteMeasure (P.trim hmY) := isFiniteMeasure_trim hmY
  let T : ℝ × ℝ → ℝ × ℝ := fun ω ↦ (researcherType ω, posteriorResid η S ω)
  have hT_meas : Measurable T := hY_meas.prodMk (measurable_posteriorResid η S)
  let F : ℝ × ℝ → ℝ := fun q ↦ lossInYZ η c_a S p (σ q.1) q.1 q.2
  have hF_meas : Measurable F := measurable_lossInYZ_uncurry hp hσ
  have hFT : ∀ ω, manipPlannerLoss η c_a S p ω (σ (researcherType ω)) = F (T ω) :=
    fun ω ↦ manipPlannerLoss_eq_lossInYZ η c_a S p ω (σ (researcherType ω))
  have hmap : P.map T =
      (gaussianReal 0 (typeVar η S)).prod (gaussianReal 0 (residVar η S)) :=
    map_type_resid_eq_prod hη S
  have hF_int : Integrable F
      ((gaussianReal 0 (typeVar η S)).prod (gaussianReal 0 (residVar η S))) := by
    rw [← hmap]
    refine (integrable_map_measure hF_meas.aestronglyMeasurable hT_meas.aemeasurable).mpr ?_
    have hFT_eq : F ∘ T = fun ω ↦ manipPlannerLoss η c_a S p ω (σ (researcherType ω)) :=
      funext fun ω ↦ (hFT ω).symm
    rw [hFT_eq]
    exact hint
  let g : ℝ → ℝ := fun y ↦ manipCondLoss η c_a S p y (σ y)
  have hg_meas : Measurable g := measurable_manipCondLoss_comp hp hσ
  have hg_eq_int : ∀ y, ∫ z, F (y, z) ∂gaussianReal 0 (residVar η S) = g y :=
    fun y ↦ integral_lossInYZ_resid η c_a S p (σ y) y
  have hg_int_Y : Integrable g (gaussianReal 0 (typeVar η S)) := by
    simpa [hg_eq_int] using hF_int.integral_prod_left
  have hmapY : P.map researcherType = gaussianReal 0 (typeVar η S) :=
    (hasLaw_researcherType η S).map_eq
  have hgY_int : Integrable (fun ω ↦ g (researcherType ω)) P :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hY_meas.aemeasurable).mp
      (hmapY ▸ hg_int_Y)
  have hgY_sm : StronglyMeasurable[MeasurableSpace.comap researcherType inferInstance]
      (fun ω ↦ g (researcherType ω)) :=
    hg_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmY hint
    (fun s _ _ ↦ hgY_int.integrableOn) ?_ hgY_sm.aestronglyMeasurable).symm
  rintro s ⟨E, hE, rfl⟩ _
  have hpre : researcherType ⁻¹' E = T ⁻¹' (E ×ˢ Set.univ) := by ext ω; simp [T]
  have h_lhs : ∫ ω in researcherType ⁻¹' E, g (researcherType ω) ∂P =
      ∫ y in E, g y ∂gaussianReal 0 (typeVar η S) := by
    rw [← hmapY]; exact (setIntegral_map hE hg_meas.aestronglyMeasurable hY_meas.aemeasurable).symm
  have h_mid : ∫ y in E, g y ∂gaussianReal 0 (typeVar η S) =
      ∫ q in E ×ˢ Set.univ, F q
        ∂((gaussianReal 0 (typeVar η S)).prod (gaussianReal 0 (residVar η S))) := by
    simp_rw [← hg_eq_int]
    simpa [Measure.restrict_univ] using
      (setIntegral_prod F (hF_int.integrableOn (s := E ×ˢ Set.univ))).symm
  have h_rhs : ∫ q in E ×ˢ Set.univ, F q
        ∂((gaussianReal 0 (typeVar η S)).prod (gaussianReal 0 (residVar η S))) =
      ∫ ω in researcherType ⁻¹' E, manipPlannerLoss η c_a S p ω (σ (researcherType ω)) ∂P := by
    rw [← hmap, setIntegral_map (hE.prod MeasurableSet.univ)
      (hmap ▸ hF_meas.aestronglyMeasurable) hT_meas.aemeasurable, ← hpre]
    exact setIntegral_congr_fun (hE.preimage hY_meas) fun ω _ ↦ (hFT ω).symm
  exact h_lhs.trans (h_mid.trans h_rhs)

private lemma integrable_manipPlannerLoss_of_linear_growth {η c_a : ℝ} (hη : 0 < η) (S : ℝ≥0)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) {σ : ℝ → Option ℝ} (hσ : Measurable σ)
    {K : ℝ} (hK : 0 ≤ K) (hbdd : ∀ᵐ y ∂volume, |chosenBias (σ y)| ≤ K * (1 + |y|)) :
    Integrable (fun ω ↦ manipPlannerLoss η c_a S p ω (σ (researcherType ω)))
      (noiseJointMeasure η S) := by
  rw [isPublicationRule_iff] at hp
  let μY := gaussianReal 0 (typeVar η S)
  let μZ := gaussianReal 0 (residVar η S)
  have hY_meas : Measurable researcherType := measurable_researcherType'
  let T : ℝ × ℝ → ℝ × ℝ := fun ω ↦ (researcherType ω, posteriorResid η S ω)
  have hT_meas : Measurable T := hY_meas.prodMk (measurable_posteriorResid η S)
  let F : ℝ × ℝ → ℝ := fun q ↦ lossInYZ η c_a S p (σ q.1) q.1 q.2
  have hF_meas : Measurable F := measurable_lossInYZ_uncurry hp.1 hσ
  have hFT : (fun ω ↦ manipPlannerLoss η c_a S p ω (σ (researcherType ω))) = F ∘ T :=
    funext fun ω ↦ manipPlannerLoss_eq_lossInYZ η c_a S p ω (σ (researcherType ω))
  rw [hFT, ← integrable_map_measure hF_meas.aestronglyMeasurable hT_meas.aemeasurable,
    map_type_resid_eq_prod hη S]
  have hvY_pos : (0 : ℝ) < (typeVar η S : ℝ) := by
    change 0 < η ^ 2 + (S : ℝ) ^ 2; positivity
  have hvY_ne : typeVar η S ≠ 0 := by exact_mod_cast hvY_pos.ne'
  have hbdd_prod : ∀ᵐ q ∂(μY.prod μZ), |chosenBias (σ q.1)| ≤ K * (1 + |q.1|) :=
    Measure.quasiMeasurePreserving_fst.ae ((gaussianReal_absolutelyContinuous 0 hvY_ne) hbdd)
  let C₁ : ℝ := 4 * (1 + K) ^ 2 + |c_a| + 4
  have hdom_int : Integrable (fun q : ℝ × ℝ ↦ C₁ * (1 + q.1 ^ 2 + q.2 ^ 2)) (μY.prod μZ) :=
    (((integrable_const (1 : ℝ)).add ((integrable_sq_gaussianReal_zero _).comp_fst μZ)).add
      ((integrable_sq_gaussianReal_zero _).comp_snd μY)).const_mul C₁
  refine hdom_int.mono' hF_meas.aestronglyMeasurable ?_
  filter_upwards [hbdd_prod] with q hq
  have hw0 : 0 ≤ posteriorWeight η S := (posteriorWeight_pos_of_pos hη S).le
  have hw1 : posteriorWeight η S ≤ 1 := posteriorWeight_le_one η S
  have hw_sq : posteriorWeight η S ^ 2 ≤ 1 := by nlinarith
  have hθ : (posteriorWeight η S * q.1 + q.2) ^ 2 ≤ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
    nlinarith [sq_nonneg (posteriorWeight η S * q.1 - q.2), sq_nonneg q.1]
  cases hσq : σ q.1 with
  | none =>
    simp only [F, lossInYZ, hσq, Real.norm_eq_abs, abs_sq, C₁]
    nlinarith [sq_nonneg (1 + K), abs_nonneg c_a, sq_nonneg q.1, sq_nonneg q.2]
  | some b =>
    simp only [hσq, chosenBias_some] at hq
    have hb0 := (hp.2 (q.1 + b)).1
    have hb1 := (hp.2 (q.1 + b)).2
    simp only [F, lossInYZ, hσq, plannerLoss_def, audienceActionPublished_eq_mul_posteriorWeight,
      Real.norm_eq_abs, C₁]
    rw [show (posteriorWeight η S * q.1 + q.2 - posteriorWeight η S * (q.1 + b)) ^ 2 =
        (q.2 - posteriorWeight η S * b) ^ 2 by ring]
    have hb_sq : b ^ 2 ≤ 2 * K ^ 2 * (1 + q.1 ^ 2) := by
      have h1 : |b| ^ 2 ≤ (K * (1 + |q.1|)) ^ 2 := by nlinarith [abs_nonneg b]
      rw [sq_abs] at h1; nlinarith [sq_nonneg (|q.1| - 1), sq_abs q.1]
    have hwb_sq : (q.2 - posteriorWeight η S * b) ^ 2 ≤ 2 * q.2 ^ 2 + 4 * K ^ 2 * (1 + q.1 ^ 2) :=
      by nlinarith [sq_nonneg (q.2 + posteriorWeight η S * b), sq_nonneg b]
    have hterm1 : p (q.1 + b) * (q.2 - posteriorWeight η S * b) ^ 2 ≤
        2 * q.2 ^ 2 + 4 * K ^ 2 * (1 + q.1 ^ 2) :=
      (mul_le_of_le_one_left (sq_nonneg _) hb1).trans hwb_sq
    have hterm2 : (1 - p (q.1 + b)) * (posteriorWeight η S * q.1 + q.2) ^ 2 ≤
        2 * (q.1 ^ 2 + q.2 ^ 2) :=
      (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans hθ
    have hnonneg : 0 ≤ p (q.1 + b) * (q.2 - posteriorWeight η S * b) ^ 2 +
        (1 - p (q.1 + b)) * (posteriorWeight η S * q.1 + q.2) ^ 2 :=
      add_nonneg (mul_nonneg hb0 (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _))
    have hpa : |c_a * p (q.1 + b)| ≤ |c_a| := by
      rw [abs_mul, abs_of_nonneg hb0]; exact mul_le_of_le_one_right (abs_nonneg _) hb1
    have htri := abs_add_le (p (q.1 + b) * (q.2 - posteriorWeight η S * b) ^ 2 +
        (1 - p (q.1 + b)) * (posteriorWeight η S * q.1 + q.2) ^ 2) (c_a * p (q.1 + b))
    rw [abs_of_nonneg hnonneg] at htri
    nlinarith [sq_nonneg K, abs_nonneg c_a, sq_nonneg q.1, sq_nonneg q.2]

/-- Conditional expectation of `manipPlannerLoss` given `researcherType` when the researcher
chooses design bias `β (researcherType ω)` under a measurable bias function `β : ℝ → ℝ` with at
most linear growth. -/
theorem condExp_manipPlannerLoss_some {η c_a : ℝ} (hη : 0 < η) (S : ℝ≥0)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) {β : ℝ → ℝ} (hβ : Measurable β)
    (hgrowth : ∃ K ≥ 0, ∀ᵐ y ∂volume, |β y| ≤ K * (1 + |y|)) :
    (noiseJointMeasure η S)[fun ω ↦
        manipPlannerLoss η c_a S p ω (some (β (researcherType ω))) |
      MeasurableSpace.comap researcherType inferInstance] =ᵐ[noiseJointMeasure η S]
      fun ω ↦ manipCondLoss η c_a S p (researcherType ω) (some (β (researcherType ω))) := by
  rcases hgrowth with ⟨K, hK, hbdd⟩
  have hσ : Measurable (fun y ↦ some (β y)) := Option.measurable_some.comp hβ
  refine condExp_manipPlannerLoss_strategy hη S (isPublicationRule_iff.mp hp).1 hσ ?_
  exact integrable_manipPlannerLoss_of_linear_growth hη S hp hσ hK (by simpa using hbdd)

/-- Conditional expectation of `manipPlannerLoss` given `researcherType` when the researcher
selects a fixed design bias `β : ℝ`. -/
theorem condExp_manipPlannerLoss_some_const {η c_a : ℝ} (hη : 0 < η) (S : ℝ≥0)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) (β : ℝ) :
    (noiseJointMeasure η S)[fun ω ↦ manipPlannerLoss η c_a S p ω (some β) |
        MeasurableSpace.comap researcherType inferInstance] =ᵐ[noiseJointMeasure η S]
      fun ω ↦ manipCondLoss η c_a S p (researcherType ω) (some β) := by
  refine condExp_manipPlannerLoss_some hη S hp measurable_const ⟨|β|, abs_nonneg β, ?_⟩
  exact Filter.Eventually.of_forall fun y ↦ by nlinarith [abs_nonneg β, abs_nonneg y]

/-- Conditional expectation of `manipPlannerLoss` given `researcherType` when no study is
conducted (`none`). -/
theorem condExp_manipPlannerLoss_none {η : ℝ} (hη : 0 < η) (c_a : ℝ) (S : ℝ≥0) (p : ℝ → ℝ) :
    (noiseJointMeasure η S)[fun ω ↦ manipPlannerLoss η c_a S p ω none |
        MeasurableSpace.comap researcherType inferInstance] =ᵐ[noiseJointMeasure η S]
      fun ω ↦ manipCondLoss η c_a S p (researcherType ω) none := by
  have hp0 : IsPublicationRule (fun _ : ℝ ↦ (0 : ℝ)) :=
    isPublicationRule_iff.mpr ⟨measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hσ : Measurable (fun _ : ℝ ↦ (none : Option ℝ)) := measurable_const
  have hint := integrable_manipPlannerLoss_of_linear_growth (c_a := c_a) hη S hp0 hσ le_rfl
    (Filter.Eventually.of_forall fun _ ↦ by simp)
  simpa using condExp_manipPlannerLoss_strategy hη S (isPublicationRule_iff.mp hp0).1 hσ hint

/-- Under any planner-preferred researcher best response `σ` to a publication rule `p`, the
ex-post planner loss `manipPlannerLoss η c_a S p ω (σ (researcherType ω))` is integrable. -/
theorem integrable_manipPlannerLoss_of_bestResponse {η c_a c_m C_0 : ℝ}
    (hη : 0 < η) (hcm : 0 < c_m) (S : ℝ≥0)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) {σ : ℝ → Option ℝ}
    (hσ : IsPlannerPreferredBestResponse η c_a c_m C_0 S p σ) :
    Integrable (fun ω ↦ manipPlannerLoss η c_a S p ω (σ (researcherType ω)))
      (noiseJointMeasure η S) := by
  rw [isPlannerPreferredBestResponse_def] at hσ
  refine integrable_manipPlannerLoss_of_linear_growth hη S hp hσ.1
    (div_nonneg (le_max_left 0 (1 - C_0)) hcm.le) ?_
  filter_upwards [hσ.2.1] with y hy
  cases hsy : σ y with
  | none => simp only [chosenBias_none, abs_zero]; positivity
  | some b =>
    have hpay : 0 ≤ manipResearcherPayoff c_m C_0 p y (some b) := by
      simpa [hsy] using hy none
    simp only [manipResearcherPayoff_some] at hpay
    have hp1 : p (y + b) ≤ 1 := ((isPublicationRule_iff.mp hp).2 (y + b)).2
    have hcm_b : |b| * c_m ≤ max 0 (1 - C_0) := le_trans (by nlinarith) (le_max_right 0 (1 - C_0))
    have hb : |b| ≤ max 0 (1 - C_0) / c_m := (le_div_iff₀ hcm).mpr hcm_b
    simp only [chosenBias_some]
    linarith [show 0 ≤ (max 0 (1 - C_0) / c_m) * |y| by positivity]

/-- Ex-ante expected planner loss under any planner-preferred best response `σ` equals the
integral of `manipCondLoss` over the Gaussian researcher-type distribution. -/
theorem expectedManipLoss_eq_integral_manipCondLoss {η c_a c_m C_0 : ℝ}
    (hη : 0 < η) (hcm : 0 < c_m) (S : ℝ≥0)
    {p : ℝ → ℝ} (hp : IsPublicationRule p) {σ : ℝ → Option ℝ}
    (hσ : IsPlannerPreferredBestResponse η c_a c_m C_0 S p σ) :
    expectedManipLoss η c_a S p σ =
      ∫ y, manipCondLoss η c_a S p y (σ y)
        ∂gaussianReal 0 (⟨η ^ 2, sq_nonneg η⟩ + S ^ 2) := by
  have hint := integrable_manipPlannerLoss_of_bestResponse hη hcm S hp hσ
  have hσ_meas : Measurable σ := by rw [isPlannerPreferredBestResponse_def] at hσ; exact hσ.1
  have hcond := condExp_manipPlannerLoss_strategy hη S (isPublicationRule_iff.mp hp).1 hσ_meas hint
  have hY_meas : Measurable researcherType := measurable_researcherType'
  have hmY : MeasurableSpace.comap researcherType inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × ℝ)) := hY_meas.comap_le
  have : IsFiniteMeasure ((noiseJointMeasure η S).trim hmY) := isFiniteMeasure_trim hmY
  rw [expectedManipLoss_def, ← integral_condExp hmY, integral_congr_ae hcond]
  have hg_meas : Measurable (fun y ↦ manipCondLoss η c_a S p y (σ y)) :=
    measurable_manipCondLoss_comp (isPublicationRule_iff.mp hp).1 hσ_meas
  rw [← (hasLaw_researcherType η S).map_eq,
    integral_map hY_meas.aemeasurable hg_meas.aestronglyMeasurable]

/-! ### Section 2: Optimization, uniqueness, and envelope derivative of `condLossStar` -/

private def manipConstraintSet (c_m v : ℝ) : Set (ℝ × ℝ) :=
  {pb : ℝ × ℝ | pb.1 ∈ Set.Icc 0 1 ∧ pb.1 - c_m * |pb.2| = v}

private noncomputable def reducedManipObj (η c_a c_m : ℝ) (S : ℝ≥0) (y v p : ℝ) : ℝ :=
  (posteriorWeight η S ^ 2 * (((p - v) / c_m) ^ 2 - y ^ 2) + c_a) * p

/-- Every feasible `(p, β)` in `[0, 1] × ℝ` with `p - c_m |β| = v` has conditional excess loss
at least `condLossStar η c_a c_m S y v`. -/
theorem condLossStar_le_of_mem {η c_a c_m : ℝ} (hca : 0 < c_a) (S : ℝ≥0) {y v : ℝ}
    {pb : ℝ × ℝ} (hpb1 : pb.1 ∈ Set.Icc 0 1) (hpb2 : pb.1 - c_m * |pb.2| = v) :
    condLossStar η c_a c_m S y v ≤
      (posteriorWeight η S ^ 2 * (pb.2 ^ 2 - y ^ 2) + c_a) * pb.1 := by
  rw [condLossStar_def]
  exact csInf_le ⟨-(posteriorWeight η S ^ 2 * y ^ 2), by
    rintro _ ⟨q, hq, rfl⟩
    have h1 : 0 ≤ (posteriorWeight η S ^ 2 * q.2 ^ 2 + c_a) * q.1 :=
      mul_nonneg (by positivity) hq.1.1
    have h2 : posteriorWeight η S ^ 2 * y ^ 2 * q.1 ≤ posteriorWeight η S ^ 2 * y ^ 2 :=
      mul_le_of_le_one_right (by positivity) hq.1.2
    nlinarith⟩ ⟨pb, ⟨hpb1, hpb2⟩, rfl⟩

private lemma manipExcessObj_eq_reduced {η c_a c_m y v : ℝ} (hcm : 0 < c_m) (S : ℝ≥0)
    {pb : ℝ × ℝ} (hpb : pb ∈ manipConstraintSet c_m v) :
    (posteriorWeight η S ^ 2 * (pb.2 ^ 2 - y ^ 2) + c_a) * pb.1 =
      reducedManipObj η c_a c_m S y v pb.1 := by
  have habs : |pb.2| = (pb.1 - v) / c_m := by have := hpb.2; field_simp [hcm.ne']; linarith
  have hsq : pb.2 ^ 2 = ((pb.1 - v) / c_m) ^ 2 := by rw [← sq_abs pb.2, habs]
  simp [reducedManipObj, hsq]

private lemma reducedManipObj_eq_cubic {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a)
    (hcm : 0 < c_m) (S : ℝ≥0) (y v p : ℝ) :
    reducedManipObj η c_a c_m S y v p =
      (posteriorWeight η S ^ 2 / c_m ^ 2) *
        (((p - v) ^ 2 - c_m ^ 2 * (y ^ 2 - gammaStar η c_a S ^ 2)) * p) := by
  simp only [reducedManipObj]
  conv_lhs => rw [← posteriorWeight_sq_mul_gammaStar_sq hη hca.le S]
  field_simp [hcm.ne']; ring

private lemma optManipPubProb_mem_Icc_and_bias_nonneg (η c_a : ℝ) {c_m : ℝ} (hcm : 0 < c_m)
    (S : ℝ≥0) (y : ℝ) {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
    optManipPubProb η c_a c_m S y v ∈ Set.Icc v 1 ∧
      0 ≤ optManipBias η c_a c_m S y v ∧
      (optManipPubProb η c_a c_m S y v, optManipBias η c_a c_m S y v) ∈
        manipConstraintSet c_m v := by
  have hp_mem : optManipPubProb η c_a c_m S y v ∈ Set.Icc v 1 := by
    rw [optManipPubProb_def]
    split_ifs with hy
    · exact ⟨le_rfl, hv.2⟩
    · refine ⟨le_min hv.2 ?_, min_le_left _ _⟩
      have hgt : gammaStar η c_a S < |y| := not_le.mp hy
      have hγ0 : 0 ≤ gammaStar η c_a S := by rw [gammaStar_def]; positivity
      have hD : 0 ≤ y ^ 2 - gammaStar η c_a S ^ 2 := by nlinarith [sq_abs y]
      have hrad : v ≤ √(v ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - gammaStar η c_a S ^ 2)) :=
        calc v = √(v ^ 2) := (Real.sqrt_sq hv.1).symm
          _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (by positivity) hD))
      linarith
  have hb_nonneg : 0 ≤ optManipBias η c_a c_m S y v := by
    rw [optManipBias_def]; exact div_nonneg (sub_nonneg.mpr hp_mem.1) hcm.le
  refine ⟨hp_mem, hb_nonneg, ⟨⟨hv.1.trans hp_mem.1, hp_mem.2⟩, ?_⟩⟩
  rw [abs_of_nonneg hb_nonneg, optManipBias_def]; field_simp [hcm.ne']; ring

private lemma reducedManipObj_opt_le_all_Icc_of_gt {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a)
    (hcm : 0 < c_m) (S : ℝ≥0) {y v : ℝ} (hy : gammaStar η c_a S < |y|) (hv : v ∈ Set.Icc 0 1)
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    reducedManipObj η c_a c_m S y v (optManipPubProb η c_a c_m S y v) ≤
      reducedManipObj η c_a c_m S y v p ∧
      (reducedManipObj η c_a c_m S y v p =
          reducedManipObj η c_a c_m S y v (optManipPubProb η c_a c_m S y v) →
        p = optManipPubProb η c_a c_m S y v) := by
  have hγ_pos : 0 < gammaStar η c_a S := gammaStar_pos_of_pos hη hca S
  have hD : 0 < y ^ 2 - gammaStar η c_a S ^ 2 := by nlinarith [sq_abs y]
  set D : ℝ := y ^ 2 - gammaStar η c_a S ^ 2
  set R : ℝ := √(v ^ 2 + 3 * c_m ^ 2 * D)
  have hR_sq : R ^ 2 = v ^ 2 + 3 * c_m ^ 2 * D := Real.sq_sqrt (by positivity)
  have hR_gt : v < R :=
    calc v = √(v ^ 2) := (Real.sqrt_sq hv.1).symm
      _ < R := Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith [mul_pos (sq_pos_of_pos hcm) hD])
  set pc : ℝ := (2 * v + R) / 3
  have hpc_gt : v < pc := by dsimp [pc]; linarith
  have hquad : v ^ 2 - c_m ^ 2 * D = 4 * v * pc - 3 * pc ^ 2 := by
    have : (3 * pc - 2 * v) ^ 2 = R ^ 2 := by ring
    linarith [hR_sq]
  have hopt_eq : optManipPubProb η c_a c_m S y v = min 1 pc := by
    rw [optManipPubProb_def]
    split_ifs with hle
    · exact absurd hle (not_le.mpr hy)
    · rfl
  have hw_pos : 0 < posteriorWeight η S ^ 2 / c_m ^ 2 := by
    have := posteriorWeight_pos_of_pos hη S; positivity
  let h : ℝ → ℝ := fun q ↦ ((q - v) ^ 2 - c_m ^ 2 * D) * q
  rw [hopt_eq, reducedManipObj_eq_cubic hη hca hcm S y v,
    reducedManipObj_eq_cubic hη hca hcm S y v]
  rcases le_or_gt pc 1 with hpc1 | hpc1
  · rw [min_eq_right hpc1]
    have hfac : h p - h pc = (p - pc) ^ 2 * (p + 2 * (pc - v)) := by
      simp only [h]; linear_combination (p - pc) * hquad
    have hdiff : 0 ≤ h p - h pc := by
      rw [hfac]; exact mul_nonneg (sq_nonneg _) (by linarith [hp.1])
    refine ⟨mul_le_mul_of_nonneg_left (by simp only [h] at hdiff; linarith) hw_pos.le,
      fun heq ↦ ?_⟩
    have hh_eq : h p - h pc = 0 := by simp only [h]; nlinarith
    rw [hfac, mul_eq_zero] at hh_eq
    rcases hh_eq with hsq0 | _
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · linarith [hp.1]
  · rw [min_eq_left hpc1.le]
    have hfac : h p - h 1 =
        (1 - p) * ((pc - 1) * (3 * pc + 3 - 4 * v) + (1 - p) * (p + 2 * (1 - v))) := by
      simp only [h]; linear_combination (p - 1) * hquad
    have hinner : 0 < (pc - 1) * (3 * pc + 3 - 4 * v) + (1 - p) * (p + 2 * (1 - v)) := by
      have h1 : 0 < 3 * pc + 3 - 4 * v := by linarith [hv.2]
      have h2 : 0 ≤ (1 - p) * (p + 2 * (1 - v)) :=
        mul_nonneg (by linarith [hp.2]) (by linarith [hp.1, hv.2])
      nlinarith
    have hdiff : 0 ≤ h p - h 1 := by rw [hfac]; exact mul_nonneg (by linarith [hp.2]) hinner.le
    refine ⟨mul_le_mul_of_nonneg_left (by simp only [h] at hdiff; linarith) hw_pos.le,
      fun heq ↦ ?_⟩
    have hh_eq : h p - h 1 = 0 := by simp only [h]; nlinarith
    rw [hfac, mul_eq_zero] at hh_eq
    rcases hh_eq with hp1 | _ <;> linarith

private lemma reducedManipObj_opt_le_of_le {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a)
    (hcm : 0 < c_m) (S : ℝ≥0) {y v : ℝ} (hy : |y| ≤ gammaStar η c_a S) (hv : v ∈ Set.Icc 0 1)
    {p : ℝ} (hp : p ∈ Set.Icc v 1) :
    reducedManipObj η c_a c_m S y v (optManipPubProb η c_a c_m S y v) ≤
      reducedManipObj η c_a c_m S y v p ∧
      (|y| < gammaStar η c_a S →
        reducedManipObj η c_a c_m S y v p =
          reducedManipObj η c_a c_m S y v (optManipPubProb η c_a c_m S y v) →
        p = optManipPubProb η c_a c_m S y v) := by
  have hopt_eq : optManipPubProb η c_a c_m S y v = v := by
    rw [optManipPubProb_def]; split_ifs; rfl
  rw [hopt_eq]
  have hw_pos : 0 < posteriorWeight η S ^ 2 / c_m ^ 2 := by
    have := posteriorWeight_pos_of_pos hη S; positivity
  have hγ_pos : 0 ≤ gammaStar η c_a S := (gammaStar_pos_of_pos hη hca S).le
  have hD_nonpos : y ^ 2 - gammaStar η c_a S ^ 2 ≤ 0 := by nlinarith [sq_abs y, abs_nonneg y]
  rw [reducedManipObj_eq_cubic hη hca hcm S y v v, reducedManipObj_eq_cubic hη hca hcm S y v p]
  have hfac : ((p - v) ^ 2 - c_m ^ 2 * (y ^ 2 - gammaStar η c_a S ^ 2)) * p -
      (((v - v) ^ 2 - c_m ^ 2 * (y ^ 2 - gammaStar η c_a S ^ 2)) * v) =
      (p - v) ^ 2 * p + c_m ^ 2 * (gammaStar η c_a S ^ 2 - y ^ 2) * (p - v) := by ring
  have hp0 : 0 ≤ p := hv.1.trans hp.1
  have hdiff : 0 ≤ (p - v) ^ 2 * p + c_m ^ 2 * (gammaStar η c_a S ^ 2 - y ^ 2) * (p - v) :=
    add_nonneg (mul_nonneg (sq_nonneg _) hp0)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sub_nonneg.mpr hp.1))
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) hw_pos.le, fun hlt heq ↦ ?_⟩
  have hD_pos : 0 < gammaStar η c_a S ^ 2 - y ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  have hsum_zero : (p - v) ^ 2 * p + c_m ^ 2 * (gammaStar η c_a S ^ 2 - y ^ 2) * (p - v) = 0 := by
    nlinarith
  have h1 : 0 ≤ (p - v) ^ 2 * p := mul_nonneg (sq_nonneg _) hp0
  have hcm2 : 0 < c_m ^ 2 * (gammaStar η c_a S ^ 2 - y ^ 2) := mul_pos (sq_pos_of_pos hcm) hD_pos
  have hp_le : p ≤ v := by nlinarith [hp.1]
  exact le_antisymm hp_le hp.1

/-- For `v ∈ [0, 1]`, the pair `(optManipPubProb η c_a c_m S y v, optManipBias η c_a c_m S y v)`
is feasible, has nonnegative bias, and achieves the minimum conditional excess loss
`condLossStar η c_a c_m S y v`. -/
theorem optManip_mem_and_achieves {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) (y : ℝ) {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
    optManipPubProb η c_a c_m S y v ∈ Set.Icc 0 1 ∧
      optManipPubProb η c_a c_m S y v - c_m * |optManipBias η c_a c_m S y v| = v ∧
      0 ≤ optManipBias η c_a c_m S y v ∧
      (posteriorWeight η S ^ 2 * (optManipBias η c_a c_m S y v ^ 2 - y ^ 2) + c_a) *
          optManipPubProb η c_a c_m S y v =
        condLossStar η c_a c_m S y v := by
  obtain ⟨_, hb_nonneg, hfeas⟩ := optManipPubProb_mem_Icc_and_bias_nonneg η c_a hcm S y hv
  refine ⟨hfeas.1, hfeas.2, hb_nonneg, ?_⟩
  apply le_antisymm
  · rw [condLossStar_def]
    refine le_csInf ⟨_, ⟨(optManipPubProb η c_a c_m S y v, optManipBias η c_a c_m S y v),
      hfeas, rfl⟩⟩ ?_
    rintro _ ⟨pb, hpb, rfl⟩
    change _ ≤ (posteriorWeight η S ^ 2 * (pb.2 ^ 2 - y ^ 2) + c_a) * pb.1
    have hopt_red : (posteriorWeight η S ^ 2 * (optManipBias η c_a c_m S y v ^ 2 - y ^ 2) + c_a) *
        optManipPubProb η c_a c_m S y v =
        reducedManipObj η c_a c_m S y v (optManipPubProb η c_a c_m S y v) :=
      manipExcessObj_eq_reduced hcm S hfeas
    rw [hopt_red, manipExcessObj_eq_reduced hcm S hpb]
    have hpb_ge : v ≤ pb.1 := by
      have hpos : 0 ≤ c_m * |pb.2| := by positivity
      linarith [hpb.2]
    rcases le_or_gt |y| (gammaStar η c_a S) with hy | hy
    · exact (reducedManipObj_opt_le_of_le hη hca hcm S hy hv ⟨hpb_ge, hpb.1.2⟩).1
    · exact (reducedManipObj_opt_le_all_Icc_of_gt hη hca hcm S hy hv hpb.1).1
  · exact condLossStar_le_of_mem hca S hfeas.1 hfeas.2

/-- When `|y| ≠ gammaStar η c_a S`, every feasible pair `pb` achieving
`condLossStar η c_a c_m S y v` has `pb.1 = optManipPubProb η c_a c_m S y v` and
`|pb.2| = optManipBias η c_a c_m S y v`. -/
theorem optManip_unique_abs {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {y v : ℝ} (hy : |y| ≠ gammaStar η c_a S) (hv : v ∈ Set.Icc 0 1)
    {pb : ℝ × ℝ} (hpb1 : pb.1 ∈ Set.Icc 0 1) (hpb2 : pb.1 - c_m * |pb.2| = v)
    (hopt : (posteriorWeight η S ^ 2 * (pb.2 ^ 2 - y ^ 2) + c_a) * pb.1 =
      condLossStar η c_a c_m S y v) :
    pb.1 = optManipPubProb η c_a c_m S y v ∧ |pb.2| = optManipBias η c_a c_m S y v := by
  obtain ⟨_, _, _, hach⟩ := optManip_mem_and_achieves hη hca hcm S y hv
  obtain ⟨_, _, hfeas_opt⟩ := optManipPubProb_mem_Icc_and_bias_nonneg η c_a hcm S y hv
  have heq_red : reducedManipObj η c_a c_m S y v pb.1 =
      reducedManipObj η c_a c_m S y v (optManipPubProb η c_a c_m S y v) := by
    rw [← manipExcessObj_eq_reduced hcm S ⟨hpb1, hpb2⟩,
      ← manipExcessObj_eq_reduced hcm S hfeas_opt]
    exact hopt.trans hach.symm
  have hp_eq : pb.1 = optManipPubProb η c_a c_m S y v := by
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · have hge : v ≤ pb.1 := by
        have hpos : 0 ≤ c_m * |pb.2| := by positivity
        linarith [hpb2]
      exact (reducedManipObj_opt_le_of_le hη hca hcm S hlt.le hv ⟨hge, hpb1.2⟩).2 hlt heq_red
    · exact (reducedManipObj_opt_le_all_Icc_of_gt hη hca hcm S hgt hv hpb1).2 heq_red
  refine ⟨hp_eq, ?_⟩
  rw [optManipBias_def, ← hp_eq]; field_simp [hcm.ne']; linarith [hpb2]

/-- When `|y| ≠ gammaStar η c_a S`, `(optManipPubProb, optManipBias)` is the unique feasible
minimizer of `condLossStar` with nonnegative bias `pb.2 ≥ 0`. -/
theorem optManip_unique_nonneg {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {y v : ℝ} (hy : |y| ≠ gammaStar η c_a S) (hv : v ∈ Set.Icc 0 1)
    {pb : ℝ × ℝ} (hpb1 : pb.1 ∈ Set.Icc 0 1) (hpb2 : pb.1 - c_m * |pb.2| = v)
    (hnonneg : 0 ≤ pb.2)
    (hopt : (posteriorWeight η S ^ 2 * (pb.2 ^ 2 - y ^ 2) + c_a) * pb.1 =
      condLossStar η c_a c_m S y v) :
    pb = (optManipPubProb η c_a c_m S y v, optManipBias η c_a c_m S y v) := by
  obtain ⟨hp_eq, hb_eq⟩ := optManip_unique_abs hη hca hcm S hy hv hpb1 hpb2 hopt
  ext
  · exact hp_eq
  · simpa [abs_of_nonneg hnonneg] using hb_eq

/-- Sign-symmetry counterexample for `condLossStar`: at `η = 1`, `c_a = 1`, `c_m = 1`, `S = 0`,
`y = 2`, `v = 1 / 2` (where `|y| = 2 ≠ 1 = gammaStar 1 1 0`), the distinct feasible pairs
`(1, 1 / 2)` and `(1, -1 / 2)` both achieve `condLossStar 1 1 1 0 2 (1 / 2)`. -/
theorem errata_eq10_sign_symmetry_two_minimizers :
    |(2 : ℝ)| ≠ gammaStar 1 1 0 ∧
      ((1 : ℝ), (1 / 2 : ℝ)) ≠ ((1 : ℝ), -(1 / 2 : ℝ)) ∧
      (1 : ℝ) ∈ Set.Icc 0 1 ∧ (1 : ℝ) - 1 * |(1 / 2 : ℝ)| = 1 / 2 ∧
      (1 : ℝ) - 1 * |-(1 / 2 : ℝ)| = 1 / 2 ∧
      (posteriorWeight 1 0 ^ 2 * ((1 / 2 : ℝ) ^ 2 - 2 ^ 2) + 1) * 1 =
        condLossStar 1 1 1 0 2 (1 / 2) ∧
      (posteriorWeight 1 0 ^ 2 * ((-(1 / 2 : ℝ)) ^ 2 - 2 ^ 2) + 1) * 1 =
        condLossStar 1 1 1 0 2 (1 / 2) := by
  have hγ : gammaStar 1 1 0 = 1 := by rw [gammaStar_def]; norm_num
  have hopt_p : optManipPubProb 1 1 1 0 2 (1 / 2) = 1 := by
    rw [optManipPubProb_def, hγ]
    split_ifs with hle
    · norm_num at hle
    · apply min_eq_left
      have hsqrt : (2 : ℝ) ≤ √((1 / 2 : ℝ) ^ 2 + 3 * 1 ^ 2 * (2 ^ 2 - 1 ^ 2)) :=
        calc (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ _ := Real.sqrt_le_sqrt (by norm_num)
      linarith
  have hopt_b : optManipBias 1 1 1 0 2 (1 / 2) = 1 / 2 := by
    rw [optManipBias_def, hopt_p]; norm_num
  have hach := (optManip_mem_and_achieves one_pos one_pos one_pos 0 2
    (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)).2.2.2
  rw [hopt_p, hopt_b] at hach
  refine ⟨by rw [hγ]; norm_num, by intro h; injection h with _ h2; norm_num at h2,
    by constructor <;> norm_num, by norm_num, by norm_num, hach, ?_⟩
  simpa using hach

/-- Closed-form expression for `condLossStar` when `|y| ≤ gammaStar η c_a S` and `v ∈ [0, 1]`. -/
theorem condLossStar_eq_of_le {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {y v : ℝ} (hy : |y| ≤ gammaStar η c_a S) (hv : v ∈ Set.Icc 0 1) :
    condLossStar η c_a c_m S y v = (c_a - posteriorWeight η S ^ 2 * y ^ 2) * v := by
  obtain ⟨_, _, _, hach⟩ := optManip_mem_and_achieves hη hca hcm S y hv
  have hp : optManipPubProb η c_a c_m S y v = v := by rw [optManipPubProb_def]; split_ifs; rfl
  have hb : optManipBias η c_a c_m S y v = 0 := by rw [optManipBias_def, hp, sub_self, zero_div]
  rw [← hach, hp, hb]; ring

/-- When `|y| = gammaStar η c_a S`, `condLossStar η c_a c_m S y v = 0` for all `v ∈ [0, 1]`. -/
theorem condLossStar_eq_zero_of_eq {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {y v : ℝ} (hy : |y| = gammaStar η c_a S) (hv : v ∈ Set.Icc 0 1) :
    condLossStar η c_a c_m S y v = 0 := by
  rw [condLossStar_eq_of_le hη hca hcm S hy.le hv,
    show y ^ 2 = gammaStar η c_a S ^ 2 by rw [← sq_abs y, hy],
    posteriorWeight_sq_mul_gammaStar_sq hη hca.le S, sub_self, zero_mul]

/-- When `|y| < gammaStar η c_a S` and `v ∈ (0, 1]`, `condLossStar η c_a c_m S y v > 0`. -/
theorem condLossStar_pos_of_lt {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {y v : ℝ} (hy : |y| < gammaStar η c_a S) (hv : v ∈ Set.Ioc 0 1) :
    0 < condLossStar η c_a c_m S y v := by
  rw [condLossStar_eq_of_le hη hca hcm S hy.le ⟨hv.1.le, hv.2⟩]
  have hca_eq := posteriorWeight_sq_mul_gammaStar_sq hη hca.le S
  have hw_pos : 0 < posteriorWeight η S ^ 2 := sq_pos_of_pos (posteriorWeight_pos_of_pos hη S)
  have hsq : y ^ 2 < gammaStar η c_a S ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  exact mul_pos (by nlinarith) hv.1

/-- When `|y| > gammaStar η c_a S` and `v ∈ (0, 1]`, `condLossStar η c_a c_m S y v < 0`. -/
theorem condLossStar_neg_of_gt {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {y v : ℝ} (hy : gammaStar η c_a S < |y|) (hv : v ∈ Set.Ioc 0 1) :
    condLossStar η c_a c_m S y v < 0 := by
  have hv_icc : v ∈ Set.Icc 0 1 := ⟨hv.1.le, hv.2⟩
  obtain ⟨_, _, hfeas_opt⟩ := optManipPubProb_mem_Icc_and_bias_nonneg η c_a hcm S y hv_icc
  obtain ⟨_, _, _, hach⟩ := optManip_mem_and_achieves hη hca hcm S y hv_icc
  have hle : condLossStar η c_a c_m S y v ≤ reducedManipObj η c_a c_m S y v v := by
    rw [← hach, manipExcessObj_eq_reduced hcm S hfeas_opt]
    exact (reducedManipObj_opt_le_all_Icc_of_gt hη hca hcm S hy hv_icc hv_icc).1
  have hneg : reducedManipObj η c_a c_m S y v v < 0 := by
    simp only [reducedManipObj, sub_self, zero_div, zero_pow two_ne_zero, zero_sub]
    have hca_eq := posteriorWeight_sq_mul_gammaStar_sq hη hca.le S
    have hw_pos : 0 < posteriorWeight η S ^ 2 := sq_pos_of_pos (posteriorWeight_pos_of_pos hη S)
    have hγ_pos : 0 < gammaStar η c_a S := gammaStar_pos_of_pos hη hca S
    have hsq : gammaStar η c_a S ^ 2 < y ^ 2 := by nlinarith [sq_abs y]
    exact mul_neg_of_neg_of_pos (by nlinarith) hv.1
  exact hle.trans_lt hneg

/-- Continuity of `v ↦ condLossStar η c_a c_m S y v` on `[0, 1]`. -/
theorem continuousOn_condLossStar {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) (y : ℝ) :
    ContinuousOn (condLossStar η c_a c_m S y) (Set.Icc 0 1) := by
  have hcont_p : Continuous (optManipPubProb η c_a c_m S y) := by
    rw [funext (optManipPubProb_def η c_a c_m S y)]
    split_ifs
    · exact continuous_id
    · fun_prop
  have hcont_b : Continuous (optManipBias η c_a c_m S y) := by
    rw [funext (optManipBias_def η c_a c_m S y)]
    exact (hcont_p.sub continuous_id).div_const c_m
  have hcont_obj : Continuous (fun v ↦
      (posteriorWeight η S ^ 2 * (optManipBias η c_a c_m S y v ^ 2 - y ^ 2) + c_a) *
        optManipPubProb η c_a c_m S y v) := by fun_prop
  exact hcont_obj.continuousOn.congr fun v hv ↦
    (optManip_mem_and_achieves hη hca hcm S y hv).2.2.2.symm

/-- Envelope derivative of `condLossStar` on `(0, 1)` when `|y| > gammaStar η c_a S`, which is
strictly negative. -/
theorem hasDerivAt_condLossStar_of_gt {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {y v₀ : ℝ} (hy : gammaStar η c_a S < |y|) (hv₀ : v₀ ∈ Set.Ioo 0 1) :
    HasDerivAt (condLossStar η c_a c_m S y)
        (-2 * posteriorWeight η S ^ 2 *
          (optManipPubProb η c_a c_m S y v₀ - v₀) * optManipPubProb η c_a c_m S y v₀ / c_m ^ 2)
        v₀ ∧
      -2 * posteriorWeight η S ^ 2 * (optManipPubProb η c_a c_m S y v₀ - v₀) *
        optManipPubProb η c_a c_m S y v₀ / c_m ^ 2 < 0 := by
  set L := condLossStar η c_a c_m S y
  set pOpt := optManipPubProb η c_a c_m S y
  let d : ℝ → ℝ := fun v ↦ -2 * posteriorWeight η S ^ 2 * (pOpt v - v) * pOpt v / c_m ^ 2
  have hd_cont : Continuous d := by
    have hp_cont : Continuous pOpt := by
      have : pOpt = fun v ↦
          min 1 ((2 * v + √(v ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - gammaStar η c_a S ^ 2))) / 3) := by
        ext v; simp [pOpt, optManipPubProb_def, not_le.mpr hy]
      rw [this]; fun_prop
    fun_prop
  have hL_eq : ∀ v ∈ Set.Icc 0 1, L v = reducedManipObj η c_a c_m S y v (pOpt v) := by
    intro v hv
    obtain ⟨_, _, hfeas⟩ := optManipPubProb_mem_Icc_and_bias_nonneg η c_a hcm S y hv
    obtain ⟨_, _, _, hach⟩ := optManip_mem_and_achieves hη hca hcm S y hv
    change condLossStar η c_a c_m S y v = reducedManipObj η c_a c_m S y v (pOpt v)
    rw [← hach]; exact manipExcessObj_eq_reduced hcm S hfeas
  have hquad_step : ∀ p u w : ℝ,
      reducedManipObj η c_a c_m S y u p - reducedManipObj η c_a c_m S y w p =
        (-2 * posteriorWeight η S ^ 2 * (p - w) * p / c_m ^ 2) * (u - w) +
          (posteriorWeight η S ^ 2 * p / c_m ^ 2) * (u - w) ^ 2 := by
    intro p u w; simp only [reducedManipObj]; field_simp [hcm.ne']; ring
  have hderiv : HasDerivAt L (d v₀) v₀ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont1 : ∀ᶠ v in nhds v₀, |d v - d v₀| < ε / 2 := by
      have htend : Filter.Tendsto (fun v ↦ |d v - d v₀|) (nhds v₀) (nhds 0) := by
        rw [← show |d v₀ - d v₀| = 0 by simp]
        exact (hd_cont.sub continuous_const).abs.continuousAt.tendsto
      exact htend.eventually (gt_mem_nhds (half_pos hε))
    set C : ℝ := posteriorWeight η S ^ 2 / c_m ^ 2 + 1
    have hcont2 : ∀ᶠ v in nhds v₀, C * |v - v₀| < ε / 2 := by
      have htend : Filter.Tendsto (fun v ↦ C * |v - v₀|) (nhds v₀) (nhds 0) := by
        rw [← show C * |v₀ - v₀| = 0 by simp]
        exact ((continuous_id.sub continuous_const).abs.const_mul C).continuousAt.tendsto
      exact htend.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [Icc_mem_nhds hv₀.1 hv₀.2, hcont1, hcont2] with v hv hd_lt hv_lt
    have hv₀_icc : v₀ ∈ Set.Icc 0 1 := ⟨hv₀.1.le, hv₀.2.le⟩
    obtain ⟨hp_v_icc, _, _⟩ := optManipPubProb_mem_Icc_and_bias_nonneg η c_a hcm S y hv
    obtain ⟨hp_v0_icc, _, _⟩ := optManipPubProb_mem_Icc_and_bias_nonneg η c_a hcm S y hv₀_icc
    have h_upper : L v - L v₀ - d v₀ * (v - v₀) ≤
        (posteriorWeight η S ^ 2 / c_m ^ 2) * (v - v₀) ^ 2 := by
      have hmin : L v ≤ reducedManipObj η c_a c_m S y v (pOpt v₀) := by
        rw [hL_eq v hv]
        exact (reducedManipObj_opt_le_all_Icc_of_gt hη hca hcm S hy hv
          ⟨hv₀.1.le.trans hp_v0_icc.1, hp_v0_icc.2⟩).1
      have hstep := hquad_step (pOpt v₀) v v₀
      rw [hL_eq v₀ hv₀_icc]
      have hsq_le : (posteriorWeight η S ^ 2 * pOpt v₀ / c_m ^ 2) * (v - v₀) ^ 2 ≤
          (posteriorWeight η S ^ 2 / c_m ^ 2) * (v - v₀) ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (sq_nonneg _) hp_v0_icc.2) (sq_nonneg _)) (sq_nonneg _)
      linarith
    have h_lower : (d v - d v₀) * (v - v₀) -
        (posteriorWeight η S ^ 2 / c_m ^ 2) * (v - v₀) ^ 2 ≤
        L v - L v₀ - d v₀ * (v - v₀) := by
      have hmin : L v₀ ≤ reducedManipObj η c_a c_m S y v₀ (pOpt v) := by
        rw [hL_eq v₀ hv₀_icc]
        exact (reducedManipObj_opt_le_all_Icc_of_gt hη hca hcm S hy hv₀_icc
          ⟨hv.1.trans hp_v_icc.1, hp_v_icc.2⟩).1
      have hstep := hquad_step (pOpt v) v₀ v
      rw [hL_eq v hv]
      have hsq_le : (posteriorWeight η S ^ 2 * pOpt v / c_m ^ 2) * (v₀ - v) ^ 2 ≤
          (posteriorWeight η S ^ 2 / c_m ^ 2) * (v - v₀) ^ 2 := by
        rw [show (v₀ - v) ^ 2 = (v - v₀) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (sq_nonneg _) hp_v_icc.2) (sq_nonneg _)) (sq_nonneg _)
      linarith
    simp only [Real.norm_eq_abs, smul_eq_mul]
    rw [show L v - L v₀ - (v - v₀) * d v₀ = L v - L v₀ - d v₀ * (v - v₀) by ring]
    have habs_bound : |L v - L v₀ - d v₀ * (v - v₀)| ≤
        (|d v - d v₀| + C * |v - v₀|) * |v - v₀| := by
      have h1 : |(d v - d v₀) * (v - v₀)| = |d v - d v₀| * |v - v₀| := abs_mul _ _
      have h2 : (posteriorWeight η S ^ 2 / c_m ^ 2) * (v - v₀) ^ 2 ≤ C * |v - v₀| * |v - v₀| := by
        rw [← sq_abs (v - v₀)]
        have : posteriorWeight η S ^ 2 / c_m ^ 2 ≤ C := by simp [C]
        nlinarith [sq_nonneg |v - v₀|]
      have h3 : 0 ≤ |d v - d v₀| * |v - v₀| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le ((d v - d v₀) * (v - v₀))],
        by linarith [le_abs_self ((d v - d v₀) * (v - v₀))]⟩
    exact habs_bound.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  refine ⟨hderiv, ?_⟩
  have hp_gt : v₀ < pOpt v₀ := by
    simp only [pOpt, optManipPubProb_def]
    split_ifs with hle
    · linarith
    · refine lt_min hv₀.2 ?_
      have hγ_pos : 0 < gammaStar η c_a S := gammaStar_pos_of_pos hη hca S
      have hD : 0 < y ^ 2 - gammaStar η c_a S ^ 2 := by nlinarith [sq_abs y]
      have hR : v₀ < √(v₀ ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - gammaStar η c_a S ^ 2)) :=
        calc v₀ = √(v₀ ^ 2) := (Real.sqrt_sq hv₀.1.le).symm
          _ < _ := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [mul_pos (sq_pos_of_pos hcm) hD])
      linarith
  have hw_pos : 0 < posteriorWeight η S ^ 2 := sq_pos_of_pos (posteriorWeight_pos_of_pos hη S)
  have hprod : 0 < (pOpt v₀ - v₀) * pOpt v₀ := mul_pos (sub_pos.mpr hp_gt) (hv₀.1.trans hp_gt)
  exact div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hcm)

/-- Derivative `0` of `condLossStar` on `(0, 1)` when `|y| = gammaStar η c_a S`. -/
theorem hasDerivAt_condLossStar_of_eq {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {y v₀ : ℝ} (hy : |y| = gammaStar η c_a S) (hv₀ : v₀ ∈ Set.Ioo 0 1) :
    HasDerivAt (condLossStar η c_a c_m S y) 0 v₀ :=
  (hasDerivAt_const v₀ (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds hv₀.1 hv₀.2) fun _ hv ↦
      condLossStar_eq_zero_of_eq hη hca hcm S hy hv)

/-- Positive constant derivative `c_a - ω^2 y^2 > 0` of `condLossStar` on `(0, 1)` when
`|y| < gammaStar η c_a S`. -/
theorem hasDerivAt_condLossStar_of_lt {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a) (hcm : 0 < c_m)
    (S : ℝ≥0) {y v₀ : ℝ} (hy : |y| < gammaStar η c_a S) (hv₀ : v₀ ∈ Set.Ioo 0 1) :
    HasDerivAt (condLossStar η c_a c_m S y) (c_a - posteriorWeight η S ^ 2 * y ^ 2) v₀ ∧
      0 < c_a - posteriorWeight η S ^ 2 * y ^ 2 := by
  have hderiv : HasDerivAt (fun v : ℝ ↦ (c_a - posteriorWeight η S ^ 2 * y ^ 2) * v)
      (c_a - posteriorWeight η S ^ 2 * y ^ 2) v₀ := by
    simpa using (hasDerivAt_id v₀).const_mul (c_a - posteriorWeight η S ^ 2 * y ^ 2)
  refine ⟨hderiv.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds hv₀.1 hv₀.2) fun _ hv ↦
      condLossStar_eq_of_le hη hca hcm S hy.le hv), ?_⟩
  have hca_eq := posteriorWeight_sq_mul_gammaStar_sq hη hca.le S
  have hw_pos : 0 < posteriorWeight η S ^ 2 := sq_pos_of_pos (posteriorWeight_pos_of_pos hη S)
  have hsq : y ^ 2 < gammaStar η c_a S ^ 2 := by nlinarith [sq_abs y, abs_nonneg y]
  nlinarith

/-- When `|y| > gammaStar η c_a S`, `condLossStar η c_a c_m S y` is strictly decreasing on
`[0, 1]`. -/
theorem strictAntiOn_condLossStar_of_gt {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a)
    (hcm : 0 < c_m) (S : ℝ≥0) {y : ℝ} (hy : gammaStar η c_a S < |y|) :
    StrictAntiOn (condLossStar η c_a c_m S y) (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (continuousOn_condLossStar hη hca hcm S y) ?_
  rw [interior_Icc]
  intro v hv
  obtain ⟨hd, hneg⟩ := hasDerivAt_condLossStar_of_gt hη hca hcm S hy hv
  rwa [hd.deriv]

/-- When `|y| < gammaStar η c_a S`, `condLossStar η c_a c_m S y` is strictly increasing on
`[0, 1]`. -/
theorem strictMonoOn_condLossStar_of_lt {η c_a c_m : ℝ} (hη : 0 < η) (hca : 0 < c_a)
    (hcm : 0 < c_m) (S : ℝ≥0) {y : ℝ} (hy : |y| < gammaStar η c_a S) :
    StrictMonoOn (condLossStar η c_a c_m S y) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuousOn_condLossStar hη hca hcm S y) ?_
  rw [interior_Icc]
  intro v hv
  obtain ⟨hd, hpos⟩ := hasDerivAt_condLossStar_of_lt hη hca hcm S hy hv
  rwa [hd.deriv]

end Papers.arxiv_2504_21156
