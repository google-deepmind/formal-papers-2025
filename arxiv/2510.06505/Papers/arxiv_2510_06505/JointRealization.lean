module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Momin Abbas, Ali Falahati, Hossein Goli,
   Mohammad Mohammadi Amiri, "Medix: Out-of-Distribution Detection from Unlabeled Wild Data via
   Robust Gradient Statistics", arXiv:2510.06505 (v2), https://arxiv.org/abs/2510.06505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06505.TwoSidedGuarantees
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Concrete Non-Degenerate Joint Huber Realization

Constructs an explicit product Bernoulli probability space (`m = 6000`, `d = 2`, `π = 2 / 5`,
`δ = 1 / 4`, `δ₁ = 1 / 4`, `σ = σ_out = 1`, `ε = 5`, `Δ = 9`, `μ₄ = 1`) with non-constant Huber
contamination indicators and non-constant Rademacher-perturbed InD and separated OOD gradient
vectors, verifying joint satisfiability of all hypotheses of Theorems 4.2 and 4.4, Corollary 4.5,
and directly instantiating both unconditional two-sided `idealEWMFilter` guarantees of
`arXiv:2510.06505v2` with nontrivial probability lower bound `≥ 1 / 2` and error bounds `< 1`.

## Main declarations

- `Papers.«arxiv-2510.06505».exists_joint_medix_huber_realization`: explicit non-degenerate
  product probability space inhabiting all theorem and corollary hypotheses simultaneously.
- `Papers.«arxiv-2510.06505».exists_joint_medix_huber_idealEWMFilter_guarantees`: direct
  instantiation of `two_sided_misclassification_bound_subgaussian_idealEWMFilter` and
  `two_sided_misclassification_bound_fourth_moments_idealEWMFilter` on that space with
  probability at least `1 / 2` and misclassification/retention error bounds strictly below `1`.

## Source correspondence

From `main.tex` (`arXiv:2510.06505v2`):

- Joint non-vacuity verification for Section 4 (`\label{ass:subgauss}`, `\label{ass:subgauss-out}`,
  `\label{thm:inlier_misclassification_bound}`, `\label{thm:outlier_misclassification_bound}`,
  `\label{cor:ref-acc-moment}`): `exists_joint_medix_huber_realization`,
  `exists_joint_medix_huber_idealEWMFilter_guarantees`.
-/

public section

namespace Papers.arxiv_2510_06505

open MeasureTheory ProbabilityTheory
open scoped NNReal

section JointNonVacuity

private abbrev JointSampleOmega : Type :=
  (Fin 6000 → Bool) × (Fin 6000 → Fin 2 → Bool) × (Fin 6000 → Fin 2 → Bool)

private noncomputable def twoFifthsUnitInterval : unitInterval := ⟨2 / 5, by norm_num, by norm_num⟩
private noncomputable def halfUnitInterval : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def jointIndMeasure : Measure (Fin 6000 → Bool) :=
  Measure.pi fun _ ↦ bernoulliMeasure true false twoFifthsUnitInterval

private noncomputable def jointCoordVecMeasure : Measure (Fin 6000 → Fin 2 → Bool) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ bernoulliMeasure true false halfUnitInterval

private noncomputable def jointSampleMeasure : Measure JointSampleOmega :=
  jointIndMeasure.prod (jointCoordVecMeasure.prod jointCoordVecMeasure)

private local instance instIsProbabilityMeasureJointInd :
    IsProbabilityMeasure jointIndMeasure := by
  dsimp [jointIndMeasure]
  infer_instance

private local instance instIsProbabilityMeasureJointCoord :
    IsProbabilityMeasure jointCoordVecMeasure := by
  dsimp [jointCoordVecMeasure]
  infer_instance

private local instance instIsProbabilityMeasureJointSample :
    IsProbabilityMeasure jointSampleMeasure := by
  dsimp [jointSampleMeasure]
  infer_instance

private def jointIsOutlier (i : Fin 6000) (ω : JointSampleOmega) : Bool := ω.1 i

private noncomputable def rademacherCoord (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def jointInlierGrad (i : Fin 6000) (ω : JointSampleOmega) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ rademacherCoord (ω.2.1 i j)

private noncomputable def jointOutlierGrad (i : Fin 6000) (ω : JointSampleOmega) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun j : Fin 2 ↦ 9 + rademacherCoord (ω.2.2 i j)

private noncomputable def jointGBar : EuclideanSpace ℝ (Fin 2) := 0

private noncomputable def jointMuOut : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 9)

private lemma hasSubgaussianMGF_bernoulliSign :
    HasSubgaussianMGF (fun b : Bool ↦ rademacherCoord b) ⟨1, by norm_num⟩
      (bernoulliMeasure true false halfUnitInterval) := by
  have hzero :
      ∫ b : Bool, rademacherCoord b ∂(bernoulliMeasure true false halfUnitInterval) = 0 := by
    rw [integral_bernoulliMeasure]
    simp [halfUnitInterval, rademacherCoord]
    ring
  have hIcc : ∀ᵐ b ∂(bernoulliMeasure true false halfUnitInterval),
      rademacherCoord b ∈ Set.Icc (-1 : ℝ) 1 := ae_of_all _ fun b ↦ by
    cases b <;> norm_num [rademacherCoord]
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero measurable_from_top.aemeasurable
    hIcc hzero
  have hc : ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = ⟨1, by norm_num⟩ :=
    Subtype.ext (by norm_num [Real.nnNorm_of_nonneg])
  rwa [hc] at hsub

private lemma iIndepFun_comp_fst {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {ι : Type*} {β : ι → Type*} {mβ : ∀ i, MeasurableSpace (β i)} {f : (i : ι) → Ω₁ → β i}
    (hf : iIndepFun f μ₁) : iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ f i ω.1) (μ₁.prod μ₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S s hs
  have hpre : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' s i) =
      (⋂ i ∈ S, (fun x : Ω₁ ↦ f i x) ⁻¹' s i) ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp
  have hpre_i (i : ι) : (fun ω : Ω₁ × Ω₂ ↦ f i ω.1) ⁻¹' s i =
      ((fun x : Ω₁ ↦ f i x) ⁻¹' s i) ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp
  rw [hpre, Measure.prod_prod, measure_univ, mul_one, hf S hs]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hpre_i, Measure.prod_prod, measure_univ, mul_one]

private lemma iIndepFun_comp_snd {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [SFinite μ₂]
    {ι : Type*} {β : ι → Type*} {mβ : ∀ i, MeasurableSpace (β i)} {f : (i : ι) → Ω₂ → β i}
    (hf : iIndepFun f μ₂) : iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ f i ω.2) (μ₁.prod μ₂) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S s hs
  have hpre : (⋂ i ∈ S, (fun ω : Ω₁ × Ω₂ ↦ f i ω.2) ⁻¹' s i) =
      Set.univ ×ˢ (⋂ i ∈ S, (fun y : Ω₂ ↦ f i y) ⁻¹' s i) := by
    ext ⟨x, y⟩; simp
  have hpre_i (i : ι) : (fun ω : Ω₁ × Ω₂ ↦ f i ω.2) ⁻¹' s i =
      Set.univ ×ˢ ((fun y : Ω₂ ↦ f i y) ⁻¹' s i) := by
    ext ⟨x, y⟩; simp
  rw [hpre, Measure.prod_prod, measure_univ, one_mul, hf S hs]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hpre_i, Measure.prod_prod, measure_univ, one_mul]

private lemma identDistrib_of_measurePreserving {α γ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure γ} {f₁ f₂ : α → γ}
    (h1 : MeasurePreserving f₁ μ ν) (h2 : MeasurePreserving f₂ μ ν) :
    IdentDistrib f₁ f₂ μ μ where
  aemeasurable_fst := h1.aemeasurable
  aemeasurable_snd := h2.aemeasurable
  map_eq := h1.map_eq.trans h2.map_eq.symm

private lemma hasSubgaussianMGF_comp_measurePreserving {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {f : Ω₁ → Ω₂} {X : Ω₂ → ℝ}
    {c : ℝ≥0} (hf : MeasurePreserving f μ₁ μ₂) (hX : HasSubgaussianMGF X c μ₂) :
    HasSubgaussianMGF (fun ω ↦ X (f ω)) c μ₁ := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have h_int : Integrable (fun x ↦ Real.exp (t * X x)) (μ₁.map f) := by
      rw [hf.map_eq]; exact hX.integrable_exp_mul t
    exact (integrable_map_measure h_int.aestronglyMeasurable hf.aemeasurable).mp h_int
  · have h_int2 : AEStronglyMeasurable (fun y ↦ Real.exp (t * X y)) (μ₁.map f) := by
      rw [hf.map_eq]; exact (hX.integrable_exp_mul t).aestronglyMeasurable
    have h_eq : mgf (fun ω ↦ X (f ω)) μ₁ t = mgf X μ₂ t := by
      calc
        mgf (fun ω ↦ X (f ω)) μ₁ t = mgf X (μ₁.map f) t :=
          (mgf_map hf.aemeasurable h_int2).symm
        _ = mgf X μ₂ t := by rw [hf.map_eq]
    rw [h_eq]
    exact hX.mgf_le t

private lemma joint_u_lt_inv_64 :
    √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))) < 1 / 64 := by
  have h8 : (2 / (1 / 4 : ℝ)) = (2 : ℝ) ^ 3 := by norm_num
  have hlog : Real.log (2 / (1 / 4 : ℝ)) < 21 / 10 := by
    rw [h8, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hdiv : Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ)) < (1 / 64 : ℝ) ^ 2 := by
    linarith
  exact (Real.sqrt_lt' (by norm_num)).mpr (by simpa [pow_two] using hdiv)

private lemma joint_exp_neg_eight_lt : Real.exp (-8 : ℝ) < 1 / 256 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp8 : (256 : ℝ) < Real.exp 8 := by
    have hpow := pow_lt_pow_left₀ hexp1 (by positivity) (by norm_num : 8 ≠ 0)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  rw [show (-8 : ℝ) = -(8 : ℝ) by ring, Real.exp_neg]
  simpa [one_div] using (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp8

private lemma jointSample_properties :
    (∃ ω₁ ω₂ : JointSampleOmega, jointIsOutlier 0 ω₁ ≠ jointIsOutlier 0 ω₂) ∧
    (∃ (i : Fin 6000) (j : Fin 2) (ω₁ ω₂ : JointSampleOmega),
      (jointInlierGrad i ω₁).ofLp j ≠ (jointInlierGrad i ω₂).ofLp j) ∧
    (∃ (i : Fin 6000) (j : Fin 2) (ω₁ ω₂ : JointSampleOmega),
      (jointOutlierGrad i ω₁).ofLp j ≠ (jointOutlierGrad i ω₂).ofLp j) ∧
    IsHuberIndicatorFamily jointIsOutlier (2 / 5) jointSampleMeasure ∧
    IsSubgaussianInlierFamily jointInlierGrad jointGBar 1 jointSampleMeasure ∧
    IsSeparatedSubgaussianOutlierFamily jointOutlierGrad jointGBar jointMuOut 1 9
      jointSampleMeasure ∧
    (∀ i : Fin 6000, Measurable (jointInlierGrad i)) ∧
    (∀ i : Fin 6000, Measurable (jointOutlierGrad i)) ∧
    IndepFun (fun ω (i : Fin 6000) ↦ jointIsOutlier i ω)
      (fun ω (i : Fin 6000) ↦ jointInlierGrad i ω) jointSampleMeasure ∧
    IndepFun (fun ω (i : Fin 6000) ↦ jointIsOutlier i ω)
      (fun ω (i : Fin 6000) ↦ jointOutlierGrad i ω) jointSampleMeasure ∧
    (5 : ℝ) ∈ Set.Ioo (1 * √(2 * Real.log (4 * 2 * 6000 / (1 / 4)))) 9 ∧
    (2 * Real.log (2 / (1 / 4 : ℝ)) / (1 - (2 / 5 : ℝ)) ^ 2 ≤ 6000) ∧
    (2 * Real.log (2 / (1 / 4 : ℝ)) / (2 / 5 : ℝ) ^ 2 ≤ 6000) ∧
    (∀ᵐ ω ∂jointSampleMeasure,
      ω ∈ referenceEWMAccurateEvent jointIsOutlier jointInlierGrad jointOutlierGrad jointGBar 5) ∧
    (1 : ℝ) / (5 : ℝ) ^ 4 < 1 / 2 ∧
    (∀ (i : Fin 6000) (j : Fin 2),
      Integrable (fun ω ↦ ((jointInlierGrad i ω).ofLp j - jointGBar.ofLp j) ^ 4)
        jointSampleMeasure ∧
      ∫ ω, ((jointInlierGrad i ω).ofLp j - jointGBar.ofLp j) ^ 4 ∂jointSampleMeasure ≤
        (1 : ℝ)) := by
  have hm_ind_eval : ∀ i : Fin 6000,
      MeasurePreserving (fun b : Fin 6000 → Bool ↦ b i) jointIndMeasure
        (bernoulliMeasure true false twoFifthsUnitInterval) := fun i ↦
    measurePreserving_eval (fun _ ↦ bernoulliMeasure true false twoFifthsUnitInterval) i
  have hm_coord_eval : ∀ i : Fin 6000,
      MeasurePreserving (fun c : Fin 6000 → Fin 2 → Bool ↦ c i) jointCoordVecMeasure
        (Measure.pi fun _ ↦ bernoulliMeasure true false halfUnitInterval) := fun i ↦
    measurePreserving_eval (fun _ ↦ Measure.pi fun _ ↦ bernoulliMeasure true false halfUnitInterval)
      i
  have hm_in_full : ∀ (i : Fin 6000),
      MeasurePreserving (fun ω : JointSampleOmega ↦ ω.2.1 i) jointSampleMeasure
        (Measure.pi fun _ ↦ bernoulliMeasure true false halfUnitInterval) := fun i ↦
    (hm_coord_eval i).comp (measurePreserving_fst.comp measurePreserving_snd)
  have hm_out_full : ∀ (i : Fin 6000),
      MeasurePreserving (fun ω : JointSampleOmega ↦ ω.2.2 i) jointSampleMeasure
        (Measure.pi fun _ ↦ bernoulliMeasure true false halfUnitInterval) := fun i ↦
    (hm_coord_eval i).comp (measurePreserving_snd.comp measurePreserving_snd)
  have hrad_meas : Measurable (fun v : Fin 2 → Bool ↦
      (WithLp.toLp 2 fun j : Fin 2 ↦ rademacherCoord (v j) : EuclideanSpace ℝ (Fin 2))) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
      (measurable_from_top (f := fun b : Bool ↦ rademacherCoord b)).comp (measurable_pi_apply j))
  have hrad9_meas : Measurable (fun v : Fin 2 → Bool ↦
      (WithLp.toLp 2 fun j : Fin 2 ↦ 9 + rademacherCoord (v j) : EuclideanSpace ℝ (Fin 2))) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦
      (measurable_from_top (f := fun b : Bool ↦ 9 + rademacherCoord b)).comp
        (measurable_pi_apply j))
  have hMeasIn : ∀ i : Fin 6000, Measurable (jointInlierGrad i) := fun i ↦
    hrad_meas.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  have hMeasOut : ∀ i : Fin 6000, Measurable (jointOutlierGrad i) := fun i ↦
    hrad9_meas.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have hHuber : IsHuberIndicatorFamily jointIsOutlier (2 / 5) jointSampleMeasure := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · exact iIndepFun_comp_fst (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
    · intro i
      exact (measurable_pi_apply i).comp measurable_fst
    · intro i
      have mp : MeasurePreserving (fun ω : JointSampleOmega ↦ ω.1 i) jointSampleMeasure
          (bernoulliMeasure true false twoFifthsUnitInterval) :=
        (hm_ind_eval i).comp
          (measurePreserving_fst (μ := jointIndMeasure)
            (ν := jointCoordVecMeasure.prod jointCoordVecMeasure))
      have hpre : {ω : JointSampleOmega | jointIsOutlier i ω = true} =
          (fun ω : JointSampleOmega ↦ ω.1 i) ⁻¹' {true} := rfl
      rw [hpre, measureReal_def, ← Measure.map_apply mp.measurable (measurableSet_singleton true),
        mp.map_eq]
      simp [twoFifthsUnitInterval]
  have hInSubG : IsSubgaussianInlierFamily jointInlierGrad jointGBar 1 jointSampleMeasure := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · have hpi : iIndepFun (fun (i : Fin 6000) (c : Fin 6000 → Fin 2 → Bool) ↦
          (WithLp.toLp 2 fun j ↦ rademacherCoord (c i j) : EuclideanSpace ℝ (Fin 2)))
          jointCoordVecMeasure :=
        (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp _ fun _ ↦ hrad_meas
      exact iIndepFun_comp_snd (iIndepFun_comp_fst hpi)
    · intro i i'
      exact (identDistrib_of_measurePreserving (hm_in_full i) (hm_in_full i')).comp hrad_meas
    · intro i j
      have mp_coord : MeasurePreserving (fun ω : JointSampleOmega ↦ ω.2.1 i j) jointSampleMeasure
          (bernoulliMeasure true false halfUnitInterval) :=
        (measurePreserving_eval (fun _ ↦ bernoulliMeasure true false halfUnitInterval) j).comp
          (hm_in_full i)
      have hcone : (⟨1 ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = ⟨1, by norm_num⟩ := by ext; norm_num
      have heq : (fun ω : JointSampleOmega ↦ (jointInlierGrad i ω).ofLp j - jointGBar.ofLp j) =
          fun ω ↦ rademacherCoord (ω.2.1 i j) := by
        ext ω; simp [jointInlierGrad, jointGBar]
      rw [hcone, heq]
      exact hasSubgaussianMGF_comp_measurePreserving mp_coord hasSubgaussianMGF_bernoulliSign
  have hOutSubG : IsSeparatedSubgaussianOutlierFamily jointOutlierGrad jointGBar jointMuOut 1 9
      jointSampleMeasure := by
    have hsep : (9 : ℝ) * √(2 : ℝ) ≤ ‖jointMuOut - jointGBar‖ := by
      have hnorm : ‖jointMuOut - jointGBar‖ = 9 * √(2 : ℝ) := by
        dsimp only [jointGBar]
        rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [jointMuOut, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
        rw [show (9 : ℝ) ^ 2 + 9 ^ 2 = 9 ^ 2 * 2 by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      linarith
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, hsep⟩
    · have hpi : iIndepFun (fun (i : Fin 6000) (c : Fin 6000 → Fin 2 → Bool) ↦
          (WithLp.toLp 2 fun j ↦ 9 + rademacherCoord (c i j) : EuclideanSpace ℝ (Fin 2)))
          jointCoordVecMeasure :=
        (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp _ fun _ ↦ hrad9_meas
      exact iIndepFun_comp_snd (iIndepFun_comp_snd hpi)
    · intro i i'
      exact (identDistrib_of_measurePreserving (hm_out_full i) (hm_out_full i')).comp hrad9_meas
    · intro i j
      have mp_coord : MeasurePreserving (fun ω : JointSampleOmega ↦ ω.2.2 i j) jointSampleMeasure
          (bernoulliMeasure true false halfUnitInterval) :=
        (measurePreserving_eval (fun _ ↦ bernoulliMeasure true false halfUnitInterval) j).comp
          (hm_out_full i)
      have hcone : (⟨1 ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = ⟨1, by norm_num⟩ := by ext; norm_num
      have heq : (fun ω : JointSampleOmega ↦ (jointOutlierGrad i ω).ofLp j - jointMuOut.ofLp j) =
          fun ω ↦ rademacherCoord (ω.2.2 i j) := by
        ext ω; simp [jointOutlierGrad, jointMuOut]
      rw [hcone, heq]
      exact hasSubgaussianMGF_comp_measurePreserving mp_coord hasSubgaussianMGF_bernoulliSign
  have hIndBase : IndepFun (fun ω : JointSampleOmega ↦ ω.1) (fun ω : JointSampleOmega ↦ ω.2)
      jointSampleMeasure :=
    indepFun_prod (measurable_id (α := Fin 6000 → Bool))
      (measurable_id (α := (Fin 6000 → Fin 2 → Bool) × (Fin 6000 → Fin 2 → Bool)))
  have hIndInMix : IndepFun (fun ω (i : Fin 6000) ↦ jointIsOutlier i ω)
      (fun ω (i : Fin 6000) ↦ jointInlierGrad i ω) jointSampleMeasure :=
    hIndBase.comp measurable_id
      ((measurable_pi_iff.mpr fun i ↦ hrad_meas.comp (measurable_pi_apply i)).comp measurable_fst)
  have hIndOutMix : IndepFun (fun ω (i : Fin 6000) ↦ jointIsOutlier i ω)
      (fun ω (i : Fin 6000) ↦ jointOutlierGrad i ω) jointSampleMeasure :=
    hIndBase.comp measurable_id
      ((measurable_pi_iff.mpr fun i ↦ hrad9_meas.comp (measurable_pi_apply i)).comp measurable_snd)
  have hacc_all : ∀ ω : JointSampleOmega,
      ω ∈ referenceEWMAccurateEvent jointIsOutlier jointInlierGrad jointOutlierGrad
        jointGBar 5 := by
    intro ω
    rw [mem_referenceEWMAccurateEvent]
    intro hne
    rw [ewmDeviation_def, coordinateSampleMedian_inlierSet_wildGradient]
    refine norm_coordinateSampleMedian_sub_lt_sqrt_mul (Nat.succ_pos 1) (by norm_num) fun j ↦ ?_
    have hbd : |finsetSampleMedian (inlierSet jointIsOutlier ω)
        (fun i ↦ (jointInlierGrad i ω).ofLp j) - jointGBar.ofLp j| ≤ 1 := by
      refine abs_finsetSampleMedian_sub_le_of_forall hne fun i _ ↦ ?_
      simp only [jointInlierGrad, jointGBar]
      cases ω.2.1 i j <;> norm_num [rademacherCoord]
    linarith
  have hm_out_cond : 2 * Real.log (2 / (1 / 4 : ℝ)) / (2 / 5 : ℝ) ^ 2 ≤ 6000 := by
    have h8 : (2 / (1 / 4 : ℝ)) = (2 : ℝ) ^ 3 := by norm_num
    have hlog8_le : Real.log (2 / (1 / 4 : ℝ)) ≤ 3 := by
      rw [h8, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    have hdiv : 2 * Real.log (2 / (1 / 4 : ℝ)) / (2 / 5 : ℝ) ^ 2 ≤ 2 * 3 / (2 / 5 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hm_in_cond : 2 * Real.log (2 / (1 / 4 : ℝ)) / (1 - (2 / 5 : ℝ)) ^ 2 ≤ 6000 := by
    refine le_trans ?_ hm_out_cond
    refine div_le_div_of_nonneg_left (mul_nonneg two_pos.le (Real.log_nonneg (by norm_num)))
      (by norm_num) (by norm_num)
  have hε_mem : (5 : ℝ) ∈ Set.Ioo (1 * √(2 * Real.log (4 * 2 * 6000 / (1 / 4)))) 9 := by
    have hle_pow : (4 * 2 * 6000 / (1 / 4 : ℝ)) ≤ (2 : ℝ) ^ 18 := by norm_num
    have hlog_lt : 2 * Real.log (4 * 2 * 6000 / (1 / 4 : ℝ)) < 25 := by
      have hlog_le : Real.log (4 * 2 * 6000 / (1 / 4 : ℝ)) ≤ Real.log ((2 : ℝ) ^ 18) :=
        Real.log_le_log (by norm_num) hle_pow
      rw [Real.log_pow] at hlog_le
      norm_num at hlog_le
      linarith [Real.log_two_lt_d9]
    have hsqrt_lt : 1 * √(2 * Real.log (4 * 2 * 6000 / (1 / 4 : ℝ))) < 5 := by
      rw [one_mul]
      refine (Real.sqrt_lt_sqrt (mul_nonneg two_pos.le (Real.log_nonneg (by norm_num)))
        hlog_lt).trans_eq ?_
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact ⟨hsqrt_lt, by norm_num⟩
  have hw1 : ∃ ω₁ ω₂ : JointSampleOmega, jointIsOutlier 0 ω₁ ≠ jointIsOutlier 0 ω₂ :=
    ⟨⟨fun _ ↦ true, fun _ _ ↦ false, fun _ _ ↦ false⟩,
      ⟨fun _ ↦ false, fun _ _ ↦ false, fun _ _ ↦ false⟩, by simp [jointIsOutlier]⟩
  have hw2 : ∃ (i : Fin 6000) (j : Fin 2) (ω₁ ω₂ : JointSampleOmega),
      (jointInlierGrad i ω₁).ofLp j ≠ (jointInlierGrad i ω₂).ofLp j :=
    ⟨0, 0, ⟨fun _ ↦ false, fun _ _ ↦ true, fun _ _ ↦ false⟩,
      ⟨fun _ ↦ false, fun _ _ ↦ false, fun _ _ ↦ false⟩,
      by norm_num [jointInlierGrad, rademacherCoord]⟩
  have hw3 : ∃ (i : Fin 6000) (j : Fin 2) (ω₁ ω₂ : JointSampleOmega),
      (jointOutlierGrad i ω₁).ofLp j ≠ (jointOutlierGrad i ω₂).ofLp j :=
    ⟨0, 0, ⟨fun _ ↦ false, fun _ _ ↦ false, fun _ _ ↦ true⟩,
      ⟨fun _ ↦ false, fun _ _ ↦ false, fun _ _ ↦ false⟩,
      by norm_num [jointOutlierGrad, rademacherCoord]⟩
  have hmom4 : ∀ (i : Fin 6000) (j : Fin 2),
      Integrable (fun ω ↦ ((jointInlierGrad i ω).ofLp j - jointGBar.ofLp j) ^ 4)
        jointSampleMeasure ∧
      ∫ ω, ((jointInlierGrad i ω).ofLp j - jointGBar.ofLp j) ^ 4 ∂jointSampleMeasure ≤
        (1 : ℝ) := by
    intro i j
    have hfun : (fun ω : JointSampleOmega ↦
        ((jointInlierGrad i ω).ofLp j - jointGBar.ofLp j) ^ 4) = fun _ ↦ (1 : ℝ) := by
      ext ω
      simp only [jointInlierGrad, jointGBar]
      cases ω.2.1 i j <;> norm_num [rademacherCoord]
    rw [hfun]
    exact ⟨integrable_const _, by simp⟩
  exact ⟨hw1, hw2, hw3, hHuber, hInSubG, hOutSubG, hMeasIn, hMeasOut, hIndInMix, hIndOutMix,
    hε_mem, hm_in_cond, hm_out_cond, ae_of_all _ hacc_all, by norm_num, hmom4⟩

/-- Concrete non-degenerate joint realization (`m = 6000`, `d = 2`, `π = 2 / 5`, `δ = 1 / 4`,
`σ = σ_out = 1`, `ε = 5`, `Δ = 9`, `μ₄ = 1`): constructs a genuine product Bernoulli space where
`isOutlier`, `G_in`, and `G_out` are non-constant random variables and all hypotheses of
Theorems 4.2 and 4.4, Corollary 4.5, and both unconditional two-sided guarantees hold
simultaneously. -/
theorem exists_joint_medix_huber_realization :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (isOutlier : Fin 6000 → Ω → Bool)
      (G_in G_out : Fin 6000 → Ω → EuclideanSpace ℝ (Fin 2))
      (g_bar μ_out : EuclideanSpace ℝ (Fin 2)),
      (∃ ω₁ ω₂ : Ω, isOutlier 0 ω₁ ≠ isOutlier 0 ω₂) ∧
      (∃ (i : Fin 6000) (j : Fin 2) (ω₁ ω₂ : Ω), (G_in i ω₁).ofLp j ≠ (G_in i ω₂).ofLp j) ∧
      (∃ (i : Fin 6000) (j : Fin 2) (ω₁ ω₂ : Ω), (G_out i ω₁).ofLp j ≠ (G_out i ω₂).ofLp j) ∧
      IsHuberIndicatorFamily isOutlier (2 / 5) P ∧
      IsSubgaussianInlierFamily G_in g_bar 1 P ∧
      IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out 1 9 P ∧
      (∀ i : Fin 6000, Measurable (G_in i)) ∧
      (∀ i : Fin 6000, Measurable (G_out i)) ∧
      IndepFun (fun ω (i : Fin 6000) ↦ isOutlier i ω) (fun ω (i : Fin 6000) ↦ G_in i ω) P ∧
      IndepFun (fun ω (i : Fin 6000) ↦ isOutlier i ω) (fun ω (i : Fin 6000) ↦ G_out i ω) P ∧
      (5 : ℝ) ∈ Set.Ioo (1 * √(2 * Real.log (4 * 2 * 6000 / (1 / 4)))) 9 ∧
      (2 * Real.log (2 / (1 / 4 : ℝ)) / (1 - (2 / 5 : ℝ)) ^ 2 ≤ 6000) ∧
      (2 * Real.log (2 / (1 / 4 : ℝ)) / (2 / 5 : ℝ) ^ 2 ≤ 6000) ∧
      (∀ᵐ ω ∂P, ω ∈ referenceEWMAccurateEvent isOutlier G_in G_out g_bar 5) ∧
      (1 : ℝ) / (5 : ℝ) ^ 4 < 1 / 2 ∧
      (∀ (i : Fin 6000) (j : Fin 2),
        Integrable (fun ω ↦ ((G_in i ω).ofLp j - g_bar.ofLp j) ^ 4) P ∧
          ∫ ω, ((G_in i ω).ofLp j - g_bar.ofLp j) ^ 4 ∂P ≤ (1 : ℝ)) :=
  ⟨JointSampleOmega, inferInstance, jointSampleMeasure, inferInstance, jointIsOutlier,
    jointInlierGrad, jointOutlierGrad, jointGBar, jointMuOut, jointSample_properties⟩

/-- Direct non-trivial instantiation of
`two_sided_misclassification_bound_subgaussian_idealEWMFilter` and
`two_sided_misclassification_bound_fourth_moments_idealEWMFilter` on the concrete
`m = 6000, d = 2, π = 2 / 5, δ = δ₁ = 1 / 4, σ = σ_out = 1, ε = 5, Δ = 9, μ₄ = 1` space:
all explicit Theorem 4.2 and 4.4 error bounds are strictly below `1` (the EWM deviation bound is
strictly below `5 √2`), the fourth-moment probability lower bound strictly exceeds `1 / 2`, and the
ideal EWM filter satisfies both simultaneous error bounds and the crisp `< 1` two-sided guarantee
with probability at least `1 / 2`. -/
theorem exists_joint_medix_huber_idealEWMFilter_guarantees :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (isOutlier : Fin 6000 → Ω → Bool)
      (G_in G_out : Fin 6000 → Ω → EuclideanSpace ℝ (Fin 2))
      (g_bar μ_out : EuclideanSpace ℝ (Fin 2)),
      let S_star : Ω → Finset (Fin 6000) := fun ω ↦
        idealEWMFilter (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar
          (inlierCount isOutlier ω)
      let errIn : ℝ := (2 / (1 - (2 / 5 : ℝ)) ^ 2) *
        √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))) + (2 / 5 : ℝ) / (1 - (2 / 5 : ℝ))
      let errEWM : ℝ :=
        (1 * √(2 * Real.log (4 * (2 : ℝ) * (6000 : ℝ) / (1 / 4 : ℝ)))) * √(2 : ℝ)
      let errOut : ℝ := 2 * (2 : ℝ) * Real.exp (-((9 : ℝ) - 5) ^ 2 / (2 * (1 : ℝ) ^ 2)) +
        (2 / (2 / 5 : ℝ) ^ 2) * √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))) +
        (1 - (2 / 5 : ℝ)) / (2 * (2 / 5 : ℝ))
      let pLB4 : ℝ := 1 - ((1 / 4 : ℝ) + (1 / 4 : ℝ) / 2 + 2 * (2 : ℝ) * Real.exp (-2 *
        ((6000 : ℝ) * (1 - (2 / 5 : ℝ) - √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))))) *
        (1 / 2 - (1 : ℝ) / (5 : ℝ) ^ 4) ^ 2))
      (∃ ω₁ ω₂ : Ω, isOutlier 0 ω₁ ≠ isOutlier 0 ω₂) ∧
      (∃ (i : Fin 6000) (j : Fin 2) (ω₁ ω₂ : Ω), (G_in i ω₁).ofLp j ≠ (G_in i ω₂).ofLp j) ∧
      (∃ (i : Fin 6000) (j : Fin 2) (ω₁ ω₂ : Ω), (G_out i ω₁).ofLp j ≠ (G_out i ω₂).ofLp j) ∧
      IsHuberIndicatorFamily isOutlier (2 / 5) P ∧
      IsSubgaussianInlierFamily G_in g_bar 1 P ∧
      IsSeparatedSubgaussianOutlierFamily G_out g_bar μ_out 1 9 P ∧
      errIn < 1 ∧ errEWM < 5 * √(2 : ℝ) ∧ errOut < 1 ∧ (1 / 2 : ℝ) < pLB4 ∧
      (1 / 2 : ℝ) ≤ P.real {ω |
        inlierMisclassificationRate (inlierSet isOutlier ω) (S_star ω) ≤ errIn ∧
        ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar (S_star ω) ≤ errEWM ∧
        outlierRetentionRate (outlierSet isOutlier ω) (S_star ω) ≤ errOut} ∧
      (1 / 2 : ℝ) ≤ P.real {ω | outlierRetentionRate (outlierSet isOutlier ω) (S_star ω) ≤
        errOut} ∧
      (1 / 2 : ℝ) ≤ P.real {ω |
        inlierMisclassificationRate (inlierSet isOutlier ω) (S_star ω) < 1 ∧
        ewmDeviation (fun i ↦ wildGradient isOutlier G_in G_out i ω) g_bar (S_star ω) <
          5 * √(2 : ℝ) ∧
        outlierRetentionRate (outlierSet isOutlier ω) (S_star ω) < 1} := by
  refine ⟨JointSampleOmega, inferInstance, jointSampleMeasure, inferInstance, jointIsOutlier,
    jointInlierGrad, jointOutlierGrad, jointGBar, jointMuOut, ?_⟩
  rcases jointSample_properties with
    ⟨hw1, hw2, hw3, hHuber, hInSubG, hOutSubG, hMeasIn, _, hIndInMix, hIndOutMix, hε_mem,
      hm_in_cond, hm_out_cond, _, hp4, hmom4⟩
  have hSubg := two_sided_misclassification_bound_subgaussian_idealEWMFilter
    (hd := Nat.succ_pos 1) hHuber ⟨by norm_num, by norm_num⟩ hInSubG hOutSubG hIndOutMix
    hε_mem.1 hε_mem.2 ⟨by norm_num, by norm_num⟩ hm_out_cond
  have hMom := two_sided_misclassification_bound_fourth_moments_idealEWMFilter
    (hd := Nat.succ_pos 1) hHuber ⟨by norm_num, by norm_num⟩ hInSubG.indep
    (fun i ↦ (hMeasIn i).aemeasurable) hIndInMix hOutSubG hIndOutMix
    ⟨lt_of_le_of_lt (mul_nonneg zero_le_one (Real.sqrt_nonneg _)) hε_mem.1, hε_mem.2⟩ hp4
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hm_out_cond hm_in_cond
    (fun i j ↦ (hmom4 i j).1) (fun i j ↦ (hmom4 i j).2)
  have hu := joint_u_lt_inv_64
  have hexp8 := joint_exp_neg_eight_lt
  have herrIn : (2 / (1 - (2 / 5 : ℝ)) ^ 2) *
      √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))) + (2 / 5 : ℝ) / (1 - (2 / 5 : ℝ)) < 1 := by
    nlinarith
  have herrEWM :
      (1 * √(2 * Real.log (4 * (2 : ℝ) * (6000 : ℝ) / (1 / 4 : ℝ)))) * √(2 : ℝ) <
        5 * √(2 : ℝ) :=
    mul_lt_mul_of_pos_right hε_mem.1 (Real.sqrt_pos.mpr two_pos)
  have hexp_out :
      Real.exp (-((9 : ℝ) - 5) ^ 2 / (2 * (1 : ℝ) ^ 2)) = Real.exp (-8 : ℝ) := by
    ring_nf
  have herrOut :
      2 * (2 : ℝ) * Real.exp (-((9 : ℝ) - 5) ^ 2 / (2 * (1 : ℝ) ^ 2)) +
        (2 / (2 / 5 : ℝ) ^ 2) * √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))) +
        (1 - (2 / 5 : ℝ)) / (2 * (2 / 5 : ℝ)) < 1 := by
    rw [hexp_out]
    nlinarith
  have hpLB4 : (1 / 2 : ℝ) <
      1 - ((1 / 4 : ℝ) + (1 / 4 : ℝ) / 2 + 2 * (2 : ℝ) * Real.exp (-2 *
        ((6000 : ℝ) * (1 - (2 / 5 : ℝ) - √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))))) *
        (1 / 2 - (1 : ℝ) / (5 : ℝ) ^ 4) ^ 2)) := by
    have hcoeff : 8 ≤ 2 *
        ((6000 : ℝ) * (1 - (2 / 5 : ℝ) - √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))))) *
        (1 / 2 - (1 : ℝ) / (5 : ℝ) ^ 4) ^ 2 := by
      have h1 : 1 / 2 < 1 - (2 / 5 : ℝ) - √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))) := by
        linarith
      have h2 : (1 / 16 : ℝ) ≤ (1 / 2 - (1 : ℝ) / (5 : ℝ) ^ 4) ^ 2 := by norm_num
      nlinarith
    have hexp_mom : Real.exp (-2 *
        ((6000 : ℝ) * (1 - (2 / 5 : ℝ) - √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))))) *
        (1 / 2 - (1 : ℝ) / (5 : ℝ) ^ 4) ^ 2) ≤ Real.exp (-8 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  have hSubg_half : (1 / 2 : ℝ) ≤ jointSampleMeasure.real {ω |
      inlierMisclassificationRate (inlierSet jointIsOutlier ω)
          (idealEWMFilter (fun i ↦ wildGradient jointIsOutlier jointInlierGrad jointOutlierGrad i ω)
            jointGBar (inlierCount jointIsOutlier ω)) ≤
        (2 / (1 - (2 / 5 : ℝ)) ^ 2) * √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))) +
          (2 / 5 : ℝ) / (1 - (2 / 5 : ℝ)) ∧
      ewmDeviation (fun i ↦ wildGradient jointIsOutlier jointInlierGrad jointOutlierGrad i ω)
          jointGBar
          (idealEWMFilter (fun i ↦ wildGradient jointIsOutlier jointInlierGrad jointOutlierGrad i ω)
            jointGBar (inlierCount jointIsOutlier ω)) ≤
        (1 * √(2 * Real.log (4 * (2 : ℝ) * (6000 : ℝ) / (1 / 4 : ℝ)))) * √(2 : ℝ) ∧
      outlierRetentionRate (outlierSet jointIsOutlier ω)
          (idealEWMFilter (fun i ↦ wildGradient jointIsOutlier jointInlierGrad jointOutlierGrad i ω)
            jointGBar (inlierCount jointIsOutlier ω)) ≤
        2 * (2 : ℝ) * Real.exp (-((9 : ℝ) - 5) ^ 2 / (2 * (1 : ℝ) ^ 2)) +
          (2 / (2 / 5 : ℝ) ^ 2) * √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))) +
          (1 - (2 / 5 : ℝ)) / (2 * (2 / 5 : ℝ))} := by
    have hnorm : (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 := by norm_num
    exact hnorm.symm.trans_le hSubg
  have hMom_half : (1 / 2 : ℝ) ≤ jointSampleMeasure.real {ω |
      outlierRetentionRate (outlierSet jointIsOutlier ω)
          (idealEWMFilter (fun i ↦ wildGradient jointIsOutlier jointInlierGrad jointOutlierGrad i ω)
            jointGBar (inlierCount jointIsOutlier ω)) ≤
        2 * (2 : ℝ) * Real.exp (-((9 : ℝ) - 5) ^ 2 / (2 * (1 : ℝ) ^ 2)) +
          (2 / (2 / 5 : ℝ) ^ 2) * √(Real.log (2 / (1 / 4 : ℝ)) / (2 * (6000 : ℝ))) +
          (1 - (2 / 5 : ℝ)) / (2 * (2 / 5 : ℝ))} :=
    hpLB4.le.trans (hMom.trans (measureReal_mono fun _ h ↦ h.2))
  have hStrict_half : (1 / 2 : ℝ) ≤ jointSampleMeasure.real {ω |
      inlierMisclassificationRate (inlierSet jointIsOutlier ω)
          (idealEWMFilter (fun i ↦ wildGradient jointIsOutlier jointInlierGrad jointOutlierGrad i ω)
            jointGBar (inlierCount jointIsOutlier ω)) < 1 ∧
      ewmDeviation (fun i ↦ wildGradient jointIsOutlier jointInlierGrad jointOutlierGrad i ω)
          jointGBar
          (idealEWMFilter (fun i ↦ wildGradient jointIsOutlier jointInlierGrad jointOutlierGrad i ω)
            jointGBar (inlierCount jointIsOutlier ω)) < 5 * √(2 : ℝ) ∧
      outlierRetentionRate (outlierSet jointIsOutlier ω)
          (idealEWMFilter (fun i ↦ wildGradient jointIsOutlier jointInlierGrad jointOutlierGrad i ω)
            jointGBar (inlierCount jointIsOutlier ω)) < 1} :=
    hSubg_half.trans (measureReal_mono fun _ ⟨h1, h2, h3⟩ ↦
      ⟨h1.trans_lt herrIn, h2.trans_lt herrEWM, h3.trans_lt herrOut⟩)
  exact ⟨hw1, hw2, hw3, hHuber, hInSubG, hOutSubG, herrIn, herrEWM, herrOut, hpLB4, hSubg_half,
    hMom_half, hStrict_half⟩

end JointNonVacuity

end Papers.arxiv_2510_06505
