module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Babenko, V. Kolesnyk, O. Kovalenko,
   "Some optimal recovery problems for operators on classes of L-space valued functions",
   arXiv:2508.18747 (v1), https://arxiv.org/abs/2508.18747v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18747.SimpleIntegration
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Lebesgue Integration in $L$-Spaces ($B(T, X)$) and Integral $(\lambda, \varphi)$-Operators

Lebesgue integral `lIntegral` / `setLIntegral` on $B(T, X)$ via a convexifying operator $P$,
Properties 1–4, agreement with the Bochner integral on separable Banach spaces, signed-lift
integration formulas, and $(P, \varphi)$-operator structure (`arXiv:2508.18747v1`).

## Main declarations
* `integrable_dist_boundedMeasurableFun`, `integrable_boundedMeasurableFun`, `lIntegral`,
  `setLIntegral`, `lIntegral_linear`, `dist_lIntegral_le`, `isConvexElem_lIntegral`,
  `apply_lIntegral_eq`, `lIntegral_compConvexifying`, `setLIntegral_union`,
  `setLIntegral_biUnion_finset`, `setLIntegral_indicator_smulFun`.
* `lIntegral_id_eq_integral`, `setLIntegral_id_eq_setIntegral`.
* `lIntegral_signedLift`, `setLIntegral_signedLift`, `signedLift_hoelder_and_lIntegral`,
  `nonneg_smul_hoelder_and_lIntegral`, `integralFunctional`, `isLambdaPhiOperator_setLIntegral`,
  `isLambdaPhiOperator_lIntegral`.

## Source correspondence
* Section 2.3 (equation (2), `output.tex:65`, Properties 1–4, Bochner agreement): `lIntegral`,
  `setLIntegral`, `lIntegral_linear`, `dist_lIntegral_le`, `apply_lIntegral_eq`,
  `lIntegral_compConvexifying`, `setLIntegral_union`, `setLIntegral_biUnion_finset`,
  `lIntegral_id_eq_integral`.
* Sections 2.4–2.5 (Lemma 5, `output.tex:343`, Example 1): `lIntegral_signedLift`,
  `setLIntegral_signedLift`, `signedLift_hoelder_and_lIntegral`,
  `nonneg_smul_hoelder_and_lIntegral`, `integralFunctional`, `isLambdaPhiOperator_setLIntegral`.

## Formalization Notes
None.
-/

public section

open Filter TopologicalSpace
open MeasureTheory (Measure IsFiniteMeasure Integrable AEStronglyMeasurable SimpleFunc)
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_18747

/-! ### 1. Lebesgue Integral in $L$-Spaces ($B(T, X)$) and Properties 1–4 -/

section BoundedIntegrability

variable {T X : Type*} [MeasurableSpace T] [MetricSpace X] [SeparableSpace X]

/-- Pointwise distance between bounded `M(T, X)` maps into separable `X` is integrable. -/
theorem integrable_dist_of_boundedMeasurable (μ : Measure T) [IsFiniteMeasure μ] {f g : T → X}
    (hf_meas : IsDistMeasurable f) (hg_meas : IsDistMeasurable g)
    (hf_bdd : IsMetricBounded f) (hg_bdd : IsMetricBounded g) :
    Integrable (fun t ↦ dist (f t) (g t)) μ := by
  rcases isMetricBounded_iff.mp hf_bdd with ⟨C₁, _, x₀, hfC⟩
  rcases hg_bdd.exists_lt x₀ with ⟨C₂, _, hgC⟩
  refine Integrable.mono' (MeasureTheory.integrable_const (C₁ + C₂))
    (hf_meas.dist hg_meas).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  exact (dist_triangle_right (f t) (g t) x₀).trans (add_lt_add (hfC t) (hgC t)).le

/-- Pointwise distance between `f, g ∈ B(T, X)` (separable `X`) is integrable on `(T, μ)`. -/
theorem integrable_dist_boundedMeasurableFun (μ : Measure T) [IsFiniteMeasure μ]
    (f g : BoundedMeasurableFun T X) : Integrable (fun t ↦ dist (f t) (g t)) μ :=
  integrable_dist_of_boundedMeasurable μ f.distMeasurable g.distMeasurable
    f.isMetricBounded g.isMetricBounded

end BoundedIntegrability

section NormedIntegrable

variable {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E] [SeparableSpace E]

/-- Every `f ∈ B(T, E)` into a separable normed group is integrable on any finite measure space. -/
theorem integrable_boundedMeasurableFun (μ : Measure T) [IsFiniteMeasure μ]
    (f : BoundedMeasurableFun T E) : Integrable f μ := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  rcases f.isMetricBounded.exists_lt 0 with ⟨C, _, hfC⟩
  refine Integrable.mono' (MeasureTheory.integrable_const C)
    (isDistMeasurable_iff_measurable.mp f.distMeasurable).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_); simpa [dist_zero_right] using (hfC t).le

end NormedIntegrable

section LIntegral

variable {T X : Type*} [MeasurableSpace T] [MetricSpace X] [AddCommMonoid X]
  [DistribMulAction ℝ X] [IsLSpace X]

private lemma tendsto_integral_dist_zero_of_ae (μ : Measure T) [IsFiniteMeasure μ]
    {f : BoundedMeasurableFun T X} {s : ℕ → T → X} (hs : ∀ k, IsSimpleFunction (s k))
    (hlim : ∀ᵐ t ∂μ, Tendsto (fun k ↦ s k t) atTop (nhds (f t)))
    (hbdd : ∃ C > 0, ∃ x₀ : X, ∀ k t, dist (s k t) x₀ < C) :
    Tendsto (fun k ↦ ∫ t, dist (s k t) (f t) ∂μ) atTop (nhds 0) := by
  rcases hbdd with ⟨C₁, _, x₀, hsC⟩; rcases f.isMetricBounded.exists_lt x₀ with ⟨C₂, _, hfC⟩
  have hmeas : ∀ k, AEStronglyMeasurable (fun t ↦ dist (s k t) (f t)) μ := fun k ↦
    ((hs k).isDistMeasurable.dist f.distMeasurable).aestronglyMeasurable
  have hbound : ∀ k, ∀ᵐ t ∂μ, ‖dist (s k t) (f t)‖ ≤ C₁ + C₂ := fun k ↦
    Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact (dist_triangle_right (s k t) (f t) x₀).trans (add_lt_add (hsC k t) (hfC t)).le
  have hae : ∀ᵐ t ∂μ, Tendsto (fun k ↦ dist (s k t) (f t)) atTop (nhds 0) := by
    filter_upwards [hlim] with t ht; simpa using ht.dist (tendsto_const_nhds (x := f t))
  simpa using MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C₁ + C₂) hmeas
    (MeasureTheory.integrable_const (C₁ + C₂)) hbound hae

/-- Every real-valued `u ∈ B(T, ℝ)` is integrable with respect to any finite measure `μ`. -/
theorem integrable_boundedMeasurableFun_real (μ : Measure T) [IsFiniteMeasure μ]
    (u : BoundedMeasurableFun T ℝ) : Integrable u μ := integrable_boundedMeasurableFun μ u

section CoreWithMeasure

variable (P : ConvexifyingOperator X) (μ : Measure T) [IsFiniteMeasure μ]

private lemma dist_simpleLIntegral_le_add_integral (f : BoundedMeasurableFun T X) {s₁ s₂ : T → X}
    (hs₁ : IsSimpleFunction s₁) (hs₂ : IsSimpleFunction s₂) :
    dist (simpleLIntegral P μ s₁) (simpleLIntegral P μ s₂) ≤
      (∫ t, dist (s₁ t) (f t) ∂μ) + (∫ t, dist (s₂ t) (f t) ∂μ) := by
  have h₁ := integrable_dist_of_boundedMeasurable μ hs₁.isDistMeasurable f.distMeasurable
    hs₁.isMetricBounded f.isMetricBounded
  have h₂ := integrable_dist_of_boundedMeasurable μ hs₂.isDistMeasurable f.distMeasurable
    hs₂.isMetricBounded f.isMetricBounded
  refine (dist_simpleLIntegral_le P μ hs₁ hs₂).trans ?_; rw [← MeasureTheory.integral_add h₁ h₂]
  exact MeasureTheory.integral_mono (integrable_dist_of_isSimpleFunction μ hs₁ hs₂) (h₁.add h₂)
    fun t ↦ dist_triangle_right (s₁ t) (s₂ t) (f t)

/-- Any uniformly bounded simple sequence converging `μ`-a.e. to `f ∈ B(T, X)` has Cauchy
`simpleLIntegral`s in `X`. -/
theorem cauchySeq_simpleLIntegral (f : BoundedMeasurableFun T X) {s : ℕ → T → X}
    (hs : ∀ k, IsSimpleFunction (s k))
    (hlim : ∀ᵐ t ∂μ, Tendsto (fun k ↦ s k t) atTop (nhds (f t)))
    (hbdd : ∃ C > 0, ∃ x₀ : X, ∀ k t, dist (s k t) x₀ < C) :
    CauchySeq (fun k ↦ simpleLIntegral P μ (s k)) := by
  have hzero := tendsto_integral_dist_zero_of_ae μ hs hlim hbdd
  rw [Metric.cauchySeq_iff]; intro ε hε
  rcases (Metric.tendsto_atTop.mp hzero) (ε / 2) (half_pos hε) with ⟨N, hN⟩
  refine ⟨N, fun k hk m hm ↦ ?_⟩; have hk_lt := hN k hk; have hm_lt := hN m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ dist_nonneg)]
    at hk_lt hm_lt
  linarith [dist_simpleLIntegral_le_add_integral P μ f (hs k) (hs m)]

private lemma exists_tendsto_simpleLIntegral (f : BoundedMeasurableFun T X) :
    ∃ L : X, ∀ (s : ℕ → T → X), (∀ k, IsSimpleFunction (s k)) →
      (∀ᵐ t ∂μ, Tendsto (fun k ↦ s k t) atTop (nhds (f t))) →
      (∃ C > 0, ∃ x₀ : X, ∀ k t, dist (s k t) x₀ < C) →
      Tendsto (fun k ↦ simpleLIntegral P μ (s k)) atTop (nhds L) := by
  rcases exists_simple_tendsto_ae_of_isDistMeasurable μ f.distMeasurable with ⟨s₀, hs₀, hlim₀, hb⟩
  rcases cauchySeq_tendsto_of_complete
    (cauchySeq_simpleLIntegral P μ f hs₀ hlim₀ (hb f.isMetricBounded)) with ⟨L, hL⟩
  refine ⟨L, fun s hs hlim hbdd ↦ ?_⟩
  have hz₀ := tendsto_integral_dist_zero_of_ae μ hs₀ hlim₀ (hb f.isMetricBounded)
  have hz := tendsto_integral_dist_zero_of_ae μ hs hlim hbdd
  have hdist_zero := squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ dist_simpleLIntegral_le_add_integral P μ f (hs k) (hs₀ k))
    (by simpa using hz.add hz₀)
  rw [Metric.tendsto_nhds] at hL ⊢; intro ε hε
  filter_upwards [hL (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp hdist_zero) (ε / 2) (half_pos hε)] with k hk₁ hk₂
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk₂
  linarith [dist_triangle (simpleLIntegral P μ (s k)) (simpleLIntegral P μ (s₀ k)) L]

/-- Lebesgue integral `∫_T f dμ` of `f ∈ B(T, X)` with respect to `P` and finite measure `μ`. -/
noncomputable def lIntegral (f : BoundedMeasurableFun T X) : X :=
  (exists_tendsto_simpleLIntegral P μ f).choose

/-- Set-restricted $L$-space integral `∫_Q f dμ`, defined as `lIntegral P (μ.restrict Q) f`. -/
noncomputable def setLIntegral (Q : Set T) (f : BoundedMeasurableFun T X) : X :=
  lIntegral P (μ.restrict Q) f

theorem setLIntegral_def (Q : Set T) (f : BoundedMeasurableFun T X) :
    setLIntegral P μ Q f = lIntegral P (μ.restrict Q) f := by rfl

theorem setLIntegral_eq_lIntegral_restrict (Q : Set T) (f : BoundedMeasurableFun T X) :
    setLIntegral P μ Q f = lIntegral P (μ.restrict Q) f := by rfl

/-- Any uniformly bounded simple sequence converging `μ`-a.e. to `f ∈ B(T, X)` has
`simpleLIntegral`s converging to `lIntegral P μ f`. -/
theorem tendsto_simpleLIntegral_lIntegral (f : BoundedMeasurableFun T X) {s : ℕ → T → X}
    (hs : ∀ k, IsSimpleFunction (s k))
    (hlim : ∀ᵐ t ∂μ, Tendsto (fun k ↦ s k t) atTop (nhds (f t)))
    (hbdd : ∃ C > 0, ∃ x₀ : X, ∀ k t, dist (s k t) x₀ < C) :
    Tendsto (fun k ↦ simpleLIntegral P μ (s k)) atTop (nhds (lIntegral P μ f)) :=
  (exists_tendsto_simpleLIntegral P μ f).choose_spec s hs hlim hbdd

end CoreWithMeasure

@[simp, grind =] theorem lIntegral_zero_measure (P : ConvexifyingOperator X)
    (f : BoundedMeasurableFun T X) : lIntegral P (0 : Measure T) f = 0 := by
  rcases exists_simple_tendsto_ae_of_isDistMeasurable (0 : Measure T) f.distMeasurable with
    ⟨s, hs, hlim, hbdd⟩
  have ht := tendsto_simpleLIntegral_lIntegral P (0 : Measure T) f hs hlim (hbdd f.isMetricBounded)
  simp only [simpleLIntegral_zero_measure] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Additivity of `lIntegral` with respect to finite measures. -/
theorem lIntegral_add_measure (P : ConvexifyingOperator X) (μ ν : Measure T)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : BoundedMeasurableFun T X) :
    lIntegral P (μ + ν) f = lIntegral P μ f + lIntegral P ν f := by
  rcases exists_simple_tendsto_of_isDistMeasurable f.distMeasurable with ⟨s, hs, hlim, hbdd⟩
  have hb := hbdd f.isMetricBounded
  have htL := tendsto_simpleLIntegral_lIntegral P (μ + ν) f hs (Eventually.of_forall hlim) hb
  have ht₁ := tendsto_simpleLIntegral_lIntegral P μ f hs (Eventually.of_forall hlim) hb
  have ht₂ := tendsto_simpleLIntegral_lIntegral P ν f hs (Eventually.of_forall hlim) hb
  simp_rw [simpleLIntegral_add_measure P μ ν (hs _)] at htL
  exact tendsto_nhds_unique htL ((continuous_add_of_isLSpace.tendsto _).comp (ht₁.prodMk_nhds ht₂))

variable (P : ConvexifyingOperator X) (μ : Measure T) [IsFiniteMeasure μ]

/-- When `f ∈ B(T, X)` is simple, `lIntegral P μ f` coincides with `simpleLIntegral P μ f`. -/
theorem lIntegral_eq_simpleLIntegral (f : BoundedMeasurableFun T X) (hf : IsSimpleFunction f) :
    lIntegral P μ f = simpleLIntegral P μ f := by
  rcases isMetricBounded_iff.mp f.isMetricBounded with ⟨C, hC, x₀, hfC⟩
  exact tendsto_nhds_unique (tendsto_simpleLIntegral_lIntegral P μ f (s := fun _ ↦ ⇑f)
    (fun _ ↦ hf) (Eventually.of_forall fun _ ↦ tendsto_const_nhds)
    ⟨C, hC, x₀, fun _ t ↦ hfC t⟩) tendsto_const_nhds

@[simp, grind =] theorem lIntegral_const (x : X) :
    lIntegral P μ (BoundedMeasurableFun.const T x) = μ.real Set.univ • P x := by
  have hconst : (⇑(BoundedMeasurableFun.const T x) : T → X) = fun _ ↦ x :=
    funext (BoundedMeasurableFun.const_apply x)
  have hs : IsSimpleFunction (BoundedMeasurableFun.const T x) :=
    hconst ▸ isSimpleFunction_const x
  rw [lIntegral_eq_simpleLIntegral P μ _ hs, hconst, simpleLIntegral_const P μ x]

@[simp, grind =] theorem lIntegral_zero : lIntegral P μ 0 = 0 := by
  have h0 : (0 : BoundedMeasurableFun T X) = BoundedMeasurableFun.const T 0 :=
    BoundedMeasurableFun.ext fun _ ↦ by simp
  rw [h0, lIntegral_const, P.map_zero, smul_zero]

/-- Real linearity of `lIntegral` on `B(T, X)`. -/
theorem lIntegral_linear (α β : ℝ) (f g : BoundedMeasurableFun T X) :
    lIntegral P μ (α • f + β • g) = α • lIntegral P μ f + β • lIntegral P μ g := by
  rcases exists_simple_tendsto_of_isDistMeasurable f.distMeasurable with ⟨s₁, hs₁, hlim₁, hbdd₁⟩
  rcases exists_simple_tendsto_of_isDistMeasurable g.distMeasurable with ⟨s₂, hs₂, hlim₂, hbdd₂⟩
  rcases hbdd₁ f.isMetricBounded with ⟨C₁, hC₁, x₁, hs₁C⟩
  rcases hbdd₂ g.isMetricBounded with ⟨C₂, hC₂, x₂, hs₂C⟩
  let s : ℕ → T → X := fun k ↦ α • s₁ k + β • s₂ k
  have hs : ∀ k, IsSimpleFunction (s k) := fun k ↦
    (hs₁ k).const_smul α |>.add ((hs₂ k).const_smul β)
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun k ↦ s k t) atTop (nhds ((α • f + β • g) t)) :=
    Eventually.of_forall fun t ↦ by
      rw [BoundedMeasurableFun.add_apply, BoundedMeasurableFun.smul_apply,
        BoundedMeasurableFun.smul_apply]
      exact (continuous_add_of_isLSpace.tendsto (α • f t, β • g t)).comp
        ((((continuous_const_smul α).tendsto (f t)).comp (hlim₁ t)).prodMk_nhds
          (((continuous_const_smul β).tendsto (g t)).comp (hlim₂ t)))
  have hbdd : ∃ C > 0, ∃ x₀ : X, ∀ k t, dist (s k t) x₀ < C := by
    refine ⟨(|α| + 1) * C₁ + (|β| + 1) * C₂, by positivity, α • x₁ + β • x₂, fun k t ↦ ?_⟩
    have hd : dist (s k t) (α • x₁ + β • x₂) ≤
        |α| * dist (s₁ k t) x₁ + |β| * dist (s₂ k t) x₂ := by
      refine (dist_add_add_le (α • s₁ k t) (α • x₁) (β • s₂ k t) (β • x₂)).trans_eq ?_
      rw [IsLSpace.dist_smul_eq, IsLSpace.dist_smul_eq]
    have h1 := (mul_le_mul_of_nonneg_left (hs₁C k t).le (abs_nonneg α)).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_one |α|) hC₁)
    have h2 := (mul_le_mul_of_nonneg_left (hs₂C k t).le (abs_nonneg β)).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_one |β|) hC₂)
    linarith
  have htL := tendsto_simpleLIntegral_lIntegral P μ (α • f + β • g) hs hlim hbdd
  have ht₁ := tendsto_simpleLIntegral_lIntegral P μ f hs₁ (Eventually.of_forall hlim₁)
    ⟨C₁, hC₁, x₁, hs₁C⟩
  have ht₂ := tendsto_simpleLIntegral_lIntegral P μ g hs₂ (Eventually.of_forall hlim₂)
    ⟨C₂, hC₂, x₂, hs₂C⟩
  simp_rw [s, simpleLIntegral_linear P μ α β (hs₁ _) (hs₂ _)] at htL
  exact tendsto_nhds_unique htL ((continuous_add_of_isLSpace.tendsto _).comp
    ((((continuous_const_smul α).tendsto _).comp ht₁).prodMk_nhds
      (((continuous_const_smul β).tendsto _).comp ht₂)))

theorem lIntegral_add (f g : BoundedMeasurableFun T X) :
    lIntegral P μ (f + g) = lIntegral P μ f + lIntegral P μ g := by
  simpa using lIntegral_linear P μ 1 1 f g

theorem lIntegral_smul (α : ℝ) (f : BoundedMeasurableFun T X) :
    lIntegral P μ (α • f) = α • lIntegral P μ f := by simpa using lIntegral_linear P μ α 0 f 0

theorem lIntegral_finset_sum {ι : Type*} (s : Finset ι) (F : ι → BoundedMeasurableFun T X) :
    lIntegral P μ (∑ i ∈ s, F i) = ∑ i ∈ s, lIntegral P μ (F i) := by
  classical
  exact Finset.induction_on s (by simp) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lIntegral_add, ih]

/-- For non-negative `u ∈ B(T, ℝ)` and `x : X`, `∫_T (u(t) • x) dμ = (∫_T u dμ) • P x`. -/
theorem lIntegral_smulConst {u : BoundedMeasurableFun T ℝ} (hu : ∀ t : T, 0 ≤ u t) (x : X) :
    lIntegral P μ (u.smulConst x) = (∫ t, u t ∂μ) • P x := by
  have hum : Measurable u := isDistMeasurable_iff_measurable.mp u.distMeasurable
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  let uk : ℕ → SimpleFunc T ℝ := SimpleFunc.approxOn u hum (Set.Ici (0 : ℝ)) 0 h0mem
  have huk_nonneg : ∀ k t, 0 ≤ uk k t := fun k t ↦ SimpleFunc.approxOn_mem hum h0mem k t
  have huk_lim : ∀ t, Tendsto (fun k ↦ uk k t) atTop (nhds (u t)) := fun t ↦
    SimpleFunc.tendsto_approxOn hum h0mem (subset_closure (hu t))
  rcases u.isMetricBounded.exists_lt 0 with ⟨Cu, hCu, huC⟩
  have huk_le : ∀ k t, |uk k t| ≤ 2 * Cu := fun k t ↦ by
    have hed := SimpleFunc.edist_approxOn_le hum h0mem t k
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, zero_sub, abs_neg] at hed
    have hut : |u t| < Cu := by simpa [Real.dist_eq] using huC t
    linarith [(ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hed,
      abs_sub_abs_le_abs_sub (uk k t) (u t)]
  let s : ℕ → T → X := fun k t ↦ uk k t • x
  have hs : ∀ k, IsSimpleFunction (s k) := fun k ↦
    (isSimpleFunction_of_simpleFunc (uk k)).comp_fun (· • x)
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun k ↦ s k t) atTop (nhds (u.smulConst x t)) :=
    Eventually.of_forall fun t ↦ by
      rw [BoundedMeasurableFun.smulConst_apply]
      exact ((continuous_smul.comp (continuous_id.prodMk continuous_const)).tendsto (u t)).comp
        (huk_lim t)
  have hbdd : ∃ C > 0, ∃ x₀ : X, ∀ k t, dist (s k t) x₀ < C := by
    refine ⟨(2 * Cu + 1) * (dist x 0 + 1), by positivity, 0, fun k t ↦ ?_⟩
    rw [dist_smul_zero_of_isLSpace]
    exact (mul_le_mul_of_nonneg_right (huk_le k t) dist_nonneg).trans_lt
      (by nlinarith [dist_nonneg (x := x) (y := (0 : X))])
  have hsk_eq : ∀ k, simpleLIntegral P μ (s k) = (∫ t, uk k t ∂μ) • P x := by
    intro k
    rcases exists_disjoint_partition_of_isSimpleFunction
      (isSimpleFunction_of_simpleFunc (uk k)) with ⟨n, A, v, hA_meas, hA_disj, hA_cov, hv⟩
    let v' : Fin n → ℝ := fun i ↦ max (v i) 0
    have hv' : ∀ i, ∀ t ∈ A i, uk k t = v' i := fun i t ht ↦
      (hv i t ht).trans (max_eq_left (hv i t ht ▸ huk_nonneg k t)).symm
    have hvs : ∀ i, ∀ t ∈ A i, s k t = v' i • x := fun i t ht ↦ by simp [s, hv' i t ht]
    have hint_uk : Integrable (uk k) μ := Integrable.mono' (MeasureTheory.integrable_const (2 * Cu))
      (uk k).measurable.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using huk_le k t)
    rw [simpleLIntegral_eq_sum_of_partition P μ hA_meas hA_disj hA_cov hvs,
      integral_simpleFunc_real_eq_sum_of_partition μ (uk k) hint_uk hA_meas hA_disj hA_cov hv',
      sum_nonneg_smul_of_isConvexElem Finset.univ _
        (fun i _ ↦ mul_nonneg MeasureTheory.measureReal_nonneg (le_max_right _ _))
        (P.isConvexElem_apply x)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [P.map_smul, smul_smul]
  have htL := tendsto_simpleLIntegral_lIntegral P μ (u.smulConst x) hs hlim hbdd
  simp_rw [hsk_eq] at htL
  have ht_int := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ 2 * Cu)
    (fun k ↦ (uk k).measurable.aestronglyMeasurable) (MeasureTheory.integrable_const (2 * Cu))
    (fun k ↦ Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using huk_le k t)
    (Eventually.of_forall huk_lim)
  exact tendsto_nhds_unique htL
    (((continuous_smul.comp (continuous_id.prodMk continuous_const)).tendsto _).comp ht_int)

/-- Metric majorization `dist (∫_T f dμ) (∫_T g dμ) ≤ ∫_T dist (f t) (g t) dμ`. -/
theorem dist_lIntegral_le (f g : BoundedMeasurableFun T X) :
    dist (lIntegral P μ f) (lIntegral P μ g) ≤ ∫ t, dist (f t) (g t) ∂μ := by
  rcases exists_simple_tendsto_of_isDistMeasurable f.distMeasurable with ⟨s₁, hs₁, hlim₁, hbdd₁⟩
  rcases exists_simple_tendsto_of_isDistMeasurable g.distMeasurable with ⟨s₂, hs₂, hlim₂, hbdd₂⟩
  rcases hbdd₁ f.isMetricBounded with ⟨C₁, hC₁, x₁, hs₁C⟩
  rcases hbdd₂ g.isMetricBounded with ⟨C₂, hC₂, x₂, hs₂C⟩
  have ht₁ := tendsto_simpleLIntegral_lIntegral P μ f hs₁ (Eventually.of_forall hlim₁)
    ⟨C₁, hC₁, x₁, hs₁C⟩
  have ht₂ := tendsto_simpleLIntegral_lIntegral P μ g hs₂ (Eventually.of_forall hlim₂)
    ⟨C₂, hC₂, x₂, hs₂C⟩
  let M : ℝ := C₁ + dist x₁ x₂ + C₂
  have hbound : ∀ k t, ‖dist (s₁ k t) (s₂ k t)‖ ≤ M := fun k t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    have h4 := dist_triangle4 (s₁ k t) x₁ x₂ (s₂ k t); rw [dist_comm x₂] at h4
    linarith [hs₁C k t, hs₂C k t]
  have htR := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ M)
    (fun k ↦ ((hs₁ k).isDistMeasurable.dist (hs₂ k).isDistMeasurable).aestronglyMeasurable)
    (MeasureTheory.integrable_const M) (fun k ↦ Eventually.of_forall (hbound k))
    (Eventually.of_forall fun t ↦ (hlim₁ t).dist (hlim₂ t))
  exact le_of_tendsto_of_tendsto (ht₁.dist ht₂) htR
    (Eventually.of_forall fun k ↦ dist_simpleLIntegral_le P μ (hs₁ k) (hs₂ k))

/-- Every $L$-space Lebesgue integral `lIntegral P μ f` is a convex element (`∈ X^c`). -/
@[simp] theorem isConvexElem_lIntegral (f : BoundedMeasurableFun T X) :
    IsConvexElem (lIntegral P μ f) := by
  rcases exists_simple_tendsto_ae_of_isDistMeasurable μ f.distMeasurable with ⟨s, hs, hlim, hbdd⟩
  exact isClosed_setOf_isConvexElem.mem_of_tendsto
    (tendsto_simpleLIntegral_lIntegral P μ f hs hlim (hbdd f.isMetricBounded))
    (Eventually.of_forall fun k ↦ isConvexElem_simpleLIntegral P μ (s k))

/-- Applying `P` to `lIntegral P μ f` acts as the identity: `P (∫_T f dμ) = ∫_T f dμ`. -/
@[simp, grind =] theorem apply_lIntegral_eq (f : BoundedMeasurableFun T X) :
    P (lIntegral P μ f) = lIntegral P μ f :=
  P.apply_eq_self_of_isConvexElem (isConvexElem_lIntegral P μ f)

/-- Post-composing `f ∈ B(T, X)` with `P` preserves `lIntegral`: `∫_T P(f(t)) dμ = ∫_T f dμ`. -/
theorem lIntegral_compConvexifying (f : BoundedMeasurableFun T X) :
    lIntegral P μ (f.compNonexpansive P P.nonexpansive) = lIntegral P μ f := by
  rcases exists_simple_tendsto_of_isDistMeasurable f.distMeasurable with ⟨s, hs, hlim, hbdd⟩
  rcases hbdd f.isMetricBounded with ⟨C, hC, x₀, hsC⟩
  have hlimP : ∀ᵐ t ∂μ, Tendsto (fun k ↦ (P ∘ s k) t) atTop
      (nhds (f.compNonexpansive P P.nonexpansive t)) :=
    Eventually.of_forall fun t ↦ by
      rw [BoundedMeasurableFun.compNonexpansive_apply]
      exact (P.continuous.tendsto (f t)).comp (hlim t)
  have htL := tendsto_simpleLIntegral_lIntegral P μ (f.compNonexpansive P P.nonexpansive)
    (fun k ↦ (hs k).comp P) hlimP
    ⟨C, hC, P x₀, fun k t ↦ (P.dist_apply_le (s k t) x₀).trans_lt (hsC k t)⟩
  simp_rw [simpleLIntegral_comp_convexifying P μ (hs _)] at htL
  exact tendsto_nhds_unique htL (tendsto_simpleLIntegral_lIntegral P μ f hs
    (Eventually.of_forall hlim) ⟨C, hC, x₀, hsC⟩)

/-! ### 2. Set-Restricted $L$-Space Integral (`setLIntegral`) and Disjoint Additivity -/

@[simp, grind =] theorem setLIntegral_univ (f : BoundedMeasurableFun T X) :
    setLIntegral P μ Set.univ f = lIntegral P μ f := by simp [setLIntegral_def]

@[simp, grind =] theorem setLIntegral_empty (f : BoundedMeasurableFun T X) :
    setLIntegral P μ ∅ f = 0 := by simp [setLIntegral_def]

@[simp, grind =] theorem setLIntegral_zero (Q : Set T) : setLIntegral P μ Q 0 = 0 :=
  lIntegral_zero P (μ.restrict Q)

@[simp, grind =] theorem setLIntegral_const (Q : Set T) (x : X) :
    setLIntegral P μ Q (BoundedMeasurableFun.const T x) = μ.real Q • P x := by
  rw [setLIntegral_def, lIntegral_const, MeasureTheory.measureReal_restrict_apply_univ]

theorem setLIntegral_linear (Q : Set T) (α β : ℝ) (f g : BoundedMeasurableFun T X) :
    setLIntegral P μ Q (α • f + β • g) = α • setLIntegral P μ Q f + β • setLIntegral P μ Q g :=
  lIntegral_linear P (μ.restrict Q) α β f g

theorem setLIntegral_add (Q : Set T) (f g : BoundedMeasurableFun T X) :
    setLIntegral P μ Q (f + g) = setLIntegral P μ Q f + setLIntegral P μ Q g :=
  lIntegral_add P (μ.restrict Q) f g

theorem setLIntegral_smul (Q : Set T) (α : ℝ) (f : BoundedMeasurableFun T X) :
    setLIntegral P μ Q (α • f) = α • setLIntegral P μ Q f := lIntegral_smul P (μ.restrict Q) α f

theorem setLIntegral_finset_sum {ι : Type*} (Q : Set T) (s : Finset ι)
    (F : ι → BoundedMeasurableFun T X) :
    setLIntegral P μ Q (∑ i ∈ s, F i) = ∑ i ∈ s, setLIntegral P μ Q (F i) :=
  lIntegral_finset_sum P (μ.restrict Q) s F

/-- Factorization of `setLIntegral` on `u.smulConst x` for non-negative `u ∈ B(T, ℝ)`. -/
theorem setLIntegral_smulConst (Q : Set T) {u : BoundedMeasurableFun T ℝ} (hu : ∀ t : T, 0 ≤ u t)
    (x : X) : setLIntegral P μ Q (u.smulConst x) = (∫ t in Q, u t ∂μ) • P x :=
  lIntegral_smulConst P (μ.restrict Q) hu x

/-- Metric majorization of `setLIntegral` on any `Q : Set T`. -/
theorem dist_setLIntegral_le (Q : Set T) (f g : BoundedMeasurableFun T X) :
    dist (setLIntegral P μ Q f) (setLIntegral P μ Q g) ≤ ∫ t in Q, dist (f t) (g t) ∂μ :=
  dist_lIntegral_le P (μ.restrict Q) f g

/-- Pointwise equality on `Q` implies equality of `setLIntegral` over `Q`. -/
theorem setLIntegral_congr {Q : Set T} {f g : BoundedMeasurableFun T X}
    (h : ∀ t ∈ Q, f t = g t) : setLIntegral P μ Q f = setLIntegral P μ Q g := by
  refine dist_le_zero.mp ((dist_setLIntegral_le P μ Q f g).trans ?_)
  rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [h t ht]]

@[simp] theorem isConvexElem_setLIntegral (Q : Set T) (f : BoundedMeasurableFun T X) :
    IsConvexElem (setLIntegral P μ Q f) := isConvexElem_lIntegral P (μ.restrict Q) f

@[simp, grind =] theorem apply_setLIntegral_eq (Q : Set T) (f : BoundedMeasurableFun T X) :
    P (setLIntegral P μ Q f) = setLIntegral P μ Q f := apply_lIntegral_eq P (μ.restrict Q) f

theorem setLIntegral_compConvexifying (Q : Set T) (f : BoundedMeasurableFun T X) :
    setLIntegral P μ Q (f.compNonexpansive P P.nonexpansive) = setLIntegral P μ Q f :=
  lIntegral_compConvexifying P (μ.restrict Q) f

/-- Disjoint set additivity of `setLIntegral` over `Q₁ ∪ Q₂`. -/
theorem setLIntegral_union {Q₁ Q₂ : Set T} (hdisj : Disjoint Q₁ Q₂) (hQ₂ : MeasurableSet Q₂)
    (f : BoundedMeasurableFun T X) :
    setLIntegral P μ (Q₁ ∪ Q₂) f = setLIntegral P μ Q₁ f + setLIntegral P μ Q₂ f := by
  simp only [setLIntegral_def, Measure.restrict_union hdisj hQ₂]
  exact lIntegral_add_measure P (μ.restrict Q₁) (μ.restrict Q₂) f

/-- Disjoint binary decomposition of `lIntegral` when `T = Q₁ ∪ Q₂`. -/
theorem lIntegral_eq_add_setLIntegral_of_union {Q₁ Q₂ : Set T} (hdisj : Disjoint Q₁ Q₂)
    (hQ₂ : MeasurableSet Q₂) (hcov : Q₁ ∪ Q₂ = Set.univ) (f : BoundedMeasurableFun T X) :
    lIntegral P μ f = setLIntegral P μ Q₁ f + setLIntegral P μ Q₂ f := by
  rw [← setLIntegral_univ P μ f, ← hcov, setLIntegral_union P μ hdisj hQ₂ f]

/-- Finite pairwise-disjoint additivity of `setLIntegral` over a `Finset`-indexed union. -/
theorem setLIntegral_biUnion_finset {ι : Type*} (s : Finset ι) {A : ι → Set T}
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hd : (s : Set ι).PairwiseDisjoint A)
    (f : BoundedMeasurableFun T X) :
    setLIntegral P μ (⋃ i ∈ s, A i) f = ∑ i ∈ s, setLIntegral P μ (A i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, setLIntegral_union P μ _
      (Finset.measurableSet_biUnion s fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)) f,
      ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)) (hd.subset (Finset.subset_insert a s))]
    exact Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (ne_of_mem_of_not_mem hi ha).symm

/-- Finite pairwise-disjoint additivity of `setLIntegral` over a `Fintype`-indexed union. -/
theorem setLIntegral_iUnion_fintype {ι : Type*} [Fintype ι] {A : ι → Set T}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Set.PairwiseDisjoint (Set.univ : Set ι) A)
    (f : BoundedMeasurableFun T X) :
    setLIntegral P μ (⋃ i, A i) f = ∑ i, setLIntegral P μ (A i) f := by
  simpa using setLIntegral_biUnion_finset P μ Finset.univ (fun i _ ↦ hA i) (by simpa using hd) f

/-- Decomposition of `setLIntegral P μ Q f` across any finite disjoint measurable cover of `T`. -/
theorem setLIntegral_eq_sum_inter_of_partition {ι : Type*} [Fintype ι] (Q : Set T)
    {A : ι → Set T} (hA : ∀ i, MeasurableSet (A i))
    (hd : Set.PairwiseDisjoint (Set.univ : Set ι) A) (hcov : (⋃ i, A i) = Set.univ)
    (f : BoundedMeasurableFun T X) :
    setLIntegral P μ Q f = ∑ i, setLIntegral P μ (A i ∩ Q) f := by
  have h1 : setLIntegral P μ Q f = setLIntegral P (μ.restrict Q) (⋃ i, A i) f := by
    rw [hcov, setLIntegral_univ, setLIntegral_def]
  rw [h1, setLIntegral_iUnion_fintype P (μ.restrict Q) hA hd f]; refine Finset.sum_congr rfl ?_
  intro i _; simp only [setLIntegral_def, Measure.restrict_restrict (hA i)]

/-- Integrating `(indicatorOne hQ).smulFun f` over `T` equals `setLIntegral P μ Q f`. -/
theorem setLIntegral_indicator_smulFun {Q : Set T} (hQ : MeasurableSet Q)
    (f : BoundedMeasurableFun T X) :
    lIntegral P μ ((BoundedMeasurableFun.indicatorOne hQ).smulFun f) = setLIntegral P μ Q f := by
  let g := (BoundedMeasurableFun.indicatorOne hQ).smulFun f
  rw [lIntegral_eq_add_setLIntegral_of_union P μ disjoint_compl_right hQ.compl
    (Set.union_compl_self Q) g]
  have hon := setLIntegral_congr P μ (Q := Q) (f := g) (g := f) fun t ht ↦ by simp [g, ht]
  have hoff := setLIntegral_congr P μ (Q := Qᶜ) (f := g) (g := 0) fun t ht ↦ by
    have ht' : t ∉ Q := ht; simp [g, ht']
  rw [hon, hoff, setLIntegral_zero, add_zero]

end LIntegral

/-! ### 3. Agreement with the Bochner Integral on Separable Banach Spaces -/

section BochnerBridge

variable {T E : Type*} [MeasurableSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SeparableSpace E] (μ : Measure T) [IsFiniteMeasure μ]

/-- On a separable real Banach space `E`, `lIntegral (ConvexifyingOperator.id E) μ f` coincides
with the Bochner integral `∫ t, f t ∂μ`. -/
theorem lIntegral_id_eq_integral (f : BoundedMeasurableFun T E) :
    lIntegral (ConvexifyingOperator.id E) μ f = ∫ t, f t ∂μ := by
  rcases exists_simple_tendsto_of_isDistMeasurable f.distMeasurable with ⟨s, hs, hlim, hbdd⟩
  rcases hbdd f.isMetricBounded with ⟨C, hC, x₀, hsC⟩
  have hsk_eq : ∀ k, simpleLIntegral (ConvexifyingOperator.id E) μ (s k) = ∫ t, s k t ∂μ := fun k ↦
    let hk := integrable_boundedMeasurableFun μ ⟨_, (hs k).isDistMeasurable, (hs k).isMetricBounded⟩
    simpleLIntegral_id_eq_integral μ (hs k) (by simpa using hk)
  have htL := tendsto_simpleLIntegral_lIntegral (ConvexifyingOperator.id E) μ f hs
    (Eventually.of_forall hlim) ⟨C, hC, x₀, hsC⟩
  simp_rw [hsk_eq] at htL
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  have _ : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have hsm := fun k ↦
    (isDistMeasurable_iff_measurable.mp (hs k).isDistMeasurable).aestronglyMeasurable (μ := μ)
  have hbound : ∀ k, ∀ᵐ t ∂μ, ‖s k t‖ ≤ C + ‖x₀‖ := fun k ↦ Eventually.of_forall fun t ↦ by
    have hd : ‖s k t - x₀‖ < C := by simpa [dist_eq_norm] using hsC k t
    linarith [norm_sub_norm_le (s k t) x₀]
  exact tendsto_nhds_unique htL (MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ)
    (fun _ ↦ C + ‖x₀‖) hsm (MeasureTheory.integrable_const (C + ‖x₀‖)) hbound
    (Eventually.of_forall hlim))

/-- On separable Banach `E`, `setLIntegral (id E) μ Q f` equals `∫ t in Q, f t ∂μ`. -/
theorem setLIntegral_id_eq_setIntegral (Q : Set T) (f : BoundedMeasurableFun T E) :
    setLIntegral (ConvexifyingOperator.id E) μ Q f = ∫ t in Q, f t ∂μ :=
  lIntegral_id_eq_integral (μ.restrict Q) f

end BochnerBridge

/-! ### 4. Integration of Signed Lifts and $(\lambda, \varphi)$-Structure of `setLIntegral` -/

section SignedLiftIntegral

variable {T X : Type*} [MeasurableSpace T] [MetricSpace X] [AddCommMonoid X]
  [DistribMulAction ℝ X] [IsLSpace X]

private lemma signedLift_eq_posPart_add_negPart (u : BoundedMeasurableFun T ℝ) (x : X) :
    u.signedLift x = u.posPart.smulConst x + u.negPart.smulConst (invElem x) :=
  BoundedMeasurableFun.ext fun _ ↦ by simp

variable (P : ConvexifyingOperator X) (μ : Measure T) [IsFiniteMeasure μ]

/-- Decomposition of `lIntegral P μ (u.signedLift x)` into positive- and negative-part integrals. -/
theorem lIntegral_signedLift_eq_add (u : BoundedMeasurableFun T ℝ) {x : X}
    (hx : IsInvertibleElem x) (hxc : IsConvexElem x) : lIntegral P μ (u.signedLift x) =
      (∫ t, posPart (u t) ∂μ) • x + (∫ t, negPart (u t) ∂μ) • invElem x := by
  rw [signedLift_eq_posPart_add_negPart, lIntegral_add,
    lIntegral_smulConst P μ (fun t ↦ by
      rw [BoundedMeasurableFun.posPart_apply]; exact posPart_nonneg (u t)) x,
    lIntegral_smulConst P μ (fun t ↦ by
      rw [BoundedMeasurableFun.negPart_apply]; exact negPart_nonneg (u t)) (invElem x),
    P.apply_eq_self_of_isConvexElem hxc,
    P.apply_eq_self_of_isConvexElem (hx.isConvexElem_invElem hxc).2]
  simp only [BoundedMeasurableFun.posPart_apply, BoundedMeasurableFun.negPart_apply]

/-- Cancelled signed-lift integral formula for `u ∈ B(T, ℝ)` and `x ∈ X^inv ∩ X^c`. -/
theorem lIntegral_signedLift (u : BoundedMeasurableFun T ℝ) {x : X} (hx : IsInvertibleElem x)
    (hxc : IsConvexElem x) : lIntegral P μ (u.signedLift x) =
      posPart (∫ t, u t ∂μ) • x + negPart (∫ t, u t ∂μ) • invElem x := by
  rw [lIntegral_signedLift_eq_add P μ u hx hxc, smul_add_smul_invElem_eq_posPart_negPart hx hxc
    (MeasureTheory.integral_nonneg fun t ↦ posPart_nonneg (u t))
    (MeasureTheory.integral_nonneg fun t ↦ negPart_nonneg (u t))]
  have hip : Integrable (fun t ↦ posPart (u t)) μ :=
    (integrable_boundedMeasurableFun μ u.posPart).congr
      (Eventually.of_forall fun t ↦ u.posPart_apply t)
  have hin : Integrable (fun t ↦ negPart (u t)) μ :=
    (integrable_boundedMeasurableFun μ u.negPart).congr
      (Eventually.of_forall fun t ↦ u.negPart_apply t)
  have hsub : (∫ t, posPart (u t) ∂μ) - (∫ t, negPart (u t) ∂μ) = ∫ t, u t ∂μ := by
    rw [← MeasureTheory.integral_sub hip hin]; simp only [posPart_sub_negPart]
  rw [hsub]

/-- Set-restricted decomposition of `setLIntegral P μ Q (u.signedLift x)` for `x ∈ X^inv ∩ X^c`. -/
theorem setLIntegral_signedLift_eq_add (Q : Set T) (u : BoundedMeasurableFun T ℝ) {x : X}
    (hx : IsInvertibleElem x) (hxc : IsConvexElem x) : setLIntegral P μ Q (u.signedLift x) =
      (∫ t in Q, posPart (u t) ∂μ) • x + (∫ t in Q, negPart (u t) ∂μ) • invElem x :=
  lIntegral_signedLift_eq_add P (μ.restrict Q) u hx hxc

/-- Set-restricted cancelled signed-lift integral formula over `Q : Set T` for `x ∈ X^inv ∩ X^c`. -/
theorem setLIntegral_signedLift (Q : Set T) (u : BoundedMeasurableFun T ℝ) {x : X}
    (hx : IsInvertibleElem x) (hxc : IsConvexElem x) : setLIntegral P μ Q (u.signedLift x) =
      posPart (∫ t in Q, u t ∂μ) • x + negPart (∫ t in Q, u t ∂μ) • invElem x :=
  lIntegral_signedLift P (μ.restrict Q) u hx hxc

end SignedLiftIntegral

section HoelderSignedLiftIntegral

variable {T X : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [AddCommMonoid X] [DistribMulAction ℝ X] [IsLSpace X]
  (P : ConvexifyingOperator X) (μ : Measure T) [IsFiniteMeasure μ]

/-- For `f ∈ H^ω(T, ℝ)` on compact Borel `T` and `x ∈ X^inv ∩ X^c` with `dist x 0 ≤ 1`,
`signedLift f x ∈ H^ω(T, X)` and both signed-lift integral identities hold. -/
theorem signedLift_hoelder_and_lIntegral {ω : ModulusOfContinuity} {f : T → ℝ}
    (hf : f ∈ hoelderClass ω T ℝ) {x : X} (hx : IsInvertibleElem x) (hxc : IsConvexElem x)
    (hdist : dist x 0 ≤ 1) : signedLift f x ∈ hoelderClass ω T X ∧
      lIntegral P μ (BoundedMeasurableFun.ofHoelder (signedLift_mem_hoelderClass hf hx hxc hdist)) =
        (∫ t, posPart (f t) ∂μ) • x + (∫ t, negPart (f t) ∂μ) • invElem x ∧
      lIntegral P μ (BoundedMeasurableFun.ofHoelder (signedLift_mem_hoelderClass hf hx hxc hdist)) =
        posPart (∫ t, f t ∂μ) • x + negPart (∫ t, f t ∂μ) • invElem x := by
  have heq : BoundedMeasurableFun.ofHoelder (signedLift_mem_hoelderClass hf hx hxc hdist) =
      (BoundedMeasurableFun.ofHoelder hf).signedLift x := BoundedMeasurableFun.ext fun _ ↦ by simp
  refine ⟨signedLift_mem_hoelderClass hf hx hxc hdist, ?_, ?_⟩ <;> rw [heq]
  · simpa only [BoundedMeasurableFun.ofHoelder_apply] using
      lIntegral_signedLift_eq_add P μ (BoundedMeasurableFun.ofHoelder hf) hx hxc
  · simpa only [BoundedMeasurableFun.ofHoelder_apply] using
      lIntegral_signedLift P μ (BoundedMeasurableFun.ofHoelder hf) hx hxc

/-- For non-negative `f ∈ H^ω(T, ℝ)` on compact Borel `T` and `x ∈ X^c` with `dist x 0 ≤ 1`,
`(fun t ↦ f t • x) ∈ H^ω(T, X)` and `∫_T (f(t) • x) dμ = (∫_T f dμ) • x`. -/
theorem nonneg_smul_hoelder_and_lIntegral {ω : ModulusOfContinuity} {f : T → ℝ}
    (hf : f ∈ hoelderClass ω T ℝ) (hnonneg : ∀ t : T, 0 ≤ f t) {x : X} (hxc : IsConvexElem x)
    (hdist : dist x 0 ≤ 1) : (fun t : T ↦ f t • x) ∈ hoelderClass ω T X ∧
      lIntegral P μ (BoundedMeasurableFun.ofHoelder
        (nonneg_smul_mem_hoelderClass hf hnonneg hxc hdist)) = (∫ t, f t ∂μ) • x := by
  have heq : BoundedMeasurableFun.ofHoelder (nonneg_smul_mem_hoelderClass hf hnonneg hxc hdist) =
      (BoundedMeasurableFun.ofHoelder hf).smulConst x := BoundedMeasurableFun.ext fun _ ↦ by simp
  refine ⟨nonneg_smul_mem_hoelderClass hf hnonneg hxc hdist, ?_⟩
  rw [heq, lIntegral_smulConst P μ (fun t ↦ by
    rw [BoundedMeasurableFun.ofHoelder_apply]; exact hnonneg t) x,
    P.apply_eq_self_of_isConvexElem hxc]
  simp [BoundedMeasurableFun.ofHoelder_apply]

end HoelderSignedLiftIntegral

section IntegralFunctional

variable {T : Type*} [MeasurableSpace T] (μ : Measure T)

/-- Set-restricted real Lebesgue integral functional `φ(u) = ∫_Q u(t) dμ` on `B(T, ℝ)`. -/
noncomputable def integralFunctional (Q : Set T) (u : BoundedMeasurableFun T ℝ) : ℝ :=
  ∫ t in Q, u t ∂μ

theorem integralFunctional_def (Q : Set T) (u : BoundedMeasurableFun T ℝ) :
    integralFunctional μ Q u = ∫ t in Q, u t ∂μ := by rfl

theorem integralFunctional_apply (Q : Set T) (u : BoundedMeasurableFun T ℝ) :
    integralFunctional μ Q u = ∫ t in Q, u t ∂μ := by rfl

@[simp, grind =] theorem integralFunctional_zero (Q : Set T) : integralFunctional μ Q 0 = 0 := by
  simp [integralFunctional_def]

@[simp, grind =] theorem integralFunctional_const (Q : Set T) (c : ℝ) :
    integralFunctional μ Q (BoundedMeasurableFun.const T c) = μ.real Q * c := by
  simp [integralFunctional_def]

theorem integralFunctional_smul (Q : Set T) (c : ℝ) (u : BoundedMeasurableFun T ℝ) :
    integralFunctional μ Q (c • u) = c * integralFunctional μ Q u := by
  simp only [integralFunctional_def, BoundedMeasurableFun.smul_apply, smul_eq_mul]
  exact MeasureTheory.integral_const_mul c u

theorem integralFunctional_univ_mul_indicatorOne {Q : Set T} (hQ : MeasurableSet Q)
    (u : BoundedMeasurableFun T ℝ) :
    integralFunctional μ Set.univ (u * BoundedMeasurableFun.indicatorOne hQ) =
      integralFunctional μ Q u := by
  rw [integralFunctional_def, integralFunctional_def, Measure.restrict_univ]
  have heq : (fun t ↦ (u * BoundedMeasurableFun.indicatorOne hQ) t) = Q.indicator u := by
    ext t; by_cases ht : t ∈ Q <;> simp [ht]
  rw [heq, MeasureTheory.integral_indicator hQ]

theorem integralFunctional_univ_indicatorOne_mul {Q : Set T} (hQ : MeasurableSet Q)
    (u : BoundedMeasurableFun T ℝ) :
    integralFunctional μ Set.univ (BoundedMeasurableFun.indicatorOne hQ * u) =
      integralFunctional μ Q u := by
  rw [show BoundedMeasurableFun.indicatorOne hQ * u = u * BoundedMeasurableFun.indicatorOne hQ from
    (BoundedMeasurableFun.ext fun _ ↦ by simp [mul_comm]),
    integralFunctional_univ_mul_indicatorOne μ hQ]

@[simp, grind =] theorem integralFunctional_univ_indicatorOne {Q : Set T} (hQ : MeasurableSet Q) :
    integralFunctional μ Set.univ (BoundedMeasurableFun.indicatorOne hQ) = μ.real Q := by
  rw [show BoundedMeasurableFun.indicatorOne hQ =
    BoundedMeasurableFun.const T (1 : ℝ) * BoundedMeasurableFun.indicatorOne hQ from
    BoundedMeasurableFun.ext fun _ ↦ by simp, integralFunctional_univ_mul_indicatorOne μ hQ,
    integralFunctional_const, mul_one]

variable [IsFiniteMeasure μ]

theorem integralFunctional_add (Q : Set T) (u v : BoundedMeasurableFun T ℝ) :
    integralFunctional μ Q (u + v) = integralFunctional μ Q u + integralFunctional μ Q v := by
  rw [integralFunctional_def, integralFunctional_def, integralFunctional_def]
  exact MeasureTheory.integral_add (integrable_boundedMeasurableFun _ u)
    (integrable_boundedMeasurableFun _ v)

theorem integralFunctional_sub (Q : Set T) (u v : BoundedMeasurableFun T ℝ) :
    integralFunctional μ Q (u - v) = integralFunctional μ Q u - integralFunctional μ Q v := by
  rw [integralFunctional_def, integralFunctional_def, integralFunctional_def,
    ← MeasureTheory.integral_sub (integrable_boundedMeasurableFun _ u)
      (integrable_boundedMeasurableFun _ v)]; congr 1; ext t; exact u.sub_apply v t

theorem integralFunctional_posPart_sub_negPart (Q : Set T) (u : BoundedMeasurableFun T ℝ) :
    integralFunctional μ Q u.posPart - integralFunctional μ Q u.negPart =
      integralFunctional μ Q u := by
  rw [← integralFunctional_sub]
  exact congrArg (integralFunctional μ Q)
    (BoundedMeasurableFun.ext fun t ↦ by simp [u.posPart_apply, u.negPart_apply])

/-- Monotonicity of `integralFunctional μ Q` (`integralFunctional μ Q ∈ 𝓜(T)`). -/
theorem isMonotoneFunctional_integralFunctional (Q : Set T) :
    IsMonotoneFunctional (integralFunctional μ Q) := by
  rw [isMonotoneFunctional_iff]; intro f g _ hfg; simp_rw [integralFunctional_def]
  exact MeasureTheory.integral_mono (integrable_boundedMeasurableFun _ f)
    (integrable_boundedMeasurableFun _ g) hfg

end IntegralFunctional

section LambdaPhiOperator

variable {T X : Type*} [MeasurableSpace T] [MetricSpace X] [AddCommMonoid X]
  [DistribMulAction ℝ X] [IsLSpace X] (P : ConvexifyingOperator X) (μ : Measure T)
  [IsFiniteMeasure μ]

/-- For any `P`, finite `μ`, and `Q`, `setLIntegral P μ Q ∈ 𝓛(P, integralFunctional μ Q)`. -/
theorem isLambdaPhiOperator_setLIntegral (Q : Set T) :
    IsLambdaPhiOperator P (integralFunctional μ Q) (setLIntegral P μ Q) where
  homogeneousLipschitz := P.isHomogeneousLipschitz
  monotoneFunctional := isMonotoneFunctional_integralFunctional μ Q
  dist_map_le f g := by
    rw [integralFunctional_def, ← setLIntegral_compConvexifying P μ Q f,
      ← setLIntegral_compConvexifying P μ Q g]
    refine (dist_setLIntegral_le P μ Q _ _).trans_eq ?_
    exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun t ↦ by
      simp [BoundedMeasurableFun.distFun_apply])
  map_smulConst _ hu x := by rw [integralFunctional_def]; exact setLIntegral_smulConst P μ Q hu x

/-- Full-space `lIntegral P μ` is of `(P, integralFunctional μ Set.univ)`-type. -/
theorem isLambdaPhiOperator_lIntegral :
    IsLambdaPhiOperator P (integralFunctional μ Set.univ) (lIntegral P μ) := by
  simpa [funext (setLIntegral_univ P μ)] using isLambdaPhiOperator_setLIntegral P μ Set.univ

end LambdaPhiOperator

end Papers.arxiv_2508_18747
