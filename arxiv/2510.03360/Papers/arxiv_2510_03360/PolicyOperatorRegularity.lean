module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zelin Zhao, Zongyi Li, Kimia Hassibi,
   Kamyar Azizzadenesheli, Junchi Yan, H. Jane Bae, Di Zhou, Anima Anandkumar, "Physics-informed
   Neural-operator Predictive Control for Drag Reduction in Turbulent Flows", arXiv:2510.03360
   (v1), https://arxiv.org/abs/2510.03360. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03360.NeuralOperators

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Fréchet Regularity and Uniform Derivative Bounds for the PINO-PC Policy Operator

This module proves joint continuity, everywhere Fréchet differentiability in the parameter vector
`θ`, joint continuity of `D_θ μ_θ(pw)`, and local uniform operator-norm bounds for both the full
trainable policy operator `paramSinPolicyOperator` (on bounded pressure balls `‖pw‖ ≤ R_p`) and
its fixed-encoder slice `paramSinPolicyFixedEncOperator` (on all of `C(Γ, ℝ)`).

## Main Results

* `Papers.arxiv_2510_03360.continuous_paramSinPolicyOperator`
* `Papers.arxiv_2510_03360.differentiable_paramSinPolicyOperator`
* `Papers.arxiv_2510_03360.continuous_fderiv_paramSinPolicyOperator`
* `Papers.arxiv_2510_03360.exists_norm_fderiv_paramSinPolicyOperator_le_on_ball`
* `Papers.arxiv_2510_03360.continuous_paramSinPolicyFixedEncOperator`
* `Papers.arxiv_2510_03360.differentiable_paramSinPolicyFixedEncOperator`
* `Papers.arxiv_2510_03360.continuous_fderiv_paramSinPolicyFixedEncOperator`
* `Papers.arxiv_2510_03360.exists_norm_fderiv_paramSinPolicyFixedEncOperator_le_on_ball`
* `Papers.arxiv_2510_03360.observerOperator_sin_id_smooth_bounded`
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03360

open MeasureTheory Set
open scoped Topology Matrix

private theorem integrable_continuous_of_compact' {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] (μD : Measure D) [IsFiniteMeasure μD]
    (f : C(D, ℝ)) : Integrable f μD :=
  (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ f.norm_coe_le_norm s)

private def fnoModalCoeffCLM' {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [MeasurableSpace D] [OpensMeasurableSpace D] {M d_in : ℕ} (μD : Measure D)
    [IsFiniteMeasure μD] (modes : Fin M → C(D, ℝ)) (m : Fin M) (j : Fin d_in) :
    C(D, Fin d_in → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ fnoModalCoeff μD modes v m j
      map_add' := fun v₁ v₂ ↦ by
        simp only [fnoModalCoeff_apply, ContinuousMap.add_apply, Pi.add_apply, mul_add]
        exact integral_add
          (integrable_continuous_of_compact' μD (modes m * ⟨fun s ↦ v₁ s j,
            (continuous_apply j).comp v₁.continuous⟩))
          (integrable_continuous_of_compact' μD (modes m * ⟨fun s ↦ v₂ s j,
            (continuous_apply j).comp v₂.continuous⟩))
      map_smul' := fun c v ↦ by
        simp only [fnoModalCoeff_apply, ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        have h_eq : (fun s ↦ modes m s * (c * v s j)) = fun s ↦ c * (modes m s * v s j) := by
          ext s; ring
        rw [h_eq, integral_const_mul] }
    (‖modes m‖ * μD.real Set.univ)
    (fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, fnoModalCoeff_apply]
      have hle : ‖∫ s, modes m s * v s j ∂μD‖ ≤ (‖modes m‖ * ‖v‖) * μD.real Set.univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun s ↦ by
          rw [norm_mul]
          exact mul_le_mul ((modes m).norm_coe_le_norm s)
            ((norm_le_pi_norm (v s) j).trans (v.norm_coe_le_norm s)) (norm_nonneg _)
            (norm_nonneg _))
      linarith)

private def IsSmoothBoundedOn {Θ X E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set X) (F : Θ → X → E) : Prop :=
  Continuous (Function.uncurry F) ∧
  (∀ θ x, DifferentiableAt ℝ (fun θ' ↦ F θ' x) θ) ∧
  Continuous (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ F θ' q.2) q.1) ∧
  ∀ R : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : Θ, ‖θ‖ ≤ R → ∀ x ∈ S,
    ‖F θ x‖ ≤ M ∧ ‖fderiv ℝ (fun θ' ↦ F θ' x) θ‖ ≤ M

private theorem isSmoothBoundedOn_const_theta {Θ X E : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set X} {g : X → E} {C : ℝ} (hg : Continuous g) (hb : ∀ x ∈ S, ‖g x‖ ≤ C) :
    IsSmoothBoundedOn S (fun (_ : Θ) x ↦ g x) :=
  ⟨hg.comp continuous_snd, fun _ x ↦ differentiableAt_const (g x),
    by simpa [fderiv_const_apply] using
      (continuous_const : Continuous fun _ : Θ × X ↦ (0 : Θ →L[ℝ] E)),
    fun _ ↦ ⟨max C 0, le_max_right C 0, fun _ _ x hx ↦
      ⟨(hb x hx).trans (le_max_left C 0), by simp [fderiv_const_apply]⟩⟩⟩

private theorem isSmoothBoundedOn_const_x {Θ X : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [ProperSpace Θ] [TopologicalSpace X] (S : Set X) {c : Θ → ℝ}
    (hc : ContDiff ℝ 2 c) :
    IsSmoothBoundedOn S (fun θ (_ : X) ↦ c θ) := by
  refine ⟨hc.continuous.comp continuous_fst, fun θ _ ↦ hc.differentiable (by norm_num) θ,
    (hc.continuous_fderiv (by norm_num)).comp continuous_fst, fun R ↦ ?_⟩
  have hcont : Continuous (fun θ : Θ ↦ max ‖c θ‖ ‖fderiv ℝ c θ‖) :=
    hc.continuous.norm.max (hc.continuous_fderiv (by norm_num)).norm
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : Θ) R).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0, le_max_right B 0, fun θ hθ _ _ ↦ ?_⟩
  have hmem : θ ∈ Metric.closedBall (0 : Θ) R := by simpa using hθ
  have hB' : ‖max ‖c θ‖ ‖fderiv ℝ c θ‖‖ ≤ B := hB θ hmem
  rw [Real.norm_eq_abs] at hB'
  have hle : max ‖c θ‖ ‖fderiv ℝ c θ‖ ≤ max B 0 :=
    (le_abs_self _).trans (hB'.trans (le_max_left B 0))
  exact ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

private theorem IsSmoothBoundedOn.add {Θ X E : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set X} {F₁ F₂ : Θ → X → E}
    (h1 : IsSmoothBoundedOn S F₁) (h2 : IsSmoothBoundedOn S F₂) :
    IsSmoothBoundedOn S (fun θ x ↦ F₁ θ x + F₂ θ x) := by
  have hfd (θ : Θ) (x : X) : fderiv ℝ (fun θ' ↦ F₁ θ' x + F₂ θ' x) θ =
      fderiv ℝ (fun θ' ↦ F₁ θ' x) θ + fderiv ℝ (fun θ' ↦ F₂ θ' x) θ :=
    ((h1.2.1 θ x).hasFDerivAt.add (h2.2.1 θ x).hasFDerivAt).fderiv
  refine ⟨h1.1.add h2.1, fun θ x ↦ (h1.2.1 θ x).add (h2.2.1 θ x), ?_, fun R ↦ ?_⟩
  · dsimp only
    rw [show (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ F₁ θ' q.2 + F₂ θ' q.2) q.1) =
      fun q ↦ fderiv ℝ (fun θ' ↦ F₁ θ' q.2) q.1 + fderiv ℝ (fun θ' ↦ F₂ θ' q.2) q.1 from
      funext fun q ↦ hfd q.1 q.2]
    exact h1.2.2.1.add h2.2.2.1
  · obtain ⟨M₁, hM₁0, hM₁⟩ := h1.2.2.2 R
    obtain ⟨M₂, hM₂0, hM₂⟩ := h2.2.2.2 R
    refine ⟨M₁ + M₂, add_nonneg hM₁0 hM₂0, fun θ hθ x hx ↦ ⟨(norm_add_le _ _).trans
      (add_le_add (hM₁ θ hθ x hx).1 (hM₂ θ hθ x hx).1), ?_⟩⟩
    dsimp only; rw [hfd θ x]
    exact (norm_add_le _ _).trans (add_le_add (hM₁ θ hθ x hx).2 (hM₂ θ hθ x hx).2)

private theorem isSmoothBoundedOn_sum {ι Θ X E : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set X) (s : Finset ι) {F : ι → Θ → X → E} (hF : ∀ i ∈ s, IsSmoothBoundedOn S (F i)) :
    IsSmoothBoundedOn S (fun θ x ↦ ∑ i ∈ s, F i θ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothBoundedOn_const_theta (S := S) (C := 0) continuous_const (by simp)
  | insert a s ha ih =>
    have h_eq : (fun θ x ↦ ∑ i ∈ insert a s, F i θ x) =
        fun θ x ↦ F a θ x + ∑ i ∈ s, F i θ x := by ext θ x; simp [Finset.sum_insert ha]
    rw [h_eq]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private theorem IsSmoothBoundedOn.clm_comp {Θ X E F : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set X} (L : E →L[ℝ] F) {G : Θ → X → E}
    (hG : IsSmoothBoundedOn S G) : IsSmoothBoundedOn S (fun θ x ↦ L (G θ x)) := by
  have hfd (θ : Θ) (x : X) :
      fderiv ℝ (fun θ' ↦ L (G θ' x)) θ = L.comp (fderiv ℝ (fun θ' ↦ G θ' x) θ) :=
    (L.hasFDerivAt.comp θ (hG.2.1 θ x).hasFDerivAt).fderiv
  refine ⟨L.continuous.comp hG.1,
    fun θ x ↦ (L.hasFDerivAt.comp θ (hG.2.1 θ x).hasFDerivAt).differentiableAt, ?_, fun R ↦ ?_⟩
  · rw [show (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ L (G θ' q.2)) q.1) =
      fun q ↦ ContinuousLinearMap.compL ℝ Θ E F L (fderiv ℝ (fun θ' ↦ G θ' q.2) q.1) from
      funext fun q ↦ hfd q.1 q.2]
    exact (ContinuousLinearMap.compL ℝ Θ E F L).continuous.comp hG.2.2.1
  · obtain ⟨M, hM0, hM⟩ := hG.2.2.2 R
    refine ⟨‖L‖ * M, mul_nonneg (norm_nonneg L) hM0, fun θ hθ x hx ↦
      ⟨(L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM θ hθ x hx).1 (norm_nonneg L)), ?_⟩⟩
    dsimp only; rw [hfd θ x]
    exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hM θ hθ x hx).2 (norm_nonneg L))

private theorem IsSmoothBoundedOn.smul {Θ X E : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set X} {c : Θ → X → ℝ} {V : Θ → X → E} (hc : IsSmoothBoundedOn S c)
    (hV : IsSmoothBoundedOn S V) : IsSmoothBoundedOn S (fun θ x ↦ c θ x • V θ x) := by
  have hfd (θ : Θ) (x : X) : fderiv ℝ (fun θ' ↦ c θ' x • V θ' x) θ =
      c θ x • fderiv ℝ (fun θ' ↦ V θ' x) θ +
        (fderiv ℝ (fun θ' ↦ c θ' x) θ).smulRight (V θ x) :=
    ((hc.2.1 θ x).hasFDerivAt.smul (hV.2.1 θ x).hasFDerivAt).fderiv
  refine ⟨hc.1.smul hV.1, fun θ x ↦ ((hc.2.1 θ x).hasFDerivAt.smul
    (hV.2.1 θ x).hasFDerivAt).differentiableAt, ?_, fun R ↦ ?_⟩
  · rw [show (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ c θ' q.2 • V θ' q.2) q.1) =
      fun q ↦ c q.1 q.2 • fderiv ℝ (fun θ' ↦ V θ' q.2) q.1 +
        ContinuousLinearMap.smulRightL ℝ Θ E (fderiv ℝ (fun θ' ↦ c θ' q.2) q.1) (V q.1 q.2) from
      funext fun q ↦ hfd q.1 q.2]
    exact (hc.1.smul hV.2.2.1).add
      (((ContinuousLinearMap.smulRightL ℝ Θ E).continuous.comp hc.2.2.1).clm_apply hV.1)
  · obtain ⟨Mc, hMc0, hMc⟩ := hc.2.2.2 R
    obtain ⟨MV, hMV0, hMV⟩ := hV.2.2.2 R
    refine ⟨2 * (Mc * MV), by positivity, fun θ hθ x hx ↦ ?_⟩
    have h1 : ‖c θ x • V θ x‖ ≤ 2 * (Mc * MV) := by
      rw [norm_smul]
      linarith [mul_le_mul (hMc θ hθ x hx).1 (hMV θ hθ x hx).1 (norm_nonneg _) hMc0,
        mul_nonneg hMc0 hMV0]
    refine ⟨h1, ?_⟩
    dsimp only; rw [hfd θ x]
    have ha : ‖c θ x • fderiv ℝ (fun θ' ↦ V θ' x) θ‖ ≤ Mc * MV := by
      rw [norm_smul]; exact mul_le_mul (hMc θ hθ x hx).1 (hMV θ hθ x hx).2 (norm_nonneg _) hMc0
    have hb : ‖(fderiv ℝ (fun θ' ↦ c θ' x) θ).smulRight (V θ x)‖ ≤ Mc * MV := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hMc θ hθ x hx).2 (hMV θ hθ x hx).1 (norm_nonneg _) hMc0
    linarith [norm_add_le (c θ x • fderiv ℝ (fun θ' ↦ V θ' x) θ)
      ((fderiv ℝ (fun θ' ↦ c θ' x) θ).smulRight (V θ x))]

private lemma abs_sin_sub_sin_sub_cos_mul_le' (x y : ℝ) :
    |Real.sin (x + y) - Real.sin x - Real.cos x * y| ≤ y ^ 2 := by
  let g : ℝ → ℝ := fun t ↦ Real.sin (x + t) - Real.sin x - Real.cos x * t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (Real.cos (x + t) - Real.cos x) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (x + s)) (Real.cos (x + t) * 1) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (x + t)).comp t ((hasDerivAt_id t).const_add x)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos x * s) (Real.cos x * 1) t :=
      (hasDerivAt_id t).const_mul (Real.cos x)
    convert (h1.sub (hasDerivAt_const t (Real.sin x))).sub h2 using 1
    ring
  have h_le : ‖g y - g 0‖ ≤ |y| * ‖y - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hg_deriv t).differentiableAt)
      (fun t ht ↦ ?_) (convex_segment (0 : ℝ) y) (left_mem_segment ℝ 0 y)
      (right_mem_segment ℝ 0 y)
    rw [(hg_deriv t).deriv, Real.norm_eq_abs]
    have hcos : |Real.cos (x + t) - Real.cos x| ≤ |(x + t) - x| := by
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ (Real.hasDerivAt_cos s).differentiableAt)
        (fun s _ ↦ by
          rw [(Real.hasDerivAt_cos s).deriv, Real.norm_eq_abs, abs_neg]
          exact Real.abs_sin_le_one s)
        (convex_segment x (x + t)) (left_mem_segment ℝ x (x + t))
        (right_mem_segment ℝ x (x + t))
      simpa [Real.norm_eq_abs] using hmv
    calc |Real.cos (x + t) - Real.cos x| ≤ |(x + t) - x| := hcos
      _ = |t| := by ring_nf
      _ ≤ |y| := by
        rw [segment_eq_image] at ht
        rcases ht with ⟨θ, hθ0, hθ1, rfl⟩
        dsimp only
        rw [smul_eq_mul, mul_zero, zero_add, smul_eq_mul, abs_mul, abs_of_nonneg hθ0.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hθ0.2
  simpa [g, Real.norm_eq_abs, sq] using h_le

private def postSinC' (Γ : Type*) [TopologicalSpace Γ] : C(Γ, ℝ) → C(Γ, ℝ) :=
  fun f ↦ ⟨fun s ↦ Real.sin (f s), Real.continuous_sin.comp f.continuous⟩

private def postCosC' (Γ : Type*) [TopologicalSpace Γ] : C(Γ, ℝ) → C(Γ, ℝ) :=
  fun f ↦ ⟨fun s ↦ Real.cos (f s), Real.continuous_cos.comp f.continuous⟩

private def multCMapCLM' {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] :
    C(Γ, ℝ) →L[ℝ] (C(Γ, ℝ) →L[ℝ] C(Γ, ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ LinearMap.mkContinuous
        { toFun := fun d ↦ h * d
          map_add' := fun d₁ d₂ ↦ mul_add h d₁ d₂
          map_smul' := fun c d ↦ mul_smul_comm c h d }
        ‖h‖ (fun d ↦ norm_mul_le h d)
      map_add' := fun h₁ h₂ ↦ by ext d s; simp [add_mul]
      map_smul' := fun c h ↦ by ext d s; simp }
    1 (fun h ↦ by
      rw [one_mul]; exact LinearMap.mkContinuous_norm_le _ (norm_nonneg h) (norm_mul_le h))

private lemma hasFDerivAt_postSinC' {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    (f : C(Γ, ℝ)) : HasFDerivAt (postSinC' Γ) (multCMapCLM' (postCosC' Γ f)) f := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]; refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : C(Γ, ℝ)) hc] with d hd
  rw [mem_ball_zero_iff] at hd
  have hnorm : ‖postSinC' Γ (f + d) - postSinC' Γ f - multCMapCLM' (postCosC' Γ f) d‖ ≤
      ‖d‖ ^ 2 := by
    refine ((postSinC' Γ (f + d) - postSinC' Γ f - multCMapCLM' (postCosC' Γ f) d).norm_le
      (sq_nonneg ‖d‖)).mpr fun s ↦ ?_
    change |Real.sin (f s + d s) - Real.sin (f s) - Real.cos (f s) * d s| ≤ ‖d‖ ^ 2
    exact (abs_sin_sub_sin_sub_cos_mul_le' (f s) (d s)).trans (sq_le_sq'
      (neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using d.norm_coe_le_norm s))
      (le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using d.norm_coe_le_norm s)))
  calc ‖postSinC' Γ (f + d) - postSinC' Γ f - multCMapCLM' (postCosC' Γ f) d‖ ≤ ‖d‖ ^ 2 := hnorm
    _ = ‖d‖ * ‖d‖ := sq ‖d‖
    _ ≤ c * ‖d‖ := mul_le_mul_of_nonneg_right hd.le (norm_nonneg d)

private lemma IsSmoothBoundedOn.postSin {Γ Θ X : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [TopologicalSpace X] {S : Set X}
    {F : Θ → X → C(Γ, ℝ)} (hF : IsSmoothBoundedOn S F) :
    IsSmoothBoundedOn S (fun θ x ↦ postSinC' Γ (F θ x)) := by
  have h_has (θ : Θ) (x : X) :
      HasFDerivAt (fun θ' ↦ postSinC' Γ (F θ' x))
        ((multCMapCLM' (postCosC' Γ (F θ x))).comp (fderiv ℝ (fun θ' ↦ F θ' x) θ)) θ := by
    simpa [Function.comp_def] using
      (hasFDerivAt_postSinC' (F θ x)).comp θ (hF.2.1 θ x).hasFDerivAt
  have hfd (θ : Θ) (x : X) :
      fderiv ℝ (fun θ' ↦ postSinC' Γ (F θ' x)) θ =
        (multCMapCLM' (postCosC' Γ (F θ x))).comp (fderiv ℝ (fun θ' ↦ F θ' x) θ) :=
    (h_has θ x).fderiv
  refine ⟨(ContinuousMap.continuous_postcomp ⟨Real.sin, Real.continuous_sin⟩).comp hF.1,
    fun θ x ↦ (h_has θ x).differentiableAt, ?_, fun R ↦ ?_⟩
  · rw [show (fun q : Θ × X ↦ fderiv ℝ (fun θ' ↦ postSinC' Γ (F θ' q.2)) q.1) =
      fun q ↦ (multCMapCLM' (postCosC' Γ (F q.1 q.2))).comp (fderiv ℝ (fun θ' ↦ F θ' q.2) q.1)
      from funext fun q ↦ hfd q.1 q.2]
    exact (multCMapCLM'.continuous.comp
      ((ContinuousMap.continuous_postcomp ⟨Real.cos, Real.continuous_cos⟩).comp hF.1)).clm_comp
      hF.2.2.1
  · obtain ⟨M, hM0, hM⟩ := hF.2.2.2 R
    refine ⟨max 1 M, zero_le_one.trans (le_max_left 1 M), fun θ hθ x hx ↦ ?_⟩
    refine ⟨((postSinC' Γ (F θ x)).norm_le zero_le_one |>.mpr fun s ↦ by
      simpa [postSinC', Real.norm_eq_abs] using Real.abs_sin_le_one _).trans (le_max_left 1 M), ?_⟩
    rw [hfd θ x]
    have h0 : ‖(multCMapCLM' (Γ := Γ))‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have h1 : ‖multCMapCLM' (postCosC' Γ (F θ x))‖ ≤ 1 := by
      have h2 : ‖postCosC' Γ (F θ x)‖ ≤ 1 :=
        ((postCosC' Γ (F θ x)).norm_le zero_le_one).mpr fun s ↦ by
          simpa [postCosC', Real.norm_eq_abs] using Real.abs_cos_le_one _
      exact ((multCMapCLM' (Γ := Γ)).le_opNorm _).trans
        (by simpa using mul_le_mul h0 h2 (norm_nonneg _) zero_le_one)
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa using mul_le_mul h1 (hM θ hθ x hx).2 (norm_nonneg _) zero_le_one)).trans
      (le_max_right 1 M)

private def chProj' {D : Type*} [TopologicalSpace D] [CompactSpace D] {n : ℕ} (k : Fin n) :
    C(D, Fin n → ℝ) →L[ℝ] C(D, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun s ↦ v s k, (continuous_apply k).comp v.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ (((⟨fun s ↦ v s k, (continuous_apply k).comp v.continuous⟩ : C(D, ℝ)).norm_le
      (by positivity)).mpr fun s ↦ by
        simpa using (norm_le_pi_norm (v s) k).trans (v.norm_coe_le_norm s))

private def chLift' {D : Type*} [TopologicalSpace D] [CompactSpace D] {n : ℕ} (k : Fin n) :
    C(D, ℝ) →L[ℝ] C(D, Fin n → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun s j ↦ if j = k then u s else 0, continuous_pi fun j ↦ by
        by_cases hj : j = k <;> simp [hj, u.continuous, continuous_const]⟩
      map_add' := fun u₁ u₂ ↦ by ext s j; by_cases hj : j = k <;> simp [hj]
      map_smul' := fun c u ↦ by ext s j; by_cases hj : j = k <;> simp [hj] }
    1 fun u ↦ (((⟨fun s j ↦ if j = k then u s else 0, continuous_pi fun j ↦ by
        by_cases hj : j = k <;> simp [hj, u.continuous, continuous_const]⟩ :
          C(D, Fin n → ℝ)).norm_le (by positivity)).mpr fun s ↦
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
          by_cases hj : j = k
          · simpa [hj] using u.norm_coe_le_norm s
          · simp [hj])

private def liftScalarCLM' {D : Type*} [TopologicalSpace D] [CompactSpace D] :
    C(D, ℝ) →L[ℝ] C(D, Fin 1 → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun pw ↦ ⟨fun s _ ↦ pw s, continuous_pi fun _ ↦ pw.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun pw ↦ (((⟨fun s _ ↦ pw s, continuous_pi fun _ ↦ pw.continuous⟩ :
      C(D, Fin 1 → ℝ)).norm_le (by positivity)).mpr fun s ↦
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ by
          simpa using pw.norm_coe_le_norm s)

private def tailMfnStep {Θ : Type*} {M L d d_m : ℕ}
    (getTail : Θ → PolicyMfnDecIndex M L d d_m → ℝ) (θ : Θ) (l : Fin L) : MfnStep d where
  weight i j := getTail θ (Sum.inl (l, Sum.inl (i, j)))
  bias i := getTail θ (Sum.inl (l, Sum.inr (Sum.inl i)))
  freq i := getTail θ (Sum.inl (l, Sum.inr (Sum.inr (Sum.inl i))))
  phase i := getTail θ (Sum.inl (l, Sum.inr (Sum.inr (Sum.inr i))))

private def mfnRecFamily {Γ Θ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    {M L d d_m : ℕ} (Re : ℝ) (hp : Θ → C(Γ, ℝ) → C(Γ, Fin d → ℝ))
    (getTail : Θ → PolicyMfnDecIndex M L d d_m → ℝ) :
    ∀ k : ℕ, k ≤ L → Θ → C(Γ, ℝ) → C(Γ, Fin d → ℝ)
  | 0, _, θ, pw => hp θ pw
  | k + 1, hk, θ, pw =>
    let prev := mfnRecFamily Re hp getTail k (Nat.le_of_succ_le hk) θ pw
    let l : Fin L := ⟨k, hk⟩
    ∑ j : Fin d, chLift' j
      (sinusoidalReynoldsFilter
        (fun i ↦ getTail θ (Sum.inl (l, Sum.inr (Sum.inr (Sum.inl i)))))
        (fun i ↦ getTail θ (Sum.inl (l, Sum.inr (Sum.inr (Sum.inr i))))) Re j •
        ((∑ i : Fin d, getTail θ (Sum.inl (l, Sum.inl (j, i))) • chProj' i prev) +
          getTail θ (Sum.inl (l, Sum.inr (Sum.inl j))) • (1 : C(Γ, ℝ))))

private theorem isSmoothBoundedOn_policyTail {Γ Θ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [ProperSpace Θ] {M L d d_m : ℕ} (μΓ : Measure Γ) [IsFiniteMeasure μΓ]
    (modes : Fin M → C(Γ, ℝ)) (Re : ℝ) (S : Set C(Γ, ℝ))
    (hp : Θ → C(Γ, ℝ) → C(Γ, Fin d → ℝ)) (hhp : IsSmoothBoundedOn S hp)
    (getTail : Θ → PolicyMfnDecIndex M L d d_m → ℝ)
    (hgetTail : ∀ idx, ContDiff ℝ 2 (fun θ ↦ getTail θ idx)) :
    IsSmoothBoundedOn S (fun θ pw ↦
      let dec : FourierLayer M d_m 1 :=
        ⟨Matrix.of fun _ j ↦ getTail θ (Sum.inr (Sum.inr (Sum.inl j))),
          fun m n ↦ Matrix.of fun _ j ↦ getTail θ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j))))),
          fun _ ↦ getTail θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))⟩
      zeroMeanSub μΓ (projScalarChannel
        (fnoLayer μΓ modes id continuous_id dec.localWeight dec.spectralWeight dec.bias
          (mfnEval (List.ofFn (tailMfnStep getTail θ))
            (Matrix.of fun i j ↦ getTail θ (Sum.inr (Sum.inl (Sum.inl (i, j)))))
            (fun i ↦ getTail θ (Sum.inr (Sum.inl (Sum.inr i)))) Re (hp θ pw))))) := by
  have hcoord (idx : PolicyMfnDecIndex M L d d_m) :
      IsSmoothBoundedOn S (fun θ (_ : C(Γ, ℝ)) ↦ getTail θ idx) :=
    isSmoothBoundedOn_const_x S (hgetTail idx)
  let oneFam : IsSmoothBoundedOn S (fun (_ : Θ) (_ : C(Γ, ℝ)) ↦ (1 : C(Γ, ℝ))) :=
    isSmoothBoundedOn_const_theta continuous_const fun _ _ ↦
      ((1 : C(Γ, ℝ)).norm_le zero_le_one).mpr fun _ ↦ by simp
  have hrec_fam : ∀ (k : ℕ) (hk : k ≤ L),
      IsSmoothBoundedOn S (mfnRecFamily Re hp getTail k hk) := by
    intro k
    induction k with
    | zero => intro hk; simpa [mfnRecFamily] using hhp
    | succ k ih =>
      intro hk
      rw [show mfnRecFamily Re hp getTail (k + 1) hk = fun θ pw ↦
          ∑ j : Fin d, (chLift' j)
            (sinusoidalReynoldsFilter
              (fun i ↦ getTail θ (Sum.inl (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inl i)))))
              (fun i ↦ getTail θ (Sum.inl (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inr i))))) Re j •
              ((∑ i : Fin d, getTail θ (Sum.inl (⟨k, hk⟩, Sum.inl (j, i))) •
                (chProj' i) (mfnRecFamily Re hp getTail k (Nat.le_of_succ_le hk) θ pw)) +
                getTail θ (Sum.inl (⟨k, hk⟩, Sum.inr (Sum.inl j))) • (1 : C(Γ, ℝ)))) from rfl]
      refine isSmoothBoundedOn_sum S Finset.univ fun j _ ↦ ?_
      have hsin : IsSmoothBoundedOn S (fun θ (_ : C(Γ, ℝ)) ↦
          Real.sin (getTail θ (Sum.inl (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inl j)))) *
            (Re / reynoldsScale) +
            getTail θ (Sum.inl (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inr j)))))) :=
        isSmoothBoundedOn_const_x S (Real.contDiff_sin.comp
          (((hgetTail _).mul contDiff_const).add (hgetTail _)))
      have hinner : IsSmoothBoundedOn S (fun θ pw ↦
          sinusoidalReynoldsFilter
            (fun i ↦ getTail θ (Sum.inl (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inl i)))))
            (fun i ↦ getTail θ (Sum.inl (⟨k, hk⟩, Sum.inr (Sum.inr (Sum.inr i))))) Re j •
            ((∑ i : Fin d, getTail θ (Sum.inl (⟨k, hk⟩, Sum.inl (j, i))) •
              (chProj' i) (mfnRecFamily Re hp getTail k (Nat.le_of_succ_le hk) θ pw)) +
              getTail θ (Sum.inl (⟨k, hk⟩, Sum.inr (Sum.inl j))) • (1 : C(Γ, ℝ)))) := by
        simpa [sinusoidalReynoldsFilter_apply] using
          hsin.smul ((isSmoothBoundedOn_sum S Finset.univ fun i _ ↦
            (hcoord _).smul ((ih (Nat.le_of_succ_le hk)).clm_comp (chProj' i))).add
            ((hcoord _).smul oneFam))
      exact IsSmoothBoundedOn.clm_comp (chLift' j) hinner
  have hrec_eq : ∀ (k : ℕ) (hk : k ≤ L) (θ : Θ) (pw : C(Γ, ℝ)) (s' : Γ),
      mfnRecFamily Re hp getTail k hk θ pw s' = mfnHiddenRecursion
        (List.ofFn fun i : Fin k ↦ tailMfnStep getTail θ ⟨i.1, lt_of_lt_of_le i.isLt hk⟩)
        Re (hp θ pw s') := by
    intro k
    induction k with
    | zero => intro hk θ pw s'; simp [mfnRecFamily]
    | succ k ih =>
      intro hk θ pw s'
      rw [List.ofFn_succ', List.concat_eq_append, mfnHiddenRecursion_append_singleton]
      ext j
      simp only [mfnRecFamily, ContinuousMap.sum_apply, Finset.sum_apply, chLift', chProj',
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
        ContinuousMap.smul_apply, ContinuousMap.add_apply, ContinuousMap.one_apply, smul_eq_mul,
        mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mfnStepEval_apply, Matrix.mulVec,
        dotProduct]
      have hlist :
          (fun i : Fin k ↦ tailMfnStep getTail θ
            ⟨(i.castSucc).1, lt_of_lt_of_le (i.castSucc).isLt hk⟩) =
          (fun i : Fin k ↦ tailMfnStep getTail θ
            ⟨i.1, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) := by
        funext i; simp only [Fin.val_castSucc]
      rw [hlist, ← ih (Nat.le_of_succ_le hk) θ pw s']
      simp [tailMfnStep, Fin.last, sinusoidalReynoldsFilter_apply]
      ring
  let zL := mfnRecFamily Re hp getTail L le_rfl
  have hzL_fam : IsSmoothBoundedOn S zL := hrec_fam L le_rfl
  let hpm (θ : Θ) (pw : C(Γ, ℝ)) : C(Γ, Fin d_m → ℝ) :=
    ∑ l : Fin d_m, chLift' l ((∑ j : Fin d,
      getTail θ (Sum.inr (Sum.inl (Sum.inl (l, j)))) • chProj' j (zL θ pw)) +
      getTail θ (Sum.inr (Sum.inl (Sum.inr l))) • (1 : C(Γ, ℝ)))
  have hhpm_fam : IsSmoothBoundedOn S hpm :=
    isSmoothBoundedOn_sum S _ fun l _ ↦ IsSmoothBoundedOn.clm_comp (chLift' l)
      ((isSmoothBoundedOn_sum S _ fun j _ ↦
        (hcoord _).smul (hzL_fam.clm_comp (chProj' j))).add ((hcoord _).smul oneFam))
  let ψ (θ : Θ) (pw : C(Γ, ℝ)) : C(Γ, ℝ) :=
    (∑ l : Fin d_m, getTail θ (Sum.inr (Sum.inr (Sum.inl l))) • chProj' l (hpm θ pw)) +
      (∑ m : Fin M, (∑ n : Fin M, ∑ l : Fin d_m,
        getTail θ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, l))))) •
          fnoModalCoeffCLM' μΓ modes n l (hpm θ pw)) • modes m) +
      getTail θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) • (1 : C(Γ, ℝ))
  have hψ_fam : IsSmoothBoundedOn S ψ :=
    (((isSmoothBoundedOn_sum S _ fun l _ ↦ (hcoord _).smul (hhpm_fam.clm_comp (chProj' l))).add
      (isSmoothBoundedOn_sum S _ fun m _ ↦
        (isSmoothBoundedOn_sum S _ fun n _ ↦ isSmoothBoundedOn_sum S _ fun l _ ↦
          (hcoord _).smul (hhpm_fam.clm_comp (fnoModalCoeffCLM' μΓ modes n l))).smul
            (isSmoothBoundedOn_const_theta (C := ‖modes m‖) continuous_const
              fun _ _ ↦ le_rfl))).add ((hcoord _).smul oneFam))
  have h_eq : (fun θ pw ↦
      let dec : FourierLayer M d_m 1 :=
        ⟨Matrix.of fun _ j ↦ getTail θ (Sum.inr (Sum.inr (Sum.inl j))),
          fun m n ↦ Matrix.of fun _ j ↦ getTail θ (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j))))),
          fun _ ↦ getTail θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))⟩
      zeroMeanSub μΓ (projScalarChannel
        (fnoLayer μΓ modes id continuous_id dec.localWeight dec.spectralWeight dec.bias
          (mfnEval (List.ofFn (tailMfnStep getTail θ))
            (Matrix.of fun i j ↦ getTail θ (Sum.inr (Sum.inl (Sum.inl (i, j)))))
            (fun i ↦ getTail θ (Sum.inr (Sum.inl (Sum.inr i)))) Re (hp θ pw))))) =
      fun θ pw ↦ zeroMeanSubCLM μΓ (ψ θ pw) := by
    funext θ pw
    rw [zeroMeanSubCLM_apply]
    refine congrArg (zeroMeanSub μΓ) ?_
    have hhpm_eq : mfnEval (List.ofFn (tailMfnStep getTail θ))
        (Matrix.of fun i j ↦ getTail θ (Sum.inr (Sum.inl (Sum.inl (i, j)))))
        (fun i ↦ getTail θ (Sum.inr (Sum.inl (Sum.inr i)))) Re (hp θ pw) = hpm θ pw := by
      ext s' l
      rw [mfnEval_apply]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hpm, chLift', chProj',
        ContinuousMap.sum_apply, Finset.sum_apply, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, zL]
      rw [hrec_eq L le_rfl θ pw s']
      rfl
    rw [hhpm_eq]
    ext s'
    rw [projScalarChannel_apply, fnoLayer_apply, id_eq, fnoPreActivation_apply]
    simp only [Matrix.mulVec, dotProduct, ψ, chProj', fnoModalCoeffCLM', ContinuousMap.add_apply,
      ContinuousMap.sum_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
      smul_eq_mul, mul_one, Matrix.of_apply]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  rw [h_eq]
  exact hψ_fam.clm_comp (zeroMeanSubCLM μΓ)

private lemma contDiff_euclideanProj {ι : Type*} [Fintype ι] (idx : ι) :
    ContDiff ℝ 2 (fun v : EuclideanSpace ℝ ι ↦ v idx) :=
  (EuclideanSpace.proj (𝕜 := ℝ) idx : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff

private theorem isSmoothBoundedOn_paramSinPolicy {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M L d d_m : ℕ} (μΓ : Measure Γ)
    [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ)) (Re R_p : ℝ) :
    IsSmoothBoundedOn (Metric.closedBall (0 : C(Γ, ℝ)) R_p)
      (paramSinPolicyOperator (L := L) (d := d) (d_m := d_m) μΓ modes Re) := by
  let Θ := EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)
  let S := Metric.closedBall (0 : C(Γ, ℝ)) R_p
  have h_lift_eq (pw : C(Γ, ℝ)) : liftScalarChannel pw = liftScalarCLM' pw := by
    ext s j; rw [liftScalarChannel_apply]; rfl
  have hcoord (idx : PolicyWeightIndex M L d d_m) :
      IsSmoothBoundedOn S (fun (θ : Θ) (_ : C(Γ, ℝ)) ↦ θ idx) :=
    isSmoothBoundedOn_const_x S (contDiff_euclideanProj idx)
  have hpw_fam : IsSmoothBoundedOn S (fun (_ : Θ) (pw : C(Γ, ℝ)) ↦ pw) :=
    isSmoothBoundedOn_const_theta continuous_id fun pw hpw ↦ by simpa [S] using hpw
  have hmod_fam (n : Fin M) :
      IsSmoothBoundedOn S (fun (_ : Θ) (pw : C(Γ, ℝ)) ↦
        fnoModalCoeffCLM' μΓ modes n 0 (liftScalarCLM' pw)) :=
    isSmoothBoundedOn_const_theta
      ((fnoModalCoeffCLM' μΓ modes n 0).comp liftScalarCLM').continuous
      fun pw hpw ↦ by
        have hle := (fnoModalCoeffCLM' μΓ modes n 0).le_opNorm (liftScalarCLM' pw)
        have hpw' : ‖pw‖ ≤ R_p := by simpa [S] using hpw
        have h_lift : ‖liftScalarCLM' pw‖ ≤ ‖pw‖ := by
          simpa using (liftScalarCLM' (D := Γ)).le_opNorm pw |>.trans
            (mul_le_of_le_one_left (norm_nonneg pw)
              (LinearMap.mkContinuous_norm_le _ zero_le_one _))
        exact hle.trans (mul_le_mul_of_nonneg_left (h_lift.trans hpw') (norm_nonneg _))
  let oneFam : IsSmoothBoundedOn S (fun (_ : Θ) (_ : C(Γ, ℝ)) ↦ (1 : C(Γ, ℝ))) :=
    isSmoothBoundedOn_const_theta continuous_const fun _ _ ↦
      ((1 : C(Γ, ℝ)).norm_le zero_le_one).mpr fun _ ↦ by simp
  let hp (θ : Θ) (pw : C(Γ, ℝ)) : C(Γ, Fin d → ℝ) :=
    fnoLayer μΓ modes Real.sin Real.continuous_sin (policyEncoderLayer θ).localWeight
      (policyEncoderLayer θ).spectralWeight (policyEncoderLayer θ).bias (liftScalarChannel pw)
  let hp' (θ : Θ) (pw : C(Γ, ℝ)) : C(Γ, Fin d → ℝ) :=
    ∑ k : Fin d, chLift' k (postSinC' Γ
      (θ (Sum.inl (Sum.inl (k, 0))) • pw +
        (∑ m : Fin M, (∑ n : Fin M,
          θ (Sum.inl (Sum.inr (Sum.inl (m, n, k, 0)))) •
            fnoModalCoeffCLM' μΓ modes n 0 (liftScalarCLM' pw)) • modes m) +
        θ (Sum.inl (Sum.inr (Sum.inr k))) • (1 : C(Γ, ℝ))))
  have hhp'_fam : IsSmoothBoundedOn S hp' :=
    isSmoothBoundedOn_sum S _ fun k _ ↦ IsSmoothBoundedOn.clm_comp (chLift' k)
      ((((hcoord _).smul hpw_fam).add (isSmoothBoundedOn_sum S _ fun m _ ↦
        (isSmoothBoundedOn_sum S _ fun n _ ↦ (hcoord _).smul (hmod_fam n)).smul
          (isSmoothBoundedOn_const_theta (C := ‖modes m‖) continuous_const
            fun _ _ ↦ le_rfl))).add ((hcoord _).smul oneFam)).postSin
  have hhp_eq : hp = hp' := by
    funext θ pw; ext s k
    dsimp only [hp, hp']
    rw [fnoLayer_apply, fnoPreActivation_apply, policyEncoderLayer_apply, h_lift_eq]
    simp only [chLift', ContinuousMap.sum_apply, Finset.sum_apply, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, postSinC', liftScalarCLM', Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul,
      mul_one, fnoModalCoeffCLM', fnoModalCoeff_apply]
    congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  rw [← hhp_eq] at hhp'_fam
  have htail := isSmoothBoundedOn_policyTail (L := L) (d := d) (d_m := d_m) μΓ modes Re S hp
    hhp'_fam (fun θ idx ↦ θ (Sum.inr idx)) fun idx ↦ contDiff_euclideanProj (Sum.inr idx)
  have h_op : paramSinPolicyOperator (L := L) (d := d) (d_m := d_m) μΓ modes Re = fun θ pw ↦
      let dec : FourierLayer M d_m 1 :=
        ⟨Matrix.of fun _ j ↦ θ (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))),
          fun m n ↦ Matrix.of fun _ j ↦
            θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j)))))),
          fun _ ↦ θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))⟩
      zeroMeanSub μΓ (projScalarChannel
        (fnoLayer μΓ modes id continuous_id dec.localWeight dec.spectralWeight dec.bias
          (mfnEval (List.ofFn (tailMfnStep (fun θ idx ↦ θ (Sum.inr idx)) θ))
            (Matrix.of fun i j ↦ θ (Sum.inr (Sum.inr (Sum.inl (Sum.inl (i, j))))))
            (fun i ↦ θ (Sum.inr (Sum.inr (Sum.inl (Sum.inr i))))) Re (hp θ pw)))) := by
    funext θ pw
    rw [paramSinPolicyOperator_apply, policyOperator_apply]
    let dec : FourierLayer M d_m 1 :=
      ⟨Matrix.of fun _ j ↦ θ (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))),
        fun m n ↦ Matrix.of fun _ j ↦
          θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j)))))),
        fun _ ↦ θ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))⟩
    have h_dec : policyDecoderLayer θ = dec := by ext <;> simp [dec]
    have h_steps : policyMfnSteps θ =
        List.ofFn (tailMfnStep (fun θ idx ↦ θ (Sum.inr idx)) θ) := by
      rw [policyMfnSteps_apply]; congr 1; funext l; simp [tailMfnStep]
    have h_w : policyMfnWeight θ =
        Matrix.of fun i j ↦ θ (Sum.inr (Sum.inr (Sum.inl (Sum.inl (i, j))))) := by
      ext i j; simp
    have h_b : policyMfnBias θ = fun i ↦ θ (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))) := by
      ext i; simp
    rw [h_dec, h_steps, h_w, h_b]
  rw [h_op]
  exact htail

private theorem isSmoothBoundedOn_paramSinPolicyFixedEnc {Γ : Type*} [TopologicalSpace Γ]
    [CompactSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M L d d_m : ℕ}
    (μΓ : Measure Γ) [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) :
    IsSmoothBoundedOn (Set.univ : Set C(Γ, ℝ))
      (paramSinPolicyFixedEncOperator (L := L) (d := d) (d_m := d_m) μΓ modes enc Re) := by
  let hp (pw : C(Γ, ℝ)) : C(Γ, Fin d → ℝ) :=
    fnoLayer μΓ modes Real.sin Real.continuous_sin enc.localWeight enc.spectralWeight enc.bias
      (liftScalarChannel pw)
  have h_lift_eq (pw : C(Γ, ℝ)) : liftScalarChannel pw = liftScalarCLM' pw := by
    ext s j; rw [liftScalarChannel_apply]; rfl
  have hhp_cont : Continuous hp := by
    have h_eq : hp = fun pw ↦ fnoLayer μΓ modes Real.sin Real.continuous_sin enc.localWeight
        enc.spectralWeight enc.bias (liftScalarCLM' pw) := by
      funext pw; simp only [hp, h_lift_eq]
    rw [h_eq]
    exact (continuous_fnoLayer μΓ modes Real.sin Real.continuous_sin _ _ _).comp
      liftScalarCLM'.continuous
  have hhp_fam : IsSmoothBoundedOn (Set.univ : Set C(Γ, ℝ))
      (fun (_ : EuclideanSpace ℝ (PolicyMfnDecIndex M L d d_m)) pw ↦ hp pw) :=
    isSmoothBoundedOn_const_theta hhp_cont fun pw _ ↦
      ((hp pw).norm_le zero_le_one).mpr fun s ↦
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
          simpa [hp, fnoLayer_apply, Real.norm_eq_abs] using Real.abs_sin_le_one _
  have htail := isSmoothBoundedOn_policyTail (L := L) (d := d) (d_m := d_m) μΓ modes Re Set.univ
    (fun _ pw ↦ hp pw) hhp_fam (fun η idx ↦ η idx) fun idx ↦ contDiff_euclideanProj idx
  have h_op : paramSinPolicyFixedEncOperator (L := L) (d := d) (d_m := d_m) μΓ modes enc Re =
      fun η pw ↦
        let dec : FourierLayer M d_m 1 :=
          ⟨Matrix.of fun _ j ↦ η (Sum.inr (Sum.inr (Sum.inl j))),
            fun m n ↦ Matrix.of fun _ j ↦ η (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j))))),
            fun _ ↦ η (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))⟩
        zeroMeanSub μΓ (projScalarChannel
          (fnoLayer μΓ modes id continuous_id dec.localWeight dec.spectralWeight dec.bias
            (mfnEval (List.ofFn (tailMfnStep (fun η idx ↦ η idx) η))
              (Matrix.of fun i j ↦ η (Sum.inr (Sum.inl (Sum.inl (i, j)))))
              (fun i ↦ η (Sum.inr (Sum.inl (Sum.inr i)))) Re (hp pw)))) := by
    funext η pw
    rw [paramSinPolicyFixedEncOperator_apply]
    erw [policyOperator_apply]
    let dec : FourierLayer M d_m 1 :=
      ⟨Matrix.of fun _ j ↦ η (Sum.inr (Sum.inr (Sum.inl j))),
        fun m n ↦ Matrix.of fun _ j ↦ η (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j))))),
        fun _ ↦ η (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))⟩
    have h_steps : List.ofFn (policyMfnStepOfTail η) =
        List.ofFn (tailMfnStep (fun η idx ↦ η idx) η) := by
      congr 1; funext l; simp [tailMfnStep, policyMfnStepOfTail_apply]
    have h_w : (fun i j ↦ η (Sum.inr (Sum.inl (Sum.inl (i, j)))) : Matrix (Fin d_m) (Fin d) ℝ) =
        Matrix.of fun i j ↦ η (Sum.inr (Sum.inl (Sum.inl (i, j)))) := rfl
    have h_dec :
        (⟨fun _ j ↦ η (Sum.inr (Sum.inr (Sum.inl j))),
          fun m n _ j ↦ η (Sum.inr (Sum.inr (Sum.inr (Sum.inl (m, n, j))))),
          fun _ ↦ η (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))⟩ : FourierLayer M d_m 1) = dec := by
      ext <;> simp [dec]
    rw [h_steps, h_w, h_dec]
    rfl
  rw [h_op]
  exact htail

/-- Joint continuity of `(θ, pw) ↦ paramSinPolicyOperator μΓ modes Re θ pw`. -/
theorem continuous_paramSinPolicyOperator {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M L d d_m : ℕ} (μΓ : Measure Γ)
    [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ)) (Re : ℝ) :
    Continuous (Function.uncurry
      (paramSinPolicyOperator (L := L) (d := d) (d_m := d_m) μΓ modes Re)) :=
  (isSmoothBoundedOn_paramSinPolicy μΓ modes Re 0).1

/-- Parameter Fréchet differentiability of `θ ↦ paramSinPolicyOperator μΓ modes Re θ pw`. -/
theorem differentiable_paramSinPolicyOperator {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M L d d_m : ℕ} (μΓ : Measure Γ)
    [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ)) (Re : ℝ) (pw : C(Γ, ℝ)) :
    Differentiable ℝ (fun θ ↦
      paramSinPolicyOperator (L := L) (d := d) (d_m := d_m) μΓ modes Re θ pw) :=
  fun θ ↦ (isSmoothBoundedOn_paramSinPolicy μΓ modes Re 0).2.1 θ pw

/-- Joint continuity of `(θ, pw) ↦ fderiv ℝ (fun θ' ↦ paramSinPolicyOperator ... θ' pw) θ`. -/
theorem continuous_fderiv_paramSinPolicyOperator {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M L d d_m : ℕ} (μΓ : Measure Γ)
    [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ)) (Re : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m) × C(Γ, ℝ) ↦
      fderiv ℝ (fun θ' ↦ paramSinPolicyOperator μΓ modes Re θ' q.2) q.1) :=
  (isSmoothBoundedOn_paramSinPolicy μΓ modes Re 0).2.2.1

/-- Uniform operator-norm bound on `fderiv ℝ (fun θ' ↦ paramSinPolicyOperator ... θ' pw) θ` over
every bounded ball `θ ∈ Metric.ball θ₀ ε` and every bounded pressure `‖pw‖ ≤ R_p`. -/
theorem exists_norm_fderiv_paramSinPolicyOperator_le_on_ball {Γ : Type*} [TopologicalSpace Γ]
    [CompactSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M L d d_m : ℕ}
    (μΓ : Measure Γ) [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ)) (Re R_p : ℝ)
    (θ₀ : EuclideanSpace ℝ (PolicyWeightIndex M L d d_m)) (ε : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ ∈ Metric.ball θ₀ ε, ∀ pw : C(Γ, ℝ), ‖pw‖ ≤ R_p →
      ‖fderiv ℝ (fun θ' ↦ paramSinPolicyOperator μΓ modes Re θ' pw) θ‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ :=
    (isSmoothBoundedOn_paramSinPolicy (L := L) (d := d) (d_m := d_m) μΓ modes Re R_p).2.2.2
      (‖θ₀‖ + max ε 0)
  refine ⟨K, hK0, fun θ hθ pw hpw ↦ (hK θ ?_ pw (by simpa using hpw)).2⟩
  have hd : ‖θ - θ₀‖ ≤ max ε 0 := (Metric.mem_ball.mp hθ).le.trans (le_max_left ε 0)
  calc ‖θ‖ = ‖(θ - θ₀) + θ₀‖ := by abel_nf
    _ ≤ ‖θ - θ₀‖ + ‖θ₀‖ := norm_add_le _ _
    _ ≤ max ε 0 + ‖θ₀‖ := add_le_add hd le_rfl
    _ = ‖θ₀‖ + max ε 0 := add_comm _ _

/-- Joint continuity of `(η, pw) ↦ paramSinPolicyFixedEncOperator μΓ modes enc Re η pw`. -/
theorem continuous_paramSinPolicyFixedEncOperator {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M L d d_m : ℕ} (μΓ : Measure Γ)
    [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ)) (enc : FourierLayer M 1 d) (Re : ℝ) :
    Continuous (Function.uncurry
      (paramSinPolicyFixedEncOperator (L := L) (d := d) (d_m := d_m) μΓ modes enc Re)) :=
  (isSmoothBoundedOn_paramSinPolicyFixedEnc μΓ modes enc Re).1

/-- Parameter Fréchet differentiability of `η ↦ paramSinPolicyFixedEncOperator ... η pw`. -/
theorem differentiable_paramSinPolicyFixedEncOperator {Γ : Type*} [TopologicalSpace Γ]
    [CompactSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M L d d_m : ℕ}
    (μΓ : Measure Γ) [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) (pw : C(Γ, ℝ)) :
    Differentiable ℝ (fun η ↦
      paramSinPolicyFixedEncOperator (L := L) (d := d) (d_m := d_m) μΓ modes enc Re η pw) :=
  fun η ↦ (isSmoothBoundedOn_paramSinPolicyFixedEnc μΓ modes enc Re).2.1 η pw

/-- Joint continuity of
`(η, pw) ↦ fderiv ℝ (fun η' ↦ paramSinPolicyFixedEncOperator ... η' pw) η`. -/
theorem continuous_fderiv_paramSinPolicyFixedEncOperator {Γ : Type*} [TopologicalSpace Γ]
    [CompactSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ] {M L d d_m : ℕ}
    (μΓ : Measure Γ) [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ) :
    Continuous (fun q : EuclideanSpace ℝ (PolicyMfnDecIndex M L d d_m) × C(Γ, ℝ) ↦
      fderiv ℝ (fun η' ↦ paramSinPolicyFixedEncOperator μΓ modes enc Re η' q.2) q.1) :=
  (isSmoothBoundedOn_paramSinPolicyFixedEnc μΓ modes enc Re).2.2.1

/-- Global uniform operator-norm bound on
`fderiv ℝ (fun η' ↦ paramSinPolicyFixedEncOperator ... η' pw) η` over every bounded ball
`η ∈ Metric.ball η₀ ε` and **all** unbounded pressures `pw : C(Γ, ℝ)`. -/
theorem exists_norm_fderiv_paramSinPolicyFixedEncOperator_le_on_ball {Γ : Type*}
    [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    {M L d d_m : ℕ} (μΓ : Measure Γ) [IsFiniteMeasure μΓ] (modes : Fin M → C(Γ, ℝ))
    (enc : FourierLayer M 1 d) (Re : ℝ)
    (η₀ : EuclideanSpace ℝ (PolicyMfnDecIndex M L d d_m)) (ε : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η ∈ Metric.ball η₀ ε, ∀ pw : C(Γ, ℝ),
      ‖fderiv ℝ (fun η' ↦ paramSinPolicyFixedEncOperator μΓ modes enc Re η' pw) η‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ :=
    (isSmoothBoundedOn_paramSinPolicyFixedEnc (L := L) (d := d) (d_m := d_m)
      μΓ modes enc Re).2.2.2 (‖η₀‖ + max ε 0)
  refine ⟨K, hK0, fun η hη pw ↦ (hK η ?_ pw trivial).2⟩
  have hd : ‖η - η₀‖ ≤ max ε 0 := (Metric.mem_ball.mp hη).le.trans (le_max_left ε 0)
  calc ‖η‖ = ‖(η - η₀) + η₀‖ := by abel_nf
    _ ≤ ‖η - η₀‖ + ‖η₀‖ := norm_add_le _ _
    _ ≤ max ε 0 + ‖η₀‖ := add_le_add hd le_rfl
    _ = ‖η₀‖ + max ε 0 := add_comm _ _

private def evalWallCLM' {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] (pt : Γ) :
    C(Γ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f pt, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa using f.norm_coe_le_norm pt)

private lemma smooth_postSinC' {Γ : Type*} [TopologicalSpace Γ] [CompactSpace Γ] :
    Differentiable ℝ (postSinC' Γ) ∧ Continuous (fderiv ℝ (postSinC' Γ)) ∧
      ∀ f : C(Γ, ℝ), ‖fderiv ℝ (postSinC' Γ) f‖ ≤ 1 := by
  have hfd : ∀ f : C(Γ, ℝ), fderiv ℝ (postSinC' Γ) f = multCMapCLM' (postCosC' Γ f) :=
    fun f ↦ (hasFDerivAt_postSinC' f).fderiv
  refine ⟨fun f ↦ (hasFDerivAt_postSinC' f).differentiableAt, ?_, fun f ↦ ?_⟩
  · rw [show fderiv ℝ (postSinC' Γ) = fun f ↦ multCMapCLM' (postCosC' Γ f) from funext hfd]
    exact multCMapCLM'.continuous.comp
      (ContinuousMap.continuous_postcomp ⟨Real.cos, Real.continuous_cos⟩)
  · rw [hfd f]
    have h0 : ‖(multCMapCLM' (Γ := Γ))‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have h1 := (multCMapCLM' (Γ := Γ)).le_opNorm (postCosC' Γ f)
    have h2 : ‖postCosC' Γ f‖ ≤ 1 := ((postCosC' Γ f).norm_le zero_le_one).mpr fun s ↦ by
      simpa [postCosC', Real.norm_eq_abs] using Real.abs_cos_le_one (f s)
    exact h1.trans (by simpa using mul_le_mul h0 h2 (norm_nonneg _) zero_le_one)

private def mfnStepSplit' {d : ℕ} (Re : ℝ) (step : MfnStep d) :
    ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) × (Fin d → ℝ) :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun z j ↦ step.weight.mulVec z j *
        sinusoidalReynoldsFilter step.freq step.phase Re j
      map_add' := fun z₁ z₂ ↦ by ext j; simp [Matrix.mulVec_add, add_mul]
      map_smul' := fun c z ↦ by ext j; simp [Matrix.mulVec_smul]; ring },
    fun j ↦ step.bias j * sinusoidalReynoldsFilter step.freq step.phase Re j)

private def mfnSplit' {d : ℕ} (Re : ℝ) :
    List (MfnStep d) → ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) × (Fin d → ℝ)
  | [] => (ContinuousLinearMap.id ℝ (Fin d → ℝ), 0)
  | step :: rest =>
      let p1 := mfnStepSplit' Re step; let p2 := mfnSplit' Re rest
      (p2.1.comp p1.1, p2.1 p1.2 + p2.2)

private lemma mfnHiddenRecursion_eq_mfnSplit' {d : ℕ} (Re : ℝ) (steps : List (MfnStep d))
    (z : Fin d → ℝ) :
    mfnHiddenRecursion steps Re z = (mfnSplit' Re steps).1 z + (mfnSplit' Re steps).2 := by
  induction steps generalizing z with
  | nil => simp [mfnSplit']
  | cons step rest ih =>
    have hstep :
        mfnStepEval step Re z = (mfnStepSplit' Re step).1 z + (mfnStepSplit' Re step).2 := by
      ext j; simp [mfnStepEval_apply, mfnStepSplit', add_mul]
    simp only [mfnHiddenRecursion_cons, ih, hstep, mfnSplit', ContinuousLinearMap.comp_apply,
      map_add, add_assoc]

/-- Smoothness, Fréchet differentiability, continuous `fderiv`, and uniform derivative bound on
`C(WallTorus Lx Lz, ℝ)` for `φ ↦ Real.sin ((observerOperator ... φ pt) 0)`. -/
theorem observerOperator_sin_id_smooth_bounded {Lx δ Lz : ℝ} [Fact (0 < Lx)] [Fact (0 < Lz)]
    {M2 M3 d0 d1 np : ℕ}
    (μΓ : Measure (WallTorus Lx Lz)) [IsFiniteMeasure μΓ]
    (modes2D : Fin M2 → C(WallTorus Lx Lz, ℝ))
    (μΩ : Measure (ChannelDomain Lx δ Lz)) [IsFiniteMeasure μΩ]
    (modes3D : Fin M3 → C(ChannelDomain Lx δ Lz, ℝ))
    (enc2D : FourierLayer M2 1 d0) (steps : List (MfnStep d0))
    (mfnWeight : Matrix (Fin d1) (Fin d0) ℝ) (mfnBias : Fin d1 → ℝ)
    (heads3D : Fin 3 → FourierLayer M3 (d1 + np) 1) (Re : ℝ) (pt : ChannelDomain Lx δ Lz) :
    let G : C(WallTorus Lx Lz, ℝ) → ℝ := fun φ ↦
      Real.sin ((observerOperator μΓ modes2D μΩ modes3D Real.sin Real.continuous_sin enc2D
        steps mfnWeight mfnBias id continuous_id heads3D Re φ pt) 0)
    Continuous G ∧ Differentiable ℝ G ∧ Continuous (fderiv ℝ G) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : C(WallTorus Lx Lz, ℝ), ‖fderiv ℝ G φ‖ ≤ B := by
  let Γ := WallTorus Lx Lz
  let Ω := ChannelDomain Lx δ Lz
  let modCLM (n : Fin M2) : C(Γ, ℝ) →L[ℝ] ℝ :=
    (fnoModalCoeffCLM' μΓ modes2D n 0).comp liftScalarCLM'
  let preCoordCLM (k : Fin d0) : C(Γ, ℝ) →L[ℝ] C(Γ, ℝ) :=
    enc2D.localWeight k 0 • ContinuousLinearMap.id ℝ C(Γ, ℝ) +
      ∑ m : Fin M2, ∑ n : Fin M2,
        (enc2D.spectralWeight m n k 0 • modCLM n).smulRight (modes2D m)
  let encCoord (k : Fin d0) (φ : C(Γ, ℝ)) : C(Γ, ℝ) :=
    postSinC' Γ (preCoordCLM k φ + ContinuousMap.const Γ (enc2D.bias k))
  let dEncCoord (k : Fin d0) (φ : C(Γ, ℝ)) : C(Γ, ℝ) →L[ℝ] C(Γ, ℝ) :=
    (fderiv ℝ (postSinC' Γ) (preCoordCLM k φ + ContinuousMap.const Γ (enc2D.bias k))).comp
      (preCoordCLM k)
  let hEnc (φ : C(Γ, ℝ)) : C(Γ, Fin d0 → ℝ) := ∑ k : Fin d0, chLift' k (encCoord k φ)
  have hEnc_eq : ∀ φ, hEnc φ = fnoLayer μΓ modes2D Real.sin Real.continuous_sin
      enc2D.localWeight enc2D.spectralWeight enc2D.bias (liftScalarChannel φ) := by
    intro φ; ext s k
    simp only [hEnc, ContinuousMap.sum_apply, Finset.sum_apply, chLift',
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
    rw [Finset.sum_eq_single k (fun c _ hc ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hc)
      (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [encCoord, postSinC', ContinuousMap.coe_mk, fnoLayer_apply, fnoPreActivation_apply,
      liftScalarChannel_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    congr 1
    simp only [preCoordCLM, modCLM, ContinuousMap.add_apply, ContinuousMap.const_apply,
      ContinuousMap.sum_apply, ContinuousMap.smul_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_id', id_eq, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, fnoModalCoeffCLM', liftScalarCLM',
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
      fnoModalCoeff_apply, liftScalarChannel_apply, ContinuousMap.coe_mk]
    rw [show (∑ m : Fin M2, ∑ n : Fin M2,
        (enc2D.spectralWeight m n k 0 * ∫ s, modes2D n s * φ s ∂μΓ) * modes2D m s) =
      ∑ m : Fin M2, modes2D m s * ∑ n : Fin M2,
        enc2D.spectralWeight m n k 0 * ∫ s, modes2D n s * φ s ∂μΓ from
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hSin := smooth_postSinC' (Γ := Γ)
  have henc_coord_hfd : ∀ k φ, HasFDerivAt (encCoord k) (dEncCoord k φ) φ := fun k φ ↦
    ((hSin.1 _).hasFDerivAt).comp φ
      ((preCoordCLM k).hasFDerivAt.add_const (ContinuousMap.const Γ (enc2D.bias k)))
  have henc_hfd : ∀ φ, HasFDerivAt hEnc
      (∑ k : Fin d0, (chLift' k).comp (dEncCoord k φ)) φ := fun φ ↦ by
    simpa [hEnc] using HasFDerivAt.fun_sum fun k _ ↦
      (chLift' k).hasFDerivAt.comp φ (henc_coord_hfd k φ)
  have henc_diff : Differentiable ℝ hEnc := fun φ ↦ (henc_hfd φ).differentiableAt
  have henc_fd_cont : Continuous (fderiv ℝ hEnc) := by
    rw [show fderiv ℝ hEnc = fun φ ↦ ∑ k : Fin d0, (chLift' k).comp (dEncCoord k φ) from
      funext fun φ ↦ (henc_hfd φ).fderiv]
    have hcont_k : ∀ k : Fin d0, Continuous (fun φ ↦ (chLift' k).comp (dEncCoord k φ)) := fun k ↦
      (ContinuousLinearMap.compL ℝ C(Γ, ℝ) C(Γ, ℝ) C(Γ, Fin d0 → ℝ)
        (chLift' k)).continuous.comp
        (((ContinuousLinearMap.compL ℝ C(Γ, ℝ) C(Γ, ℝ) C(Γ, ℝ)).flip
          (preCoordCLM k)).continuous.comp
          (hSin.2.1.comp ((preCoordCLM k).continuous.add continuous_const)))
    have hsum : ∀ s : Finset (Fin d0),
        Continuous (fun φ ↦ ∑ k ∈ s, (chLift' k).comp (dEncCoord k φ)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hcont_k a).add ih
    exact hsum Finset.univ
  let mfnOutL : (Fin d0 → ℝ) →L[ℝ] (Fin d1 → ℝ) :=
    (LinearMap.toContinuousLinearMap mfnWeight.mulVecLin).comp (mfnSplit' Re steps).1
  let mfnOutC : Fin d1 → ℝ := mfnWeight.mulVec (mfnSplit' Re steps).2 + mfnBias
  have hmfnEval_eq : ∀ (hc : C(Γ, Fin d0 → ℝ)) (s : Γ),
      mfnEval steps mfnWeight mfnBias Re hc s = mfnOutL (hc s) + mfnOutC := by
    intro hc s
    simp only [mfnEval_apply, mfnHiddenRecursion_eq_mfnSplit', Matrix.mulVec_add, mfnOutL,
      mfnOutC, ContinuousLinearMap.comp_apply]
    change mfnWeight.mulVec _ + mfnWeight.mulVec _ + mfnBias =
      mfnWeight.mulVec _ + (mfnWeight.mulVec _ + mfnBias)
    rw [add_assoc]
  let mkLift (hc : C(Γ, Fin d0 → ℝ)) : C(Ω, Fin (d1 + np) → ℝ) :=
    ⟨fun q ↦ Fin.append (mfnOutL (hc (q.1, q.2.2))) (0 : Fin np → ℝ),
      (Fin.appendHomeomorph d1 np).continuous.comp
        ((mfnOutL.continuous.comp (hc.continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).prodMk
            (continuous_const (y := (0 : Fin np → ℝ))))⟩
  let lift2D3D : C(Γ, Fin d0 → ℝ) →L[ℝ] C(Ω, Fin (d1 + np) → ℝ) :=
    LinearMap.mkContinuous
      { toFun := mkLift
        map_add' := fun hc₁ hc₂ ↦ by
          ext q j
          change Fin.append (mfnOutL ((hc₁ + hc₂) (q.1, q.2.2))) (0 : Fin np → ℝ) j =
            Fin.append (mfnOutL (hc₁ (q.1, q.2.2))) (0 : Fin np → ℝ) j +
            Fin.append (mfnOutL (hc₂ (q.1, q.2.2))) (0 : Fin np → ℝ) j
          simp only [ContinuousMap.add_apply, map_add]
          induction j using Fin.addCases <;> simp
        map_smul' := fun c hc ↦ by
          ext q j
          change Fin.append (mfnOutL ((c • hc) (q.1, q.2.2))) (0 : Fin np → ℝ) j =
            c * Fin.append (mfnOutL (hc (q.1, q.2.2))) (0 : Fin np → ℝ) j
          simp only [ContinuousMap.smul_apply, map_smul]
          induction j using Fin.addCases <;> simp }
      ‖mfnOutL‖ (fun hc ↦ ((mkLift hc).norm_le
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun q ↦
          (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun j ↦ by
            change ‖Fin.append (mfnOutL (hc (q.1, q.2.2))) (0 : Fin np → ℝ) j‖ ≤ ‖mfnOutL‖ * ‖hc‖
            induction j using Fin.addCases with
            | left a =>
              rw [Fin.append_left]
              calc ‖mfnOutL (hc (q.1, q.2.2)) a‖
                  ≤ ‖mfnOutL (hc (q.1, q.2.2))‖ := norm_le_pi_norm _ _
                _ ≤ ‖mfnOutL‖ * ‖hc (q.1, q.2.2)‖ := mfnOutL.le_opNorm _
                _ ≤ ‖mfnOutL‖ * ‖hc‖ :=
                  mul_le_mul_of_nonneg_left (hc.norm_coe_le_norm _) (norm_nonneg _)
            | right _ =>
              rw [Fin.append_right, Pi.zero_apply, norm_zero]
              exact mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let hinConst : C(Ω, Fin (d1 + np) → ℝ) :=
    ⟨fun q ↦ Fin.append mfnOutC (posEmb np (q.2.1 : ℝ)),
      (Fin.appendHomeomorph d1 np).continuous.comp
        (continuous_const.prodMk ((continuous_posEmb np).comp
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))))⟩
  have hInf_eq : ∀ hc : C(Γ, Fin d0 → ℝ),
      inflateFeature (np := np) (mfnEval steps mfnWeight mfnBias Re hc) =
        lift2D3D hc + hinConst := by
    intro hc; ext q j
    simp only [inflateFeature_apply, hmfnEval_eq]
    change Fin.append (mfnOutL (hc (q.1, q.2.2)) + mfnOutC) (posEmb np (q.2.1 : ℝ)) j =
      Fin.append (mfnOutL (hc (q.1, q.2.2))) (0 : Fin np → ℝ) j +
      Fin.append mfnOutC (posEmb np (q.2.1 : ℝ)) j
    induction j using Fin.addCases <;> simp
  let headL : C(Ω, Fin (d1 + np) → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin (d1 + np),
      (heads3D 0).localWeight 0 j • ((evalWallCLM' pt).comp (chProj' j)) +
    ∑ m : Fin M3, ∑ n : Fin M3, ∑ j : Fin (d1 + np),
      (modes3D m pt * (heads3D 0).spectralWeight m n 0 j) •
        (fnoModalCoeffCLM' μΩ modes3D n j)
  let L_obs : C(Γ, Fin d0 → ℝ) →L[ℝ] ℝ := headL.comp lift2D3D
  let c_obs : ℝ := headL hinConst + (heads3D 0).bias 0
  have hObs_eq : ∀ φ : C(Γ, ℝ),
      observerOperator μΓ modes2D μΩ modes3D Real.sin Real.continuous_sin enc2D steps mfnWeight
        mfnBias id continuous_id heads3D Re φ pt 0 = L_obs (hEnc φ) + c_obs := by
    intro φ
    rw [observerOperator_apply, fnoLayer_apply, id_eq, fnoPreActivation_apply,
      ← hEnc_eq φ, hInf_eq (hEnc φ)]
    have hhead : ∀ hin : C(Ω, Fin (d1 + np) → ℝ),
        ((heads3D 0).localWeight.mulVec (hin pt)) 0 + (∑ m : Fin M3, modes3D m pt *
          ∑ n : Fin M3, ((heads3D 0).spectralWeight m n).mulVec
            (fnoModalCoeff μΩ modes3D hin n) 0) = headL hin := by
      intro hin
      simp only [headL, add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
        evalWallCLM', fnoModalCoeffCLM', chProj', LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, ContinuousMap.coe_mk, smul_eq_mul, Matrix.mulVec, dotProduct,
        fnoModalCoeff_apply]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hhead (lift2D3D (hEnc φ) + hinConst), map_add headL]
    change headL (lift2D3D (hEnc φ)) + headL hinConst + (heads3D 0).bias 0 = _
    simp [L_obs, c_obs, add_assoc]
  have hG_eq : (fun φ ↦ Real.sin ((observerOperator μΓ modes2D μΩ modes3D Real.sin
      Real.continuous_sin enc2D steps mfnWeight mfnBias id continuous_id heads3D Re φ pt) 0)) =
      fun φ ↦ Real.sin (L_obs (hEnc φ) + c_obs) := funext fun φ ↦ by rw [hObs_eq φ]
  have hG_hfd : ∀ φ, HasFDerivAt (fun φ' ↦ Real.sin (L_obs (hEnc φ') + c_obs))
      (Real.cos (L_obs (hEnc φ) + c_obs) • (L_obs.comp (fderiv ℝ hEnc φ))) φ := fun φ ↦ by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (L_obs (hEnc φ) + c_obs)).comp_hasFDerivAt φ
        ((L_obs.hasFDerivAt.comp φ (henc_diff φ).hasFDerivAt).add_const c_obs)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hG_eq]; exact Real.continuous_sin.comp
      ((L_obs.continuous.comp henc_diff.continuous).add continuous_const)
  · rw [hG_eq]; exact fun φ ↦ (hG_hfd φ).differentiableAt
  · rw [hG_eq]
    have hfd_eq : fderiv ℝ (fun φ' ↦ Real.sin (L_obs (hEnc φ') + c_obs)) =
        fun φ ↦ Real.cos (L_obs (hEnc φ) + c_obs) • (L_obs.comp (fderiv ℝ hEnc φ)) :=
      funext fun φ ↦ (hG_hfd φ).fderiv
    rw [hfd_eq]
    exact (Real.continuous_cos.comp
      ((L_obs.continuous.comp henc_diff.continuous).add continuous_const)).smul
      ((ContinuousLinearMap.compL ℝ C(Γ, ℝ) C(Γ, Fin d0 → ℝ) ℝ L_obs).continuous.comp
        henc_fd_cont)
  · refine ⟨‖L_obs‖ * ∑ k : Fin d0, ‖chLift' (D := Γ) k‖ * ‖preCoordCLM k‖, by positivity,
        fun φ ↦ ?_⟩
    rw [hG_eq, (hG_hfd φ).fderiv, norm_smul, Real.norm_eq_abs]
    have h_enc_bd :
        ‖fderiv ℝ hEnc φ‖ ≤ ∑ k : Fin d0, ‖chLift' (D := Γ) k‖ * ‖preCoordCLM k‖ := by
      rw [(henc_hfd φ).fderiv]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦
        ((chLift' (D := Γ) k).opNorm_comp_le (dEncCoord k φ)).trans ?_)
      refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
        (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right (hSin.2.2 _) (norm_nonneg _)).trans_eq (one_mul _)
    calc |Real.cos (L_obs (hEnc φ) + c_obs)| * ‖L_obs.comp (fderiv ℝ hEnc φ)‖
        ≤ 1 * (‖L_obs‖ * ‖fderiv ℝ hEnc φ‖) :=
          mul_le_mul (Real.abs_cos_le_one _) (L_obs.opNorm_comp_le _) (norm_nonneg _) zero_le_one
      _ = ‖L_obs‖ * ‖fderiv ℝ hEnc φ‖ := one_mul _
      _ ≤ ‖L_obs‖ * ∑ k : Fin d0, ‖chLift' (D := Γ) k‖ * ‖preCoordCLM k‖ :=
          mul_le_mul_of_nonneg_left h_enc_bd (norm_nonneg _)

end Papers.arxiv_2510_03360

end
