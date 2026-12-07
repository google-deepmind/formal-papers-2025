module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: De-xuan Xu, Zhun Gou, Nan-jing Huang,
   "Linear-quadratic stochastic nonzero-sum differential games between graphon teams",
   arXiv:2506.11468, https://arxiv.org/abs/2506.11468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11468.C12ItoPrelims

/-!
# Dyadic Itô Discretization Error Terms and Martingale Cancellation Step

Defines the six dyadic discretization error terms `c12Error1`–`c12Error5` for the `C^{1,2}`
Itô expectation proof, proves their `AEStronglyMeasurable` regularity, and establishes the exact
telescoping expectation identity `c12_step_id` at dyadic level `m` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.11468».c12Error1`, `Papers.«arxiv-2506.11468».c12Error2`,
  `Papers.«arxiv-2506.11468».c12Error3a`, `Papers.«arxiv-2506.11468».c12Error3b`,
  `Papers.«arxiv-2506.11468».c12Error4`, `Papers.«arxiv-2506.11468».c12Error5`:
  dyadic discretization error terms for the `C^{1,2}` Itô expansion.
* `Papers.«arxiv-2506.11468».c12_aem_helpers`: joint measurability of the six dyadic errors.
* `Papers.«arxiv-2506.11468».c12_step_id`: exact level-`m` dyadic expectation identity via
  first- and second-order Wiener increment orthogonality.

## Source correspondence

Cites `LQSNDGBGFT.tex` (`arXiv:2506.11468v1`):
* Proposition 2.1, lines 231–239: dyadic discretization identity used to prove Eq. (5).

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter Set
open scoped NNReal ENNReal InnerProductSpace lp Topology Interval

namespace Papers.arxiv_2506_11468

variable {Ω κ₁ κ₂ : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Section 1: Dyadic discretization error terms -/

/-- Dyadic time-derivative remainder `E₁` in the `C^{1,2}` Itô expansion. -/
@[expose] def c12Error1 (T : ℝ≥0) (Vt : ℝ → JointStateSpace → ℝ)
    (x : ℝ≥0 → Ω → JointStateSpace) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ m),
    ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
      (Vt s (x (dyadicTime T m (k + 1)) ω) - Vt s (x s.toNNReal ω))

/-- Dyadic gradient-drift remainder `E₂` in the `C^{1,2}` Itô expansion. -/
@[expose] def c12Error2 (T : ℝ≥0) (V : ℝ → JointStateSpace → ℝ)
    (x b₀ : ℝ≥0 → Ω → JointStateSpace) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ m),
    ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
      ⟪stateGrad (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω) -
        stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ

/-- Dyadic quadratic drift-drift remainder `E_{3a}` in the `C^{1,2}` Itô expansion. -/
@[expose] def c12Error3a (T : ℝ≥0) (V : ℝ → JointStateSpace → ℝ)
    (x b₀ : ℝ≥0 → Ω → JointStateSpace) (m : ℕ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
    ⟪stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω)
        (∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ), b₀ s.toNNReal ω),
      ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ), b₀ s.toNNReal ω⟫_ℝ

/-- Dyadic quadratic drift-noise cross remainder `E_{3b}` in the `C^{1,2}` Itô expansion. -/
@[expose] def c12Error3b (T : ℝ≥0) (V : ℝ → JointStateSpace → ℝ)
    (x b₀ I : ℝ≥0 → Ω → JointStateSpace) (m : ℕ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
    (⟪stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω)
        (∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ), b₀ s.toNNReal ω),
      I (dyadicTime T m (k + 1)) ω - I (dyadicTime T m k) ω⟫_ℝ +
    ⟪stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω)
        (I (dyadicTime T m (k + 1)) ω - I (dyadicTime T m k) ω),
      ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ), b₀ s.toNNReal ω⟫_ℝ)

/-- Dyadic second-order Taylor Hessian remainder `E₄` in the `C^{1,2}` Itô expansion. -/
@[expose] def c12Error4 (T : ℝ≥0) (V : ℝ → JointStateSpace → ℝ)
    (x : ℝ≥0 → Ω → JointStateSpace) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ m),
    ∫ θ in (0 : ℝ)..1, (1 - θ) *
      ⟪(stateHessOp (V (dyadicTime T m k : ℝ))
            ((1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω) -
          stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω))
          (x (dyadicTime T m (k + 1)) ω - x (dyadicTime T m k) ω),
        x (dyadicTime T m (k + 1)) ω - x (dyadicTime T m k) ω⟫_ℝ

/-- Dyadic trace remainder `E₅` in the `C^{1,2}` Itô expansion. -/
@[expose] def c12Error5 (P : TeamGameParams) (Q : JointStateSpace →L[ℝ] JointStateSpace)
    (V : ℝ → JointStateSpace → ℝ) (x : ℝ≥0 → Ω → JointStateSpace) (m : ℕ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
    ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
      ((stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
          stateHessOp (V s) (x s.toNNReal ω)) ∘L
        (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace

/-- Defining equation for `c12Error1`. -/
theorem c12Error1_def (T : ℝ≥0) (Vt : ℝ → JointStateSpace → ℝ)
    (x : ℝ≥0 → Ω → JointStateSpace) (m : ℕ) (ω : Ω) :
    c12Error1 T Vt x m ω = ∑ k ∈ Finset.range (2 ^ m),
      ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
        (Vt s (x (dyadicTime T m (k + 1)) ω) - Vt s (x s.toNNReal ω)) := rfl

/-- Defining equation for `c12Error2`. -/
theorem c12Error2_def (T : ℝ≥0) (V : ℝ → JointStateSpace → ℝ)
    (x b₀ : ℝ≥0 → Ω → JointStateSpace) (m : ℕ) (ω : Ω) :
    c12Error2 T V x b₀ m ω = ∑ k ∈ Finset.range (2 ^ m),
      ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
        ⟪stateGrad (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω) -
          stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ := rfl

/-- Defining equation for `c12Error3a`. -/
theorem c12Error3a_def (T : ℝ≥0) (V : ℝ → JointStateSpace → ℝ)
    (x b₀ : ℝ≥0 → Ω → JointStateSpace) (m : ℕ) (ω : Ω) :
    c12Error3a T V x b₀ m ω = (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
      ⟪stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω)
          (∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ), b₀ s.toNNReal ω),
        ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
          b₀ s.toNNReal ω⟫_ℝ := rfl

/-- Defining equation for `c12Error3b`. -/
theorem c12Error3b_def (T : ℝ≥0) (V : ℝ → JointStateSpace → ℝ)
    (x b₀ I : ℝ≥0 → Ω → JointStateSpace) (m : ℕ) (ω : Ω) :
    c12Error3b T V x b₀ I m ω = (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
      (⟪stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω)
          (∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ), b₀ s.toNNReal ω),
        I (dyadicTime T m (k + 1)) ω - I (dyadicTime T m k) ω⟫_ℝ +
      ⟪stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω)
          (I (dyadicTime T m (k + 1)) ω - I (dyadicTime T m k) ω),
        ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ),
          b₀ s.toNNReal ω⟫_ℝ) := rfl

/-- Defining equation for `c12Error4`. -/
theorem c12Error4_def (T : ℝ≥0) (V : ℝ → JointStateSpace → ℝ)
    (x : ℝ≥0 → Ω → JointStateSpace) (m : ℕ) (ω : Ω) :
    c12Error4 T V x m ω = ∑ k ∈ Finset.range (2 ^ m),
      ∫ θ in (0 : ℝ)..1, (1 - θ) *
        ⟪(stateHessOp (V (dyadicTime T m k : ℝ))
              ((1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω) -
            stateHessOp (V (dyadicTime T m k : ℝ)) (x (dyadicTime T m k) ω))
            (x (dyadicTime T m (k + 1)) ω - x (dyadicTime T m k) ω),
          x (dyadicTime T m (k + 1)) ω - x (dyadicTime T m k) ω⟫_ℝ := rfl

/-- Defining equation for `c12Error5`. -/
theorem c12Error5_def (P : TeamGameParams) (Q : JointStateSpace →L[ℝ] JointStateSpace)
    (V : ℝ → JointStateSpace → ℝ) (x : ℝ≥0 → Ω → JointStateSpace) (m : ℕ) (ω : Ω) :
    c12Error5 P Q V x m ω = (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
      ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
        ((stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
            stateHessOp (V s) (x s.toNNReal ω)) ∘L
          (noiseOp P ∘L Q ∘L (noiseOp P).adjoint)).operatorTrace := rfl

/-! ### Section 2: Measurability and dyadic expectation identity -/

private lemma stronglyMeasurable_eval_prod_Iic
    {E : Type*} [TopologicalSpace E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {f : ℝ≥0 → Ω → E}
    (hf : IsStronglyProgressiveOn ℱ T f) :
    StronglyMeasurable (fun q : ℝ × Ω ↦ f (min q.1.toNNReal T) q.2) := by
  let φ : ℝ × Ω → Iic T × Ω := fun q ↦ (⟨min q.1.toNNReal T, min_le_right _ _⟩, q.2)
  have h1 : @Measurable (ℝ × Ω) (Iic T) inferInstance Subtype.instMeasurableSpace
      (fun q : ℝ × Ω ↦ (φ q).1) :=
    ((continuous_real_toNNReal.measurable.comp (@measurable_fst ℝ Ω inferInstance mΩ)).min
      measurable_const).subtype_mk
  have h2 : @Measurable (ℝ × Ω) Ω inferInstance (ℱ T) (fun q : ℝ × Ω ↦ (φ q).2) :=
    fun _ hs ↦ @measurable_snd ℝ Ω inferInstance mΩ _ (ℱ.le T _ hs)
  exact (hf T le_rfl).comp_measurable
    (@Measurable.prod (ℝ × Ω) (Iic T) Ω inferInstance Subtype.instMeasurableSpace (ℱ T) φ h1 h2)

/-- Almost-everywhere strong measurability of all six dyadic discretization errors `c12Error1`–
`c12Error5`. -/
theorem c12_aem_helpers
    {P : TeamGameParams} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {x : ℝ≥0 → Ω → JointStateSpace} (hx : HasContinuousSupMoment ℱ μP P.T 2 x)
    {b₀ : ℝ≥0 → Ω → JointStateSpace} (hb₀_prog : IsStronglyProgressiveOn ℱ P.T b₀)
    {I : ℝ≥0 → Ω → JointStateSpace}
    (hI : IsCylindricalHSWienerIntegral ℱ μP β (jointBasis e₁ e₂) P.T
      (fun _ _ ↦ noiseOp P ∘L
        jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) I)
    {V Vt : ℝ → JointStateSpace → ℝ}
    (hVt_cont : ContinuousOn (fun p : ℝ × JointStateSpace ↦ Vt p.1 p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    (hVx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateGrad (V p.1) p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    (hVxx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateHessOp (V p.1) p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    (m : ℕ) :
    let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
    AEStronglyMeasurable (c12Error1 P.T Vt x m) μP ∧
    AEStronglyMeasurable (c12Error2 P.T V x b₀ m) μP ∧
    AEStronglyMeasurable (c12Error3a P.T V x b₀ m) μP ∧
    AEStronglyMeasurable (c12Error3b P.T V x b₀ I m) μP ∧
    AEStronglyMeasurable (c12Error4 P.T V x m) μP ∧
    AEStronglyMeasurable (c12Error5 P Q V x m) μP := by
  let _ : IsProbabilityMeasure μP := hβ.isProbabilityMeasure
  let ΔB : ℕ → ℕ → Ω → JointStateSpace := fun m' k ω ↦
    ∫ s in Ioc (dyadicTime P.T m' k : ℝ) (dyadicTime P.T m' (k + 1) : ℝ), b₀ s.toNNReal ω
  let ΔI : ℕ → ℕ → Ω → JointStateSpace :=
    fun m' k ω ↦ I (dyadicTime P.T m' (k + 1)) ω - I (dyadicTime P.T m' k) ω
  let Δx : ℕ → ℕ → Ω → JointStateSpace :=
    fun m' k ω ↦ x (dyadicTime P.T m' (k + 1)) ω - x (dyadicTime P.T m' k) ω
  let clampT : ℝ → ℝ := fun r ↦ min (max r 0) (P.T : ℝ)
  have hclamp_mem (r : ℝ) : clampT r ∈ Icc (0 : ℝ) P.T :=
    ⟨le_min (le_max_right r 0) P.T.2, min_le_right _ _⟩
  have hclamp_cont : Continuous clampT := (continuous_id.max continuous_const).min continuous_const
  have hx_prod := stronglyMeasurable_eval_prod_Iic hx.isStronglyProgressiveOn
  have hb₀_prod := stronglyMeasurable_eval_prod_Iic hb₀_prog
  have hΔB_aem (k : ℕ) (hk : k < 2 ^ m) : AEStronglyMeasurable (ΔB m k) μP := by
    have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk)
    refine (StronglyMeasurable.integral_prod_left
      (f := fun s ω ↦ b₀ (min s.toNNReal P.T) ω)
      (μ := volume.restrict (Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)))
      hb₀_prod).aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [min_eq_left
          (Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr hbT)))])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show c12Error1 P.T Vt x m = fun ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
          (Vt s (x (dyadicTime P.T m (k + 1)) ω) - Vt s (x s.toNNReal ω)) from
      funext (c12Error1_def P.T Vt x m)]
    refine Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    have hVt_c : Continuous fun p : ℝ × JointStateSpace ↦ Vt (clampT p.1) p.2 :=
      hVt_cont.comp_continuous ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨hclamp_mem p.1, mem_univ _⟩
    have hf_sm : StronglyMeasurable (fun q : ℝ × Ω ↦ q.1) :=
      (@measurable_fst ℝ Ω inferInstance mΩ).stronglyMeasurable
    have hsm : StronglyMeasurable (Function.uncurry fun s ω ↦
        Vt (clampT s) (x (dyadicTime P.T m (k + 1)) ω) -
          Vt (clampT s) (x (min s.toNNReal P.T) ω)) :=
      (hVt_c.comp_stronglyMeasurable (hf_sm.prodMk
        (((hx.stronglyAdapted hbT).mono (ℱ.le _)).comp_measurable
          (@measurable_snd ℝ Ω inferInstance mΩ)))).sub
        (hVt_c.comp_stronglyMeasurable (hf_sm.prodMk hx_prod))
    refine (hsm.integral_prod_left
      (μ := volume.restrict (Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)))
      ).aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
    have hs_Icc : s ∈ Icc (0 : ℝ) P.T :=
      ⟨(dyadicTime P.T m k).2.trans hs.1.le, hs.2.trans (NNReal.coe_le_coe.mpr hbT)⟩
    have hcl : clampT s = s := by simp [clampT, max_eq_left hs_Icc.1, min_eq_left hs_Icc.2]
    simp [hcl, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs_Icc.2)]
  · rw [show c12Error2 P.T V x b₀ m = fun ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
          ⟪stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
            stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ from
      funext (c12Error2_def P.T V x b₀ m)]
    refine Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    have haT := (dyadicTime_mono (T := P.T) m (Nat.le_succ k)).trans hbT
    have hVx_c : Continuous fun p : ℝ × JointStateSpace ↦ stateGrad (V (clampT p.1)) p.2 :=
      hVx_cont.comp_continuous ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨hclamp_mem p.1, mem_univ _⟩
    have hg0_sm : StronglyMeasurable
        (fun q : ℝ × Ω ↦ stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) q.2)) :=
      (hVx_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨⟨(dyadicTime P.T m k).2, NNReal.coe_le_coe.mpr haT⟩, mem_univ _⟩
      ).comp_stronglyMeasurable
        (((hx.stronglyAdapted haT).mono (ℱ.le _)).comp_measurable
          (@measurable_snd ℝ Ω inferInstance mΩ))
    have hf_sm : StronglyMeasurable (fun q : ℝ × Ω ↦ q.1) :=
      (@measurable_fst ℝ Ω inferInstance mΩ).stronglyMeasurable
    have hsm : StronglyMeasurable (Function.uncurry fun s ω ↦
        ⟪stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
          stateGrad (V (clampT s)) (x (min s.toNNReal P.T) ω),
          b₀ (min s.toNNReal P.T) ω⟫_ℝ) :=
      (hg0_sm.sub (hVx_c.comp_stronglyMeasurable (hf_sm.prodMk hx_prod))).inner hb₀_prod
    refine (hsm.integral_prod_left
      (μ := volume.restrict (Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)))
      ).aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
    have hs_Icc : s ∈ Icc (0 : ℝ) P.T :=
      ⟨(dyadicTime P.T m k).2.trans hs.1.le, hs.2.trans (NNReal.coe_le_coe.mpr hbT)⟩
    have hcl : clampT s = s := by simp [clampT, max_eq_left hs_Icc.1, min_eq_left hs_Icc.2]
    simp [hcl, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs_Icc.2)]
  · rw [show c12Error3a P.T V x b₀ m = fun ω ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
        ⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)
            (ΔB m k ω), ΔB m k ω⟫_ℝ from
      funext (c12Error3a_def P.T V x b₀ m)]
    refine (Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ?_).const_mul (1 / 2 : ℝ)
    have hk_lt := Finset.mem_range.mp hk
    have haT := (dyadicTime_mono (T := P.T) m (Nat.le_succ k)).trans
      (dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk_lt))
    have hH_sm : StronglyMeasurable
        (fun ω ↦ stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)) :=
      (hVxx_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨⟨(dyadicTime P.T m k).2, NNReal.coe_le_coe.mpr haT⟩, mem_univ _⟩
      ).comp_stronglyMeasurable ((hx.stronglyAdapted haT).mono (ℱ.le _))
    exact (((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
      (hH_sm.aestronglyMeasurable.prodMk (hΔB_aem k hk_lt))).inner (hΔB_aem k hk_lt))
  · rw [show c12Error3b P.T V x b₀ I m = fun ω ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
        (⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)
            (ΔB m k ω), ΔI m k ω⟫_ℝ +
          ⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)
            (ΔI m k ω), ΔB m k ω⟫_ℝ) from
      funext (c12Error3b_def P.T V x b₀ I m)]
    refine (Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ?_).const_mul (1 / 2 : ℝ)
    have hk_lt := Finset.mem_range.mp hk
    have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk_lt)
    have haT := (dyadicTime_mono (T := P.T) m (Nat.le_succ k)).trans hbT
    have hH_sm : StronglyMeasurable
        (fun ω ↦ stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)) :=
      (hVxx_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨⟨(dyadicTime P.T m k).2, NNReal.coe_le_coe.mpr haT⟩, mem_univ _⟩
      ).comp_stronglyMeasurable ((hx.stronglyAdapted haT).mono (ℱ.le _))
    have hΔI_sm : StronglyMeasurable (ΔI m k) :=
      ((hI.hasContinuousSupMoment.stronglyAdapted hbT).mono (ℱ.le _)).sub
        ((hI.hasContinuousSupMoment.stronglyAdapted haT).mono (ℱ.le _))
    exact (((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_aestronglyMeasurable
      (hH_sm.aestronglyMeasurable.prodMk (hΔB_aem k hk_lt))).inner hΔI_sm.aestronglyMeasurable).add
      (((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_stronglyMeasurable
        (hH_sm.prodMk hΔI_sm)).aestronglyMeasurable.inner (hΔB_aem k hk_lt))
  · rw [show c12Error4 P.T V x m = fun ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        ∫ θ in (0 : ℝ)..1, (1 - θ) *
          ⟪(stateHessOp (V (dyadicTime P.T m k : ℝ))
                ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω) -
              stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω))
              (x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω),
            x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω⟫_ℝ from
      funext (c12Error4_def P.T V x m)]
    refine Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    have haT := (dyadicTime_mono (T := P.T) m (Nat.le_succ k)).trans hbT
    have hH_cont : Continuous (stateHessOp (V (dyadicTime P.T m k : ℝ))) :=
      hVxx_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨⟨(dyadicTime P.T m k).2, NNReal.coe_le_coe.mpr haT⟩, mem_univ _⟩
    have hx0_sm : StronglyMeasurable (fun q : ℝ × Ω ↦ x (dyadicTime P.T m k) q.2) :=
      ((hx.stronglyAdapted haT).mono (ℱ.le _)).comp_measurable
        (@measurable_snd ℝ Ω inferInstance mΩ)
    have hx1_sm : StronglyMeasurable (fun q : ℝ × Ω ↦ x (dyadicTime P.T m (k + 1)) q.2) :=
      ((hx.stronglyAdapted hbT).mono (ℱ.le _)).comp_measurable
        (@measurable_snd ℝ Ω inferInstance mΩ)
    have hdx_sm : StronglyMeasurable (fun q : ℝ × Ω ↦ Δx m k q.2) := hx1_sm.sub hx0_sm
    have hf_sm : StronglyMeasurable (fun q : ℝ × Ω ↦ q.1) :=
      (@measurable_fst ℝ Ω inferInstance mΩ).stronglyMeasurable
    have h1sub_sm : StronglyMeasurable (fun q : ℝ × Ω ↦ 1 - q.1) :=
      stronglyMeasurable_const.sub hf_sm
    have hconv_sm : StronglyMeasurable (fun q : ℝ × Ω ↦
        (1 - q.1) • x (dyadicTime P.T m k) q.2 + q.1 • x (dyadicTime P.T m (k + 1)) q.2) :=
      (h1sub_sm.smul hx0_sm).add (hf_sm.smul hx1_sm)
    have hsm : StronglyMeasurable (Function.uncurry fun θ ω ↦ (1 - θ) *
        ⟪(stateHessOp (V (dyadicTime P.T m k : ℝ))
              ((1 - θ) • x (dyadicTime P.T m k) ω +
                θ • x (dyadicTime P.T m (k + 1)) ω) -
            stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω))
            (Δx m k ω), Δx m k ω⟫_ℝ) :=
      h1sub_sm.mul
        (((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_stronglyMeasurable
          (((hH_cont.comp_stronglyMeasurable hconv_sm).sub
            (hH_cont.comp_stronglyMeasurable hx0_sm)).prodMk hdx_sm)).inner hdx_sm)
    refine (hsm.integral_prod_left
      (μ := volume.restrict (Ioc (0 : ℝ) 1))).aestronglyMeasurable.congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Δx]
    rw [intervalIntegral.integral_of_le zero_le_one]
  · rw [show c12Error5 P (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) V x m =
        fun ω ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
          ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            ((stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
                stateHessOp (V s) (x s.toNNReal ω)) ∘L
              (noiseOp P ∘L jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
                (noiseOp P).adjoint)).operatorTrace from
      funext (c12Error5_def P _ V x m)]
    refine (Finset.aestronglyMeasurable_fun_sum _ fun k hk ↦ ?_).const_mul (1 / 2 : ℝ)
    have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
    have haT := (dyadicTime_mono (T := P.T) m (Nat.le_succ k)).trans hbT
    have hVxx_c : Continuous fun p : ℝ × JointStateSpace ↦ stateHessOp (V (clampT p.1)) p.2 :=
      hVxx_cont.comp_continuous ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨hclamp_mem p.1, mem_univ _⟩
    have hH0_sm : StronglyMeasurable (fun q : ℝ × Ω ↦
        stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) q.2)) :=
      (hVxx_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨⟨(dyadicTime P.T m k).2, NNReal.coe_le_coe.mpr haT⟩, mem_univ _⟩
      ).comp_stronglyMeasurable
        (((hx.stronglyAdapted haT).mono (ℱ.le _)).comp_measurable
          (@measurable_snd ℝ Ω inferInstance mΩ))
    have hf_sm : StronglyMeasurable (fun q : ℝ × Ω ↦ q.1) :=
      (@measurable_fst ℝ Ω inferInstance mΩ).stronglyMeasurable
    have hsm : StronglyMeasurable (Function.uncurry fun s ω ↦
        ((stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
          stateHessOp (V (clampT s)) (x (min s.toNNReal P.T) ω)) ∘L
          (noiseOp P ∘L jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum ∘L
            (noiseOp P).adjoint)).operatorTrace) :=
      (continuous_noiseCov_operatorTrace P e₁ hlam₁_nn hlam₁_sum
        e₂ hlam₂_nn hlam₂_sum).comp_stronglyMeasurable
        (hH0_sm.sub (hVxx_c.comp_stronglyMeasurable (hf_sm.prodMk hx_prod)))
    refine (hsm.integral_prod_left
      (μ := volume.restrict (Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)))
      ).aestronglyMeasurable.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
    have hs_Icc : s ∈ Icc (0 : ℝ) P.T :=
      ⟨(dyadicTime P.T m k).2.trans hs.1.le, hs.2.trans (NNReal.coe_le_coe.mpr hbT)⟩
    have hcl : clampT s = s := by simp [clampT, max_eq_left hs_Icc.1, min_eq_left hs_Icc.2]
    simp [hcl, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs_Icc.2)]

/-- Exact dyadic level-`m` expectation identity relating `E[V(T, x_T)] - V(0, x₀)` minus the
expected generator integral to the sum of the six dyadic discretization error terms. -/
theorem c12_step_id
    {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω}
    {β : κ₁ ⊕ κ₂ → ℝ≥0 → Ω → ℝ} (hβ : IsNormalCylindricalBrownian ℱ β μP)
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {x₀ : JointStateSpace} {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    {W x : ℝ≥0 → Ω → JointStateSpace}
    (hx : IsStateTrajectory P ε ℱ μP x₀ u₁ u₂ W x)
    (hW0 : ∀ ω, W 0 ω = 0)
    {I : ℝ≥0 → Ω → JointStateSpace}
    (hI : IsCylindricalHSWienerIntegral ℱ μP β (jointBasis e₁ e₂) P.T
      (fun _ _ ↦ noiseOp P ∘L
        jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum) I)
    (hI_eq : ∀ r ω, I r ω = noiseOp P (W r ω))
    {V Vt : ℝ → JointStateSpace → ℝ}
    (hVt : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
      HasDerivWithinAt (fun s ↦ V s y) (Vt t y) (Icc (0 : ℝ) P.T) t)
    (hVx_diff : ∀ t ∈ Icc (0 : ℝ) P.T, Differentiable ℝ (V t))
    (hVxx_diff : ∀ t ∈ Icc (0 : ℝ) P.T, Differentiable ℝ (stateGrad (V t)))
    (hVt_cont : ContinuousOn (fun p : ℝ × JointStateSpace ↦ Vt p.1 p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    (hVxx_cont : ContinuousOn
      (fun p : ℝ × JointStateSpace ↦ stateHessOp (V p.1) p.2) (Icc (0 : ℝ) P.T ×ˢ univ))
    {Cx Cxx : ℝ} (hCxx_nn : 0 ≤ Cxx)
    (hCx : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y, ‖stateGrad (V t) y‖ ≤ Cx * (1 + ‖y‖))
    (hCxx : ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y, ‖stateHessOp (V t) y‖ ≤ Cxx)
    (hV_eval_int : ∀ {r : ℝ≥0}, r ≤ P.T → Integrable (fun ω ↦ V (r : ℝ) (x r ω)) μP)
    (hb₀_ae_all : ∀ᵐ ω ∂μP,
      IntegrableOn (fun s : ℝ ↦ trajDriftProcess P ε x u₁ u₂ s.toNNReal ω) (Icc (0 : ℝ) P.T))
    (hG_ae : ∀ᵐ ω ∂μP, IntegrableOn (fun s : ℝ ↦
      Vt s (x s.toNNReal ω) +
        gameGenerator P ε (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
          (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω)) (Icc (0 : ℝ) P.T))
    (hG_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) P.T,
      (Vt s (x s.toNNReal ω) +
        gameGenerator P ε (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
          (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω))) μP)
    (m : ℕ) :
    let b₀ := trajDriftProcess P ε x u₁ u₂
    let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
    (∫ ω, V (P.T : ℝ) (x P.T ω) ∂μP) - V 0 x₀ -
        (∫ ω, (∫ s in Icc (0 : ℝ) P.T, (Vt s (x s.toNNReal ω) +
          gameGenerator P ε Q (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω))) ∂μP) =
      ∫ ω, (c12Error1 P.T Vt x m ω + c12Error2 P.T V x b₀ m ω +
        c12Error3a P.T V x b₀ m ω + c12Error3b P.T V x b₀ I m ω +
        c12Error4 P.T V x m ω + c12Error5 P Q V x m ω) ∂μP := by
  let _ : IsProbabilityMeasure μP := hβ.isProbabilityMeasure
  intro b₀ Q
  let Φ₀ := noiseOp P ∘L jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
  let Nop := noiseOp P ∘L Q ∘L (noiseOp P).adjoint
  let ΔB : ℕ → ℕ → Ω → JointStateSpace := fun m' k ω ↦
    ∫ s in Ioc (dyadicTime P.T m' k : ℝ) (dyadicTime P.T m' (k + 1) : ℝ), b₀ s.toNNReal ω
  let ΔI : ℕ → ℕ → Ω → JointStateSpace :=
    fun m' k ω ↦ I (dyadicTime P.T m' (k + 1)) ω - I (dyadicTime P.T m' k) ω
  let Δx : ℕ → ℕ → Ω → JointStateSpace :=
    fun m' k ω ↦ x (dyadicTime P.T m' (k + 1)) ω - x (dyadicTime P.T m' k) ω
  let M1 : ℕ → Ω → ℝ := fun m' ω ↦ ∑ k ∈ Finset.range (2 ^ m'),
    ⟪stateGrad (V (dyadicTime P.T m' k : ℝ)) (x (dyadicTime P.T m' k) ω), ΔI m' k ω⟫_ℝ
  let M2 : ℕ → Ω → ℝ := fun m' ω ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m'),
    (⟪stateHessOp (V (dyadicTime P.T m' k : ℝ)) (x (dyadicTime P.T m' k) ω) (ΔI m' k ω),
        ΔI m' k ω⟫_ℝ -
      ((dyadicTime P.T m' (k + 1) : ℝ) - (dyadicTime P.T m' k : ℝ)) *
        (stateHessOp (V (dyadicTime P.T m' k : ℝ)) (x (dyadicTime P.T m' k) ω) ∘L
          Nop).operatorTrace)
  have hae_exp : ∀ᵐ ω ∂μP,
      (V (P.T : ℝ) (x P.T ω) - V 0 x₀) -
        (∫ s in Icc (0 : ℝ) P.T, (Vt s (x s.toNNReal ω) +
          gameGenerator P ε Q (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω))) =
      M1 m ω + M2 m ω + (c12Error1 P.T Vt x m ω + c12Error2 P.T V x b₀ m ω +
        c12Error3a P.T V x b₀ m ω + c12Error3b P.T V x b₀ I m ω +
        c12Error4 P.T V x m ω + c12Error5 P Q V x m ω) := by
    filter_upwards [hx.2, hb₀_ae_all, hG_ae] with ω hω hb₀ω hGω
    have h0 := hω 0 zero_le
    rw [NNReal.coe_zero, Icc_self, Measure.restrict_singleton, Real.volume_singleton, zero_smul,
      integral_zero_measure, hW0 ω, map_zero, add_zero, add_zero] at h0
    have hV0_eq : V 0 (x 0 ω) = V 0 x₀ := by rw [h0]
    have htele : V (P.T : ℝ) (x P.T ω) - V 0 x₀ =
        ∑ k ∈ Finset.range (2 ^ m),
          (V (dyadicTime P.T m (k + 1) : ℝ) (x (dyadicTime P.T m (k + 1)) ω) -
            V (dyadicTime P.T m k : ℝ) (x (dyadicTime P.T m k) ω)) := by
      rw [← hV0_eq, Finset.sum_range_sub
        (fun k ↦ V (dyadicTime P.T m k : ℝ) (x (dyadicTime P.T m k) ω))]
      simp only [dyadicTime_zero, NNReal.coe_zero, dyadicTime_pow]
    have hIcc_G : (∫ s in Icc (0 : ℝ) P.T, (Vt s (x s.toNNReal ω) +
          gameGenerator P ε Q (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω))) =
        ∑ k ∈ Finset.range (2 ^ m),
          ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            (Vt s (x s.toNNReal ω) +
              ⟪stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ +
              (1 / 2 : ℝ) * (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace) := by
      rw [← dyadic_Ioc_sum_eq m P.T hGω]
      refine Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [gameGenerator_def]; dsimp only [b₀, trajDriftProcess_apply, Nop, Q]; ring
    have hstep_eq (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
        (V (dyadicTime P.T m (k + 1) : ℝ) (x (dyadicTime P.T m (k + 1)) ω) -
            V (dyadicTime P.T m k : ℝ) (x (dyadicTime P.T m k) ω)) -
          (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            (Vt s (x s.toNNReal ω) +
              ⟪stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ +
              (1 / 2 : ℝ) * (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace)) =
        ⟪stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω), ΔI m k ω⟫_ℝ +
        (1 / 2 : ℝ) *
          (⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔI m k ω),
              ΔI m k ω⟫_ℝ -
            ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
              (stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) ∘L
                Nop).operatorTrace) +
        (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
          (Vt s (x (dyadicTime P.T m (k + 1)) ω) - Vt s (x s.toNNReal ω))) +
        (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
          ⟪stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
            stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ) +
        (1 / 2 : ℝ) *
          ⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔB m k ω),
            ΔB m k ω⟫_ℝ +
        (1 / 2 : ℝ) *
          (⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔB m k ω),
              ΔI m k ω⟫_ℝ +
            ⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔI m k ω),
              ΔB m k ω⟫_ℝ) +
        (∫ θ in (0 : ℝ)..1, (1 - θ) *
          ⟪(stateHessOp (V (dyadicTime P.T m k : ℝ))
                ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω) -
              stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω))
              (Δx m k ω), Δx m k ω⟫_ℝ) +
        (1 / 2 : ℝ) * ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
          ((stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) -
              stateHessOp (V s) (x s.toNNReal ω)) ∘L Nop).operatorTrace := by
      have hk_lt := Finset.mem_range.mp hk
      have hab := dyadicTime_mono (T := P.T) m (Nat.le_succ k)
      have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk_lt)
      have haT := hab.trans hbT
      have ha_mem : (dyadicTime P.T m k : ℝ) ∈ Icc (0 : ℝ) P.T :=
        ⟨(dyadicTime P.T m k).2, NNReal.coe_le_coe.mpr haT⟩
      have hsub : Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ) ⊆ Icc (0 : ℝ) P.T :=
        Ioc_subset_Icc_self.trans
          (Icc_subset_Icc (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hbT))
      have hVt_k : V (dyadicTime P.T m (k + 1) : ℝ) (x (dyadicTime P.T m (k + 1)) ω) -
            V (dyadicTime P.T m k : ℝ) (x (dyadicTime P.T m (k + 1)) ω) =
          ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            Vt s (x (dyadicTime P.T m (k + 1)) ω) := by
        rw [← Nat.succ_eq_add_one]
        exact v_sub_v_eq_setIntegral_Ioc hVt hVt_cont
          (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hab) (NNReal.coe_le_coe.mpr hbT)
          (x (dyadicTime P.T m (k + 1)) ω)
      have hVx_k := taylor_second_order_jointState ha_mem (hVx_diff _ ha_mem) (hVxx_diff _ ha_mem)
        hVxx_cont (x (dyadicTime P.T m k) ω) (Δx m k ω)
      have hsum_add : x (dyadicTime P.T m k) ω + Δx m k ω = x (dyadicTime P.T m (k + 1)) ω := by
        dsimp only [Δx]; abel
      rw [hsum_add] at hVx_k
      have hconv_eq (θ : ℝ) : x (dyadicTime P.T m k) ω + θ • Δx m k ω =
          (1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω := by
        dsimp only [Δx]; module
      simp_rw [hconv_eq] at hVx_k
      have hΔx_eq : Δx m k ω = ΔB m k ω + ΔI m k ω := by
        dsimp only [Δx, ΔB, ΔI]
        have hu : Ioc (0 : ℝ) (dyadicTime P.T m k : ℝ) ∪
            Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ) =
            Ioc (0 : ℝ) (dyadicTime P.T m (k + 1) : ℝ) :=
          Ioc_union_Ioc_eq_Ioc (a := (0 : ℝ)) (b := (dyadicTime P.T m k : ℝ))
            (c := (dyadicTime P.T m (k + 1) : ℝ)) (dyadicTime P.T m k).2
            (NNReal.coe_le_coe.mpr hab)
        have hb₀ω' : IntegrableOn (fun s : ℝ ↦ driftOp P ε (x s.toNNReal ω) +
            controlOp₁ P (u₁ s.toNNReal ω) + controlOp₂ P (u₂ s.toNNReal ω)) (Icc (0 : ℝ) P.T) :=
          hb₀ω
        rw [hω (dyadicTime P.T m (k + 1)) hbT, hω (dyadicTime P.T m k) haT, hI_eq, hI_eq,
          integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← hu,
          setIntegral_union (μ := volume)
            (Ioc_disjoint_Ioc_of_le (a := (0 : ℝ)) (b := (dyadicTime P.T m k : ℝ))
              (c := (dyadicTime P.T m k : ℝ)) (d := (dyadicTime P.T m (k + 1) : ℝ)) le_rfl)
            measurableSet_Ioc
            (hb₀ω'.mono_set (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr haT))))
            (hb₀ω'.mono_set (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hbT))))]
        dsimp only [b₀, trajDriftProcess_apply]; abel
      let H₀ := stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)
      have hhalf : (∫ θ in (0 : ℝ)..1, (1 - θ) * ⟪H₀ (Δx m k ω), Δx m k ω⟫_ℝ) =
          (1 / 2 : ℝ) * ⟪H₀ (Δx m k ω), Δx m k ω⟫_ℝ := by
        have h12 : (∫ θ in (0 : ℝ)..1, (1 - θ)) = 1 / 2 := by
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun θ : ℝ ↦ θ - θ ^ 2 / 2) (f' := fun θ : ℝ ↦ 1 - θ)
            (fun θ _ ↦ ((hasDerivAt_id θ).sub
              (((hasDerivAt_pow 2 θ).div_const 2).congr_deriv (by ring))))
            ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
          rw [h]; norm_num
        rw [intervalIntegral.integral_mul_const, h12]
      have hθ_int1 : IntervalIntegrable (fun θ : ℝ ↦
          (1 - θ) * ⟪stateHessOp (V (dyadicTime P.T m k : ℝ))
            ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω)
            (Δx m k ω), Δx m k ω⟫_ℝ) volume 0 1 := by
        refine Continuous.intervalIntegrable ?_ 0 1
        refine (continuous_const.sub continuous_id).mul ?_
        refine ((hVxx_cont.comp_continuous (continuous_const.prodMk
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)))
          fun _ ↦ ⟨ha_mem, mem_univ _⟩).clm_apply continuous_const).inner continuous_const
      have hθ_int2 : IntervalIntegrable (fun θ : ℝ ↦
          (1 - θ) * ⟪H₀ (Δx m k ω), Δx m k ω⟫_ℝ) volume 0 1 :=
        ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
      have hR_split :
          (∫ θ in (0 : ℝ)..1, (1 - θ) *
            ⟪stateHessOp (V (dyadicTime P.T m k : ℝ))
              ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω)
              (Δx m k ω), Δx m k ω⟫_ℝ) =
          (1 / 2 : ℝ) * ⟪H₀ (Δx m k ω), Δx m k ω⟫_ℝ +
          ∫ θ in (0 : ℝ)..1, (1 - θ) *
            ⟪(stateHessOp (V (dyadicTime P.T m k : ℝ))
                ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω) -
              H₀) (Δx m k ω), Δx m k ω⟫_ℝ := by
        have hfn : (fun θ : ℝ ↦ (1 - θ) *
            ⟪(stateHessOp (V (dyadicTime P.T m k : ℝ))
                ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω) -
              H₀) (Δx m k ω), Δx m k ω⟫_ℝ) =
          fun θ : ℝ ↦
            (1 - θ) * ⟪stateHessOp (V (dyadicTime P.T m k : ℝ))
              ((1 - θ) • x (dyadicTime P.T m k) ω + θ • x (dyadicTime P.T m (k + 1)) ω)
              (Δx m k ω), Δx m k ω⟫_ℝ -
            (1 - θ) * ⟪H₀ (Δx m k ω), Δx m k ω⟫_ℝ := by
          funext θ; simp only [sub_apply, inner_sub_left]; ring
        rw [hfn, intervalIntegral.integral_sub hθ_int1 hθ_int2, hhalf]; ring
      have hquad_exp : ⟪H₀ (Δx m k ω), Δx m k ω⟫_ℝ =
          ⟪H₀ (ΔB m k ω), ΔB m k ω⟫_ℝ +
          (⟪H₀ (ΔB m k ω), ΔI m k ω⟫_ℝ + ⟪H₀ (ΔI m k ω), ΔB m k ω⟫_ℝ) +
          ⟪H₀ (ΔI m k ω), ΔI m k ω⟫_ℝ := by
        rw [hΔx_eq, map_add, inner_add_left, inner_add_right, inner_add_right]; ring
      let g₀ := stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)
      have hb_k : IntegrableOn (fun s : ℝ ↦ b₀ s.toNNReal ω)
          (Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) := hb₀ω.mono_set hsub
      have hlin1 : ⟪g₀, ΔB m k ω⟫_ℝ =
          ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            ⟪g₀, b₀ s.toNNReal ω⟫_ℝ :=
        ((InnerProductSpace.toDual ℝ JointStateSpace g₀).integral_comp_comm hb_k).symm
      have hG_k : IntegrableOn (fun s : ℝ ↦ Vt s (x s.toNNReal ω) +
            ⟪stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ +
            (1 / 2 : ℝ) * (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace)
          (Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) := by
        refine (hGω.mono_set hsub).congr_fun (fun s _ ↦ ?_) measurableSet_Ioc
        dsimp only [b₀, trajDriftProcess_apply, Nop, Q]; rw [gameGenerator_def]; ring
      have hVt1_int : IntegrableOn (fun s : ℝ ↦ Vt s (x (dyadicTime P.T m (k + 1)) ω))
          (Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) :=
        (hVt_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦
          ⟨Icc_subset_Icc (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hbT) hs, mem_univ _⟩
        ).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hVt2_int : IntegrableOn (fun s : ℝ ↦ Vt s (x s.toNNReal ω))
          (Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) := by
        have hcont : ContinuousOn (fun s : ℝ ↦ Vt s (x s.toNNReal ω))
            (Icc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) :=
          hVt_cont.comp (continuousOn_id.prodMk
            ((hx.1.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
              fun s (hs : s ∈ Icc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) ↦
                Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr hbT))))
            fun s hs ↦
              ⟨Icc_subset_Icc (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hbT) hs, mem_univ _⟩
        exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hg0b_int : IntegrableOn (fun s : ℝ ↦ ⟪g₀, b₀ s.toNNReal ω⟫_ℝ)
          (Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) :=
        (InnerProductSpace.toDual ℝ JointStateSpace g₀).integrable_comp hb_k
      have hH_trace_cont : ContinuousOn
          (fun s : ℝ ↦ (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace)
          (Icc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) := by
        have h1 : ContinuousOn (fun s : ℝ ↦ stateHessOp (V s) (x s.toNNReal ω))
            (Icc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) :=
          hVxx_cont.comp (continuousOn_id.prodMk
            ((hx.1.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
              fun s (hs : s ∈ Icc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) ↦
                Real.toNNReal_le_iff_le_coe.mpr (hs.2.trans (NNReal.coe_le_coe.mpr hbT))))
            fun s hs ↦
              ⟨Icc_subset_Icc (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hbT) hs, mem_univ _⟩
        exact (continuous_noiseCov_operatorTrace P e₁ hlam₁_nn hlam₁_sum
          e₂ hlam₂_nn hlam₂_sum).comp_continuousOn h1
      have hH_int : IntegrableOn
          (fun s : ℝ ↦ (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace)
          (Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) :=
        hH_trace_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hgb_int : IntegrableOn
          (fun s : ℝ ↦ ⟪stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ)
          (Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) := by
        have heq : (fun s : ℝ ↦ ⟪stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ) =
            fun s ↦ (Vt s (x s.toNNReal ω) +
              ⟪stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ +
              (1 / 2 : ℝ) * (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace) -
            (Vt s (x s.toNNReal ω) +
              (1 / 2 : ℝ) * (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace) := by
          funext s; ring
        rw [heq]; exact hG_k.sub (hVt2_int.fun_add (hH_int.const_mul _))
      have hH0_const_int : IntegrableOn (fun _ : ℝ ↦ (H₀ ∘L Nop).operatorTrace)
          (Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ)) :=
        integrableOn_const (hs := by simp [Real.volume_Ioc])
      have hH0_const_val :
          (∫ _ in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            (H₀ ∘L Nop).operatorTrace) =
          ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
            (H₀ ∘L Nop).operatorTrace := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]
      have hsub_tr_int : (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            ((H₀ - stateHessOp (V s) (x s.toNNReal ω)) ∘L Nop).operatorTrace) =
          ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) * (H₀ ∘L Nop).operatorTrace -
          ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace := by
        rw [show (fun s : ℝ ↦ ((H₀ - stateHessOp (V s) (x s.toNNReal ω)) ∘L Nop).operatorTrace) =
            fun s ↦ (H₀ ∘L Nop).operatorTrace -
              (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace from funext fun s ↦ by
            dsimp only [Nop, Q]
            exact noiseCov_operatorTrace_sub P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum H₀ _]
        rw [integral_sub hH0_const_int hH_int, hH0_const_val]
      have hG_split : (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            (Vt s (x s.toNNReal ω) +
              ⟪stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ +
              (1 / 2 : ℝ) * (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace)) =
          (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            Vt s (x s.toNNReal ω)) +
          (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            ⟪stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ) +
          (1 / 2 : ℝ) * ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace := by
        rw [integral_add (hVt2_int.fun_add hgb_int) (hH_int.const_mul _),
          integral_add hVt2_int hgb_int, integral_const_mul]
      have hVt_sub : (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            (Vt s (x (dyadicTime P.T m (k + 1)) ω) - Vt s (x s.toNNReal ω))) =
          (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            Vt s (x (dyadicTime P.T m (k + 1)) ω)) -
          (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            Vt s (x s.toNNReal ω)) :=
        integral_sub hVt1_int hVt2_int
      have hgb_sub : (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            ⟪g₀ - stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ) =
          (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            ⟪g₀, b₀ s.toNNReal ω⟫_ℝ) -
          (∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
            ⟪stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ) := by
        simp_rw [inner_sub_left]; exact integral_sub hg0b_int hgb_int
      have hV_tele_k : V (dyadicTime P.T m (k + 1) : ℝ) (x (dyadicTime P.T m (k + 1)) ω) -
            V (dyadicTime P.T m k : ℝ) (x (dyadicTime P.T m k) ω) =
          (V (dyadicTime P.T m (k + 1) : ℝ) (x (dyadicTime P.T m (k + 1)) ω) -
            V (dyadicTime P.T m k : ℝ) (x (dyadicTime P.T m (k + 1)) ω)) +
          (V (dyadicTime P.T m k : ℝ) (x (dyadicTime P.T m (k + 1)) ω) -
            V (dyadicTime P.T m k : ℝ) (x (dyadicTime P.T m k) ω)) := by ring
      have hg0_x : ⟪g₀, Δx m k ω⟫_ℝ = ⟪g₀, ΔB m k ω⟫_ℝ + ⟪g₀, ΔI m k ω⟫_ℝ := by
        rw [hΔx_eq, inner_add_right]
      dsimp only [H₀, g₀] at hR_split hquad_exp hlin1 hsub_tr_int hgb_sub hg0_x
      linarith
    rw [htele, hIcc_G, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hstep_eq]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, M1, M2, c12Error1_def, c12Error2_def,
      c12Error3a_def, c12Error3b_def, c12Error4_def, c12Error5_def]
    dsimp only [Nop, Q, ΔB, ΔI, Δx]
    ring
  have hk_M1_int (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      Integrable (fun ω ↦
        ⟪stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω), ΔI m k ω⟫_ℝ) μP := by
    have hk_lt := Finset.mem_range.mp hk
    have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk_lt)
    have haT := (dyadicTime_mono (T := P.T) m (Nat.le_succ k)).trans hbT
    have ha_mem : (dyadicTime P.T m k : ℝ) ∈ Icc (0 : ℝ) P.T :=
      ⟨(dyadicTime P.T m k).2, NNReal.coe_le_coe.mpr haT⟩
    have hξ_sm : StronglyMeasurable
        (fun ω ↦ stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)) :=
      (hVxx_diff _ ha_mem).continuous.comp_stronglyMeasurable
        ((hx.1.stronglyAdapted haT).mono (ℱ.le _))
    have hξ_mem : MemLp
        (fun ω ↦ stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)) 2 μP := by
      refine ((memLp_const Cx).add ((hx.1.memLp_eval haT).norm.const_mul Cx)).mono'
        hξ_sm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      simpa [mul_add, mul_one] using hCx _ ha_mem (x (dyadicTime P.T m k) ω)
    have hΔI_mem : MemLp (ΔI m k) 2 μP :=
      (hI.hasContinuousSupMoment.memLp_eval hbT).sub (hI.hasContinuousSupMoment.memLp_eval haT)
    exact ((hξ_mem.norm.integrable_sq.fun_add hΔI_mem.norm.integrable_sq).const_mul
        (1 / 2 : ℝ)).mono'
      (hξ_sm.aestronglyMeasurable.inner hΔI_mem.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (by
          nlinarith [sq_nonneg
            (‖stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)‖ - ‖ΔI m k ω‖)]))
  have hk_M2_int (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      Integrable (fun ω ↦
        ⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) (ΔI m k ω),
            ΔI m k ω⟫_ℝ -
          ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
            (stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) ∘L
              Nop).operatorTrace) μP := by
    have hk_lt := Finset.mem_range.mp hk
    have hab := dyadicTime_mono (T := P.T) m (Nat.le_succ k)
    have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk_lt)
    have haT := hab.trans hbT
    have ha_mem : (dyadicTime P.T m k : ℝ) ∈ Icc (0 : ℝ) P.T :=
      ⟨(dyadicTime P.T m k).2, NNReal.coe_le_coe.mpr haT⟩
    have hH_sm : StronglyMeasurable
        (fun ω ↦ stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)) :=
      (hVxx_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨ha_mem, mem_univ _⟩).comp_stronglyMeasurable
        ((hx.1.stronglyAdapted haT).mono (ℱ.le _))
    have hΔI_sm : StronglyMeasurable (ΔI m k) :=
      ((hI.hasContinuousSupMoment.stronglyAdapted hbT).mono (ℱ.le _)).sub
        ((hI.hasContinuousSupMoment.stronglyAdapted haT).mono (ℱ.le _))
    have hΔI_mem : MemLp (ΔI m k) 2 μP :=
      (hI.hasContinuousSupMoment.memLp_eval hbT).sub (hI.hasContinuousSupMoment.memLp_eval haT)
    have h1 : Integrable (fun ω ↦ ⟪stateHessOp (V (dyadicTime P.T m k : ℝ))
        (x (dyadicTime P.T m k) ω) (ΔI m k ω), ΔI m k ω⟫_ℝ) μP := by
      have hsm : StronglyMeasurable (fun ω ↦ ⟪stateHessOp (V (dyadicTime P.T m k : ℝ))
          (x (dyadicTime P.T m k) ω) (ΔI m k ω), ΔI m k ω⟫_ℝ) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_stronglyMeasurable
          (hH_sm.prodMk hΔI_sm)).inner hΔI_sm
      refine (hΔI_mem.norm.integrable_sq.const_mul Cxx).mono' hsm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      have hq := ((stateHessOp (V (dyadicTime P.T m k : ℝ))
          (x (dyadicTime P.T m k) ω)).le_opNorm (ΔI m k ω)).trans
        (mul_le_mul_of_nonneg_right (hCxx _ ha_mem _) (norm_nonneg _))
      exact (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans_eq (by ring)
    have h2 : Integrable (fun ω ↦
        ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
          (stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) ∘L
            Nop).operatorTrace) μP := by
      have hsm_tr : StronglyMeasurable (fun ω ↦
          (stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) ∘L
            Nop).operatorTrace) :=
        (continuous_noiseCov_operatorTrace P e₁ hlam₁_nn hlam₁_sum
          e₂ hlam₂_nn hlam₂_sum).comp_stronglyMeasurable hH_sm
      have hdt_nn : 0 ≤ (dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ) :=
        sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
      refine (integrable_const (((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
          (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx))).mono'
        (hsm_tr.const_mul _).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdt_nn]
      exact mul_le_mul_of_nonneg_left
        ((abs_noiseCov_operatorTrace_le P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum _).trans
          (mul_le_mul_of_nonneg_left (hCxx _ ha_mem _) (sq_nonneg _))) hdt_nn
    exact h1.sub h2
  have hM1_int : Integrable (M1 m) μP := integrable_finsetSum _ hk_M1_int
  have hM2_int : Integrable (M2 m) μP :=
    Integrable.const_mul (integrable_finsetSum _ hk_M2_int) (1 / 2 : ℝ)
  have hM1_zero : ∫ ω, M1 m ω ∂μP = 0 := by
    rw [integral_finsetSum _ hk_M1_int]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    have hab := dyadicTime_mono (T := P.T) m (Nat.le_succ k)
    have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk_lt)
    have haT := hab.trans hbT
    have ha_mem : (dyadicTime P.T m k : ℝ) ∈ Icc (0 : ℝ) P.T :=
      ⟨(dyadicTime P.T m k).2, NNReal.coe_le_coe.mpr haT⟩
    have hξ_sm : StronglyMeasurable[ℱ (dyadicTime P.T m k)]
        (fun ω ↦ stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)) :=
      (hVxx_diff _ ha_mem).continuous.comp_stronglyMeasurable (hx.1.stronglyAdapted haT)
    have hξ_mem : MemLp
        (fun ω ↦ stateGrad (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)) 2 μP := by
      refine ((memLp_const Cx).add ((hx.1.memLp_eval haT).norm.const_mul Cx)).mono'
        (hξ_sm.mono (ℱ.le _)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      simpa [mul_add, mul_one] using hCx _ ha_mem (x (dyadicTime P.T m k) ω)
    exact integral_grad_inner_wiener_inc_eq_zero hβ hab hbT hI hξ_sm hξ_mem
  have hM2_zero : ∫ ω, M2 m ω ∂μP = 0 := by
    have hsum_eq : (∫ ω, M2 m ω ∂μP) = (1 / 2 : ℝ) * ∑ k ∈ Finset.range (2 ^ m),
        ∫ ω, (⟪stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)
            (ΔI m k ω), ΔI m k ω⟫_ℝ -
          ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
            (stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) ∘L
              Nop).operatorTrace) ∂μP := by
      dsimp only [M2]; rw [integral_const_mul, integral_finsetSum _ hk_M2_int]
    rw [hsum_eq]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k hk ↦ ?_)
    have hk_lt := Finset.mem_range.mp hk
    have hab := dyadicTime_mono (T := P.T) m (Nat.le_succ k)
    have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt hk_lt)
    have haT := hab.trans hbT
    have ha_mem : (dyadicTime P.T m k : ℝ) ∈ Icc (0 : ℝ) P.T :=
      ⟨(dyadicTime P.T m k).2, NNReal.coe_le_coe.mpr haT⟩
    have hH_sm : StronglyMeasurable[ℱ (dyadicTime P.T m k)]
        (fun ω ↦ stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω)) :=
      (hVxx_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨ha_mem, mem_univ _⟩).comp_stronglyMeasurable (hx.1.stronglyAdapted haT)
    have hΔI_mem : MemLp (ΔI m k) 2 μP :=
      (hI.hasContinuousSupMoment.memLp_eval hbT).sub (hI.hasContinuousSupMoment.memLp_eval haT)
    have h1 : Integrable (fun ω ↦ ⟪stateHessOp (V (dyadicTime P.T m k : ℝ))
        (x (dyadicTime P.T m k) ω) (ΔI m k ω), ΔI m k ω⟫_ℝ) μP := by
      have hsm : StronglyMeasurable (fun ω ↦ ⟪stateHessOp (V (dyadicTime P.T m k : ℝ))
          (x (dyadicTime P.T m k) ω) (ΔI m k ω), ΔI m k ω⟫_ℝ) :=
        ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp_stronglyMeasurable
          ((hH_sm.mono (ℱ.le _)).prodMk
            (((hI.hasContinuousSupMoment.stronglyAdapted hbT).mono (ℱ.le _)).sub
              ((hI.hasContinuousSupMoment.stronglyAdapted haT).mono (ℱ.le _))))).inner
          (((hI.hasContinuousSupMoment.stronglyAdapted hbT).mono (ℱ.le _)).sub
            ((hI.hasContinuousSupMoment.stronglyAdapted haT).mono (ℱ.le _)))
      refine (hΔI_mem.norm.integrable_sq.const_mul Cxx).mono' hsm.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      have hq := ((stateHessOp (V (dyadicTime P.T m k : ℝ))
          (x (dyadicTime P.T m k) ω)).le_opNorm (ΔI m k ω)).trans
        (mul_le_mul_of_nonneg_right (hCxx _ ha_mem _) (norm_nonneg _))
      exact (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans_eq (by ring)
    have h2 : Integrable (fun ω ↦
        ((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
          (stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) ∘L
            Nop).operatorTrace) μP := by
      have hsm_tr : StronglyMeasurable (fun ω ↦
          (stateHessOp (V (dyadicTime P.T m k : ℝ)) (x (dyadicTime P.T m k) ω) ∘L
            Nop).operatorTrace) :=
        ((continuous_noiseCov_operatorTrace P e₁ hlam₁_nn hlam₁_sum
          e₂ hlam₂_nn hlam₂_sum).comp_stronglyMeasurable (hH_sm.mono (ℱ.le _)))
      have hdt_nn : 0 ≤ (dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ) :=
        sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
      refine (integrable_const (((dyadicTime P.T m (k + 1) : ℝ) - (dyadicTime P.T m k : ℝ)) *
          (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx))).mono'
        (hsm_tr.const_mul _).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdt_nn]
      exact mul_le_mul_of_nonneg_left
        ((abs_noiseCov_operatorTrace_le P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum _).trans
          (mul_le_mul_of_nonneg_left (hCxx _ ha_mem _) (sq_nonneg _))) hdt_nn
    rw [integral_sub h1 h2, sub_eq_zero]
    exact integral_hess_wiener_inc_eq_trace hβ hI hab hbT hH_sm hCxx_nn fun ω ↦ hCxx _ ha_mem _
  have hV_sub_int : Integrable (fun ω ↦ V (P.T : ℝ) (x P.T ω) - V 0 x₀) μP :=
    (hV_eval_int le_rfl).sub (integrable_const _)
  have hG_int' : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) P.T,
      (Vt s (x s.toNNReal ω) +
        gameGenerator P ε Q (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω))) μP :=
    hG_int
  have hlhs_int : Integrable (fun ω ↦ (V (P.T : ℝ) (x P.T ω) - V 0 x₀) -
      (∫ s in Icc (0 : ℝ) P.T, (Vt s (x s.toNNReal ω) +
        gameGenerator P ε Q (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω)))) μP :=
    hV_sub_int.sub hG_int'
  have hlhs_eq : (∫ ω, ((V (P.T : ℝ) (x P.T ω) - V 0 x₀) -
        (∫ s in Icc (0 : ℝ) P.T, (Vt s (x s.toNNReal ω) +
          gameGenerator P ε Q (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)
            (V s) (x s.toNNReal ω)))) ∂μP) =
      (∫ ω, V (P.T : ℝ) (x P.T ω) ∂μP) - V 0 x₀ -
        (∫ ω, (∫ s in Icc (0 : ℝ) P.T, (Vt s (x s.toNNReal ω) +
          gameGenerator P ε Q (u₁ s.toNNReal ω) (u₂ s.toNNReal ω)
            (V s) (x s.toNNReal ω))) ∂μP) := by
    rw [integral_sub hV_sub_int hG_int',
      integral_sub (hV_eval_int le_rfl) (integrable_const _), integral_const, smul_eq_mul,
      Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  have hE_eq_sum : (fun ω ↦ c12Error1 P.T Vt x m ω + c12Error2 P.T V x b₀ m ω +
        c12Error3a P.T V x b₀ m ω + c12Error3b P.T V x b₀ I m ω +
        c12Error4 P.T V x m ω + c12Error5 P Q V x m ω) =ᵐ[μP]
      fun ω ↦ ((V (P.T : ℝ) (x P.T ω) - V 0 x₀) -
        (∫ s in Icc (0 : ℝ) P.T, (Vt s (x s.toNNReal ω) +
          gameGenerator P ε Q (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω)))) -
        (M1 m ω + M2 m ω) :=
    hae_exp.mono fun ω hω ↦ by linarith
  have hE_int : Integrable (fun ω ↦ c12Error1 P.T Vt x m ω + c12Error2 P.T V x b₀ m ω +
        c12Error3a P.T V x b₀ m ω + c12Error3b P.T V x b₀ I m ω +
        c12Error4 P.T V x m ω + c12Error5 P Q V x m ω) μP :=
    (hlhs_int.sub (hM1_int.fun_add hM2_int)).congr hE_eq_sum.symm
  have hrhs_eq := integral_congr_ae hae_exp
  rw [integral_add (hM1_int.fun_add hM2_int) hE_int, integral_add hM1_int hM2_int,
    hM1_zero, hM2_zero, zero_add, zero_add] at hrhs_eq
  rw [← hlhs_eq]; exact hrhs_eq

end Papers.arxiv_2506_11468
