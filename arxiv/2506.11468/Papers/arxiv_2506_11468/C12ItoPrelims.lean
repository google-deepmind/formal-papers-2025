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

public import Papers.arxiv_2506_11468.StochasticGenerator

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Regularity, Dyadic Time Grid, and Drift/Taylor Preliminaries for Itô Verification

Defines `IsC12ValueFunction`, the uniform dyadic time partition `dyadicTime`, and the trajectory
drift process `trajDriftProcess`, and proves pathwise integrability, second-order Taylor expansion,
and uniform path-oscillation lemmas needed for the `C^{1,2}` Itô expectation formula under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.11468».IsC12ValueFunction`: `C^{1,2}` value-function regularity and growth.
* `Papers.«arxiv-2506.11468».dyadicTime`, `Papers.«arxiv-2506.11468».dyadic_Ioc_sum_eq`:
  dyadic partition of `[0, T]` and additive splitting of Bochner set integrals.
* `Papers.«arxiv-2506.11468».trajDriftProcess`,
  `Papers.«arxiv-2506.11468».b₀_integrableOn_and_sq_le`,
  `Papers.«arxiv-2506.11468».dyadic_sum_db_dx_sq_le`: trajectory drift integrability and dyadic
  quadratic bounds.
* `Papers.«arxiv-2506.11468».integrable_c12_generator`,
  `Papers.«arxiv-2506.11468».dyadic_path_osc_bound`,
  `Papers.«arxiv-2506.11468».integrable_c12_eval`: generator and evaluation integrability and
  uniform pathwise oscillation bounds.

## Source correspondence

Cites `LQSNDGBGFT.tex` (`arXiv:2506.11468v1`):
* Proposition 2.1(i), lines 205–208 & 231–237: `IsC12ValueFunction`, `integrable_c12_generator`,
  `integrable_c12_eval`, `taylor_second_order_jointState`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory ContinuousLinearMap Filter Set
open scoped NNReal ENNReal InnerProductSpace lp Topology Interval

namespace Papers.arxiv_2506_11468

variable {Ω κ₁ κ₂ : Type*} {mΩ : MeasurableSpace Ω}

/-! ### Section 1: `C^{1,2}` value functions and dyadic time partitions -/

/-- Regularity and standard polynomial growth conditions for a `C^{1,2}` value function
`V(t, x)` on `[0, P.T] × JointStateSpace` with time derivative `Vt(t, x)`. Makes explicit the
joint continuity and quadratic/linear/bounded growth bounds on `(Vt, V_x, V_{xx})` needed for
infinite-dimensional Itô integration and `L¹`-integrability under `L²`-admissible controls
(automatically satisfied by quadratic value functions via `isC12ValueFunction_quad`). -/
@[expose] def IsC12ValueFunction (P : TeamGameParams) (V Vt : ℝ → JointStateSpace → ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
    HasDerivWithinAt (fun s ↦ V s y) (Vt t y) (Icc (0 : ℝ) P.T) t) ∧
  (∀ t ∈ Icc (0 : ℝ) P.T, Differentiable ℝ (V t)) ∧
  (∀ t ∈ Icc (0 : ℝ) P.T, Differentiable ℝ (stateGrad (V t))) ∧
  ContinuousOn (fun p : ℝ × JointStateSpace ↦ Vt p.1 p.2) (Icc (0 : ℝ) P.T ×ˢ univ) ∧
  ContinuousOn (fun p : ℝ × JointStateSpace ↦ stateGrad (V p.1) p.2)
    (Icc (0 : ℝ) P.T ×ˢ univ) ∧
  ContinuousOn (fun p : ℝ × JointStateSpace ↦ stateHessOp (V p.1) p.2)
    (Icc (0 : ℝ) P.T ×ˢ univ) ∧
  (∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace, |Vt t y| ≤ C * (1 + ‖y‖ ^ 2)) ∧
  (∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
    ‖stateGrad (V t) y‖ ≤ C * (1 + ‖y‖)) ∧
  (∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace, ‖stateHessOp (V t) y‖ ≤ C)

/-- Defining equation for `IsC12ValueFunction`. -/
theorem isC12ValueFunction_def (P : TeamGameParams) (V Vt : ℝ → JointStateSpace → ℝ) :
    IsC12ValueFunction P V Vt =
      ((∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
        HasDerivWithinAt (fun s ↦ V s y) (Vt t y) (Icc (0 : ℝ) P.T) t) ∧
      (∀ t ∈ Icc (0 : ℝ) P.T, Differentiable ℝ (V t)) ∧
      (∀ t ∈ Icc (0 : ℝ) P.T, Differentiable ℝ (stateGrad (V t))) ∧
      ContinuousOn (fun p : ℝ × JointStateSpace ↦ Vt p.1 p.2) (Icc (0 : ℝ) P.T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × JointStateSpace ↦ stateGrad (V p.1) p.2)
        (Icc (0 : ℝ) P.T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × JointStateSpace ↦ stateHessOp (V p.1) p.2)
        (Icc (0 : ℝ) P.T ×ˢ univ) ∧
      (∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace, |Vt t y| ≤ C * (1 + ‖y‖ ^ 2)) ∧
      (∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
        ‖stateGrad (V t) y‖ ≤ C * (1 + ‖y‖)) ∧
      (∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
        ‖stateHessOp (V t) y‖ ≤ C)) := rfl

@[grind =]
theorem isC12ValueFunction_iff {P : TeamGameParams} {V Vt : ℝ → JointStateSpace → ℝ} :
    IsC12ValueFunction P V Vt ↔
      (∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
        HasDerivWithinAt (fun s ↦ V s y) (Vt t y) (Icc (0 : ℝ) P.T) t) ∧
      (∀ t ∈ Icc (0 : ℝ) P.T, Differentiable ℝ (V t)) ∧
      (∀ t ∈ Icc (0 : ℝ) P.T, Differentiable ℝ (stateGrad (V t))) ∧
      ContinuousOn (fun p : ℝ × JointStateSpace ↦ Vt p.1 p.2) (Icc (0 : ℝ) P.T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × JointStateSpace ↦ stateGrad (V p.1) p.2)
        (Icc (0 : ℝ) P.T ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × JointStateSpace ↦ stateHessOp (V p.1) p.2)
        (Icc (0 : ℝ) P.T ×ˢ univ) ∧
      (∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace, |Vt t y| ≤ C * (1 + ‖y‖ ^ 2)) ∧
      (∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
        ‖stateGrad (V t) y‖ ≤ C * (1 + ‖y‖)) ∧
      (∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) P.T, ∀ y : JointStateSpace,
        ‖stateHessOp (V t) y‖ ≤ C) := Iff.rfl

/-- Dyadic partition node `(k / 2^m) * T` on `[0, T]`. -/
@[expose] def dyadicTime (T : ℝ≥0) (m k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / (2 ^ m : ℝ≥0) * T

/-- Defining equation for `dyadicTime`. -/
theorem dyadicTime_def (T : ℝ≥0) (m k : ℕ) :
    dyadicTime T m k = (k : ℝ≥0) / (2 ^ m : ℝ≥0) * T := rfl

@[simp]
theorem dyadicTime_zero (T : ℝ≥0) (m : ℕ) : dyadicTime T m 0 = 0 := by
  simp [dyadicTime_def]

@[simp]
theorem dyadicTime_pow (T : ℝ≥0) (m : ℕ) : dyadicTime T m (2 ^ m) = T := by
  simp [dyadicTime_def]

/-- Dyadic partition nodes at indices `k ≤ 2^m` remain in `[0, T]`. -/
theorem dyadicTime_le {T : ℝ≥0} {m k : ℕ} (hk : k ≤ 2 ^ m) : dyadicTime T m k ≤ T := by
  rw [dyadicTime_def]
  have h1 : (k : ℝ≥0) / (2 ^ m : ℝ≥0) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) zero_le
  simpa using mul_le_mul_of_nonneg_right h1 zero_le

/-- Monotonicity of `dyadicTime T m` in the grid index `k`. -/
theorem dyadicTime_mono {T : ℝ≥0} (m : ℕ) {i j : ℕ} (hij : i ≤ j) :
    dyadicTime T m i ≤ dyadicTime T m j := by
  rw [dyadicTime_def, dyadicTime_def]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hij) zero_le)
    zero_le

/-- Step width `(dyadicTime T m (k + 1) : ℝ) - (dyadicTime T m k : ℝ) = (T : ℝ) / 2 ^ m`. -/
theorem dyadicTime_sub_coe (T : ℝ≥0) (m k : ℕ) :
    (dyadicTime T m (k + 1) : ℝ) - (dyadicTime T m k : ℝ) = (T : ℝ) / (2 : ℝ) ^ m := by
  rw [dyadicTime_def, dyadicTime_def]; push_cast; ring

/-- Decomposition of a set integral on `[0, T]` as the sum over `2^m` dyadic `Ioc` subintervals. -/
theorem dyadic_Ioc_sum_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (T : ℝ≥0) {f : ℝ → E} (hf : IntegrableOn f (Icc (0 : ℝ) T)) :
    (∑ k ∈ Finset.range (2 ^ m),
      ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ), f s) =
      ∫ s in Icc (0 : ℝ) T, f s := by
  have hpart : ∀ n ≤ 2 ^ m,
      (∑ k ∈ Finset.range n,
        ∫ s in Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ), f s) =
        ∫ s in Ioc (0 : ℝ) (dyadicTime T m n : ℝ), f s := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn1
      have hn : n ≤ 2 ^ m := Nat.le_of_succ_le hn1
      have hle : (dyadicTime T m n : ℝ) ≤ (dyadicTime T m (n + 1) : ℝ) :=
        NNReal.coe_le_coe.mpr (dyadicTime_mono m (Nat.le_succ n))
      rw [Finset.sum_range_succ, ih hn, ← setIntegral_union (μ := volume)
        (Ioc_disjoint_Ioc_of_le (a := (0 : ℝ)) (b := (dyadicTime T m n : ℝ))
          (c := (dyadicTime T m n : ℝ)) (d := (dyadicTime T m (n + 1) : ℝ)) le_rfl)
        measurableSet_Ioc
        (hf.mono_set (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (dyadicTime_le hn)))))
        (hf.mono_set (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc (dyadicTime T m n).2 (NNReal.coe_le_coe.mpr (dyadicTime_le hn1)))))]
      rw [Ioc_union_Ioc_eq_Ioc (a := (0 : ℝ)) (b := (dyadicTime T m n : ℝ))
        (c := (dyadicTime T m (n + 1) : ℝ)) (dyadicTime T m n).2 hle]
  have hfull := hpart (2 ^ m) le_rfl
  rwa [dyadicTime_pow, ← integral_Icc_eq_integral_Ioc] at hfull

private lemma sq_setIntegral_Ioc_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioc a b)) (hf2 : IntegrableOn (fun s ↦ f s ^ 2) (Ioc a b)) :
    (∫ s in Ioc a b, f s) ^ 2 ≤ (b - a) * ∫ s in Ioc a b, f s ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hlen : 0 < b - a := sub_pos.mpr hlt
    let c : ℝ := (∫ s in Ioc a b, f s) / (b - a)
    have h1 : IntegrableOn (fun s ↦ f s ^ 2 - 2 * c * f s) (Ioc a b) := hf2.sub (hf.const_mul _)
    have heq : (fun s ↦ (f s - c) ^ 2) = fun s ↦ (f s ^ 2 - 2 * c * f s) + c ^ 2 := by
      funext s; ring
    have hnonneg : 0 ≤ ∫ s in Ioc a b, (f s - c) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    rw [heq, integral_add h1 (integrableOn_const (hs := by simp [Real.volume_Ioc])),
      integral_sub hf2 (hf.const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hlen.le] at hnonneg
    dsimp only [c] at hnonneg
    have hmul := mul_nonneg hnonneg hlen.le
    have hcancel : (∫ s in Ioc a b, f s) / (b - a) * (b - a) = ∫ s in Ioc a b, f s :=
      div_mul_cancel₀ _ hlen.ne'
    nlinarith [sq_nonneg (∫ s in Ioc a b, f s)]

/-! ### Section 2: Trajectory drift bounds and Taylor / pathwise oscillation lemmas -/

/-- Trajectory drift process `A_ε x_s + B₁ u¹_s + B₂ u²_s` in `JointStateSpace`. -/
@[expose] def trajDriftProcess (P : TeamGameParams) (ε : ℝ) (x : ℝ≥0 → Ω → JointStateSpace)
    (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) (s : ℝ≥0) (ω : Ω) : JointStateSpace :=
  driftOp P ε (x s ω) + controlOp₁ P (u₁ s ω) + controlOp₂ P (u₂ s ω)

/-- Defining equation for `trajDriftProcess`. -/
theorem trajDriftProcess_def (P : TeamGameParams) (ε : ℝ) (x : ℝ≥0 → Ω → JointStateSpace)
    (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) (s : ℝ≥0) (ω : Ω) :
    trajDriftProcess P ε x u₁ u₂ s ω =
      driftOp P ε (x s ω) + controlOp₁ P (u₁ s ω) + controlOp₂ P (u₂ s ω) := rfl

@[simp]
theorem trajDriftProcess_apply (P : TeamGameParams) (ε : ℝ) (x : ℝ≥0 → Ω → JointStateSpace)
    (u₁ u₂ : ℝ≥0 → Ω → TeamSpace) (s : ℝ≥0) (ω : Ω) :
    trajDriftProcess P ε x u₁ u₂ s ω =
      driftOp P ε (x s ω) + controlOp₁ P (u₁ s ω) + controlOp₂ P (u₂ s ω) := rfl

private lemma aestronglyMeasurable_eval_Icc
    {E : Type*} [NormedAddCommGroup E]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {f : ℝ≥0 → Ω → E}
    (hf_prog : IsStronglyProgressiveOn ℱ T f) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  let φ : ℝ → Iic T × Ω := fun s ↦ (⟨min s.toNNReal T, min_le_right _ _⟩, ω)
  have hφ : @Measurable ℝ (Iic T × Ω) inferInstance (Subtype.instMeasurableSpace.prod (ℱ T)) φ :=
    ((continuous_real_toNNReal.measurable.min measurable_const).subtype_mk).prodMk
      (@measurable_const Ω ℝ (ℱ T) inferInstance ω)
  refine ((hf_prog T le_rfl).comp_measurable hφ).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  dsimp only [Function.comp_apply, φ]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

/-- Pathwise `Icc [0, P.T]` integrability and `L¹(μP)` integrability of the time integral for any
strongly progressive real process dominated by `C₀ + C₁ (sup ‖x‖)^2 + C₂ ‖u₁‖^2 + C₃ ‖u₂‖^2`. -/
theorem integrable_setIntegral_Icc_of_le_sSup_add_controls
    {P : TeamGameParams} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} [IsProbabilityMeasure μP]
    {x : ℝ≥0 → Ω → JointStateSpace} (hx : HasContinuousSupMoment ℱ μP P.T 2 x)
    {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {f : ℝ≥0 → Ω → ℝ} (hf_prog : IsStronglyProgressiveOn ℱ P.T f)
    {C₀ C₁ C₂ C₃ : ℝ}
    (hpt : ∀ ω, ∀ s ∈ Icc (0 : ℝ) P.T,
      |f s.toNNReal ω| ≤ C₀ + C₁ * (sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic P.T)) ^ 2 +
        C₂ * ‖u₁ s.toNNReal ω‖ ^ 2 + C₃ * ‖u₂ s.toNNReal ω‖ ^ 2) :
    (∀ᵐ ω ∂μP, IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Icc (0 : ℝ) P.T)) ∧
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) P.T, f s.toNNReal ω) μP := by
  let Sx : Ω → ℝ := fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic P.T)
  have hSx_sq : Integrable (fun ω ↦ Sx ω ^ 2) μP := by
    simpa [Real.norm_eq_abs, sq_abs] using hx.memLp_sSup_norm.integrable_sq
  have hae : ∀ᵐ ω ∂μP, IntegrableOn (fun s : ℝ ↦ f s.toNNReal ω) (Icc (0 : ℝ) P.T) := by
    filter_upwards [hu₁.2.1, hu₂.2.1] with ω hu1ω hu2ω
    have hconst_i : IntegrableOn (fun _ : ℝ ↦ C₀ + C₁ * Sx ω ^ 2) (Icc (0 : ℝ) P.T) :=
      integrableOn_const (hs := by simp [Real.volume_Icc])
    refine ((hconst_i.fun_add (hu1ω.const_mul C₂)).fun_add (hu2ω.const_mul C₃)).mono'
      (aestronglyMeasurable_eval_Icc hf_prog ω) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]; exact hpt ω s hs
  refine ⟨hae, ?_⟩
  have hsm := (hf_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le P.T)
  refine ((((integrable_const (C₀ * (P.T : ℝ))).fun_add (hSx_sq.const_mul (C₁ * (P.T : ℝ)))).fun_add
    (hu₁.2.2.const_mul C₂)).fun_add (hu₂.2.2.const_mul C₃)).mono' hsm.aestronglyMeasurable ?_
  filter_upwards [hae, hu₁.2.1, hu₂.2.1] with ω hω hu1ω hu2ω
  rw [Real.norm_eq_abs]
  have hconst_i : IntegrableOn (fun _ : ℝ ↦ C₀ + C₁ * Sx ω ^ 2) (Icc (0 : ℝ) P.T) :=
    integrableOn_const (hs := by simp [Real.volume_Icc])
  have hrhs_i := (hconst_i.fun_add (hu1ω.const_mul C₂)).fun_add (hu2ω.const_mul C₃)
  have hadd1 := integral_add (hconst_i.fun_add (hu1ω.const_mul C₂)) (hu2ω.const_mul C₃)
  have hadd2 := integral_add hconst_i (hu1ω.const_mul C₂)
  calc |∫ s in Icc (0 : ℝ) P.T, f s.toNNReal ω|
      ≤ ∫ s in Icc (0 : ℝ) P.T, |f s.toNNReal ω| := abs_integral_le_integral_abs
    _ ≤ ∫ s in Icc (0 : ℝ) P.T,
          (C₀ + C₁ * Sx ω ^ 2 + C₂ * ‖u₁ s.toNNReal ω‖ ^ 2 + C₃ * ‖u₂ s.toNNReal ω‖ ^ 2) :=
        setIntegral_mono_on hω.norm hrhs_i measurableSet_Icc fun s hs ↦ hpt ω s hs
    _ = ((C₀ + C₁ * Sx ω ^ 2) * (P.T : ℝ) +
          C₂ * ∫ s in Icc (0 : ℝ) P.T, ‖u₁ s.toNNReal ω‖ ^ 2) +
          C₃ * ∫ s in Icc (0 : ℝ) P.T, ‖u₂ s.toNNReal ω‖ ^ 2 := by
        rw [hadd1, hadd2, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (NNReal.coe_nonneg P.T), mul_comm (P.T : ℝ)]
        simp only [integral_const_mul]
    _ = ((C₀ * (P.T : ℝ) + C₁ * (P.T : ℝ) * Sx ω ^ 2) +
          C₂ * ∫ s in Icc (0 : ℝ) P.T, ‖u₁ s.toNNReal ω‖ ^ 2) +
          C₃ * ∫ s in Icc (0 : ℝ) P.T, ‖u₂ s.toNNReal ω‖ ^ 2 := by ring

/-- Progressive measurability, pathwise `L¹`/`L²` integrability, and `L¹(μP)` square-norm bound
for `trajDriftProcess P ε x u₁ u₂`. -/
theorem b₀_integrableOn_and_sq_le
    {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} [IsProbabilityMeasure μP]
    {x : ℝ≥0 → Ω → JointStateSpace} (hx : HasContinuousSupMoment ℱ μP P.T 2 x)
    {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂) :
    let b₀ := trajDriftProcess P ε x u₁ u₂
    IsStronglyProgressiveOn ℱ P.T b₀ ∧
    (∀ᵐ ω ∂μP, IntegrableOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (Icc (0 : ℝ) P.T) ∧
      IntegrableOn (fun s : ℝ ↦ ‖b₀ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) P.T) ∧
      (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) ≤
        3 * ((P.T : ℝ) * ‖driftOp P ε‖ ^ 2 * (sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic P.T)) ^ 2 +
          ‖controlOp₁ P‖ ^ 2 * (∫ s in Icc (0 : ℝ) P.T, ‖u₁ s.toNNReal ω‖ ^ 2) +
          ‖controlOp₂ P‖ ^ 2 * (∫ s in Icc (0 : ℝ) P.T, ‖u₂ s.toNNReal ω‖ ^ 2)) ∧
      (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖) ^ 2 ≤
        (P.T : ℝ) * ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) ∧
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) μP := by
  intro b₀
  have hb₀_prog : IsStronglyProgressiveOn ℱ P.T b₀ := fun t ht ↦
    (((driftOp P ε).continuous.comp_stronglyMeasurable (hx.isStronglyProgressiveOn t ht)).add
      ((controlOp₁ P).continuous.comp_stronglyMeasurable (hu₁.1 t ht))).add
      ((controlOp₂ P).continuous.comp_stronglyMeasurable (hu₂.1 t ht))
  let Sx : Ω → ℝ := fun ω ↦ sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic P.T)
  have hpt_sq (ω : Ω) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) P.T) :
      ‖b₀ s.toNNReal ω‖ ^ 2 ≤
        0 + (3 * ‖driftOp P ε‖ ^ 2) * Sx ω ^ 2 +
          (3 * ‖controlOp₁ P‖ ^ 2) * ‖u₁ s.toNNReal ω‖ ^ 2 +
          (3 * ‖controlOp₂ P‖ ^ 2) * ‖u₂ s.toNNReal ω‖ ^ 2 := by
    have hx_le :=
      norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2) (hx.continuousOn_path ω)
    have hn : ‖b₀ s.toNNReal ω‖ ≤ ‖driftOp P ε‖ * Sx ω +
        ‖controlOp₁ P‖ * ‖u₁ s.toNNReal ω‖ + ‖controlOp₂ P‖ * ‖u₂ s.toNNReal ω‖ := by
      dsimp only [b₀, trajDriftProcess_apply, Sx]
      have ht1 := norm_add_le
        (driftOp P ε (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω))
        (controlOp₂ P (u₂ s.toNNReal ω))
      have ht2 := norm_add_le (driftOp P ε (x s.toNNReal ω)) (controlOp₁ P (u₁ s.toNNReal ω))
      have ha :=
        ((driftOp P ε).le_opNorm _).trans (mul_le_mul_of_nonneg_left hx_le (norm_nonneg _))
      linarith [(controlOp₁ P).le_opNorm (u₁ s.toNNReal ω),
        (controlOp₂ P).le_opNorm (u₂ s.toNNReal ω)]
    have h3 (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (h3 _ _ _)
    have hq1 : (‖driftOp P ε‖ * Sx ω) ^ 2 = ‖driftOp P ε‖ ^ 2 * Sx ω ^ 2 := by ring
    have hq2 : (‖controlOp₁ P‖ * ‖u₁ s.toNNReal ω‖) ^ 2 =
        ‖controlOp₁ P‖ ^ 2 * ‖u₁ s.toNNReal ω‖ ^ 2 := by ring
    have hq3 : (‖controlOp₂ P‖ * ‖u₂ s.toNNReal ω‖) ^ 2 =
        ‖controlOp₂ P‖ ^ 2 * ‖u₂ s.toNNReal ω‖ ^ 2 := by ring
    linarith
  obtain ⟨hb2_ae, hb2_int⟩ := integrable_setIntegral_Icc_of_le_sSup_add_controls hx hu₁ hu₂
    (f := fun t ω ↦ ‖b₀ t ω‖ ^ 2) (fun t ht ↦ (hb₀_prog.norm t ht).pow 2)
    (fun ω s hs ↦ by rw [abs_of_nonneg (sq_nonneg ‖b₀ s.toNNReal ω‖)]; exact hpt_sq ω hs)
  refine ⟨hb₀_prog, ?_, hb2_int⟩
  filter_upwards [hb2_ae, hu₁.2.1, hu₂.2.1] with ω hb2 hu1ω hu2ω
  have hb1 : IntegrableOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (Icc (0 : ℝ) P.T) :=
    (hb2.fun_add (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Icc]))).mono'
      (aestronglyMeasurable_eval_Icc hb₀_prog ω)
      (Eventually.of_forall fun s ↦ by nlinarith [sq_nonneg (‖b₀ s.toNNReal ω‖ - 1)])
  have hconst_i : IntegrableOn (fun _ : ℝ ↦ 0 + (3 * ‖driftOp P ε‖ ^ 2) * Sx ω ^ 2)
      (Icc (0 : ℝ) P.T) := integrableOn_const (hs := by simp [Real.volume_Icc])
  have hdom_i := ((hconst_i.fun_add (hu1ω.const_mul (3 * ‖controlOp₁ P‖ ^ 2))).fun_add
    (hu2ω.const_mul (3 * ‖controlOp₂ P‖ ^ 2)))
  have hj : (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖) ^ 2 ≤
      (P.T : ℝ) * ∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2 := by
    have := sq_setIntegral_Ioc_le P.T.2
      (hb1.mono_set Ioc_subset_Icc_self).norm (hb2.mono_set Ioc_subset_Icc_self)
    simpa [← integral_Icc_eq_integral_Ioc, sub_zero] using this
  refine ⟨hb1, hb2, ?_, hj⟩
  calc (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2)
      ≤ ∫ s in Icc (0 : ℝ) P.T, (0 + (3 * ‖driftOp P ε‖ ^ 2) * Sx ω ^ 2 +
          (3 * ‖controlOp₁ P‖ ^ 2) * ‖u₁ s.toNNReal ω‖ ^ 2 +
          (3 * ‖controlOp₂ P‖ ^ 2) * ‖u₂ s.toNNReal ω‖ ^ 2) :=
        setIntegral_mono_on hb2 hdom_i measurableSet_Icc fun _ hs ↦ hpt_sq ω hs
    _ = 3 * ((P.T : ℝ) * ‖driftOp P ε‖ ^ 2 * Sx ω ^ 2 +
          ‖controlOp₁ P‖ ^ 2 * (∫ s in Icc (0 : ℝ) P.T, ‖u₁ s.toNNReal ω‖ ^ 2) +
          ‖controlOp₂ P‖ ^ 2 * (∫ s in Icc (0 : ℝ) P.T, ‖u₂ s.toNNReal ω‖ ^ 2)) := by
        rw [integral_add (hconst_i.fun_add (hu1ω.const_mul _)) (hu2ω.const_mul _),
          integral_add hconst_i (hu1ω.const_mul _), setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (NNReal.coe_nonneg P.T),
          integral_const_mul, integral_const_mul]
        ring

/-- Dyadic `L²`-sum bounds for integrated drift increments `ΔB` and trajectory increments `Δx`. -/
theorem dyadic_sum_db_dx_sq_le
    {P : TeamGameParams} {x₀ : JointStateSpace} {b₀ I x : ℝ≥0 → Ω → JointStateSpace}
    (m : ℕ) {ω : Ω}
    (hb1 : IntegrableOn (fun s : ℝ ↦ b₀ s.toNNReal ω) (Icc (0 : ℝ) P.T))
    (hb2 : IntegrableOn (fun s : ℝ ↦ ‖b₀ s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) P.T))
    (hω : ∀ r ≤ P.T, x r ω = x₀ + (∫ t in Icc (0 : ℝ) r, b₀ t.toNNReal ω) + I r ω) :
    let ΔB : ℕ → JointStateSpace :=
      fun k ↦ ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ), b₀ s.toNNReal ω
    let ΔI : ℕ → JointStateSpace :=
      fun k ↦ I (dyadicTime P.T m (k + 1)) ω - I (dyadicTime P.T m k) ω
    let Δx : ℕ → JointStateSpace :=
      fun k ↦ x (dyadicTime P.T m (k + 1)) ω - x (dyadicTime P.T m k) ω
    (∑ k ∈ Finset.range (2 ^ m), ‖ΔB k‖ ^ 2) ≤
      ((P.T : ℝ) / (2 : ℝ) ^ m) * (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) ∧
    (∑ k ∈ Finset.range (2 ^ m), ‖Δx k‖ ^ 2) ≤
      2 * ((P.T : ℝ) / (2 : ℝ) ^ m) * (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) +
        2 * (∑ k ∈ Finset.range (2 ^ m), ‖ΔI k‖ ^ 2) := by
  intro ΔB ΔI Δx
  have hΔB : (∑ k ∈ Finset.range (2 ^ m), ‖ΔB k‖ ^ 2) ≤
      ((P.T : ℝ) / (2 : ℝ) ^ m) * (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) := by
    calc (∑ k ∈ Finset.range (2 ^ m), ‖ΔB k‖ ^ 2)
        ≤ ∑ k ∈ Finset.range (2 ^ m), ((P.T : ℝ) / (2 : ℝ) ^ m) *
            ∫ s in Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ),
              ‖b₀ s.toNNReal ω‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hab := dyadicTime_mono (T := P.T) m (Nat.le_succ k)
          have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
          have hsub : Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ) ⊆
              Icc (0 : ℝ) P.T :=
            Ioc_subset_Icc_self.trans
              (Icc_subset_Icc (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hbT))
          have hcs := sq_setIntegral_Ioc_le (NNReal.coe_le_coe.mpr hab)
            (hb1.mono_set hsub).norm (hb2.mono_set hsub)
          rw [dyadicTime_sub_coe] at hcs
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2).trans hcs
      _ = ((P.T : ℝ) / (2 : ℝ) ^ m) * (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) := by
          rw [← Finset.mul_sum, dyadic_Ioc_sum_eq m P.T hb2]
  refine ⟨hΔB, ?_⟩
  calc (∑ k ∈ Finset.range (2 ^ m), ‖Δx k‖ ^ 2)
      ≤ ∑ k ∈ Finset.range (2 ^ m), (2 * ‖ΔB k‖ ^ 2 + 2 * ‖ΔI k‖ ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hab := dyadicTime_mono (T := P.T) m (Nat.le_succ k)
        have hbT := dyadicTime_le (T := P.T) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))
        have haT := hab.trans hbT
        have hΔx_eq : Δx k = ΔB k + ΔI k := by
          dsimp only [Δx, ΔB, ΔI]
          have hu : Ioc (0 : ℝ) (dyadicTime P.T m k : ℝ) ∪
              Ioc (dyadicTime P.T m k : ℝ) (dyadicTime P.T m (k + 1) : ℝ) =
              Ioc (0 : ℝ) (dyadicTime P.T m (k + 1) : ℝ) :=
            Ioc_union_Ioc_eq_Ioc (a := (0 : ℝ)) (b := (dyadicTime P.T m k : ℝ))
              (c := (dyadicTime P.T m (k + 1) : ℝ)) (dyadicTime P.T m k).2
              (NNReal.coe_le_coe.mpr hab)
          rw [hω (dyadicTime P.T m (k + 1)) hbT, hω (dyadicTime P.T m k) haT,
            integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← hu,
            setIntegral_union (μ := volume)
              (Ioc_disjoint_Ioc_of_le (a := (0 : ℝ)) (b := (dyadicTime P.T m k : ℝ))
                (c := (dyadicTime P.T m k : ℝ)) (d := (dyadicTime P.T m (k + 1) : ℝ)) le_rfl)
              measurableSet_Ioc
              (hb1.mono_set (Ioc_subset_Icc_self.trans
                (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr haT))))
              (hb1.mono_set (Ioc_subset_Icc_self.trans
                (Icc_subset_Icc (dyadicTime P.T m k).2 (NNReal.coe_le_coe.mpr hbT))))]
          abel
        rw [hΔx_eq]
        have hn := norm_add_le (ΔB k) (ΔI k)
        nlinarith [sq_nonneg (‖ΔB k‖ - ‖ΔI k‖), norm_nonneg (ΔB k + ΔI k)]
    _ = 2 * (∑ k ∈ Finset.range (2 ^ m), ‖ΔB k‖ ^ 2) +
          2 * (∑ k ∈ Finset.range (2 ^ m), ‖ΔI k‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * ((P.T : ℝ) / (2 : ℝ) ^ m) * (∫ s in Icc (0 : ℝ) P.T, ‖b₀ s.toNNReal ω‖ ^ 2) +
          2 * (∑ k ∈ Finset.range (2 ^ m), ‖ΔI k‖ ^ 2) := by linarith

/-- Fundamental theorem of calculus in time for `C¹`-in-`t` functions on `[0, T] × JointStateSpace`.
-/
theorem v_sub_v_eq_setIntegral_Ioc {T : ℝ≥0} {V Vt : ℝ → JointStateSpace → ℝ}
    (hVt : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : JointStateSpace,
      HasDerivWithinAt (fun s ↦ V s y) (Vt t y) (Icc (0 : ℝ) T) t)
    (hVt_cont : ContinuousOn (fun p : ℝ × JointStateSpace ↦ Vt p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ))
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hle : t₀ ≤ t₁) (ht₁ : t₁ ≤ (T : ℝ)) (y : JointStateSpace) :
    V t₁ y - V t₀ y = ∫ s in Ioc t₀ t₁, Vt s y := by
  have hsub : Icc t₀ t₁ ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ht₀ ht₁
  have hcont_y : ContinuousOn (fun s ↦ Vt s y) (Icc t₀ t₁) :=
    hVt_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨hsub hs, mem_univ _⟩
  have hcont_V : ContinuousOn (fun s ↦ V s y) (Icc t₀ t₁) :=
    fun s hs ↦ ((hVt s (hsub hs) y).continuousWithinAt).mono hsub
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont_V
    (fun s hs ↦ (hVt s (hsub (Ioo_subset_Icc_self hs)) y).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt ht₀ hs.1) (lt_of_lt_of_le hs.2 ht₁)))
    (hcont_y.intervalIntegrable_of_Icc hle)
  rw [← hftc, intervalIntegral.integral_of_le hle]

/-- Second-order Taylor expansion with integral remainder on `JointStateSpace`. -/
theorem taylor_second_order_jointState {T : ℝ≥0} {V : ℝ → JointStateSpace → ℝ}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hVx_diff : Differentiable ℝ (V t)) (hVxx_diff : Differentiable ℝ (stateGrad (V t)))
    (hVxx_cont : ContinuousOn (fun p : ℝ × JointStateSpace ↦ stateHessOp (V p.1) p.2)
      (Icc (0 : ℝ) T ×ˢ univ))
    (y h : JointStateSpace) :
    V t (y + h) - V t y =
      ⟪stateGrad (V t) y, h⟫_ℝ +
        ∫ θ in (0 : ℝ)..1, (1 - θ) * ⟪stateHessOp (V t) (y + θ • h) h, h⟫_ℝ := by
  let γ : ℝ → JointStateSpace := fun θ ↦ y + θ • h
  have hγ_deriv (θ : ℝ) : HasDerivAt γ h θ := by
    simpa [γ] using ((hasDerivAt_id θ).smul_const h).const_add y
  let g : ℝ → ℝ := fun θ ↦ V t (γ θ)
  let g' : ℝ → ℝ := fun θ ↦ ⟪h, stateGrad (V t) (γ θ)⟫_ℝ
  let g'' : ℝ → ℝ := fun θ ↦ ⟪h, stateHessOp (V t) (γ θ) h⟫_ℝ
  have hg_deriv (θ : ℝ) : HasDerivAt g (g' θ) θ := by
    have h1 := ((hVx_diff (γ θ)).hasFDerivAt).comp_hasDerivAt θ (hγ_deriv θ)
    have hf : fderiv ℝ (V t) (γ θ) =
        InnerProductSpace.toDual ℝ JointStateSpace (stateGrad (V t) (γ θ)) := by
      rw [stateGrad_def]; simp
    rwa [hf, InnerProductSpace.toDual_apply_apply, real_inner_comm] at h1
  have hg'_deriv (θ : ℝ) : HasDerivAt g' (g'' θ) θ := by
    have h1 := ((hVxx_diff (γ θ)).hasFDerivAt).comp_hasDerivAt θ (hγ_deriv θ)
    exact ((InnerProductSpace.toDual ℝ JointStateSpace h).hasFDerivAt).comp_hasDerivAt θ h1
  have hg'_cont : Continuous g' :=
    continuous_iff_continuousAt.mpr fun θ ↦ (hg'_deriv θ).continuousAt
  have hg''_cont : Continuous g'' :=
    continuous_const.inner ((hVxx_cont.comp_continuous (continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const)))
      fun _ ↦ ⟨ht, mem_univ _⟩).clm_apply continuous_const)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
    (u := fun θ ↦ 1 - θ) (u' := fun _ ↦ -1) (v := g') (v' := g'')
    (fun θ _ ↦ (hasDerivAt_id θ).const_sub 1) (fun θ _ ↦ hg'_deriv θ)
    intervalIntegrable_const (hg''_cont.intervalIntegrable _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun θ _ ↦ hg_deriv θ) (hg'_cont.intervalIntegrable _ _)
  simp only [neg_one_mul, intervalIntegral.integral_neg] at hibp
  have hg0 : g 0 = V t y := by dsimp only [g, γ]; simp
  have hg1 : g 1 = V t (y + h) := by dsimp only [g, γ]; simp
  have hg'0 : g' 0 = ⟪stateGrad (V t) y, h⟫_ℝ := by
    dsimp only [g', γ]; rw [zero_smul, add_zero, real_inner_comm]
  have hint_eq : (∫ θ in (0 : ℝ)..1, (1 - θ) * ⟪stateHessOp (V t) (y + θ • h) h, h⟫_ℝ) =
      ∫ θ in (0 : ℝ)..1, (1 - θ) * g'' θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [g'', γ]; rw [real_inner_comm]
  rw [hint_eq]; linarith

private lemma isStronglyProgressiveOn_gen_eval
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {x : ℝ≥0 → Ω → JointStateSpace} (hx : IsStronglyProgressiveOn ℱ T x)
    {b : ℝ≥0 → Ω → JointStateSpace} (hb : IsStronglyProgressiveOn ℱ T b)
    {f₁ : ℝ → JointStateSpace → ℝ} (hf₁ : Continuous fun p : ℝ × JointStateSpace ↦ f₁ p.1 p.2)
    {f₂ : ℝ → JointStateSpace → JointStateSpace}
    (hf₂ : Continuous fun p : ℝ × JointStateSpace ↦ f₂ p.1 p.2)
    {f₃ : ℝ → JointStateSpace → ℝ} (hf₃ : Continuous fun p : ℝ × JointStateSpace ↦ f₃ p.1 p.2) :
    IsStronglyProgressiveOn ℱ T (fun s ω ↦
      f₁ (s : ℝ) (x s ω) + ⟪f₂ (s : ℝ) (x s ω), b s ω⟫_ℝ + (1 / 2 : ℝ) * f₃ (s : ℝ) (x s ω)) := by
  intro t ht
  have htime : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
      (fun p : Iic t × Ω ↦ (p.1.1 : ℝ)) :=
    ((NNReal.continuous_coe.comp continuous_subtype_val).measurable.comp
      (@measurable_fst (Iic t) Ω Subtype.instMeasurableSpace (ℱ t))).stronglyMeasurable
  have hpair := htime.prodMk (hx t ht)
  exact ((hf₁.comp_stronglyMeasurable hpair).add
    ((hf₂.comp_stronglyMeasurable hpair).inner (hb t ht))).add
    (stronglyMeasurable_const.mul (hf₃.comp_stronglyMeasurable hpair))

/-- Pathwise and `L¹(μP)` integrability of `(∂_t V + ℒ_{u¹ u²} V)(s, x_s)` under
`IsC12ValueFunction`. -/
theorem integrable_c12_generator
    {P : TeamGameParams} {ε : ℝ} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} [IsProbabilityMeasure μP]
    {e₁ : HilbertBasis κ₁ ℝ TeamSpace} {lam₁ : κ₁ → ℝ}
    {hlam₁_nn : ∀ k, 0 ≤ lam₁ k} {hlam₁_sum : Summable lam₁}
    {e₂ : HilbertBasis κ₂ ℝ TeamSpace} {lam₂ : κ₂ → ℝ}
    {hlam₂_nn : ∀ k, 0 ≤ lam₂ k} {hlam₂_sum : Summable lam₂}
    {x : ℝ≥0 → Ω → JointStateSpace} (hx : HasContinuousSupMoment ℱ μP P.T 2 x)
    {u₁ u₂ : ℝ≥0 → Ω → TeamSpace}
    (hu₁ : IsAdmissibleControl ℱ μP P.T u₁) (hu₂ : IsAdmissibleControl ℱ μP P.T u₂)
    {V Vt : ℝ → JointStateSpace → ℝ} (hV : IsC12ValueFunction P V Vt) :
    (∀ᵐ ω ∂μP, IntegrableOn (fun s : ℝ ↦
      Vt s (x s.toNNReal ω) +
        gameGenerator P ε (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
          (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω)) (Icc (0 : ℝ) P.T)) ∧
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) P.T,
      (Vt s (x s.toNNReal ω) +
        gameGenerator P ε (jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum)
          (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω))) μP := by
  obtain ⟨_, _, _, hVt_cont, hVx_cont, hVxx_cont, ⟨Ct, hCt_nn, hCt⟩,
    ⟨Cx, hCx_nn, hCx⟩, ⟨Cxx, hCxx_nn, hCxx⟩⟩ := hV
  let Q := jointCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
  let Φ₀ := noiseOp P ∘L jointSqrtCovOp e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
  let Nop := noiseOp P ∘L Q ∘L (noiseOp P).adjoint
  let clampT : ℝ → ℝ := fun r ↦ min (max r 0) (P.T : ℝ)
  have hclamp_mem (r : ℝ) : clampT r ∈ Icc (0 : ℝ) P.T :=
    ⟨le_min (le_max_right r 0) P.T.2, min_le_right _ _⟩
  have hclamp_cont : Continuous clampT := (continuous_id.max continuous_const).min continuous_const
  let b₀ := trajDriftProcess P ε x u₁ u₂
  have hG_prog : IsStronglyProgressiveOn ℱ P.T (fun s ω ↦
      Vt (clampT (s : ℝ)) (x s ω) +
        ⟪stateGrad (V (clampT (s : ℝ))) (x s ω), b₀ s ω⟫_ℝ +
        (1 / 2 : ℝ) * (stateHessOp (V (clampT (s : ℝ))) (x s ω) ∘L Nop).operatorTrace) :=
    isStronglyProgressiveOn_gen_eval
      (f₁ := fun r y ↦ Vt (clampT r) y)
      (f₂ := fun r y ↦ stateGrad (V (clampT r)) y)
      (f₃ := fun r y ↦ (stateHessOp (V (clampT r)) y ∘L Nop).operatorTrace)
      hx.isStronglyProgressiveOn (b₀_integrableOn_and_sq_le (ε := ε) hx hu₁ hu₂).1
      (hVt_cont.comp_continuous ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨hclamp_mem p.1, mem_univ _⟩)
      (hVx_cont.comp_continuous ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨hclamp_mem p.1, mem_univ _⟩)
      ((continuous_noiseCov_operatorTrace P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum).comp
        (hVxx_cont.comp_continuous ((hclamp_cont.comp continuous_fst).prodMk continuous_snd)
          fun p ↦ ⟨hclamp_mem p.1, mem_univ _⟩))
  let K₀ : ℝ := Ct + Cx * (1 + 2 * ‖driftOp P ε‖) +
    (1 / 2 : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx) +
    (Cx * ‖controlOp₁ P‖) ^ 2 + (Cx * ‖controlOp₂ P‖) ^ 2 + 1
  obtain ⟨hae, hint⟩ := integrable_setIntegral_Icc_of_le_sSup_add_controls hx hu₁ hu₂ hG_prog
    (C₀ := K₀) (C₁ := K₀) (C₂ := 1 / 2) (C₃ := 1 / 2) fun ω s hs ↦ by
      have hcl : clampT (s.toNNReal : ℝ) = s := by
        simp [clampT, Real.coe_toNNReal s hs.1, max_eq_left hs.1, min_eq_left hs.2]
      rw [hcl]
      let Sx : ℝ := sSup ((fun r : ℝ≥0 ↦ ‖x r ω‖) '' Iic P.T)
      have hx_le := norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
        (hx.continuousOn_path ω)
      have h1 : |Vt s (x s.toNNReal ω)| ≤ Ct * (1 + Sx ^ 2) :=
        (hCt s hs _).trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hx_le 2)) hCt_nn)
      have h2 : ‖stateGrad (V s) (x s.toNNReal ω)‖ ≤ Cx * (1 + Sx) :=
        (hCx s hs _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx_le) hCx_nn)
      have hSx_nn : 0 ≤ Sx := (norm_nonneg _).trans hx_le
      have hb_le : ‖b₀ s.toNNReal ω‖ ≤ ‖driftOp P ε‖ * Sx +
          ‖controlOp₁ P‖ * ‖u₁ s.toNNReal ω‖ + ‖controlOp₂ P‖ * ‖u₂ s.toNNReal ω‖ := by
        dsimp only [b₀, trajDriftProcess_apply, Sx]
        have ht1 := norm_add_le
          (driftOp P ε (x s.toNNReal ω) + controlOp₁ P (u₁ s.toNNReal ω))
          (controlOp₂ P (u₂ s.toNNReal ω))
        have ht2 := norm_add_le (driftOp P ε (x s.toNNReal ω)) (controlOp₁ P (u₁ s.toNNReal ω))
        have ha := ((driftOp P ε).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hx_le (norm_nonneg _))
        linarith [(controlOp₁ P).le_opNorm (u₁ s.toNNReal ω),
          (controlOp₂ P).le_opNorm (u₂ s.toNNReal ω)]
      have h3 : |⟪stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ| ≤
          Cx * (1 + Sx) * (‖driftOp P ε‖ * Sx +
            ‖controlOp₁ P‖ * ‖u₁ s.toNNReal ω‖ + ‖controlOp₂ P‖ * ‖u₂ s.toNNReal ω‖) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul h2 hb_le (norm_nonneg _)
          (mul_nonneg hCx_nn (by linarith)))
      have h4 : |(1 / 2 : ℝ) * (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace| ≤
          (1 / 2 : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left
          ((abs_noiseCov_operatorTrace_le P e₁ hlam₁_nn hlam₁_sum e₂ hlam₂_nn hlam₂_sum
            (stateHessOp (V s) (x s.toNNReal ω))).trans
            (mul_le_mul_of_nonneg_left (hCxx s hs _) (sq_nonneg _))) (by norm_num)
      have htri1 := abs_add_le
        (Vt s (x s.toNNReal ω) + ⟪stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ)
        ((1 / 2 : ℝ) * (stateHessOp (V s) (x s.toNNReal ω) ∘L Nop).operatorTrace)
      have htri2 := abs_add_le
        (Vt s (x s.toNNReal ω)) ⟪stateGrad (V s) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ
      have h1S : (1 + Sx) * Sx ≤ 2 * (1 + Sx ^ 2) := by nlinarith [sq_nonneg (Sx - 1), sq_nonneg Sx]
      have h1S2 : (1 + Sx) ^ 2 ≤ 2 * (1 + Sx ^ 2) := by nlinarith [sq_nonneg (Sx - 1)]
      have hd_bd : Cx * ‖driftOp P ε‖ * ((1 + Sx) * Sx) ≤
          2 * Cx * ‖driftOp P ε‖ * (1 + Sx ^ 2) := by
        have h := mul_le_mul_of_nonneg_left h1S (mul_nonneg hCx_nn (norm_nonneg (driftOp P ε)))
        linarith
      have hu1_bd : (Cx * ‖controlOp₁ P‖ * (1 + Sx)) * ‖u₁ s.toNNReal ω‖ ≤
          (Cx * ‖controlOp₁ P‖) ^ 2 * (1 + Sx ^ 2) + (1 / 2 : ℝ) * ‖u₁ s.toNNReal ω‖ ^ 2 := by
        let a₁ : ℝ := Cx * ‖controlOp₁ P‖ * (1 + Sx)
        let b₁ : ℝ := ‖u₁ s.toNNReal ω‖
        have ha : a₁ * b₁ ≤ (1 / 2 : ℝ) * a₁ ^ 2 + (1 / 2 : ℝ) * b₁ ^ 2 := by
          nlinarith [sq_nonneg (a₁ - b₁)]
        have hb : a₁ ^ 2 ≤ 2 * (Cx * ‖controlOp₁ P‖) ^ 2 * (1 + Sx ^ 2) := by
          have hring : a₁ ^ 2 = (Cx * ‖controlOp₁ P‖) ^ 2 * (1 + Sx) ^ 2 := by
            dsimp only [a₁]; ring
          have hm := mul_le_mul_of_nonneg_left h1S2 (sq_nonneg (Cx * ‖controlOp₁ P‖))
          linarith
        dsimp only [a₁, b₁] at ha hb; linarith
      have hu2_bd : (Cx * ‖controlOp₂ P‖ * (1 + Sx)) * ‖u₂ s.toNNReal ω‖ ≤
          (Cx * ‖controlOp₂ P‖) ^ 2 * (1 + Sx ^ 2) + (1 / 2 : ℝ) * ‖u₂ s.toNNReal ω‖ ^ 2 := by
        let a₂ : ℝ := Cx * ‖controlOp₂ P‖ * (1 + Sx)
        let b₂ : ℝ := ‖u₂ s.toNNReal ω‖
        have ha : a₂ * b₂ ≤ (1 / 2 : ℝ) * a₂ ^ 2 + (1 / 2 : ℝ) * b₂ ^ 2 := by
          nlinarith [sq_nonneg (a₂ - b₂)]
        have hb : a₂ ^ 2 ≤ 2 * (Cx * ‖controlOp₂ P‖) ^ 2 * (1 + Sx ^ 2) := by
          have hring : a₂ ^ 2 = (Cx * ‖controlOp₂ P‖) ^ 2 * (1 + Sx) ^ 2 := by
            dsimp only [a₂]; ring
          have hm := mul_le_mul_of_nonneg_left h1S2 (sq_nonneg (Cx * ‖controlOp₂ P‖))
          linarith
        dsimp only [a₂, b₂] at ha hb; linarith
      have hexp : Cx * (1 + Sx) * (‖driftOp P ε‖ * Sx +
          ‖controlOp₁ P‖ * ‖u₁ s.toNNReal ω‖ + ‖controlOp₂ P‖ * ‖u₂ s.toNNReal ω‖) =
          Cx * ‖driftOp P ε‖ * ((1 + Sx) * Sx) +
          (Cx * ‖controlOp₁ P‖ * (1 + Sx)) * ‖u₁ s.toNNReal ω‖ +
          (Cx * ‖controlOp₂ P‖ * (1 + Sx)) * ‖u₂ s.toNNReal ω‖ := by ring
      have h4_nn : 0 ≤ (1 / 2 : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx) := by positivity
      have hrem_nn : 0 ≤ (Cx + 1) * (1 + Sx ^ 2) := by positivity
      have hk_expand : K₀ + K₀ * Sx ^ 2 =
          Ct * (1 + Sx ^ 2) + 2 * Cx * ‖driftOp P ε‖ * (1 + Sx ^ 2) +
          (1 / 2 : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx) * (1 + Sx ^ 2) +
          (Cx * ‖controlOp₁ P‖) ^ 2 * (1 + Sx ^ 2) +
          (Cx * ‖controlOp₂ P‖) ^ 2 * (1 + Sx ^ 2) + (Cx + 1) * (1 + Sx ^ 2) := by
        dsimp only [K₀]; ring
      have h4_le : (1 / 2 : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx) ≤
          (1 / 2 : ℝ) * (Φ₀.hilbertSchmidtNorm ^ 2 * Cxx) * (1 + Sx ^ 2) := by
        nlinarith [sq_nonneg Sx]
      linarith
  have heq_fn (ω : Ω) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) P.T) :
      Vt (clampT (s.toNNReal : ℝ)) (x s.toNNReal ω) +
        ⟪stateGrad (V (clampT (s.toNNReal : ℝ))) (x s.toNNReal ω), b₀ s.toNNReal ω⟫_ℝ +
        (1 / 2 : ℝ) * (stateHessOp (V (clampT (s.toNNReal : ℝ)))
          (x s.toNNReal ω) ∘L Nop).operatorTrace =
      Vt s (x s.toNNReal ω) +
        gameGenerator P ε Q (u₁ s.toNNReal ω) (u₂ s.toNNReal ω) (V s) (x s.toNNReal ω) := by
    have hcl : clampT (s.toNNReal : ℝ) = s := by
      simp [clampT, Real.coe_toNNReal s hs.1, max_eq_left hs.1, min_eq_left hs.2]
    rw [hcl, gameGenerator_def]
    dsimp only [b₀, trajDriftProcess_apply, Nop, Q]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with ω hω
    exact hω.congr (ae_restrict_mem measurableSet_Icc |>.mono fun s hs ↦ heq_fn ω hs)
  · exact hint.congr (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ heq_fn ω hs)

/-- Uniform pathwise oscillation bound for `ContinuousOn` functionals composed with continuous
trajectories `x` along dyadic partitions of `[0, T]`. -/
theorem dyadic_path_osc_bound {T : ℝ≥0}
    {x : ℝ≥0 → Ω → JointStateSpace} (hx_cont : ∀ ω, ContinuousOn (fun r : ℝ≥0 ↦ x r ω) (Iic T))
    {E : Type*} [PseudoMetricSpace E] {F : ℝ → JointStateSpace → E}
    (hF_cont : ContinuousOn (fun p : ℝ × JointStateSpace ↦ F p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ))
    (ω : Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ k : ℕ, k < 2 ^ m →
      ∀ s ∈ Ioc (dyadicTime T m k : ℝ) (dyadicTime T m (k + 1) : ℝ), ∀ θ ∈ Icc (0 : ℝ) 1,
      dist (F s (x (dyadicTime T m (k + 1)) ω)) (F s (x s.toNNReal ω)) < ε ∧
      dist (F (dyadicTime T m k : ℝ) (x (dyadicTime T m k) ω)) (F s (x s.toNNReal ω)) < ε ∧
      dist (F (dyadicTime T m k : ℝ)
        ((1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω))
        (F (dyadicTime T m k : ℝ) (x (dyadicTime T m k) ω)) < ε := by
  have hIic : IsCompact (Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
  let Kx : Set JointStateSpace := (fun r : ℝ≥0 ↦ x r ω) '' Iic T
  have hKx : IsCompact Kx := hIic.image_of_continuousOn (hx_cont ω)
  let φ : (JointStateSpace × JointStateSpace) × ℝ → JointStateSpace :=
    fun p ↦ (1 - p.2) • p.1.1 + p.2 • p.1.2
  have hφ_cont : Continuous φ :=
    ((continuous_const.sub continuous_snd).smul (continuous_fst.comp continuous_fst)).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst))
  let Kconv : Set JointStateSpace := φ '' ((Kx ×ˢ Kx) ×ˢ Icc (0 : ℝ) 1)
  have hKconv : IsCompact Kconv := ((hKx.prod hKx).prod isCompact_Icc).image hφ_cont
  have hmem_conv {r : ℝ≥0} (hr : r ∈ Iic T) : x r ω ∈ Kconv :=
    ⟨((x r ω, x r ω), 0), ⟨⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩, left_mem_Icc.mpr zero_le_one⟩, by simp [φ]⟩
  obtain ⟨δ, hδ, hF_δ⟩ := (Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hKconv).uniformContinuousOn_of_continuous
      (hF_cont.mono (Set.prod_mono_right (subset_univ _))))) ε hε
  obtain ⟨δ₁, hδ₁, hx_δ₁⟩ := (Metric.uniformContinuousOn_iff.mp
    (hIic.uniformContinuousOn_of_continuous (hx_cont ω))) δ hδ
  have htend : Tendsto (fun m : ℕ ↦ (T : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (lt_min hδ hδ₁)))
  refine ⟨N, fun m hm k hk s hs θ hθ ↦ ?_⟩
  have hdt_lt : (T : ℝ) / (2 : ℝ) ^ m < min δ δ₁ := hN m hm
  have hab := dyadicTime_mono (T := T) m (Nat.le_succ k)
  have hbT := dyadicTime_le (T := T) (Nat.succ_le_of_lt hk)
  have haT := hab.trans hbT
  have ha_mem : (dyadicTime T m k : ℝ) ∈ Icc (0 : ℝ) T :=
    ⟨(dyadicTime T m k).2, NNReal.coe_le_coe.mpr haT⟩
  have hdt := dyadicTime_sub_coe T m k
  have hs_Icc : s ∈ Icc (0 : ℝ) T :=
    ⟨(dyadicTime T m k).2.trans hs.1.le, hs.2.trans (NNReal.coe_le_coe.mpr hbT)⟩
  have hs_nn : s.toNNReal ∈ Iic T := Real.toNNReal_le_iff_le_coe.mpr hs_Icc.2
  have hdx1 : dist (x (dyadicTime T m (k + 1)) ω) (x (dyadicTime T m k) ω) < δ :=
    hx_δ₁ _ hbT _ haT <| by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)), hdt]
      exact hdt_lt.trans_le (min_le_right _ _)
  have hdx2 : dist (x s.toNNReal ω) (x (dyadicTime T m k) ω) < δ := hx_δ₁ _ hs_nn _ haT <| by
    rw [NNReal.dist_eq, Real.coe_toNNReal s hs_Icc.1, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
    have hle : s - (dyadicTime T m k : ℝ) ≤
        (dyadicTime T m (k + 1) : ℝ) - (dyadicTime T m k : ℝ) := sub_le_sub_right hs.2 _
    rw [hdt] at hle; exact hle.trans_lt (hdt_lt.trans_le (min_le_right _ _))
  have hdx3 : dist (x (dyadicTime T m (k + 1)) ω) (x s.toNNReal ω) < δ :=
    hx_δ₁ _ hbT _ hs_nn <| by
      rw [NNReal.dist_eq, Real.coe_toNNReal s hs_Icc.1, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      have hle : (dyadicTime T m (k + 1) : ℝ) - s ≤
          (dyadicTime T m (k + 1) : ℝ) - (dyadicTime T m k : ℝ) := sub_le_sub_left hs.1.le _
      rw [hdt] at hle; exact hle.trans_lt (hdt_lt.trans_le (min_le_right _ _))
  have hdx_conv : dist ((1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω)
      (x (dyadicTime T m k) ω) < δ := by
    have heq : ((1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω) -
        x (dyadicTime T m k) ω = θ • (x (dyadicTime T m (k + 1)) ω - x (dyadicTime T m k) ω) := by
      module
    rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg hθ.1, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hθ.2).trans_lt hdx1
  have hconv_mem : (1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω ∈ Kconv :=
    ⟨((x (dyadicTime T m k) ω, x (dyadicTime T m (k + 1)) ω), θ),
      ⟨⟨⟨dyadicTime T m k, haT, rfl⟩, ⟨dyadicTime T m (k + 1), hbT, rfl⟩⟩, hθ⟩, rfl⟩
  have hosc1 : dist (F s (x (dyadicTime T m (k + 1)) ω)) (F s (x s.toNNReal ω)) < ε :=
    hF_δ (s, x (dyadicTime T m (k + 1)) ω) ⟨hs_Icc, hmem_conv hbT⟩ (s, x s.toNNReal ω)
      ⟨hs_Icc, hmem_conv hs_nn⟩ (by rw [Prod.dist_eq]; exact max_lt (by simpa using hδ) hdx3)
  have hosc2 : dist (F (dyadicTime T m k : ℝ) (x (dyadicTime T m k) ω))
      (F s (x s.toNNReal ω)) < ε := by
    refine hF_δ ((dyadicTime T m k : ℝ), x (dyadicTime T m k) ω) ⟨ha_mem, hmem_conv haT⟩
      (s, x s.toNNReal ω) ⟨hs_Icc, hmem_conv hs_nn⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub]
    have hle : s - (dyadicTime T m k : ℝ) ≤
        (dyadicTime T m (k + 1) : ℝ) - (dyadicTime T m k : ℝ) := sub_le_sub_right hs.2 _
    rw [hdt] at hle
    exact max_lt (hle.trans_lt (hdt_lt.trans_le (min_le_left _ _)))
      (by simpa [dist_comm] using hdx2)
  have hosc3 : dist (F (dyadicTime T m k : ℝ)
      ((1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω))
      (F (dyadicTime T m k : ℝ) (x (dyadicTime T m k) ω)) < ε :=
    hF_δ ((dyadicTime T m k : ℝ),
      (1 - θ) • x (dyadicTime T m k) ω + θ • x (dyadicTime T m (k + 1)) ω) ⟨ha_mem, hconv_mem⟩
      ((dyadicTime T m k : ℝ), x (dyadicTime T m k) ω) ⟨ha_mem, hmem_conv haT⟩
      (by rw [Prod.dist_eq]; exact max_lt (by simpa using hδ) hdx_conv)
  exact ⟨hosc1, hosc2, hosc3⟩

/-- `L¹(μP)` integrability of `V(r, x_r)` at any time `r ≤ P.T` under `IsC12ValueFunction`. -/
theorem integrable_c12_eval
    {P : TeamGameParams} {ℱ : Filtration ℝ≥0 mΩ} {μP : Measure Ω} [IsProbabilityMeasure μP]
    {x : ℝ≥0 → Ω → JointStateSpace} (hx : HasContinuousSupMoment ℱ μP P.T 2 x)
    {V Vt : ℝ → JointStateSpace → ℝ} (hV : IsC12ValueFunction P V Vt)
    {r : ℝ≥0} (hr : r ≤ P.T) :
    Integrable (fun ω ↦ V (r : ℝ) (x r ω)) μP := by
  obtain ⟨_, hVx_diff, hVxx_diff, _, _, hVxx_cont, _, ⟨Cx, hCx_nn, hCx⟩, ⟨Cxx, hCxx_nn, hCxx⟩⟩ := hV
  let Sx : Ω → ℝ := fun ω ↦ sSup ((fun s : ℝ≥0 ↦ ‖x s ω‖) '' Iic P.T)
  have hSx_sq : Integrable (fun ω ↦ Sx ω ^ 2) μP := by
    simpa [Real.norm_eq_abs, sq_abs] using hx.memLp_sSup_norm.integrable_sq
  have hSx_int : Integrable Sx μP := (hx.memLp_sSup_norm.mono_exponent one_le_two).integrable le_rfl
  have hr_mem : (r : ℝ) ∈ Icc (0 : ℝ) P.T := ⟨r.2, NNReal.coe_le_coe.mpr hr⟩
  have hsm : StronglyMeasurable (fun ω ↦ V (r : ℝ) (x r ω)) :=
    (hVx_diff (r : ℝ) hr_mem).continuous.comp_stronglyMeasurable
      ((hx.stronglyAdapted hr).mono (ℱ.le r))
  refine ((integrable_const (|V (r : ℝ) 0|)).fun_add
    ((hSx_int.const_mul Cx).fun_add (hSx_sq.const_mul ((1 / 2 : ℝ) * Cxx)))).mono'
    hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have htay := sub_eq_iff_eq_add.mp (taylor_second_order_jointState hr_mem
    (hVx_diff (r : ℝ) hr_mem) (hVxx_diff (r : ℝ) hr_mem) hVxx_cont 0 (x r ω))
  simp only [zero_add] at htay
  have hxle := norm_le_sSup_image_Iic hr (hx.continuousOn_path ω)
  have hSx_nn : 0 ≤ Sx ω := (norm_nonneg _).trans hxle
  have h1 : |⟪stateGrad (V (r : ℝ)) 0, x r ω⟫_ℝ| ≤ Cx * Sx ω :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul
      (by simpa using hCx (r : ℝ) hr_mem 0) hxle (norm_nonneg _) hCx_nn)
  have hcont_th : Continuous fun θ : ℝ ↦
      (1 - θ) * ⟪stateHessOp (V (r : ℝ)) (θ • x r ω) (x r ω), x r ω⟫_ℝ :=
    (continuous_const.sub continuous_id).mul
      (((hVxx_cont.comp_continuous (continuous_const.prodMk (continuous_id.smul continuous_const))
        fun _ ↦ ⟨hr_mem, mem_univ _⟩).clm_apply continuous_const).inner continuous_const)
  have h2 : |∫ θ in (0 : ℝ)..1,
      (1 - θ) * ⟪stateHessOp (V (r : ℝ)) (θ • x r ω) (x r ω), x r ω⟫_ℝ| ≤
      (1 / 2 : ℝ) * Cxx * Sx ω ^ 2 := by
    calc |∫ θ in (0 : ℝ)..1, (1 - θ) * ⟪stateHessOp (V (r : ℝ)) (θ • x r ω) (x r ω), x r ω⟫_ℝ|
        ≤ ∫ θ in (0 : ℝ)..1,
            |(1 - θ) * ⟪stateHessOp (V (r : ℝ)) (θ • x r ω) (x r ω), x r ω⟫_ℝ| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ θ in (0 : ℝ)..1, (1 - θ) * (Cxx * Sx ω ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_th.norm.intervalIntegrable _ _)
            (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable _ _)
            fun θ hθ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
          refine mul_le_mul_of_nonneg_left
            ((abs_real_inner_le_norm _ _).trans ?_) (sub_nonneg.mpr hθ.2)
          have hq := ((stateHessOp (V (r : ℝ)) (θ • x r ω)).le_opNorm (x r ω)).trans
            (mul_le_mul_of_nonneg_right (hCxx (r : ℝ) hr_mem _) (norm_nonneg _))
          calc ‖stateHessOp (V (r : ℝ)) (θ • x r ω) (x r ω)‖ * ‖x r ω‖
              ≤ (Cxx * ‖x r ω‖) * Sx ω :=
                mul_le_mul hq hxle (norm_nonneg _) (mul_nonneg hCxx_nn (norm_nonneg _))
            _ ≤ (Cxx * Sx ω) * Sx ω :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hxle hCxx_nn) hSx_nn
            _ = Cxx * Sx ω ^ 2 := by ring
      _ = (1 / 2 : ℝ) * Cxx * Sx ω ^ 2 := by
          have hsub : (∫ θ in (0 : ℝ)..1, (1 - θ)) = 1 / 2 := by
            have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun θ : ℝ ↦ θ - θ ^ 2 / 2) (f' := fun θ : ℝ ↦ 1 - θ)
              (fun θ _ ↦ ((hasDerivAt_id θ).sub
                (((hasDerivAt_pow 2 θ).div_const 2).congr_deriv (by ring))))
              ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
            rw [h]; norm_num
          rw [intervalIntegral.integral_mul_const, hsub]; ring
  have htri1 := abs_add_le (V (r : ℝ) 0)
    (⟪stateGrad (V (r : ℝ)) 0, x r ω⟫_ℝ +
      ∫ θ in (0 : ℝ)..1, (1 - θ) * ⟪stateHessOp (V (r : ℝ)) (θ • x r ω) (x r ω), x r ω⟫_ℝ)
  have htri2 := abs_add_le ⟪stateGrad (V (r : ℝ)) 0, x r ω⟫_ℝ
    (∫ θ in (0 : ℝ)..1, (1 - θ) * ⟪stateHessOp (V (r : ℝ)) (θ • x r ω) (x r ω), x r ω⟫_ℝ)
  rw [htay, add_comm _ (V (r : ℝ) 0)]
  linarith [abs_nonneg (V (r : ℝ) 0), h1, h2, htri1, htri2]

end Papers.arxiv_2506_11468
