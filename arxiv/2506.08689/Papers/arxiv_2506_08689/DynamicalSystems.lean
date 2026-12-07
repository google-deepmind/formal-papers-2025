module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Figueiredo, Steven Adams, Peyman
   Mohajerin Esfahani, Luca Laurenti, "Efficient Uncertainty Propagation with Guarantees in
   Wasserstein Distance", arXiv:2506.08689 (v2), https://arxiv.org/abs/2506.08689. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Group.Convolution
public import Papers.arxiv_2506_08689.ErrorBounds

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Product

/-!
# Iterative Uncertainty Propagation for Stochastic Dynamical Systems

This module formalizes Section 7, Figure 4, and Appendix A.6 of *Efficient Uncertainty Propagation
with Guarantees in Wasserstein Distance* (`arXiv:2506.08689v2`), under standard Lean axioms:

1. **Joint state-noise space and product couplings**: `jointStateNoiseSet`
   ($\mathcal{X} \times \mathcal{W}$ endowed with the $L_\rho$ product norm), `jointMeasure`
   ($\mathbb{P}_{x_t} \times \mathbb{P}_\omega$), moment-concentration preservation
   (`isFiniteMomentProb_jointMeasure`), and ambiguity-ball product bounds
   (`jointMeasure_mem_ambiguityBall_left`, `jointMeasure_mem_ambiguityBall_add`).
2. **Discrete approximation scheme for stochastic dynamical systems (Figure 4)**:
   `actualStateDist` ($\mathbb{P}_{x_t}$), `approxStateDist` ($\hat{\mathbb{P}}_{x_t}$),
   `approxJointDist` ($\hat{\mathbb{P}}_t$), and moment-concentration preservation along both
   trajectories (`isFiniteMomentProb_actualStateDist`, `isFiniteMomentProb_approxStateDist`,
   `isFiniteMomentProb_actualStateDist_of_lipschitz`).
3. **Approximation error dynamics and contractive fixed-point bounds** (Theorem 7.1 and
   Appendix A.6): the error evolution recurrence `errorDynamicsSeq`, the general inductive error
   bound `dynamicalSystem_error_bound` (Theorem 7.1(i)), the contractive recurrence
   `contractionRecurrenceSeq` and its fixed-point limit `tendsto_contractionRecurrenceSeq`, the
   nonasymptotic Lipschitz bound `dynamicalSystem_lipschitz_nonasymptotic`, and the repaired
   asymptotic `limsup` and conditional limit bounds `dynamicalSystem_limsup_bound` and
   `dynamicalSystem_tendsto_bound` (Theorem 7.1(ii)).
4. **Separable dynamics and ambiguous initial/noise distributions (Remarks 5 & 6)**:
   subadditivity of Wasserstein distance under convolution (`wassersteinDist_conv_le`), the
   additive separable dynamics convolution identity and error bound
   (`separableDynamics_pushforward_bound`, eq. (26), `\label{eq:28}`), and the first-step
   ambiguity-ball propagation bound (`ambiguousInitialNoise_firstStep_bound`,
   `ambiguousInitialNoise_firstStep_dist_le`).

## Main declarations

- `Papers.«arxiv-2506.08689».jointStateNoiseSet`, `Papers.«arxiv-2506.08689».jointMeasure`,
  `Papers.«arxiv-2506.08689».isFiniteMomentProb_jointMeasure`,
  `Papers.«arxiv-2506.08689».jointMeasure_mem_ambiguityBall_left`,
  `Papers.«arxiv-2506.08689».jointMeasure_mem_ambiguityBall_add`.
- `Papers.«arxiv-2506.08689».actualStateDist`, `Papers.«arxiv-2506.08689».approxStateDist`,
  `Papers.«arxiv-2506.08689».approxJointDist`,
  `Papers.«arxiv-2506.08689».isFiniteMomentProb_actualStateDist`,
  `Papers.«arxiv-2506.08689».isFiniteMomentProb_approxStateDist`,
  `Papers.«arxiv-2506.08689».isFiniteMomentProb_actualStateDist_of_lipschitz`.
- `Papers.«arxiv-2506.08689».errorDynamicsSeq`,
  `Papers.«arxiv-2506.08689».dynamicalSystem_error_bound`,
  `Papers.«arxiv-2506.08689».contractionRecurrenceSeq`,
  `Papers.«arxiv-2506.08689».tendsto_contractionRecurrenceSeq`,
  `Papers.«arxiv-2506.08689».dynamicalSystem_lipschitz_nonasymptotic`,
  `Papers.«arxiv-2506.08689».dynamicalSystem_limsup_bound`,
  `Papers.«arxiv-2506.08689».dynamicalSystem_tendsto_bound`.
- `Papers.«arxiv-2506.08689».wassersteinDist_conv_le`,
  `Papers.«arxiv-2506.08689».separableDynamics_pushforward_bound`,
  `Papers.«arxiv-2506.08689».ambiguousInitialNoise_firstStep_bound`,
  `Papers.«arxiv-2506.08689».ambiguousInitialNoise_firstStep_dist_le`.

## Source correspondence

- `dynamical_systems.tex`: Section 7 discrete-time stochastic system (`\label{eq:system-def}`,
  eq. (25)), Figure 4 (`\label{fig:approximation-scheme-dynamical-systems}`), Theorem 7.1
  (`\label{thm:how-to-propagate-stochastic-systems}`), Remark 5 (`\label{eq:28}`, eq. (26)), and
  Remark 6 (line 77).
- `appendix_proofs.tex`: Appendix A.6 (`\label{proof:thm:how-to-propagate-stochastic-systems}`).

## Formalization notes

- In Theorem 7.1(ii), the sequence $\mathbb{W}_\rho(\mathbb{P}_{x_t}, \hat{\mathbb{P}}_{x_t})$ is
  upper-bounded by the contractive sequence $\theta_t \to \frac{\mathcal{L}_f}{1 - \mathcal{L}_f}
  \epsilon$, which yields the nonasymptotic, $\limsup$, and conditional limit bounds formalized
  here; without additional regularity on the time-varying partitions
  $(\bm{\mathcal{R}}_t, \bm{\mathcal{C}}_t)$, the sequence
  $\mathbb{W}_\rho(\mathbb{P}_{x_t}, \hat{\mathbb{P}}_{x_t})$ itself may oscillate below
  $\theta_t$.
- In Remark 6, the quantization operator at the first time step is applied to the known nominal
  joint distribution $\tilde{\mathbb{P}} \times \tilde{\mathbb{T}}$ rather than the unknown true
  joint distribution $\mathbb{P}_{x_0} \times \mathbb{P}_\omega$.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_08689

/-! ### 1. Joint State-Noise Space and Product Coupling Helpers -/

section JointSpace

/-- Joint state-noise domain $\mathcal{X} \times \mathcal{W}$ embedded in the $L_\rho$ product
space `WithLp (ENNReal.ofReal ρ) (E × W)`. -/
def jointStateNoiseSet {E W : Type*} (ρ : ℝ) (X : Set E) (WSet : Set W) :
    Set (WithLp (ENNReal.ofReal ρ) (E × W)) :=
  WithLp.equiv (ENNReal.ofReal ρ) (E × W) ⁻¹' (X ×ˢ WSet)

/-- Definitional equation for `jointStateNoiseSet`. -/
theorem jointStateNoiseSet_def {E W : Type*} (ρ : ℝ) (X : Set E) (WSet : Set W) :
    jointStateNoiseSet ρ X WSet =
      WithLp.equiv (ENNReal.ofReal ρ) (E × W) ⁻¹' (X ×ˢ WSet) :=
  rfl

/-- Coordinate membership characterization for `jointStateNoiseSet`. -/
@[simp]
theorem mem_jointStateNoiseSet_iff {E W : Type*} (ρ : ℝ) (X : Set E) (WSet : Set W)
    (z : WithLp (ENNReal.ofReal ρ) (E × W)) :
    z ∈ jointStateNoiseSet ρ X WSet ↔ z.fst ∈ X ∧ z.snd ∈ WSet :=
  Iff.rfl

/-- Measurability of `jointStateNoiseSet ρ X WSet` when `X` and `WSet` are measurable. -/
theorem measurableSet_jointStateNoiseSet {E W : Type*} [MeasurableSpace E] [MeasurableSpace W]
    (ρ : ℝ) {X : Set E} {WSet : Set W} (hX : MeasurableSet X) (hW : MeasurableSet WSet) :
    MeasurableSet (jointStateNoiseSet ρ X WSet) :=
  (hX.prod hW).preimage (WithLp.measurable_ofLp (ENNReal.ofReal ρ) (E × W))

/-- Product measure of a state distribution and a noise distribution on the $L_\rho$ joint
state-noise space. -/
def jointMeasure {E W : Type*} [MeasurableSpace E] [MeasurableSpace W] (ρ : ℝ)
    (μX : Measure E) (μW : Measure W) : Measure (WithLp (ENNReal.ofReal ρ) (E × W)) :=
  (μX.prod μW).map (MeasurableEquiv.toLp (ENNReal.ofReal ρ) (E × W))

/-- Definitional equation for `jointMeasure`. -/
theorem jointMeasure_def {E W : Type*} [MeasurableSpace E] [MeasurableSpace W] (ρ : ℝ)
    (μX : Measure E) (μW : Measure W) :
    jointMeasure ρ μX μW =
      (μX.prod μW).map (MeasurableEquiv.toLp (ENNReal.ofReal ρ) (E × W)) :=
  rfl

/-- The product of two probability measures on `E` and `W` pushes forward to a probability measure
on the $L_\rho$ joint space. -/
theorem isProbabilityMeasure_jointMeasure {E W : Type*} [MeasurableSpace E] [MeasurableSpace W]
    (ρ : ℝ) (μX : Measure E) (μW : Measure W) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μW] :
    IsProbabilityMeasure (jointMeasure ρ μX μW) :=
  ⟨by rw [jointMeasure_def, Measure.map_apply
    (MeasurableEquiv.toLp (ENNReal.ofReal ρ) (E × W)).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- If `μX` is concentrated on `X` and `μW` is concentrated on `WSet`, then `jointMeasure ρ μX μW`
is concentrated on `jointStateNoiseSet ρ X WSet`. -/
theorem jointMeasure_compl_eq_zero {E W : Type*} [MeasurableSpace E] [MeasurableSpace W]
    (ρ : ℝ) {X : Set E} {WSet : Set W} {μX : Measure E} {μW : Measure W}
    [IsProbabilityMeasure μW]
    (hμX : μX Xᶜ = 0) (hμW : μW WSetᶜ = 0) :
    jointMeasure ρ μX μW (jointStateNoiseSet ρ X WSet)ᶜ = 0 := by
  obtain ⟨A, hXA, hAm, hA0⟩ := exists_measurable_superset_of_null hμX
  obtain ⟨B, hWB, hBm, hB0⟩ := exists_measurable_superset_of_null hμW
  let e := MeasurableEquiv.toLp (ENNReal.ofReal ρ) (E × W)
  let U : Set (E × W) := (A ×ˢ (univ : Set W)) ∪ ((univ : Set E) ×ˢ B)
  have hUm : MeasurableSet U :=
    (hAm.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hBm)
  have hsub : (jointStateNoiseSet ρ X WSet)ᶜ ⊆ e '' U := by
    intro z hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    simp only [mem_compl_iff, mem_jointStateNoiseSet_iff, not_and_or] at hz
    rcases hz with hx | hw
    · exact Or.inl ⟨hXA hx, trivial⟩
    · exact Or.inr ⟨trivial, hWB hw⟩
  have hU0 : (μX.prod μW) U = 0 := by
    refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hA0, zero_mul]
    · rw [Measure.prod_prod, hB0, mul_zero]
  refine measure_mono_null hsub ?_
  rw [jointMeasure_def, Measure.map_apply e.measurable (e.measurableSet_image.2 hUm),
    e.preimage_image, hU0]

/-- Product concentration and finite `ρ`-th moment preservation on the $L_\rho$ joint state-noise
space. -/
theorem isFiniteMomentProb_jointMeasure {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {ρ : ℝ} {X : Set E} {WSet : Set W}
    {μX : Measure E} {μW : Measure W}
    (hμX : IsFiniteMomentProb ρ X μX) (hμW : IsFiniteMomentProb ρ WSet μW)
    [Fact (1 ≤ ENNReal.ofReal ρ)] :
    IsFiniteMomentProb ρ (jointStateNoiseSet ρ X WSet) (jointMeasure ρ μX μW) := by
  let _ : IsProbabilityMeasure μX := hμX.isProbabilityMeasure
  let _ : IsProbabilityMeasure μW := hμW.isProbabilityMeasure
  refine ⟨isProbabilityMeasure_jointMeasure ρ μX μW,
    jointMeasure_compl_eq_zero ρ hμX.compl_eq_zero hμW.compl_eq_zero, ?_⟩
  rw [jointMeasure_def, MeasurableEquiv.coe_toLp]
  exact (TauCeti.hasFiniteMoment_map_toLp_prod_iff ENNReal.ofReal_ne_top
    measurable_edist measurable_edist).2 ⟨hμX.hasFiniteMoment, hμW.hasFiniteMoment⟩

private lemma isProbabilityMeasure_of_wassersteinEDist_lt_top {E : Type*} [PseudoEMetricSpace E]
    [MeasurableSpace E] {p : ℝ≥0∞} {μ ν : Measure E} [IsProbabilityMeasure μ]
    (h : TauCeti.wassersteinEDist p μ ν < ⊤) :
    IsProbabilityMeasure ν := by
  obtain ⟨π, hπ, _⟩ := TauCeti.wassersteinEDist_lt_iff.1 h
  refine ⟨?_⟩
  rw [← hπ.snd_eq, Measure.snd_univ, ← Measure.fst_univ, hπ.fst_eq, measure_univ]

private lemma rpow_add_rpow_one_div_le {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 1 ≤ ρ) :
    (a ^ ρ + b ^ ρ) ^ (1 / ρ) ≤ a + b := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    rw [Real.zero_rpow hρ_pos.ne', add_zero, Real.zero_rpow (one_div_pos.2 hρ_pos).ne']
  · set s : ℝ := a + b
    have has : a / s ≤ 1 := (div_le_one hab_pos).2 (le_add_of_nonneg_right hb)
    have hbs : b / s ≤ 1 := (div_le_one hab_pos).2 (le_add_of_nonneg_left ha)
    have hpow_a : (a / s) ^ ρ ≤ a / s :=
      Real.rpow_le_self_of_le_one (div_nonneg ha hab_pos.le) has hρ
    have hpow_b : (b / s) ^ ρ ≤ b / s :=
      Real.rpow_le_self_of_le_one (div_nonneg hb hab_pos.le) hbs hρ
    have hsum_div : (a / s) ^ ρ + (b / s) ^ ρ ≤ 1 := by
      calc (a / s) ^ ρ + (b / s) ^ ρ
          ≤ a / s + b / s := add_le_add hpow_a hpow_b
        _ = 1 := by rw [← add_div, div_self hab_pos.ne']
    have hsum_pow : a ^ ρ + b ^ ρ ≤ s ^ ρ := by
      have ha_eq : a ^ ρ = s ^ ρ * (a / s) ^ ρ := by
        rw [Real.div_rpow ha hab_pos.le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hab_pos ρ).ne']
      have hb_eq : b ^ ρ = s ^ ρ * (b / s) ^ ρ := by
        rw [Real.div_rpow hb hab_pos.le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hab_pos ρ).ne']
      rw [ha_eq, hb_eq, ← mul_add]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hab_pos.le ρ) hsum_div
    calc (a ^ ρ + b ^ ρ) ^ (1 / ρ)
        ≤ (s ^ ρ) ^ (1 / ρ) :=
          Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg ha ρ) (Real.rpow_nonneg hb ρ))
            hsum_pow (by positivity)
      _ = s := by
          rw [← Real.rpow_mul hab_pos.le, mul_one_div_cancel hρ_pos.ne', Real.rpow_one]

/-- Product coupling with a fixed noise law preserves membership in the `ρ`-Wasserstein ambiguity
ball of radius `θ`. -/
theorem jointMeasure_mem_ambiguityBall_left {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {ρ : ℝ} {X : Set E} {WSet : Set W}
    {μX νX : Measure E} {θ : ℝ} (hμX : μX ∈ ambiguityBall ρ X νX θ)
    {μW : Measure W} (hμW : IsFiniteMomentProb ρ WSet μW)
    [Fact (1 ≤ ENNReal.ofReal ρ)] :
    jointMeasure ρ μX μW ∈
      ambiguityBall ρ (jointStateNoiseSet ρ X WSet) (jointMeasure ρ νX μW) θ := by
  rw [mem_ambiguityBall_iff] at hμX ⊢
  rcases hμX with ⟨hμXP, hμXX, hW⟩
  let _ : IsProbabilityMeasure μX := hμXP
  let _ : IsProbabilityMeasure νX :=
    isProbabilityMeasure_of_wassersteinEDist_lt_top (hW.trans_lt ENNReal.ofReal_lt_top)
  let _ : IsProbabilityMeasure μW := hμW.isProbabilityMeasure
  refine ⟨isProbabilityMeasure_jointMeasure ρ μX μW,
    jointMeasure_compl_eq_zero ρ hμXX hμW.compl_eq_zero, ?_⟩
  rw [jointMeasure_def, jointMeasure_def, MeasurableEquiv.coe_toLp]
  rw [TauCeti.wassersteinEDist_map_toLp_prod_right ENNReal.ofReal_ne_top
    measurable_edist measurable_edist]
  exact hW

/-- Product coupling of two laws in ambiguity balls of radii `θ₀` and `θW` lies in the joint
ambiguity ball of radius `θ₀ + θW`. -/
theorem jointMeasure_mem_ambiguityBall_add {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)] {X : Set E} {WSet : Set W}
    {μX νX : Measure E} {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (hμX : μX ∈ ambiguityBall ρ X νX θ₀)
    {μW νW : Measure W} {θW : ℝ} (hθW : 0 ≤ θW) (hμW : μW ∈ ambiguityBall ρ WSet νW θW) :
    jointMeasure ρ μX μW ∈
      ambiguityBall ρ (jointStateNoiseSet ρ X WSet) (jointMeasure ρ νX νW) (θ₀ + θW) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rw [mem_ambiguityBall_iff] at hμX hμW ⊢
  rcases hμX with ⟨hμXP, hμXX, hWX⟩
  rcases hμW with ⟨hμWP, hμWW, hWW⟩
  let _ : IsProbabilityMeasure μX := hμXP
  let _ : IsProbabilityMeasure νX :=
    isProbabilityMeasure_of_wassersteinEDist_lt_top (hWX.trans_lt ENNReal.ofReal_lt_top)
  let _ : IsProbabilityMeasure μW := hμWP
  let _ : IsProbabilityMeasure νW :=
    isProbabilityMeasure_of_wassersteinEDist_lt_top (hWW.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨isProbabilityMeasure_jointMeasure ρ μX μW,
    jointMeasure_compl_eq_zero ρ hμXX hμWW, ?_⟩
  rw [jointMeasure_def, jointMeasure_def, MeasurableEquiv.coe_toLp,
    TauCeti.wassersteinEDist_map_toLp_prod ENNReal.ofReal_ne_top
      measurable_edist measurable_edist,
    ENNReal.toReal_ofReal hρ_pos.le]
  calc (TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μX νX ^ ρ +
          TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μW νW ^ ρ) ^ (1 / ρ)
      ≤ (ENNReal.ofReal θ₀ ^ ρ + ENNReal.ofReal θW ^ ρ) ^ (1 / ρ) := by
        refine ENNReal.rpow_le_rpow (add_le_add
          (ENNReal.rpow_le_rpow hWX hρ_pos.le)
          (ENNReal.rpow_le_rpow hWW hρ_pos.le)) (by positivity)
    _ = ENNReal.ofReal ((θ₀ ^ ρ + θW ^ ρ) ^ (1 / ρ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hθ₀ hρ_pos.le,
          ENNReal.ofReal_rpow_of_nonneg hθW hρ_pos.le,
          ← ENNReal.ofReal_add (Real.rpow_nonneg hθ₀ ρ) (Real.rpow_nonneg hθW ρ),
          ENNReal.ofReal_rpow_of_nonneg
            (add_nonneg (Real.rpow_nonneg hθ₀ ρ) (Real.rpow_nonneg hθW ρ)) (by positivity)]
    _ ≤ ENNReal.ofReal (θ₀ + θW) :=
        ENNReal.ofReal_le_ofReal (rpow_add_rpow_one_div_le hθ₀ hθW hρ)

end JointSpace

/-! ### 2. Discrete Approximation Scheme for Stochastic Dynamical Systems (Figure 4) -/

section ApproximationScheme

/-- True state distribution $\mathbb{P}_{x_t}$ of the discrete-time stochastic system
$x_{t+1} = f(x_t, \omega_t)$ with initial distribution `μ₀` and i.i.d. noise `μW`. -/
def actualStateDist {E W : Type*} [MeasurableSpace E] [MeasurableSpace W] (ρ : ℝ)
    (μ₀ : Measure E) (μW : Measure W) (f : WithLp (ENNReal.ofReal ρ) (E × W) → E) :
    ℕ → Measure E
  | 0 => μ₀
  | t + 1 => (jointMeasure ρ (actualStateDist ρ μ₀ μW f t) μW).map f

@[simp]
theorem actualStateDist_zero {E W : Type*} [MeasurableSpace E] [MeasurableSpace W] (ρ : ℝ)
    (μ₀ : Measure E) (μW : Measure W) (f : WithLp (ENNReal.ofReal ρ) (E × W) → E) :
    actualStateDist ρ μ₀ μW f 0 = μ₀ :=
  rfl

@[simp]
theorem actualStateDist_succ {E W : Type*} [MeasurableSpace E] [MeasurableSpace W] (ρ : ℝ)
    (μ₀ : Measure E) (μW : Measure W) (f : WithLp (ENNReal.ofReal ρ) (E × W) → E) (t : ℕ) :
    actualStateDist ρ μ₀ μW f (t + 1) =
      (jointMeasure ρ (actualStateDist ρ μ₀ μW f t) μW).map f :=
  rfl

/-- Approximate discrete state distribution $\hat{\mathbb{P}}_{x_t}$ obtained by quantizing the
joint state-noise distribution at each time step `t` with partition `R t` and centers `c t`. -/
def approxStateDist {E W : Type*} [AddCommGroup E] [AddCommGroup W] [MeasurableSpace E]
    [MeasurableSpace W] (ρ : ℝ) (μ₀ : Measure E) (μW : Measure W)
    (f : WithLp (ENNReal.ofReal ρ) (E × W) → E) (N : ℕ → ℕ)
    (R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W)))
    (c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W)) : ℕ → Measure E
  | 0 => μ₀
  | t + 1 =>
    (quantizedDist (jointMeasure ρ (approxStateDist ρ μ₀ μW f N R c t) μW) (R t) (c t)).map f

@[simp]
theorem approxStateDist_zero {E W : Type*} [AddCommGroup E] [AddCommGroup W] [MeasurableSpace E]
    [MeasurableSpace W] (ρ : ℝ) (μ₀ : Measure E) (μW : Measure W)
    (f : WithLp (ENNReal.ofReal ρ) (E × W) → E) (N : ℕ → ℕ)
    (R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W)))
    (c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W)) :
    approxStateDist ρ μ₀ μW f N R c 0 = μ₀ :=
  rfl

@[simp]
theorem approxStateDist_succ {E W : Type*} [AddCommGroup E] [AddCommGroup W] [MeasurableSpace E]
    [MeasurableSpace W] (ρ : ℝ) (μ₀ : Measure E) (μW : Measure W)
    (f : WithLp (ENNReal.ofReal ρ) (E × W) → E) (N : ℕ → ℕ)
    (R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W)))
    (c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W)) (t : ℕ) :
    approxStateDist ρ μ₀ μW f N R c (t + 1) =
      (quantizedDist (jointMeasure ρ (approxStateDist ρ μ₀ μW f N R c t) μW) (R t) (c t)).map f :=
  rfl

/-- Approximate state-noise joint distribution $\hat{\mathbb{P}}_t = \hat{\mathbb{P}}_{x_t} \times
\mathbb{P}_\omega$ at time `t`. -/
def approxJointDist {E W : Type*} [AddCommGroup E] [AddCommGroup W] [MeasurableSpace E]
    [MeasurableSpace W] (ρ : ℝ) (μ₀ : Measure E) (μW : Measure W)
    (f : WithLp (ENNReal.ofReal ρ) (E × W) → E) (N : ℕ → ℕ)
    (R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W)))
    (c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W)) (t : ℕ) :
    Measure (WithLp (ENNReal.ofReal ρ) (E × W)) :=
  jointMeasure ρ (approxStateDist ρ μ₀ μW f N R c t) μW

/-- Definitional equation for `approxJointDist`. -/
theorem approxJointDist_def {E W : Type*} [AddCommGroup E] [AddCommGroup W] [MeasurableSpace E]
    [MeasurableSpace W] (ρ : ℝ) (μ₀ : Measure E) (μW : Measure W)
    (f : WithLp (ENNReal.ofReal ρ) (E × W) → E) (N : ℕ → ℕ)
    (R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W)))
    (c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W)) (t : ℕ) :
    approxJointDist ρ μ₀ μW f N R c t =
      jointMeasure ρ (approxStateDist ρ μ₀ μW f N R c t) μW :=
  rfl

@[simp]
theorem approxJointDist_zero {E W : Type*} [AddCommGroup E] [AddCommGroup W] [MeasurableSpace E]
    [MeasurableSpace W] (ρ : ℝ) (μ₀ : Measure E) (μW : Measure W)
    (f : WithLp (ENNReal.ofReal ρ) (E × W) → E) (N : ℕ → ℕ)
    (R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W)))
    (c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W)) :
    approxJointDist ρ μ₀ μW f N R c 0 = jointMeasure ρ μ₀ μW :=
  rfl

private lemma measurableSet_left_of_partition_jointStateNoiseSet {E W : Type*}
    [MeasurableSpace E] [NormedAddCommGroup W] [MeasurableSpace W]
    {ρ : ℝ} {X : Set E} {WSet : Set W} {μW : Measure W}
    (hμW : IsFiniteMomentProb ρ WSet μW) {M : ℕ}
    {R0 : Fin M → Set (WithLp (ENNReal.ofReal ρ) (E × W))}
    (hR0 : IsMeasurablePartitionOf (jointStateNoiseSet ρ X WSet) R0) :
    MeasurableSet X := by
  have hY : MeasurableSet (jointStateNoiseSet ρ X WSet) := by
    rw [← hR0.1.2.1]
    exact MeasurableSet.iUnion hR0.2
  have hW_ne : WSet.Nonempty := by
    by_contra hW_empty
    rw [not_nonempty_iff_eq_empty] at hW_empty
    have h1 : μW univ = 0 := by simpa [hW_empty] using hμW.compl_eq_zero
    exact one_ne_zero (hμW.isProbabilityMeasure.measure_univ.symm.trans h1)
  obtain ⟨w₀, hw₀⟩ := hW_ne
  let φ : E → WithLp (ENNReal.ofReal ρ) (E × W) := fun x ↦ WithLp.toLp (ENNReal.ofReal ρ) (x, w₀)
  have hφ : Measurable φ :=
    (WithLp.measurable_toLp (ENNReal.ofReal ρ) (E × W)).comp
      (measurable_id.prodMk measurable_const)
  have hpre : φ ⁻¹' jointStateNoiseSet ρ X WSet = X := by
    ext x
    simp [φ, hw₀]
  rw [← hpre]
  exact hY.preimage hφ

private lemma hasGlobalNormLinearization_to_local {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {ρ : ℝ} {Y : Set E} {f : E → F} {N : ℕ} {R : Fin N → Set E}
    (hR : IsPartitionOf Y R) {c : Fin N → E} {α β : Fin N → ℝ}
    (hlin : HasGlobalNormLinearization ρ Y f c α β) :
    HasLocalNormLinearization ρ R f c α β :=
  ⟨hlin.1, hlin.2.1, fun k x hx ↦ hlin.2.2 k x (hR.1 k hx)⟩

private lemma rpow_add_le_two_rpow_mul' {a b ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 ≤ ρ) :
    (a + b) ^ ρ ≤ (2 : ℝ) ^ ρ * (a ^ ρ + b ^ ρ) := by
  have hm : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ ρ ≤ (2 * max a b) ^ ρ := Real.rpow_le_rpow (add_nonneg ha hb) hm hρ
  rw [Real.mul_rpow (by positivity) (le_trans ha (le_max_left a b))] at h1
  have h2 : max a b ^ ρ ≤ a ^ ρ + b ^ ρ := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (Real.rpow_nonneg ha ρ)
    · rw [max_eq_left hab]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hb ρ)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two ρ))

private lemma isFiniteMomentProb_map_of_localNormLinearization {Z E : Type*}
    [NormedAddCommGroup Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {Y : Set Z} {X : Set E} (hX : MeasurableSet X)
    {f : Z → E} (hf : Measurable f) (hfX : ∀ z ∈ Y, f z ∈ X)
    {ν : Measure Z} (hν : IsFiniteMomentProb ρ Y ν) {M : ℕ} {R : Fin M → Set Z}
    (hR : IsMeasurablePartitionOf Y R) {c : Fin M → Z} {α β : Fin M → ℝ}
    (hloc : HasLocalNormLinearization ρ R f c α β) :
    IsFiniteMomentProb ρ X (ν.map f) := by
  let _ : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let _ : IsFiniteMeasure ν := inferInstance
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hp0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ_pos).ne'
  have hp_top : ENNReal.ofReal ρ ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_, ?_⟩
  · rw [Measure.map_apply hf hX.compl]
    have hsub : f ⁻¹' Xᶜ ⊆ Yᶜ := fun z hz hzy ↦ hz (hfX z hzy)
    exact measure_mono_null hsub hν.compl_eq_zero
  · rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp_top (0 : E) (ν.map f),
      ENNReal.toReal_ofReal hρ_pos.le]
    have hmeas_ed : Measurable fun y : E ↦ edist (0 : E) y ^ ρ :=
      (measurable_const.edist measurable_id).pow_const ρ
    rw [lintegral_map hmeas_ed hf, ← lt_top_iff_ne_top]
    let g : Z → ℝ≥0∞ := fun z ↦ edist (0 : E) (f z) ^ ρ
    have huniv : (univ : Set Z) ⊆ Yᶜ ∪ ⋃ k : Fin M, R k := fun z _ ↦ by
      by_cases hz : z ∈ Y
      · exact Or.inr (hR.1.2.1.symm ▸ hz)
      · exact Or.inl hz
    have hsplit1 : ∫⁻ z : Z, g z ∂ν ≤
        ∫⁻ z in Yᶜ, g z ∂ν + ∫⁻ z in ⋃ k : Fin M, R k, g z ∂ν := by
      rw [← setLIntegral_univ]
      exact (lintegral_mono_set huniv).trans (lintegral_union_le _ _ _)
    have hcompl0 : ∫⁻ z in Yᶜ, g z ∂ν = 0 := by
      rw [Measure.restrict_eq_zero.2 hν.compl_eq_zero, lintegral_zero_measure]
    have hsplit2 : ∫⁻ z in ⋃ k : Fin M, R k, g z ∂ν ≤
        ∑ k : Fin M, ∫⁻ z in R k, g z ∂ν := by
      have hsub : ∀ s : Finset (Fin M),
          ∫⁻ z in ⋃ k ∈ s, R k, g z ∂ν ≤ ∑ k ∈ s, ∫⁻ z in R k, g z ∂ν := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert k s hk ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
          exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
      simpa using hsub Finset.univ
    have hcell_lt : ∀ k : Fin M, ∫⁻ z in R k, g z ∂ν < ⊤ := by
      intro k
      have hmom_ck :=
        (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp_top (c k) ν).1
          hν.hasFiniteMoment
      let A1 : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ρ * α k)
      let A2 : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ρ * (β k + ‖f (c k)‖ ^ ρ))
      have hpt : ∀ z ∈ R k, g z ≤ A1 * edist (c k) z ^ ρ + A2 := by
        intro z hz
        have htri : ‖f z‖ ≤ ‖f z - f (c k)‖ + ‖f (c k)‖ := by
          calc ‖f z‖ = ‖(f z - f (c k)) + f (c k)‖ := by rw [sub_add_cancel]
            _ ≤ ‖f z - f (c k)‖ + ‖f (c k)‖ := norm_add_le _ _
        have hrpow1 : ‖f z‖ ^ ρ ≤ (2 : ℝ) ^ ρ * (‖f z - f (c k)‖ ^ ρ + ‖f (c k)‖ ^ ρ) :=
          (Real.rpow_le_rpow (norm_nonneg _) htri hρ_pos.le).trans
            (rpow_add_le_two_rpow_mul' (norm_nonneg _) (norm_nonneg _) hρ_pos.le)
        have hrpow2 : ‖f z‖ ^ ρ ≤
            (2 : ℝ) ^ ρ * α k * ‖z - c k‖ ^ ρ +
              (2 : ℝ) ^ ρ * (β k + ‖f (c k)‖ ^ ρ) := by
          have hlin_k := hloc.2.2 k z hz
          have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ ρ := Real.rpow_nonneg zero_le_two ρ
          calc ‖f z‖ ^ ρ
              ≤ (2 : ℝ) ^ ρ * (‖f z - f (c k)‖ ^ ρ + ‖f (c k)‖ ^ ρ) := hrpow1
            _ ≤ (2 : ℝ) ^ ρ * ((α k * ‖z - c k‖ ^ ρ + β k) + ‖f (c k)‖ ^ ρ) :=
                mul_le_mul_of_nonneg_left (add_le_add hlin_k le_rfl) h2nn
            _ = (2 : ℝ) ^ ρ * α k * ‖z - c k‖ ^ ρ +
                  (2 : ℝ) ^ ρ * (β k + ‖f (c k)‖ ^ ρ) := by ring
        have hgz : g z = ENNReal.ofReal (‖f z‖ ^ ρ) := by
          dsimp only [g]
          rw [edist_dist, dist_zero_left,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le]
        have hedz : ENNReal.ofReal ((2 : ℝ) ^ ρ * α k * ‖z - c k‖ ^ ρ) =
            A1 * edist (c k) z ^ ρ := by
          rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg zero_le_two ρ) (hloc.1 k)),
            edist_dist, dist_comm, dist_eq_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le]
        rw [hgz, ← hedz, ← ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two ρ) (hloc.1 k))
            (Real.rpow_nonneg (norm_nonneg _) ρ))
          (mul_nonneg (Real.rpow_nonneg zero_le_two ρ)
            (add_nonneg (hloc.2.1 k) (Real.rpow_nonneg (norm_nonneg _) ρ)))]
        exact ENNReal.ofReal_le_ofReal hrpow2
      have hmeas_rhs : Measurable fun z : Z ↦ A1 * edist (c k) z ^ ρ + A2 :=
        ((measurable_const.edist measurable_id).pow_const ρ).const_mul A1 |>.add
          measurable_const
      have hmono := setLIntegral_mono_ae hmeas_rhs.aemeasurable (ae_of_all ν fun z hz ↦ hpt z hz)
      have hmeas_edk : Measurable fun z : Z ↦ edist (c k) z ^ ρ :=
        (measurable_const.edist measurable_id).pow_const ρ
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeas_edk,
        lintegral_const, Measure.restrict_apply_univ] at hmono
      refine hmono.trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((lintegral_mono_set (subset_univ _)).trans_lt
            (by rw [setLIntegral_univ]
                simpa only [ENNReal.toReal_ofReal hρ_pos.le] using hmom_ck.lt_top))
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν (R k))
    rw [hcompl0, zero_add] at hsplit1
    exact (hsplit1.trans hsplit2).trans_lt (ENNReal.sum_lt_top.2 fun k _ ↦ hcell_lt k)

/-- Every true state distribution `actualStateDist ρ μ₀ μW f t` is a probability measure
concentrated on `X` with finite `ρ`-th moment under local and global norm-linearization bounds on
`f`. -/
theorem isFiniteMomentProb_actualStateDist {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)] {X : Set E} {WSet : Set W}
    {μ₀ : Measure E} (hμ₀ : IsFiniteMomentProb ρ X μ₀)
    {μW : Measure W} (hμW : IsFiniteMomentProb ρ WSet μW)
    {f : WithLp (ENNReal.ofReal ρ) (E × W) → E} (hf : Measurable f)
    (hfX : ∀ z ∈ jointStateNoiseSet ρ X WSet, f z ∈ X)
    {N : ℕ → ℕ} {R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W))}
    (hR : ∀ t, IsMeasurablePartitionOf (jointStateNoiseSet ρ X WSet) (R t))
    {c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W)} {α β : ∀ t, Fin (N t) → ℝ}
    (hlin0 : HasLocalNormLinearization ρ (R 0) f (c 0) (α 0) (β 0))
    (hlin : ∀ t ≥ 1,
      HasGlobalNormLinearization ρ (jointStateNoiseSet ρ X WSet) f (c t) (α t) (β t)) :
    ∀ t : ℕ, IsFiniteMomentProb ρ X (actualStateDist ρ μ₀ μW f t) := by
  have hX : MeasurableSet X := measurableSet_left_of_partition_jointStateNoiseSet hμW (hR 0)
  intro t
  induction t with
  | zero => exact hμ₀
  | succ t ih =>
    rw [actualStateDist_succ]
    have hjoint := isFiniteMomentProb_jointMeasure ih hμW
    have hloc : HasLocalNormLinearization ρ (R t) f (c t) (α t) (β t) := by
      rcases t with _ | s
      · exact hlin0
      · exact hasGlobalNormLinearization_to_local (hR (s + 1)).1 (hlin (s + 1) (by omega))
    exact isFiniteMomentProb_map_of_localNormLinearization hρ hX hf hfX hjoint (hR t) hloc

/-- Every approximate discrete state distribution `approxStateDist ρ μ₀ μW f N R c t` is a
probability measure concentrated on `X` with finite `ρ`-th moment. -/
theorem isFiniteMomentProb_approxStateDist {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {ρ : ℝ} {X : Set E} {WSet : Set W}
    {μ₀ : Measure E} (hμ₀ : IsFiniteMomentProb ρ X μ₀)
    {μW : Measure W} (hμW : IsFiniteMomentProb ρ WSet μW)
    [Fact (1 ≤ ENNReal.ofReal ρ)]
    {f : WithLp (ENNReal.ofReal ρ) (E × W) → E} (hf : Measurable f)
    (hfX : ∀ z ∈ jointStateNoiseSet ρ X WSet, f z ∈ X)
    {N : ℕ → ℕ} {R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W))}
    (hR : ∀ t, IsMeasurablePartitionOf (jointStateNoiseSet ρ X WSet) (R t))
    {c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W)}
    (hc : ∀ t, ∀ k, c t k ∈ jointStateNoiseSet ρ X WSet) :
    ∀ t : ℕ, IsFiniteMomentProb ρ X (approxStateDist ρ μ₀ μW f N R c t) := by
  classical
  let Z := WithLp (ENNReal.ofReal ρ) (E × W)
  let _ : MeasurableAdd₂ Z := ⟨continuous_add.measurable⟩
  have hX : MeasurableSet X := measurableSet_left_of_partition_jointStateNoiseSet hμW (hR 0)
  intro t
  induction t with
  | zero => exact hμ₀
  | succ t ih =>
    rw [approxStateDist_succ]
    have hjoint := isFiniteMomentProb_jointMeasure ih hμW
    let ν := jointMeasure ρ (approxStateDist ρ μ₀ μW f N R c t) μW
    have hν_prob : IsProbabilityMeasure ν := hjoint.isProbabilityMeasure
    have hq_prob : IsProbabilityMeasure (quantizedDist ν (R t) (c t)) :=
      isProbabilityMeasure_quantizedDist (hR t).2 (c t) ν
    have hmap_prob : IsProbabilityMeasure ((quantizedDist ν (R t) (c t)).map f) :=
      ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
    refine ⟨hmap_prob, ?_, ?_⟩
    · rw [Measure.map_apply hf hX.compl]
      have hsub : f ⁻¹' Xᶜ ⊆ (jointStateNoiseSet ρ X WSet)ᶜ := fun z hz hzy ↦ hz (hfX z hzy)
      exact measure_mono_null hsub
        (quantizedDist_compl_eq_zero (hR t) (hc t) hjoint.compl_eq_zero)
    · let S : Finset E := Finset.univ.image fun k : Fin (N t) ↦ f (c t k)
      have hae : ∀ᵐ y : E ∂((quantizedDist ν (R t) (c t)).map f), y ∈ S := by
        have hSc : MeasurableSet {a : E | a ∉ S} := S.measurableSet.compl
        rw [ae_iff, Measure.map_apply hf hSc,
          quantizedDist_eq_sum_dirac (hR t) (c t) hjoint.compl_eq_zero]
        simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hmem : f (c t k) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ k)
        have hnot : c t k ∉ f ⁻¹' {a : E | a ∉ S} := fun h ↦ h hmem
        rw [Measure.dirac_apply' _ (hSc.preimage hf), indicator_of_notMem hnot, mul_zero]
      exact TauCeti.hasFiniteMoment_of_ae_mem_finset (s := S) (0 : E) hae

/-- Every true state distribution `actualStateDist ρ μ₀ μW f t` is a probability measure
concentrated on `X` with finite `ρ`-th moment when `f` is `L_f`-Lipschitz on
`jointStateNoiseSet ρ X WSet`. -/
theorem isFiniteMomentProb_actualStateDist_of_lipschitz {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)] {X : Set E} (hX : MeasurableSet X)
    {WSet : Set W} {μ₀ : Measure E} (hμ₀ : IsFiniteMomentProb ρ X μ₀)
    {μW : Measure W} (hμW : IsFiniteMomentProb ρ WSet μW)
    {f : WithLp (ENNReal.ofReal ρ) (E × W) → E} (hf : Measurable f)
    (hfX : ∀ z ∈ jointStateNoiseSet ρ X WSet, f z ∈ X)
    {L_f : ℝ} (hL0 : 0 ≤ L_f)
    (hfLip : ∀ z₁ ∈ jointStateNoiseSet ρ X WSet, ∀ z₂ ∈ jointStateNoiseSet ρ X WSet,
      ‖f z₁ - f z₂‖ ≤ L_f * ‖z₁ - z₂‖) :
    ∀ t : ℕ, IsFiniteMomentProb ρ X (actualStateDist ρ μ₀ μW f t) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hp0 : ENNReal.ofReal ρ ≠ 0 := (ENNReal.ofReal_pos.2 hρ_pos).ne'
  have hp_top : ENNReal.ofReal ρ ≠ ∞ := ENNReal.ofReal_ne_top
  let Z := WithLp (ENNReal.ofReal ρ) (E × W)
  let Y : Set Z := jointStateNoiseSet ρ X WSet
  intro t
  induction t with
  | zero => exact hμ₀
  | succ t ih =>
    rw [actualStateDist_succ]
    have hjoint := isFiniteMomentProb_jointMeasure ih hμW
    let ν := jointMeasure ρ (actualStateDist ρ μ₀ μW f t) μW
    let _ : IsProbabilityMeasure ν := hjoint.isProbabilityMeasure
    let _ : IsFiniteMeasure ν := inferInstance
    refine ⟨⟨by
        rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_, ?_⟩
    · rw [Measure.map_apply hf hX.compl]
      have hsub : f ⁻¹' Xᶜ ⊆ Yᶜ := fun z hz hzy ↦ hz (hfX z hzy)
      exact measure_mono_null hsub hjoint.compl_eq_zero
    · have hY_ne : Y.Nonempty := by
        by_contra hY_empty
        rw [not_nonempty_iff_eq_empty] at hY_empty
        have h1 : ν univ = 0 := by simpa [Y, hY_empty] using hjoint.compl_eq_zero
        exact one_ne_zero (hjoint.isProbabilityMeasure.measure_univ.symm.trans h1)
      obtain ⟨z₀, hz₀⟩ := hY_ne
      rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp_top (0 : E) (ν.map f),
        ENNReal.toReal_ofReal hρ_pos.le]
      have hmeas_ed : Measurable fun y : E ↦ edist (0 : E) y ^ ρ :=
        (measurable_const.edist measurable_id).pow_const ρ
      rw [lintegral_map hmeas_ed hf, ← lt_top_iff_ne_top]
      let g : Z → ℝ≥0∞ := fun z ↦ edist (0 : E) (f z) ^ ρ
      have hmom_z₀ :=
        (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp_top z₀ ν).1
          hjoint.hasFiniteMoment
      let A1 : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ρ * L_f ^ ρ)
      let A2 : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ρ * ‖f z₀‖ ^ ρ)
      have hpt : ∀ z ∈ Y, g z ≤ A1 * edist z₀ z ^ ρ + A2 := by
        intro z hz
        have htri : ‖f z‖ ≤ ‖f z - f z₀‖ + ‖f z₀‖ := by
          calc ‖f z‖ = ‖(f z - f z₀) + f z₀‖ := by rw [sub_add_cancel]
            _ ≤ ‖f z - f z₀‖ + ‖f z₀‖ := norm_add_le _ _
        have hrpow1 : ‖f z‖ ^ ρ ≤ (2 : ℝ) ^ ρ * (‖f z - f z₀‖ ^ ρ + ‖f z₀‖ ^ ρ) :=
          (Real.rpow_le_rpow (norm_nonneg _) htri hρ_pos.le).trans
            (rpow_add_le_two_rpow_mul' (norm_nonneg _) (norm_nonneg _) hρ_pos.le)
        have hlip_rpow : ‖f z - f z₀‖ ^ ρ ≤ L_f ^ ρ * ‖z - z₀‖ ^ ρ := by
          rw [← Real.mul_rpow hL0 (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hfLip z hz z₀ hz₀) hρ_pos.le
        have hrpow2 : ‖f z‖ ^ ρ ≤
            (2 : ℝ) ^ ρ * L_f ^ ρ * ‖z - z₀‖ ^ ρ + (2 : ℝ) ^ ρ * ‖f z₀‖ ^ ρ := by
          have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ ρ := Real.rpow_nonneg zero_le_two ρ
          calc ‖f z‖ ^ ρ
              ≤ (2 : ℝ) ^ ρ * (‖f z - f z₀‖ ^ ρ + ‖f z₀‖ ^ ρ) := hrpow1
            _ ≤ (2 : ℝ) ^ ρ * (L_f ^ ρ * ‖z - z₀‖ ^ ρ + ‖f z₀‖ ^ ρ) :=
                mul_le_mul_of_nonneg_left (add_le_add hlip_rpow le_rfl) h2nn
            _ = (2 : ℝ) ^ ρ * L_f ^ ρ * ‖z - z₀‖ ^ ρ + (2 : ℝ) ^ ρ * ‖f z₀‖ ^ ρ := by ring
        have hgz : g z = ENNReal.ofReal (‖f z‖ ^ ρ) := by
          dsimp only [g]
          rw [edist_dist, dist_zero_left,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le]
        have hedz : ENNReal.ofReal ((2 : ℝ) ^ ρ * L_f ^ ρ * ‖z - z₀‖ ^ ρ) =
            A1 * edist z₀ z ^ ρ := by
          rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg zero_le_two ρ)
            (Real.rpow_nonneg hL0 ρ)), edist_dist, dist_comm, dist_eq_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hρ_pos.le]
        rw [hgz, ← hedz, ← ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two ρ) (Real.rpow_nonneg hL0 ρ))
            (Real.rpow_nonneg (norm_nonneg _) ρ))
          (mul_nonneg (Real.rpow_nonneg zero_le_two ρ) (Real.rpow_nonneg (norm_nonneg _) ρ))]
        exact ENNReal.ofReal_le_ofReal hrpow2
      have hae_ind : g =ᵐ[ν] Y.indicator g := by
        dsimp only [EventuallyEq]
        rw [ae_iff]
        have hsub : {z : Z | g z ≠ Y.indicator g z} ⊆ Yᶜ :=
          fun z hz hzy ↦ hz (indicator_of_mem hzy g).symm
        exact measure_mono_null hsub hjoint.compl_eq_zero
      have hle_all : ∀ z : Z, Y.indicator g z ≤ A1 * edist z₀ z ^ ρ + A2 := fun z ↦ by
        by_cases hz : z ∈ Y
        · rw [indicator_of_mem hz]
          exact hpt z hz
        · rw [indicator_of_notMem hz]
          exact bot_le
      have hmeas_ed0 : Measurable fun z : Z ↦ edist z₀ z ^ ρ :=
        (measurable_const.edist measurable_id).pow_const ρ
      have hmono : ∫⁻ z : Z, g z ∂ν ≤
          A1 * (∫⁻ z : Z, edist z₀ z ^ ρ ∂ν) + A2 * ν univ := by
        calc ∫⁻ z : Z, g z ∂ν
            = ∫⁻ z : Z, Y.indicator g z ∂ν := lintegral_congr_ae hae_ind
          _ ≤ ∫⁻ z : Z, A1 * edist z₀ z ^ ρ + A2 ∂ν := lintegral_mono hle_all
          _ = A1 * (∫⁻ z : Z, edist z₀ z ^ ρ ∂ν) + A2 * ν univ := by
              rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeas_ed0,
                lintegral_const]
      refine hmono.trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (by simpa only [ENNReal.toReal_ofReal hρ_pos.le] using hmom_z₀.lt_top)
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν univ)

end ApproximationScheme

/-! ### 3. Approximation Error Dynamics and Contractive Fixed-Point Bounds -/

section ErrorDynamics

private lemma standardBorelSpace_of_measurableEquiv {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) : StandardBorelSpace β := by
  obtain ⟨τ, hB, hP⟩ := ‹StandardBorelSpace α›.polish
  let τβ : TopologicalSpace β := TopologicalSpace.induced e.symm τ
  have hclosed : @IsClosedEmbedding β α τβ τ e.symm :=
    { toIsInducing := ⟨rfl⟩
      injective := e.symm.injective
      isClosed_range := by
        rw [e.symm.surjective.range_eq]
        exact @isClosed_univ α τ }
  have hPolish : @PolishSpace β τβ :=
    let _ := τ
    let _ := τβ
    let _ := hP
    hclosed.polishSpace
  have hBorel : @BorelSpace β τβ _ := by
    refine @BorelSpace.mk β τβ _ (le_antisymm ?_ ?_)
    · intro s hs
      rw [@borel_comap β α e.symm τ, ← @BorelSpace.measurable_eq α τ _ hB]
      refine ⟨e ⁻¹' s, e.measurable hs, ?_⟩
      ext x
      simp
    · rw [@borel_comap β α e.symm τ, ← @BorelSpace.measurable_eq α τ _ hB]
      exact e.measurable_invFun.comap_le
  exact ⟨⟨τβ, hBorel, hPolish⟩⟩

private lemma withLp_prod_norm_nonneg {E W : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup W] (p : ℝ≥0∞) (z : WithLp p (E × W)) : 0 ≤ ‖z‖ := by
  rcases p.trichotomy with rfl | rfl | hp
  · rw [WithLp.prod_norm_eq_card]
    split_ifs <;> norm_num
  · rw [WithLp.prod_norm_eq_sup]
    exact le_sup_of_le_left (norm_nonneg _)
  · rw [WithLp.prod_norm_eq_add hp]
    exact Real.rpow_nonneg
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- Iterative approximation error sequence $(\theta_t)_{t \ge 0}$:
$\theta_0 = 0$, $\theta_1$ is given by the zero-ambiguity pushforward bound at $t = 0$, and
$\theta_{t+1} = \left(\alpha_{\max, t}(\theta_t + \epsilon)^\rho +
\sum_{k=1}^{N_t} \hat{\mathbb{P}}_t(\mathcal{R}_{t, k}) \beta_{t, k}\right)^{1/\rho}$
for $t \ge 1$. -/
def errorDynamicsSeq {E W : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup W] [MeasurableSpace W] (ρ : ℝ)
    (μ₀ : Measure E) (μW : Measure W) (f : WithLp (ENNReal.ofReal ρ) (E × W) → E)
    (N : ℕ → ℕ) (R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W)))
    (c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W))
    (α β : ∀ t, Fin (N t) → ℝ) (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 =>
    let Phat0 := approxJointDist ρ μ₀ μW f N R c 0
    (∑ k : Fin (N 0), α 0 k * (∫ z in R 0 k, ‖z - c 0 k‖ ^ ρ ∂Phat0) +
      ∑ k : Fin (N 0), (Phat0 (R 0 k)).toReal * β 0 k) ^ (1 / ρ)
  | t + 2 =>
    let s := t + 1
    let Phats := approxJointDist ρ μ₀ μW f N R c s
    let αMax := if h : 0 < N s then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (α s) else 0
    (αMax * (errorDynamicsSeq ρ μ₀ μW f N R c α β ε s + ε) ^ ρ +
      ∑ k : Fin (N s), (Phats (R s k)).toReal * β s k) ^ (1 / ρ)

@[simp]
theorem errorDynamicsSeq_zero {E W : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup W] [MeasurableSpace W] (ρ : ℝ)
    (μ₀ : Measure E) (μW : Measure W) (f : WithLp (ENNReal.ofReal ρ) (E × W) → E)
    (N : ℕ → ℕ) (R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W)))
    (c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W))
    (α β : ∀ t, Fin (N t) → ℝ) (ε : ℝ) :
    errorDynamicsSeq ρ μ₀ μW f N R c α β ε 0 = 0 :=
  rfl

@[simp]
theorem errorDynamicsSeq_one {E W : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup W] [MeasurableSpace W] (ρ : ℝ)
    (μ₀ : Measure E) (μW : Measure W) (f : WithLp (ENNReal.ofReal ρ) (E × W) → E)
    (N : ℕ → ℕ) (R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W)))
    (c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W))
    (α β : ∀ t, Fin (N t) → ℝ) (ε : ℝ) :
    errorDynamicsSeq ρ μ₀ μW f N R c α β ε 1 =
      (∑ k : Fin (N 0),
          α 0 k * (∫ z in R 0 k, ‖z - c 0 k‖ ^ ρ ∂approxJointDist ρ μ₀ μW f N R c 0) +
        ∑ k : Fin (N 0),
          (approxJointDist ρ μ₀ μW f N R c 0 (R 0 k)).toReal * β 0 k) ^ (1 / ρ) :=
  rfl

/-- Recurrence equation for `errorDynamicsSeq` at index `t + 2`. -/
theorem errorDynamicsSeq_succ_succ {E W : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup W] [MeasurableSpace W] (ρ : ℝ)
    (μ₀ : Measure E) (μW : Measure W) (f : WithLp (ENNReal.ofReal ρ) (E × W) → E)
    (N : ℕ → ℕ) (R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W)))
    (c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W))
    (α β : ∀ t, Fin (N t) → ℝ) (ε : ℝ) (t : ℕ) :
    errorDynamicsSeq ρ μ₀ μW f N R c α β ε (t + 2) =
      ((if h : 0 < N (t + 1) then
          Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (α (t + 1)) else 0) *
          (errorDynamicsSeq ρ μ₀ μW f N R c α β ε (t + 1) + ε) ^ ρ +
        ∑ k : Fin (N (t + 1)),
          (approxJointDist ρ μ₀ μW f N R c (t + 1) (R (t + 1) k)).toReal *
            β (t + 1) k) ^ (1 / ρ) :=
  rfl

/-- Nonnegativity of `errorDynamicsSeq` under nonnegative linearization coefficients and
quantization error threshold `0 ≤ ε`. -/
theorem errorDynamicsSeq_nonneg {E W : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedAddCommGroup W] [MeasurableSpace W] (ρ : ℝ)
    (μ₀ : Measure E) (μW : Measure W) (f : WithLp (ENNReal.ofReal ρ) (E × W) → E)
    (N : ℕ → ℕ) (R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W)))
    (c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W))
    {α β : ∀ t, Fin (N t) → ℝ} (hα : ∀ t k, 0 ≤ α t k) (hβ : ∀ t k, 0 ≤ β t k)
    {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) :
    0 ≤ errorDynamicsSeq ρ μ₀ μW f N R c α β ε t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases t with _ | s
    · rw [errorDynamicsSeq_one]
      refine Real.rpow_nonneg (add_nonneg
        (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hα 0 k) (integral_nonneg fun z ↦
            Real.rpow_nonneg (withLp_prod_norm_nonneg (ENNReal.ofReal ρ) (z - c 0 k)) ρ))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (hβ 0 k))) _
    · rw [errorDynamicsSeq_succ_succ]
      have hαMax : 0 ≤ if h : 0 < N (s + 1) then
          Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (α (s + 1)) else 0 := by
        split_ifs with h
        · exact le_trans (hα (s + 1) ⟨0, h⟩)
            (Finset.le_sup' (α (s + 1)) (Finset.mem_univ _))
        · exact le_rfl
      exact Real.rpow_nonneg (add_nonneg
        (mul_nonneg hαMax (Real.rpow_nonneg (add_nonneg ih hε) ρ))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (hβ (s + 1) k))) _

/-- Inductive `ρ`-Wasserstein error bound between the true state distribution `actualStateDist`
and the discrete approximation `approxStateDist` at every time step `t : ℕ`. -/
theorem dynamicalSystem_error_bound {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [StandardBorelSpace W]
    [SecondCountableTopology W]
    {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)] {X : Set E} {WSet : Set W}
    {μ₀ : Measure E} (hμ₀ : IsFiniteMomentProb ρ X μ₀)
    {μW : Measure W} (hμW : IsFiniteMomentProb ρ WSet μW)
    {f : WithLp (ENNReal.ofReal ρ) (E × W) → E} (hf : Measurable f)
    (hfX : ∀ z ∈ jointStateNoiseSet ρ X WSet, f z ∈ X)
    {N : ℕ → ℕ} {R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W))}
    (hR : ∀ t, IsMeasurablePartitionOf (jointStateNoiseSet ρ X WSet) (R t))
    {c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W)}
    (hc : ∀ t, ∀ k, c t k ∈ jointStateNoiseSet ρ X WSet)
    {α β : ∀ t, Fin (N t) → ℝ}
    (hlin0 : HasLocalNormLinearization ρ (R 0) f (c 0) (α 0) (β 0))
    (hlin : ∀ t ≥ 1,
      HasGlobalNormLinearization ρ (jointStateNoiseSet ρ X WSet) f (c t) (α t) (β t))
    {ε : ℝ}
    (hquant : ∀ t, quantizationError ρ (approxJointDist ρ μ₀ μW f N R c t) (R t) (c t) ≤ ε) :
    ∀ t : ℕ,
      wassersteinDist ρ (actualStateDist ρ μ₀ μW f t) (approxStateDist ρ μ₀ μW f N R c t) ≤
        errorDynamicsSeq ρ μ₀ μW f N R c α β ε t := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  let Z := WithLp (ENNReal.ofReal ρ) (E × W)
  let _ : StandardBorelSpace Z :=
    standardBorelSpace_of_measurableEquiv (MeasurableEquiv.toLp (ENNReal.ofReal ρ) (E × W))
  let _ : MeasurableAdd₂ Z := ⟨continuous_add.measurable⟩
  have hAct := isFiniteMomentProb_actualStateDist hρ hμ₀ hμW hf hfX hR hlin0 hlin
  have hApp := isFiniteMomentProb_approxStateDist hμ₀ hμW hf hfX hR hc
  have hα : ∀ t k, 0 ≤ α t k := by
    intro t k
    rcases t with _ | s
    · exact hlin0.1 k
    · exact (hlin (s + 1) (by omega)).1 k
  have hβ : ∀ t k, 0 ≤ β t k := by
    intro t k
    rcases t with _ | s
    · exact hlin0.2.1 k
    · exact (hlin (s + 1) (by omega)).2.1 k
  have hε_nn : 0 ≤ ε := (quantizationError_nonneg _ _ _ _).trans (hquant 0)
  intro t
  induction t with
  | zero =>
    rw [actualStateDist_zero, approxStateDist_zero, errorDynamicsSeq_zero, wassersteinDist_def,
      TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist, ENNReal.toReal_zero]
  | succ t ih =>
    rcases t with _ | s
    · rw [actualStateDist_succ, approxStateDist_succ, actualStateDist_zero, approxStateDist_zero,
        errorDynamicsSeq_one, approxJointDist_zero]
      exact zeroAmbiguity_pushforward_bound hρ hf
        (isFiniteMomentProb_jointMeasure hμ₀ hμW) (hR 0) (c 0) hlin0
    · let s' := s + 1
      let Phat := approxJointDist ρ μ₀ μW f N R c s'
      have hPhat : IsFiniteMomentProb ρ (jointStateNoiseSet ρ X WSet) Phat :=
        isFiniteMomentProb_jointMeasure (hApp s') hμW
      have hN : 0 < N s' := pos_of_isFiniteMomentProb_isPartitionOf hPhat (hR s').1
      let θ := errorDynamicsSeq ρ μ₀ μW f N R c α β ε s'
      have hθ : 0 ≤ θ := errorDynamicsSeq_nonneg ρ μ₀ μW f N R c hα hβ hε_nn s'
      have hmem_state : actualStateDist ρ μ₀ μW f s' ∈
          ambiguityBall ρ X (approxStateDist ρ μ₀ μW f N R c s') θ := by
        let _ : IsProbabilityMeasure (approxStateDist ρ μ₀ μW f N R c s') :=
          (hApp s').isProbabilityMeasure
        rw [mem_ambiguityBall_iff_real (hApp s').hasFiniteMoment hθ, wassersteinDist_comm]
        exact ⟨hAct s', ih⟩
      have hmem_joint : jointMeasure ρ (actualStateDist ρ μ₀ μW f s') μW ∈
          ambiguityBall ρ (jointStateNoiseSet ρ X WSet) Phat θ :=
        jointMeasure_mem_ambiguityBall_left hmem_state hμW
      have hlin_s := hlin s' (by omega)
      have hfin : worstCasePushforwardEDist ρ (jointStateNoiseSet ρ X WSet) f Phat
          (quantizedDist Phat (R s') (c s')) θ ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (ambiguityBall_pushforward_bound_edist hρ hf hPhat (hR s') (c s') hlin_s hθ)
      have hle_wc :
          wassersteinDist ρ (actualStateDist ρ μ₀ μW f (s' + 1))
            (approxStateDist ρ μ₀ μW f N R c (s' + 1)) ≤
          worstCasePushforwardDist ρ (jointStateNoiseSet ρ X WSet) f Phat
            (quantizedDist Phat (R s') (c s')) θ := by
        rw [actualStateDist_succ, approxStateDist_succ]
        exact wassersteinDist_map_le_worstCasePushforwardDist hfin hmem_joint
      have hwc_le := ambiguityBall_pushforward_bound hρ hf hPhat (hR s') (c s') hlin_s hθ
      dsimp only at hwc_le
      let αMax := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (α s')
      have hαMax_nn : 0 ≤ αMax :=
        le_trans (hlin_s.1 ⟨0, hN⟩) (Finset.le_sup' (α s') (Finset.mem_univ _))
      have hq_nn : 0 ≤ quantizationError ρ Phat (R s') (c s') :=
        quantizationError_nonneg _ _ _ _
      have hrpow_mono :
          (αMax * (θ + quantizationError ρ Phat (R s') (c s')) ^ ρ +
            ∑ k : Fin (N s'), (Phat (R s' k)).toReal * β s' k) ^ (1 / ρ) ≤
          (αMax * (θ + ε) ^ ρ +
            ∑ k : Fin (N s'), (Phat (R s' k)).toReal * β s' k) ^ (1 / ρ) := by
        refine Real.rpow_le_rpow (add_nonneg
          (mul_nonneg hαMax_nn (Real.rpow_nonneg (add_nonneg hθ hq_nn) ρ))
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (hlin_s.2.1 k)))
          (add_le_add (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (add_nonneg hθ hq_nn) (add_le_add le_rfl (hquant s')) hρ_pos.le)
            hαMax_nn) le_rfl) (by positivity)
      have hseq_eq :
          (αMax * (θ + ε) ^ ρ +
            ∑ k : Fin (N s'), (Phat (R s' k)).toReal * β s' k) ^ (1 / ρ) =
          errorDynamicsSeq ρ μ₀ μW f N R c α β ε (s + 2) := by
        rw [errorDynamicsSeq_succ_succ]
        have hdite : (if h : 0 < N s' then
            Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (α s') else 0) = αMax :=
          dite_eq_left hN
        change (αMax * (θ + ε) ^ ρ + _) ^ (1 / ρ) = _
        rw [hdite]
      exact (hle_wc.trans hwc_le).trans (hrpow_mono.trans_eq hseq_eq)

/-- Linear contraction recurrence $u_0 = 0$, $u_1 = \theta_1$, $u_{t+1} = L_f (u_t + \epsilon)$
for $t \ge 1$. -/
def contractionRecurrenceSeq (L_f θ₁ ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => θ₁
  | t + 2 => L_f * (contractionRecurrenceSeq L_f θ₁ ε (t + 1) + ε)

@[simp]
theorem contractionRecurrenceSeq_zero (L_f θ₁ ε : ℝ) :
    contractionRecurrenceSeq L_f θ₁ ε 0 = 0 :=
  rfl

@[simp]
theorem contractionRecurrenceSeq_one (L_f θ₁ ε : ℝ) :
    contractionRecurrenceSeq L_f θ₁ ε 1 = θ₁ :=
  rfl

/-- Recurrence equation for `contractionRecurrenceSeq` at index `t + 2`. -/
theorem contractionRecurrenceSeq_succ_succ (L_f θ₁ ε : ℝ) (t : ℕ) :
    contractionRecurrenceSeq L_f θ₁ ε (t + 2) =
      L_f * (contractionRecurrenceSeq L_f θ₁ ε (t + 1) + ε) :=
  rfl

/-- Closed-form geometric formula for `contractionRecurrenceSeq` at positive indices. -/
theorem contractionRecurrenceSeq_succ_eq {L_f : ℝ} (hL1 : L_f ≠ 1) (θ₁ ε : ℝ) (k : ℕ) :
    contractionRecurrenceSeq L_f θ₁ ε (k + 1) =
      (L_f / (1 - L_f)) * ε + L_f ^ k * (θ₁ - (L_f / (1 - L_f)) * ε) := by
  have h1L : 1 - L_f ≠ 0 := sub_ne_zero.2 hL1.symm
  set uStar : ℝ := (L_f / (1 - L_f)) * ε
  have hfix : L_f * (uStar + ε) = uStar := by
    dsimp only [uStar]
    field_simp
    ring
  induction k with
  | zero =>
    simp [uStar]
  | succ k ih =>
    rw [contractionRecurrenceSeq_succ_succ, ih]
    calc L_f * ((uStar + L_f ^ k * (θ₁ - uStar)) + ε)
        = L_f * (uStar + ε) + L_f ^ (k + 1) * (θ₁ - uStar) := by ring
      _ = uStar + L_f ^ (k + 1) * (θ₁ - uStar) := by rw [hfix]

/-- Fixed-point convergence of `contractionRecurrenceSeq` to `(L_f / (1 - L_f)) * ε` when
`0 ≤ L_f < 1`. -/
theorem tendsto_contractionRecurrenceSeq {L_f : ℝ} (hL0 : 0 ≤ L_f) (hL1 : L_f < 1)
    (θ₁ ε : ℝ) :
    Tendsto (contractionRecurrenceSeq L_f θ₁ ε) atTop (𝓝 ((L_f / (1 - L_f)) * ε)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [contractionRecurrenceSeq_succ_eq hL1.ne θ₁ ε]
  have hpow : Tendsto (fun k : ℕ ↦ L_f ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hL0 hL1
  have hlim : Tendsto
      (fun k : ℕ ↦ (L_f / (1 - L_f)) * ε + L_f ^ k * (θ₁ - (L_f / (1 - L_f)) * ε))
      atTop (𝓝 ((L_f / (1 - L_f)) * ε + 0 * (θ₁ - (L_f / (1 - L_f)) * ε))) :=
    tendsto_const_nhds.add (hpow.mul tendsto_const_nhds)
  simpa using hlim

/-- Nonasymptotic geometric and steady-state `ρ`-Wasserstein error bounds when `f` is
`L_f`-Lipschitz on `jointStateNoiseSet ρ X WSet` with `0 ≤ L_f < 1`. -/
theorem dynamicalSystem_lipschitz_nonasymptotic {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [StandardBorelSpace W]
    [SecondCountableTopology W]
    {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)] {X : Set E} {WSet : Set W}
    {μ₀ : Measure E} (hμ₀ : IsFiniteMomentProb ρ X μ₀)
    {μW : Measure W} (hμW : IsFiniteMomentProb ρ WSet μW)
    {f : WithLp (ENNReal.ofReal ρ) (E × W) → E} (hf : Measurable f)
    (hfX : ∀ z ∈ jointStateNoiseSet ρ X WSet, f z ∈ X)
    {L_f : ℝ} (hL0 : 0 ≤ L_f) (hL1 : L_f < 1)
    (hfLip : ∀ z₁ ∈ jointStateNoiseSet ρ X WSet, ∀ z₂ ∈ jointStateNoiseSet ρ X WSet,
      ‖f z₁ - f z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    {N : ℕ → ℕ} {R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W))}
    (hR : ∀ t, IsMeasurablePartitionOf (jointStateNoiseSet ρ X WSet) (R t))
    {c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W)}
    (hc : ∀ t, ∀ k, c t k ∈ jointStateNoiseSet ρ X WSet)
    {ε : ℝ}
    (hquant : ∀ t, quantizationError ρ (approxJointDist ρ μ₀ μW f N R c t) (R t) (c t) ≤ ε) :
    ∀ t ≥ 1,
      wassersteinDist ρ (actualStateDist ρ μ₀ μW f t) (approxStateDist ρ μ₀ μW f N R c t) ≤
        (L_f * (1 - L_f ^ t) / (1 - L_f)) * ε ∧
      wassersteinDist ρ (actualStateDist ρ μ₀ μW f t) (approxStateDist ρ μ₀ μW f N R c t) ≤
        (L_f / (1 - L_f)) * ε := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  let α : ∀ t, Fin (N t) → ℝ := fun _ _ ↦ L_f ^ ρ
  let β : ∀ t, Fin (N t) → ℝ := fun _ _ ↦ 0
  have hα : ∀ t k, 0 ≤ α t k := fun _ _ ↦ Real.rpow_nonneg hL0 ρ
  have hβ : ∀ t k, 0 ≤ β t k := fun _ _ ↦ le_rfl
  have hlin_global : ∀ t,
      HasGlobalNormLinearization ρ (jointStateNoiseSet ρ X WSet) f (c t) (α t) (β t) := by
    intro t
    refine ⟨fun _ ↦ Real.rpow_nonneg hL0 ρ, fun _ ↦ le_rfl, fun k z hz ↦ ?_⟩
    rw [add_zero, ← Real.mul_rpow hL0 (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hfLip z hz (c t k) (hc t k)) hρ_pos.le
  have hlin0 : HasLocalNormLinearization ρ (R 0) f (c 0) (α 0) (β 0) :=
    hasGlobalNormLinearization_to_local (hR 0).1 (hlin_global 0)
  have herr := dynamicalSystem_error_bound hρ hμ₀ hμW hf hfX hR hc hlin0
    (fun t _ ↦ hlin_global t) hquant
  have hApp := isFiniteMomentProb_approxStateDist hμ₀ hμW hf hfX hR hc
  have h1L_pos : 0 < 1 - L_f := sub_pos.2 hL1
  have h1L_ne : 1 - L_f ≠ 0 := h1L_pos.ne'
  have hε_nn : 0 ≤ ε := (quantizationError_nonneg _ _ _ _).trans (hquant 0)
  have hseq_geom : ∀ t ≥ 1,
      errorDynamicsSeq ρ μ₀ μW f N R c α β ε t ≤ (L_f * (1 - L_f ^ t) / (1 - L_f)) * ε := by
    intro t ht
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
    clear ht
    induction k with
    | zero =>
      rw [zero_add, errorDynamicsSeq_one]
      let Phat0 := approxJointDist ρ μ₀ μW f N R c 0
      have hsum_eq : ∑ j : Fin (N 0),
          α 0 j * (∫ z in R 0 j, ‖z - c 0 j‖ ^ ρ ∂Phat0) +
          ∑ j : Fin (N 0), (Phat0 (R 0 j)).toReal * β 0 j =
          L_f ^ ρ * quantizationError ρ Phat0 (R 0) (c 0) ^ ρ := by
        simp only [α, β, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.mul_sum,
          quantizationError_rpow_eq_sum hρ_pos Phat0 (R 0) (c 0)]
      have hq0_nn : 0 ≤ quantizationError ρ Phat0 (R 0) (c 0) :=
        quantizationError_nonneg _ _ _ _
      rw [hsum_eq, Real.mul_rpow (Real.rpow_nonneg hL0 ρ) (Real.rpow_nonneg hq0_nn ρ),
        ← Real.rpow_mul hL0, mul_one_div_cancel hρ_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hq0_nn, mul_one_div_cancel hρ_pos.ne', Real.rpow_one]
      have hgeom1 : (L_f * (1 - L_f ^ 1) / (1 - L_f)) * ε = L_f * ε := by
        field_simp
      rw [hgeom1]
      exact mul_le_mul_of_nonneg_left (hquant 0) hL0
    | succ k ih =>
      rw [errorDynamicsSeq_succ_succ]
      let s' := k + 1
      let Phat := approxJointDist ρ μ₀ μW f N R c s'
      have hPhat : IsFiniteMomentProb ρ (jointStateNoiseSet ρ X WSet) Phat :=
        isFiniteMomentProb_jointMeasure (hApp s') hμW
      have hN : 0 < N s' := pos_of_isFiniteMomentProb_isPartitionOf hPhat (hR s').1
      have hsup : (if h : 0 < N s' then
          Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (α s') else 0) = L_f ^ ρ := by
        rw [dite_eq_left hN]
        refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
          (Finset.le_sup' (α s') (Finset.mem_univ ⟨0, hN⟩))
      have hsum_nn : 0 ≤ errorDynamicsSeq ρ μ₀ μW f N R c α β ε s' + ε :=
        add_nonneg (errorDynamicsSeq_nonneg ρ μ₀ μW f N R c hα hβ hε_nn s') hε_nn
      simp only [β, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hsup, Real.mul_rpow (Real.rpow_nonneg hL0 ρ) (Real.rpow_nonneg hsum_nn ρ),
        ← Real.rpow_mul hL0, mul_one_div_cancel hρ_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hsum_nn, mul_one_div_cancel hρ_pos.ne', Real.rpow_one]
      have hstep : L_f * (errorDynamicsSeq ρ μ₀ μW f N R c α β ε s' + ε) ≤
          L_f * ((L_f * (1 - L_f ^ (k + 1)) / (1 - L_f)) * ε + ε) :=
        mul_le_mul_of_nonneg_left (add_le_add ih le_rfl) hL0
      have halg : L_f * ((L_f * (1 - L_f ^ (k + 1)) / (1 - L_f)) * ε + ε) =
          (L_f * (1 - L_f ^ (k + 2)) / (1 - L_f)) * ε := by
        have hpow : L_f ^ (k + 2) = L_f ^ (k + 1) * L_f := pow_succ L_f (k + 1)
        rw [hpow]
        field_simp
        ring
      exact hstep.trans_eq halg
  intro t ht
  have h1 := (herr t).trans (hseq_geom t ht)
  refine ⟨h1, h1.trans ?_⟩
  have hpow_nn : 0 ≤ L_f ^ t := pow_nonneg hL0 t
  have hfrac_le : L_f * (1 - L_f ^ t) / (1 - L_f) ≤ L_f / (1 - L_f) := by
    refine div_le_div_of_nonneg_right ?_ h1L_pos.le
    exact mul_le_of_le_one_right hL0 (sub_le_self 1 hpow_nn)
  exact mul_le_mul_of_nonneg_right hfrac_le hε_nn

/-- Asymptotic `limsup` error bound when `f` is `L_f`-Lipschitz on `jointStateNoiseSet ρ X WSet`
with `0 ≤ L_f < 1`. -/
theorem dynamicalSystem_limsup_bound {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [StandardBorelSpace W]
    [SecondCountableTopology W]
    {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)] {X : Set E} {WSet : Set W}
    {μ₀ : Measure E} (hμ₀ : IsFiniteMomentProb ρ X μ₀)
    {μW : Measure W} (hμW : IsFiniteMomentProb ρ WSet μW)
    {f : WithLp (ENNReal.ofReal ρ) (E × W) → E} (hf : Measurable f)
    (hfX : ∀ z ∈ jointStateNoiseSet ρ X WSet, f z ∈ X)
    {L_f : ℝ} (hL0 : 0 ≤ L_f) (hL1 : L_f < 1)
    (hfLip : ∀ z₁ ∈ jointStateNoiseSet ρ X WSet, ∀ z₂ ∈ jointStateNoiseSet ρ X WSet,
      ‖f z₁ - f z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    {N : ℕ → ℕ} {R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W))}
    (hR : ∀ t, IsMeasurablePartitionOf (jointStateNoiseSet ρ X WSet) (R t))
    {c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W)}
    (hc : ∀ t, ∀ k, c t k ∈ jointStateNoiseSet ρ X WSet)
    {ε : ℝ}
    (hquant : ∀ t, quantizationError ρ (approxJointDist ρ μ₀ μW f N R c t) (R t) (c t) ≤ ε) :
    Filter.limsup
      (fun t : ℕ ↦
        (wassersteinDist ρ (actualStateDist ρ μ₀ μW f t) (approxStateDist ρ μ₀ μW f N R c t) :
          EReal)) atTop ≤
      (((L_f / (1 - L_f)) * ε : ℝ) : EReal) := by
  have hbound :=
    dynamicalSystem_lipschitz_nonasymptotic hρ hμ₀ hμW hf hfX hL0 hL1 hfLip hR hc hquant
  exact Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩
    ((eventually_ge_atTop 1).mono fun t ht ↦ EReal.coe_le_coe_iff.2 (hbound t ht).2)

/-- Conditional limit bound: whenever the `ρ`-Wasserstein approximation error converges to `l` as
`t → ∞`, `l ≤ (L_f / (1 - L_f)) * ε`. -/
theorem dynamicalSystem_tendsto_bound {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [StandardBorelSpace W]
    [SecondCountableTopology W]
    {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)] {X : Set E} {WSet : Set W}
    {μ₀ : Measure E} (hμ₀ : IsFiniteMomentProb ρ X μ₀)
    {μW : Measure W} (hμW : IsFiniteMomentProb ρ WSet μW)
    {f : WithLp (ENNReal.ofReal ρ) (E × W) → E} (hf : Measurable f)
    (hfX : ∀ z ∈ jointStateNoiseSet ρ X WSet, f z ∈ X)
    {L_f : ℝ} (hL0 : 0 ≤ L_f) (hL1 : L_f < 1)
    (hfLip : ∀ z₁ ∈ jointStateNoiseSet ρ X WSet, ∀ z₂ ∈ jointStateNoiseSet ρ X WSet,
      ‖f z₁ - f z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    {N : ℕ → ℕ} {R : ∀ t, Fin (N t) → Set (WithLp (ENNReal.ofReal ρ) (E × W))}
    (hR : ∀ t, IsMeasurablePartitionOf (jointStateNoiseSet ρ X WSet) (R t))
    {c : ∀ t, Fin (N t) → WithLp (ENNReal.ofReal ρ) (E × W)}
    (hc : ∀ t, ∀ k, c t k ∈ jointStateNoiseSet ρ X WSet)
    {ε : ℝ}
    (hquant : ∀ t, quantizationError ρ (approxJointDist ρ μ₀ μW f N R c t) (R t) (c t) ≤ ε)
    {l : ℝ}
    (htend : Tendsto
      (fun t : ℕ ↦
        wassersteinDist ρ (actualStateDist ρ μ₀ μW f t) (approxStateDist ρ μ₀ μW f N R c t))
      atTop (𝓝 l)) :
    l ≤ (L_f / (1 - L_f)) * ε := by
  have hbound :=
    dynamicalSystem_lipschitz_nonasymptotic hρ hμ₀ hμW hf hfX hL0 hL1 hfLip hR hc hquant
  exact le_of_tendsto htend ((eventually_ge_atTop 1).mono fun t ht ↦ (hbound t ht).2)

end ErrorDynamics

/-! ### 4. Separable Dynamics and Ambiguous Initial/Noise Distributions (Remarks 5 & 6) -/

section SeparableAndAmbiguous

/-- Subadditivity of `ρ`-Wasserstein distance under additive convolution of finite-moment
probability measures (`1 ≤ ρ`). -/
theorem wassersteinDist_conv_le {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [SecondCountableTopology E] {ρ : ℝ} (hρ : 1 ≤ ρ)
    (μ₁ μ₂ ν₁ ν₂ : Measure E)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hμ₁ : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) μ₁)
    (hμ₂ : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) μ₂)
    (hν₁ : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) ν₁)
    (hν₂ : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) ν₂) :
    wassersteinDist ρ (μ₁ ∗ ν₁) (μ₂ ∗ ν₂) ≤
      wassersteinDist ρ μ₁ μ₂ + wassersteinDist ρ ν₁ ν₂ := by
  have hp1 : 1 ≤ ENNReal.ofReal ρ := by simpa using ENNReal.ofReal_le_ofReal hρ
  have htri : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ₁ ∗ ν₁) (μ₂ ∗ ν₂) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ₁ ∗ ν₁) (μ₁ ∗ ν₂) +
        TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ₁ ∗ ν₂) (μ₂ ∗ ν₂) :=
    TauCeti.wassersteinEDist_triangle measurable_edist hp1 (μ₁ ∗ ν₁) (μ₁ ∗ ν₂) (μ₂ ∗ ν₂)
  have hleft : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ₁ ∗ ν₁) (μ₁ ∗ ν₂) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal ρ) ν₁ ν₂ :=
    TauCeti.wassersteinEDist_conv_left_le measurable_edist ν₁ ν₂ μ₁
  have hright : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ₁ ∗ ν₂) (μ₂ ∗ ν₂) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ₁ μ₂ :=
    TauCeti.wassersteinEDist_conv_right_le measurable_edist μ₁ μ₂ ν₂
  have hsum : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) (μ₁ ∗ ν₁) (μ₂ ∗ ν₂) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ₁ μ₂ +
        TauCeti.wassersteinEDist (ENNReal.ofReal ρ) ν₁ ν₂ := by
    rw [add_comm (TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ₁ μ₂)]
    exact htri.trans (add_le_add hleft hright)
  have h12 : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) μ₁ μ₂ ≠ ⊤ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hμ₁ hμ₂
  have h34 : TauCeti.wassersteinEDist (ENNReal.ofReal ρ) ν₁ ν₂ ≠ ⊤ :=
    wassersteinEDist_ne_top_of_hasFiniteMoment hν₁ hν₂
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h12, h34⟩) hsum
  rwa [ENNReal.toReal_add h12 h34] at htoReal

private lemma prod_map_add_eq_conv {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace W] (μ : Measure E) (ν : Measure W) [SFinite ν]
    {g : E → E} (hg : Measurable g) {s : W → E} (hs : Measurable s) :
    (μ.prod ν).map (fun z : E × W ↦ g z.1 + s z.2) = (μ.map g) ∗ (ν.map s) := by
  symm
  rw [Measure.conv, Measure.map_prod_map μ ν hg hs,
    Measure.map_map measurable_add (hg.prodMap hs)]
  rfl

/-- Separable additive dynamics `f (x, w) = g x + s w`: exact convolution identity and additive
decoupling of the one-step `ρ`-Wasserstein approximation error into state-pushforward error plus
noise-pushforward error. -/
theorem separableDynamics_pushforward_bound {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [SecondCountableTopology E]
    [AddCommMonoid W] [MeasurableSpace W] [MeasurableAdd₂ W]
    {ρ : ℝ} (hρ : 1 ≤ ρ) {X : Set E} {WSet : Set W}
    (P_x P_hat_x : Measure E) [IsProbabilityMeasure P_x] [IsProbabilityMeasure P_hat_x]
    (hP_hat_x : P_hat_x Xᶜ = 0)
    (P_w P_hat_w : Measure W) [IsProbabilityMeasure P_w] [IsProbabilityMeasure P_hat_w]
    (hP_hat_w : P_hat_w WSetᶜ = 0)
    {g : E → E} (hg : Measurable g) {s : W → E} (hs : Measurable s)
    (hgMom : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) (P_x.map g))
    (hsMom : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) (P_w.map s))
    {N_x : ℕ} {R_x : Fin N_x → Set E} (hRx : IsMeasurablePartitionOf X R_x) (c_x : Fin N_x → E)
    {N_w : ℕ} {R_w : Fin N_w → Set W} (hRw : IsMeasurablePartitionOf WSet R_w)
    (c_w : Fin N_w → W) :
    wassersteinDist ρ
        ((P_x.prod P_w).map (fun z : E × W ↦ g z.1 + s z.2))
        (((quantizedDist P_hat_x R_x c_x).prod (quantizedDist P_hat_w R_w c_w)).map
          (fun z : E × W ↦ g z.1 + s z.2)) =
      wassersteinDist ρ
        ((P_x.map g) ∗ (P_w.map s))
        (((quantizedDist P_hat_x R_x c_x).map g) ∗ ((quantizedDist P_hat_w R_w c_w).map s)) ∧
    wassersteinDist ρ
        ((P_x.prod P_w).map (fun z : E × W ↦ g z.1 + s z.2))
        (((quantizedDist P_hat_x R_x c_x).prod (quantizedDist P_hat_w R_w c_w)).map
          (fun z : E × W ↦ g z.1 + s z.2)) ≤
      wassersteinDist ρ (P_x.map g) ((quantizedDist P_hat_x R_x c_x).map g) +
        wassersteinDist ρ (P_w.map s) ((quantizedDist P_hat_w R_w c_w).map s) := by
  classical
  let qx := quantizedDist P_hat_x R_x c_x
  let qw := quantizedDist P_hat_w R_w c_w
  have hqx_prob : IsProbabilityMeasure qx := isProbabilityMeasure_quantizedDist hRx.2 c_x P_hat_x
  have hqw_prob : IsProbabilityMeasure qw := isProbabilityMeasure_quantizedDist hRw.2 c_w P_hat_w
  have hPx_g : IsProbabilityMeasure (P_x.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hqx_g : IsProbabilityMeasure (qx.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hPw_s : IsProbabilityMeasure (P_w.map s) :=
    ⟨by rw [Measure.map_apply hs MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hqw_s : IsProbabilityMeasure (qw.map s) :=
    ⟨by rw [Measure.map_apply hs MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hqx_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) (qx.map g) := by
    let S : Finset E := Finset.univ.image fun k : Fin N_x ↦ g (c_x k)
    refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := S) (0 : E) ?_
    have hSc : MeasurableSet {a : E | a ∉ S} := S.measurableSet.compl
    rw [ae_iff, Measure.map_apply hg hSc]
    dsimp only [qx]
    rw [quantizedDist_eq_sum_dirac hRx c_x hP_hat_x]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hmem : g (c_x k) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hnot : c_x k ∉ g ⁻¹' {a : E | a ∉ S} := fun h ↦ h hmem
    rw [Measure.dirac_apply' _ (hSc.preimage hg), indicator_of_notMem hnot, mul_zero]
  have hqw_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal ρ) (qw.map s) := by
    let S : Finset E := Finset.univ.image fun k : Fin N_w ↦ s (c_w k)
    refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := S) (0 : E) ?_
    have hSc : MeasurableSet {a : E | a ∉ S} := S.measurableSet.compl
    rw [ae_iff, Measure.map_apply hs hSc]
    dsimp only [qw]
    rw [quantizedDist_eq_sum_dirac hRw c_w hP_hat_w]
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hmem : s (c_w k) ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hnot : c_w k ∉ s ⁻¹' {a : E | a ∉ S} := fun h ↦ h hmem
    rw [Measure.dirac_apply' _ (hSc.preimage hs), indicator_of_notMem hnot, mul_zero]
  rw [prod_map_add_eq_conv P_x P_w hg hs, prod_map_add_eq_conv qx qw hg hs]
  exact ⟨rfl, wassersteinDist_conv_le hρ (P_x.map g) (qx.map g) (P_w.map s) (qw.map s)
    hgMom hqx_mom hsMom hqw_mom⟩

/-- First-step uncertainty propagation bound when both the initial state distribution `μ₀` and
noise distribution `μW` lie in ambiguity balls `ambiguityBall ρ X ν₀ θ₀` and
`ambiguityBall ρ WSet νW θW`. -/
theorem ambiguousInitialNoise_firstStep_bound {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [StandardBorelSpace W]
    [SecondCountableTopology W]
    {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)] {X : Set E} {WSet : Set W}
    {f : WithLp (ENNReal.ofReal ρ) (E × W) → E} (hf : Measurable f)
    {ν₀ : Measure E} (hν₀ : IsFiniteMomentProb ρ X ν₀)
    {νW : Measure W} (hνW : IsFiniteMomentProb ρ WSet νW)
    {N : ℕ} {R : Fin N → Set (WithLp (ENNReal.ofReal ρ) (E × W))}
    (hR : IsMeasurablePartitionOf (jointStateNoiseSet ρ X WSet) R)
    (c : Fin N → WithLp (ENNReal.ofReal ρ) (E × W)) {α β : Fin N → ℝ}
    (hlin : HasGlobalNormLinearization ρ (jointStateNoiseSet ρ X WSet) f c α β)
    {θ₀ θW : ℝ} (hθ₀ : 0 ≤ θ₀) (hθW : 0 ≤ θW) :
    have hN : 0 < N := pos_of_isFiniteMomentProb_isPartitionOf
      (isFiniteMomentProb_jointMeasure hν₀ hνW) hR.1
    let αMax : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ α
    let νJoint := jointMeasure ρ ν₀ νW
    (∀ μ₀ ∈ ambiguityBall ρ X ν₀ θ₀, ∀ μW ∈ ambiguityBall ρ WSet νW θW,
      wassersteinDist ρ ((jointMeasure ρ μ₀ μW).map f)
        ((quantizedDist νJoint R c).map f) ≤
      worstCasePushforwardDist ρ (jointStateNoiseSet ρ X WSet) f νJoint
        (quantizedDist νJoint R c) (θ₀ + θW)) ∧
    worstCasePushforwardDist ρ (jointStateNoiseSet ρ X WSet) f νJoint
        (quantizedDist νJoint R c) (θ₀ + θW) ≤
      (αMax * (θ₀ + θW + quantizationError ρ νJoint R c) ^ ρ +
        ∑ k : Fin N, (νJoint (R k)).toReal * β k) ^ (1 / ρ) := by
  intro hN αMax νJoint
  let Z := WithLp (ENNReal.ofReal ρ) (E × W)
  let _ : StandardBorelSpace Z :=
    standardBorelSpace_of_measurableEquiv (MeasurableEquiv.toLp (ENNReal.ofReal ρ) (E × W))
  have hνJoint : IsFiniteMomentProb ρ (jointStateNoiseSet ρ X WSet) νJoint :=
    isFiniteMomentProb_jointMeasure hν₀ hνW
  have hθ_sum : 0 ≤ θ₀ + θW := add_nonneg hθ₀ hθW
  have hfin : worstCasePushforwardEDist ρ (jointStateNoiseSet ρ X WSet) f νJoint
      (quantizedDist νJoint R c) (θ₀ + θW) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (ambiguityBall_pushforward_bound_edist hρ hf hνJoint hR c hlin hθ_sum)
  refine ⟨fun μ₀ hμ₀ μW hμW ↦ ?_,
    ambiguityBall_pushforward_bound hρ hf hνJoint hR c hlin hθ_sum⟩
  exact wassersteinDist_map_le_worstCasePushforwardDist hfin
    (jointMeasure_mem_ambiguityBall_add hρ hθ₀ hμ₀ hθW hμW)

/-- Direct first-step `ρ`-Wasserstein upper bound for any `μ₀ ∈ ambiguityBall ρ X ν₀ θ₀` and
`μW ∈ ambiguityBall ρ WSet νW θW`. -/
theorem ambiguousInitialNoise_firstStep_dist_le {E W : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [SecondCountableTopology E]
    [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W] [StandardBorelSpace W]
    [SecondCountableTopology W]
    {ρ : ℝ} (hρ : 1 ≤ ρ) [Fact (1 ≤ ENNReal.ofReal ρ)] {X : Set E} {WSet : Set W}
    {f : WithLp (ENNReal.ofReal ρ) (E × W) → E} (hf : Measurable f)
    {ν₀ : Measure E} (hν₀ : IsFiniteMomentProb ρ X ν₀)
    {νW : Measure W} (hνW : IsFiniteMomentProb ρ WSet νW)
    {N : ℕ} {R : Fin N → Set (WithLp (ENNReal.ofReal ρ) (E × W))}
    (hR : IsMeasurablePartitionOf (jointStateNoiseSet ρ X WSet) R)
    (c : Fin N → WithLp (ENNReal.ofReal ρ) (E × W)) {α β : Fin N → ℝ}
    (hlin : HasGlobalNormLinearization ρ (jointStateNoiseSet ρ X WSet) f c α β)
    {θ₀ θW : ℝ} (hθ₀ : 0 ≤ θ₀) (hθW : 0 ≤ θW)
    {μ₀ : Measure E} (hμ₀ : μ₀ ∈ ambiguityBall ρ X ν₀ θ₀)
    {μW : Measure W} (hμW : μW ∈ ambiguityBall ρ WSet νW θW) :
    have hN : 0 < N := pos_of_isFiniteMomentProb_isPartitionOf
      (isFiniteMomentProb_jointMeasure hν₀ hνW) hR.1
    let αMax : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ α
    let νJoint := jointMeasure ρ ν₀ νW
    wassersteinDist ρ ((jointMeasure ρ μ₀ μW).map f) ((quantizedDist νJoint R c).map f) ≤
      (αMax * (θ₀ + θW + quantizationError ρ νJoint R c) ^ ρ +
        ∑ k : Fin N, (νJoint (R k)).toReal * β k) ^ (1 / ρ) := by
  intro hN αMax νJoint
  have hb := ambiguousInitialNoise_firstStep_bound hρ hf hν₀ hνW hR c hlin hθ₀ hθW
  exact (hb.1 μ₀ hμ₀ μW hμW).trans hb.2

end SeparableAndAmbiguous

end Papers.arxiv_2506_08689
