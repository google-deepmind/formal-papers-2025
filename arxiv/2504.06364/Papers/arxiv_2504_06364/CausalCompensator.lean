module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Zheng Dong, Yao Xie, "Deep
   spatio-temporal point processes: Advances and new directions", arXiv:2504.06364 (v2),
   https://arxiv.org/abs/2504.06364v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2504_06364.ClassicalIntensity

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Measurable

/-!
# Causal Point-Process Compensators and History-Conditioned Rate Limits

Establishes the Papangelou–Brémaud causal compensator framework (`IsCausalProcess`,
`HasCausalConditionalIntensity`) shared across the conditional intensity rate limit of Section
2, the maximum-likelihood perturbation and identifiability theory of
Section 4.2.2, and the
least-squares unbiasedness identity of Section 4.3 (Eqs. (14) and (15)) in
Cheng, Dong, and Xie, *Deep Spatio-temporal Point Processes: Advances and New Directions*
(`arXiv:2504.06364v2`):

1. **Strict causal processes and causal conditional intensity**:
   - `IsCausalProcess`: measurability/adaptivity condition requiring a process `H ω x` to depend
     on `ω` solely through the strict causal restriction
     `(N ω).restrict {x' | timeOf x' < timeOf x}`;
   - `HasCausalConditionalIntensity`: nonnegative `lintegral` compensator characterization
     `∫⁻ ω, ∫⁻ x, H ω x ∂(N ω) ∂P = ∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P` across all
     jointly measurable strictly causal nonnegative test processes `H`.
2. **Automatic finiteness and signed Bochner compensator transfer**:
   - `HasCausalConditionalIntensity.ae_univ_lt_top`: derives almost-sure finiteness
     `N ω Set.univ < ∞` from an almost-sure upper bound `lam ω x ≤ c₂` on finite `(X, ν)` and
     `(Ω, P)`;
   - `HasCausalConditionalIntensity.integral_eq`: transfers the nonnegative `lintegral` compensator
     identity to bounded signed real-valued causal processes `g : Ω → X → ℝ`.
3. **Conditional intensity rate limit given causal history**:
   - `tendsto_conditionalIntensity_of_hasCausalConditionalIntensity`: proves that on any
     positive-probability causal history event `E` determined by strict past events prior to `t`,
     under `L¹(P.restrict E)` right-continuity of `q ↦ lam · q` at `(t, s)` (allowing
     self-exciting jumps upon arrivals inside `(t, t + Δt)`), the conditional expected count over
     `[t, t + Δt] × B(s, Δs)` normalized by `Δt * volume (B(s, Δs))` converges to
     `(∫ ω in E, lam ω (t, s) ∂P) / P.real E` as `(Δt, Δs) → (0⁺, 0⁺)`.

## Main declarations

- `Papers.arxiv_2504_06364.IsCausalProcess`,
  `Papers.arxiv_2504_06364.isCausalProcess_iff`,
  `Papers.arxiv_2504_06364.HasCausalConditionalIntensity`,
  `Papers.arxiv_2504_06364.hasCausalConditionalIntensity_def`,
  `Papers.arxiv_2504_06364.hasCausalConditionalIntensity_iff`,
  `Papers.arxiv_2504_06364.HasCausalConditionalIntensity.ae_univ_lt_top`,
  `Papers.arxiv_2504_06364.HasCausalConditionalIntensity.integral_eq`,
  `Papers.arxiv_2504_06364.tendsto_conditionalIntensity_of_hasCausalConditionalIntensity`,
  `Papers.arxiv_2504_06364.tendsto_conditionalIntensity_of_hasCausalConditionalIntensity_eq`,
  `Papers.arxiv_2504_06364.tendsto_conditionalIntensity_selfExciting_witness`.

## Source correspondence

- `final.tex` (`arXiv:2504.06364v2`):
  - Section 2 (lines 160–170): conditional intensity rate limit given
    causal history $\mathcal{H}_t$;
  - Section 4.2.2 (lines 712–721): martingale compensator identity
    $\mathbb{E}[d\mathbb{N}_j(x) / \lambda_j[k^*](x) - dx] = 0$ and quadratic compensator identity;
  - Section 4.3 (lines 747–762): conditional expectation identity for empirical least-squares loss.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_06364

/-- A process `H : Ω → X → β` is strictly causal with respect to `timeOf` and random counting
measure `N` if `H ω x` depends on `ω` only through `(N ω).restrict {x' | timeOf x' < timeOf x}`. -/
def IsCausalProcess {Ω X β : Type*} [MeasurableSpace X] (timeOf : X → ℝ)
    (N : Ω → Measure X) (H : Ω → X → β) : Prop :=
  ∀ ω₁ ω₂ x,
    (N ω₁).restrict {x' | timeOf x' < timeOf x} =
      (N ω₂).restrict {x' | timeOf x' < timeOf x} →
    H ω₁ x = H ω₂ x

/-- Definitional expansion of `IsCausalProcess`. -/
theorem isCausalProcess_def {Ω X β : Type*} [MeasurableSpace X] (timeOf : X → ℝ)
    (N : Ω → Measure X) (H : Ω → X → β) :
    IsCausalProcess timeOf N H =
      (∀ ω₁ ω₂ x,
        (N ω₁).restrict {x' | timeOf x' < timeOf x} =
          (N ω₂).restrict {x' | timeOf x' < timeOf x} →
        H ω₁ x = H ω₂ x) := by
  rfl

/-- Equivalence characterization of `IsCausalProcess`. -/
@[simp] theorem isCausalProcess_iff {Ω X β : Type*} [MeasurableSpace X]
    {timeOf : X → ℝ} {N : Ω → Measure X} {H : Ω → X → β} :
    IsCausalProcess timeOf N H ↔
      ∀ ω₁ ω₂ x,
        (N ω₁).restrict {x' | timeOf x' < timeOf x} =
          (N ω₂).restrict {x' | timeOf x' < timeOf x} →
        H ω₁ x = H ω₂ x := by
  rfl

/-- **Papangelou–Brémaud causal conditional intensity**: `N : Ω → Measure X` on `(Ω, P)` admits
causal conditional intensity `lam : Ω → X → ℝ` with respect to reference measure `ν` and time map
`timeOf` if `N` is measurable, `lam` is jointly measurable, strictly causal, and a.s. nonnegative,
and every nonnegative jointly measurable strictly causal test process `H : Ω → X → ℝ≥0∞` satisfies
`∫⁻ ω, ∫⁻ x, H ω x ∂(N ω) ∂P = ∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P`. -/
def HasCausalConditionalIntensity {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (timeOf : X → ℝ) (ν : Measure X) (P : Measure Ω)
    (N : Ω → Measure X) (lam : Ω → X → ℝ) : Prop :=
  Measurable N ∧
  Measurable (Function.uncurry lam) ∧
  IsCausalProcess timeOf N lam ∧
  (∀ᵐ ω ∂P, ∀ x, 0 ≤ lam ω x) ∧
  ∀ H : Ω → X → ℝ≥0∞,
    Measurable (Function.uncurry H) →
    IsCausalProcess timeOf N H →
    ∫⁻ ω, ∫⁻ x, H ω x ∂(N ω) ∂P =
      ∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P

/-- Definitional expansion of `HasCausalConditionalIntensity`. -/
theorem hasCausalConditionalIntensity_def {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (timeOf : X → ℝ) (ν : Measure X) (P : Measure Ω)
    (N : Ω → Measure X) (lam : Ω → X → ℝ) :
    HasCausalConditionalIntensity timeOf ν P N lam =
      (Measurable N ∧
      Measurable (Function.uncurry lam) ∧
      IsCausalProcess timeOf N lam ∧
      (∀ᵐ ω ∂P, ∀ x, 0 ≤ lam ω x) ∧
      ∀ H : Ω → X → ℝ≥0∞,
        Measurable (Function.uncurry H) →
        IsCausalProcess timeOf N H →
        ∫⁻ ω, ∫⁻ x, H ω x ∂(N ω) ∂P =
          ∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P) := by
  rfl

/-- Equivalence characterization of `HasCausalConditionalIntensity`. -/
theorem hasCausalConditionalIntensity_iff {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {timeOf : X → ℝ} {ν : Measure X} {P : Measure Ω}
    {N : Ω → Measure X} {lam : Ω → X → ℝ} :
    HasCausalConditionalIntensity timeOf ν P N lam ↔
      Measurable N ∧
      Measurable (Function.uncurry lam) ∧
      IsCausalProcess timeOf N lam ∧
      (∀ᵐ ω ∂P, ∀ x, 0 ≤ lam ω x) ∧
      ∀ H : Ω → X → ℝ≥0∞,
        Measurable (Function.uncurry H) →
        IsCausalProcess timeOf N H →
        ∫⁻ ω, ∫⁻ x, H ω x ∂(N ω) ∂P =
          ∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P := by
  rfl

/-- Under `HasCausalConditionalIntensity` on a finite reference space `(X, ν)` and finite measure
`P` with an almost-sure upper bound `lam ω x ≤ c₂`, `N ω` has finite total mass almost surely. -/
theorem HasCausalConditionalIntensity.ae_univ_lt_top {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {timeOf : X → ℝ} {ν : Measure X} [IsFiniteMeasure ν]
    {P : Measure Ω} [IsFiniteMeasure P] {N : Ω → Measure X} {lam : Ω → X → ℝ}
    (hInt : HasCausalConditionalIntensity timeOf ν P N lam)
    {c₂ : ℝ} (hbound : ∀ᵐ ω ∂P, ∀ x, lam ω x ≤ c₂) :
    ∀ᵐ ω ∂P, N ω Set.univ < ∞ := by
  rw [hasCausalConditionalIntensity_iff] at hInt
  rcases hInt with ⟨hN, _, _, _, hcomp⟩
  have h1 := hcomp (fun _ _ ↦ 1) measurable_const (fun _ _ _ _ ↦ rfl)
  simp only [lintegral_one, one_mul] at h1
  have hrhs_le :
      (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (lam ω x) ∂ν ∂P) ≤
        ENNReal.ofReal c₂ * ν Set.univ * P Set.univ := by
    have hae : (fun ω ↦ ∫⁻ x, ENNReal.ofReal (lam ω x) ∂ν) ≤ᵐ[P]
        fun _ ↦ ENNReal.ofReal c₂ * ν Set.univ := by
      filter_upwards [hbound] with ω hω
      calc (∫⁻ x, ENNReal.ofReal (lam ω x) ∂ν)
          ≤ ∫⁻ _, ENNReal.ofReal c₂ ∂ν :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hω x)
        _ = ENNReal.ofReal c₂ * ν Set.univ := lintegral_const _
    calc (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (lam ω x) ∂ν ∂P)
        ≤ ∫⁻ _, ENNReal.ofReal c₂ * ν Set.univ ∂P := lintegral_mono_ae hae
      _ = ENNReal.ofReal c₂ * ν Set.univ * P Set.univ := by
          rw [lintegral_const, mul_assoc]
  have hfin : (∫⁻ ω, N ω Set.univ ∂P) < ∞ := by
    rw [h1]
    exact lt_of_le_of_lt hrhs_le
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _))
        (measure_lt_top P _))
  exact ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp hN) hfin.ne

/-- **Signed Bochner compensator identity**: for a bounded jointly measurable strictly causal
process `g : Ω → X → ℝ` under `HasCausalConditionalIntensity` with a.s. bounded intensity
`0 ≤ lam ω x ≤ c₂` on finite `(X, ν)` and `(Ω, P)`, `g ω` is a.s. `N ω`-integrable and
`∫ ω, (∫ x, g ω x ∂(N ω)) ∂P = ∫ ω, (∫ x, g ω x * lam ω x ∂ν) ∂P`. -/
theorem HasCausalConditionalIntensity.integral_eq {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {timeOf : X → ℝ} {ν : Measure X} [IsFiniteMeasure ν]
    {P : Measure Ω} [IsFiniteMeasure P] {N : Ω → Measure X} {lam : Ω → X → ℝ}
    (hInt : HasCausalConditionalIntensity timeOf ν P N lam)
    {g : Ω → X → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_causal : IsCausalProcess timeOf N g)
    {M c₂ : ℝ} (hM : 0 ≤ M)
    (hg_bd : ∀ᵐ ω ∂P, ∀ x, |g ω x| ≤ M)
    (hlam_bd : ∀ᵐ ω ∂P, ∀ x, lam ω x ≤ c₂) :
    (∀ᵐ ω ∂P, Integrable (g ω) (N ω)) ∧
    Integrable (fun ω ↦ ∫ x, g ω x ∂(N ω)) P ∧
    Integrable (fun ω ↦ ∫ x, g ω x * lam ω x ∂ν) P ∧
    (∫ ω, (∫ x, g ω x ∂(N ω)) ∂P) = ∫ ω, (∫ x, g ω x * lam ω x ∂ν) ∂P := by
  have hNfin : ∀ᵐ ω ∂P, N ω Set.univ < ∞ := hInt.ae_univ_lt_top hlam_bd
  rw [hasCausalConditionalIntensity_iff] at hInt
  rcases hInt with ⟨hN, hlam_meas, _, hlam_nn, hcomp⟩
  have hpart : ∀ h : Ω → X → ℝ,
      Measurable (Function.uncurry h) →
      IsCausalProcess timeOf N h →
      (∀ ω x, 0 ≤ h ω x) →
      (∀ᵐ ω ∂P, ∀ x, h ω x ≤ M) →
      (∀ᵐ ω ∂P, Integrable (h ω) (N ω)) ∧
      Integrable (fun ω ↦ ∫ x, h ω x ∂(N ω)) P ∧
      Integrable (fun ω ↦ ∫ x, h ω x * lam ω x ∂ν) P ∧
      (∫ ω, (∫ x, h ω x ∂(N ω)) ∂P) = ∫ ω, (∫ x, h ω x * lam ω x ∂ν) ∂P := by
    intro h hh_meas hh_causal hh_nn hh_bd
    let H : Ω → X → ℝ≥0∞ := fun ω x ↦ ENNReal.ofReal (h ω x)
    have hH_meas : Measurable (Function.uncurry H) :=
      ENNReal.measurable_ofReal.comp hh_meas
    have hH_causal : IsCausalProcess timeOf N H := fun ω₁ ω₂ x hrest ↦
      congrArg ENNReal.ofReal (hh_causal ω₁ ω₂ x hrest)
    have hH_eq := hcomp H hH_meas hH_causal
    have hae_int_N : ∀ᵐ ω ∂P, Integrable (h ω) (N ω) := by
      filter_upwards [hNfin, hh_bd] with ω hω_fin hω_bd
      have : IsFiniteMeasure (N ω) := ⟨hω_fin⟩
      refine ⟨(hh_meas.comp
        (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable, ?_⟩
      calc (∫⁻ x, ‖h ω x‖ₑ ∂(N ω))
          ≤ ∫⁻ _, ENNReal.ofReal M ∂(N ω) := lintegral_mono fun x ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg (hh_nn ω x)]
            exact ENNReal.ofReal_le_ofReal (hω_bd x)
        _ = ENNReal.ofReal M * N ω Set.univ := lintegral_const _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω_fin
    have hpt_int : ∀ ω, (∀ x, h ω x ≤ M) → (∀ x, 0 ≤ lam ω x) → (∀ x, lam ω x ≤ c₂) →
        Integrable (fun x ↦ h ω x * lam ω x) ν := by
      intro ω hω_h hω_nn hω_c₂
      have hprod_meas : Measurable (Function.uncurry fun ω x ↦ h ω x * lam ω x) :=
        hh_meas.mul hlam_meas
      refine ⟨(hprod_meas.comp
        (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable, ?_⟩
      calc (∫⁻ x, ‖h ω x * lam ω x‖ₑ ∂ν)
          ≤ ∫⁻ _, ENNReal.ofReal (M * c₂) ∂ν := lintegral_mono fun x ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (hh_nn ω x) (hω_nn x))]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul (hω_h x) (hω_c₂ x) (hω_nn x) hM)
        _ = ENNReal.ofReal (M * c₂) * ν Set.univ := lintegral_const _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)
    have hint_rhs : Integrable (fun ω ↦ ∫ x, h ω x * lam ω x ∂ν) P := by
      have hprod_meas : Measurable (Function.uncurry fun ω x ↦ h ω x * lam ω x) :=
        hh_meas.mul hlam_meas
      refine ⟨(hprod_meas.stronglyMeasurable.integral_prod_right).aestronglyMeasurable, ?_⟩
      have hae_le : (fun ω ↦ ‖∫ x, h ω x * lam ω x ∂ν‖ₑ) ≤ᵐ[P]
          fun _ ↦ ENNReal.ofReal (M * c₂ * ν.real Set.univ) := by
        filter_upwards [hh_bd, hlam_nn, hlam_bd] with ω hω_h hω_nn hω_c₂
        rw [← ofReal_norm, Real.norm_of_nonneg
          (integral_nonneg fun x ↦ mul_nonneg (hh_nn ω x) (hω_nn x))]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (∫ x, h ω x * lam ω x ∂ν)
            ≤ ∫ _, M * c₂ ∂ν := integral_mono (hpt_int ω hω_h hω_nn hω_c₂)
              (integrable_const _) fun x ↦ mul_le_mul (hω_h x) (hω_c₂ x) (hω_nn x) hM
          _ = M * c₂ * ν.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      calc (∫⁻ ω, ‖∫ x, h ω x * lam ω x ∂ν‖ₑ ∂P)
          ≤ ∫⁻ _, ENNReal.ofReal (M * c₂ * ν.real Set.univ) ∂P := lintegral_mono_ae hae_le
        _ = ENNReal.ofReal (M * c₂ * ν.real Set.univ) * P Set.univ := lintegral_const _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _)
    have hrhs_lint :
        (∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P) < ∞ := by
      have hae_le : (fun ω ↦ ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν) ≤ᵐ[P]
          fun _ ↦ ENNReal.ofReal (M * c₂) * ν Set.univ := by
        filter_upwards [hh_bd, hlam_nn, hlam_bd] with ω hω_h hω_nn hω_c₂
        calc (∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν)
            ≤ ∫⁻ _, ENNReal.ofReal (M * c₂) ∂ν := lintegral_mono fun x ↦ by
              dsimp only [H]
              rw [← ENNReal.ofReal_mul (hh_nn ω x)]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul (hω_h x) (hω_c₂ x) (hω_nn x) hM)
          _ = ENNReal.ofReal (M * c₂) * ν Set.univ := lintegral_const _
      calc (∫⁻ ω, ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν ∂P)
          ≤ ∫⁻ _, ENNReal.ofReal (M * c₂) * ν Set.univ ∂P := lintegral_mono_ae hae_le
        _ = ENNReal.ofReal (M * c₂) * ν Set.univ * P Set.univ := by
            rw [lintegral_const, mul_assoc]
        _ < ∞ := ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)) (measure_lt_top P _)
    have hlhs_lint : (∫⁻ ω, ∫⁻ x, H ω x ∂(N ω) ∂P) < ∞ := hH_eq.symm ▸ hrhs_lint
    have hint_lhs : Integrable (fun ω ↦ ∫ x, h ω x ∂(N ω)) P := by
      have haesm : AEStronglyMeasurable (fun ω ↦ ∫ x, h ω x ∂(N ω)) P :=
        hh_meas.stronglyMeasurable.aestronglyMeasurable_integral_measure hN
          (hNfin.mono fun _ hω ↦ hω.ne)
      refine ⟨haesm, ?_⟩
      have hae_eq : (fun ω ↦ ‖∫ x, h ω x ∂(N ω)‖ₑ) =ᵐ[P] fun ω ↦ ∫⁻ x, H ω x ∂(N ω) := by
        filter_upwards [hae_int_N] with ω hω_int
        rw [← ofReal_norm, Real.norm_of_nonneg (integral_nonneg (hh_nn ω)),
          integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hh_nn ω))
            hω_int.aestronglyMeasurable,
          ENNReal.ofReal_toReal]
        exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hh_nn ω))).1
          hω_int.hasFiniteIntegral |>.ne
      rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hae_eq]
      exact hlhs_lint
    have heq_bochner :
        (∫ ω, (∫ x, h ω x ∂(N ω)) ∂P) = ∫ ω, (∫ x, h ω x * lam ω x ∂ν) ∂P := by
      rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun ω ↦ integral_nonneg (hh_nn ω))
          hint_lhs.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae
          (by filter_upwards [hlam_nn] with ω hω; exact integral_nonneg fun x ↦
            mul_nonneg (hh_nn ω x) (hω x))
          hint_rhs.aestronglyMeasurable]
      have hlhs_congr :
          (fun ω ↦ ENNReal.ofReal (∫ x, h ω x ∂(N ω))) =ᵐ[P]
            fun ω ↦ ∫⁻ x, H ω x ∂(N ω) := by
        filter_upwards [hae_int_N] with ω hω_int
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hh_nn ω))
          hω_int.aestronglyMeasurable, ENNReal.ofReal_toReal]
        exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hh_nn ω))).1
          hω_int.hasFiniteIntegral |>.ne
      have hrhs_congr :
          (fun ω ↦ ENNReal.ofReal (∫ x, h ω x * lam ω x ∂ν)) =ᵐ[P]
            fun ω ↦ ∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν := by
        filter_upwards [hh_bd, hlam_nn, hlam_bd] with ω hω_h hω_nn hω_c₂
        have hnn_prod : ∀ x, 0 ≤ h ω x * lam ω x := fun x ↦ mul_nonneg (hh_nn ω x) (hω_nn x)
        have haesm_prod : AEStronglyMeasurable (fun x ↦ h ω x * lam ω x) ν :=
          ((hh_meas.mul hlam_meas).comp
            (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn_prod) haesm_prod]
        have hmul_eq : (fun x ↦ ENNReal.ofReal (h ω x * lam ω x)) =
            fun x ↦ H ω x * ENNReal.ofReal (lam ω x) := by
          ext x; exact ENNReal.ofReal_mul (hh_nn ω x)
        rw [hmul_eq, ENNReal.ofReal_toReal]
        refine ne_of_lt ?_
        calc (∫⁻ x, H ω x * ENNReal.ofReal (lam ω x) ∂ν)
            ≤ ∫⁻ _, ENNReal.ofReal (M * c₂) ∂ν := lintegral_mono fun x ↦ by
              dsimp only [H]
              rw [← ENNReal.ofReal_mul (hh_nn ω x)]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul (hω_h x) (hω_c₂ x) (hω_nn x) hM)
          _ = ENNReal.ofReal (M * c₂) * ν Set.univ := lintegral_const _
          _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)
      rw [lintegral_congr_ae hlhs_congr, lintegral_congr_ae hrhs_congr, hH_eq]
    exact ⟨hae_int_N, hint_lhs, hint_rhs, heq_bochner⟩
  let gPos : Ω → X → ℝ := fun ω x ↦ max (g ω x) 0
  let gNeg : Ω → X → ℝ := fun ω x ↦ max (-g ω x) 0
  have hgPos_meas : Measurable (Function.uncurry gPos) := hg_meas.max measurable_const
  have hgNeg_meas : Measurable (Function.uncurry gNeg) := hg_meas.neg.max measurable_const
  have hgPos_causal : IsCausalProcess timeOf N gPos := fun ω₁ ω₂ x hr ↦ by
    dsimp only [gPos]; rw [hg_causal ω₁ ω₂ x hr]
  have hgNeg_causal : IsCausalProcess timeOf N gNeg := fun ω₁ ω₂ x hr ↦ by
    dsimp only [gNeg]; rw [hg_causal ω₁ ω₂ x hr]
  have hgPos_bd : ∀ᵐ ω ∂P, ∀ x, gPos ω x ≤ M := by
    filter_upwards [hg_bd] with ω hω x
    exact max_le ((le_abs_self _).trans (hω x)) hM
  have hgNeg_bd : ∀ᵐ ω ∂P, ∀ x, gNeg ω x ≤ M := by
    filter_upwards [hg_bd] with ω hω x
    exact max_le ((neg_le_abs _).trans (hω x)) hM
  obtain ⟨hIntN_pos, hIntP_pos, hIntR_pos, hEq_pos⟩ :=
    hpart gPos hgPos_meas hgPos_causal (fun _ _ ↦ le_max_right _ _) hgPos_bd
  obtain ⟨hIntN_neg, hIntP_neg, hIntR_neg, hEq_neg⟩ :=
    hpart gNeg hgNeg_meas hgNeg_causal (fun _ _ ↦ le_max_right _ _) hgNeg_bd
  have hg_decomp : ∀ ω x, g ω x = gPos ω x - gNeg ω x := fun ω x ↦ by
    dsimp only [gPos, gNeg]
    rcases le_total 0 (g ω x) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  have hprod_int_pos : ∀ ω, (∀ x, gPos ω x ≤ M) → (∀ x, 0 ≤ lam ω x) → (∀ x, lam ω x ≤ c₂) →
      Integrable (fun x ↦ gPos ω x * lam ω x) ν := by
    intro ω hp_bd h_nn h_c₂
    refine ⟨((hgPos_meas.mul hlam_meas).comp
      (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable, ?_⟩
    calc (∫⁻ x, ‖gPos ω x * lam ω x‖ₑ ∂ν)
        ≤ ∫⁻ _, ENNReal.ofReal (M * c₂) ∂ν := lintegral_mono fun x ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (h_nn x))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul (hp_bd x) (h_c₂ x) (h_nn x) hM)
      _ = ENNReal.ofReal (M * c₂) * ν Set.univ := lintegral_const _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)
  have hprod_int_neg : ∀ ω, (∀ x, gNeg ω x ≤ M) → (∀ x, 0 ≤ lam ω x) → (∀ x, lam ω x ≤ c₂) →
      Integrable (fun x ↦ gNeg ω x * lam ω x) ν := by
    intro ω hn_bd h_nn h_c₂
    refine ⟨((hgNeg_meas.mul hlam_meas).comp
      (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable, ?_⟩
    calc (∫⁻ x, ‖gNeg ω x * lam ω x‖ₑ ∂ν)
        ≤ ∫⁻ _, ENNReal.ofReal (M * c₂) ∂ν := lintegral_mono fun x ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (h_nn x))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul (hn_bd x) (h_c₂ x) (h_nn x) hM)
      _ = ENNReal.ofReal (M * c₂) * ν Set.univ := lintegral_const _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν _)
  have hae_int_g : ∀ᵐ ω ∂P, Integrable (g ω) (N ω) := by
    filter_upwards [hIntN_pos, hIntN_neg] with ω hp hn
    have hfun : g ω = fun x ↦ gPos ω x - gNeg ω x := funext (hg_decomp ω)
    rw [hfun]
    exact hp.sub hn
  have hIntP_g : Integrable (fun ω ↦ ∫ x, g ω x ∂(N ω)) P := by
    refine (hIntP_pos.sub hIntP_neg).congr ?_
    filter_upwards [hIntN_pos, hIntN_neg] with ω hp hn
    simp only [Pi.sub_apply]
    rw [← integral_sub hp hn]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hg_decomp ω x).symm)
  have hIntR_g : Integrable (fun ω ↦ ∫ x, g ω x * lam ω x ∂ν) P := by
    refine (hIntR_pos.sub hIntR_neg).congr ?_
    filter_upwards [hgPos_bd, hgNeg_bd, hlam_nn, hlam_bd] with ω hp_bd hn_bd h_nn h_c₂
    simp only [Pi.sub_apply]
    rw [← integral_sub (hprod_int_pos ω hp_bd h_nn h_c₂) (hprod_int_neg ω hn_bd h_nn h_c₂)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only
      rw [hg_decomp ω x, sub_mul])
  have hEq_g : (∫ ω, (∫ x, g ω x ∂(N ω)) ∂P) = ∫ ω, (∫ x, g ω x * lam ω x ∂ν) ∂P := by
    have hlhs_split :
        (∫ ω, (∫ x, g ω x ∂(N ω)) ∂P) =
          (∫ ω, (∫ x, gPos ω x ∂(N ω)) ∂P) - ∫ ω, (∫ x, gNeg ω x ∂(N ω)) ∂P := by
      rw [← integral_sub hIntP_pos hIntP_neg]
      refine integral_congr_ae ?_
      filter_upwards [hIntN_pos, hIntN_neg] with ω hp hn
      rw [← integral_sub hp hn]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hg_decomp ω x)
    have hrhs_split :
        (∫ ω, (∫ x, g ω x * lam ω x ∂ν) ∂P) =
          (∫ ω, (∫ x, gPos ω x * lam ω x ∂ν) ∂P) -
            ∫ ω, (∫ x, gNeg ω x * lam ω x ∂ν) ∂P := by
      rw [← integral_sub hIntR_pos hIntR_neg]
      refine integral_congr_ae ?_
      filter_upwards [hgPos_bd, hgNeg_bd, hlam_nn, hlam_bd] with ω hp_bd hn_bd h_nn h_c₂
      rw [← integral_sub (hprod_int_pos ω hp_bd h_nn h_c₂) (hprod_int_neg ω hn_bd h_nn h_c₂)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only
        rw [hg_decomp ω x, sub_mul])
    rw [hlhs_split, hrhs_split, hEq_pos, hEq_neg]
  exact ⟨hae_int_g, hIntP_g, hIntR_g, hEq_g⟩

/-- **Conditional intensity rate limit given causal history**: for a point process `N` satisfying
`HasCausalConditionalIntensity` on `ℝ × EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) and any
positive-probability causal history event `E` determined by strict past events before `t`, if
`ω ↦ lam ω (t, s)` is integrable on `E`, `ω ↦ lam ω q` is integrable on `E` for `q` near `(t, s)`
with `t ≤ q.1`, and `q ↦ ∫ ω in E, |lam ω q - lam ω (t, s)| ∂P` vanishes as `q → (t, s)` within
`{q | t ≤ q.1}` (allowing self-exciting intensity jumps upon arrivals in `(t, t + Δt)`), then the
normalized conditional expected count
`(∫ ω in E, (N ω).real ([t, t + Δt] × B(s, Δs)) ∂P) / P.real E`
divided by `Δt * volume (B(s, Δs))` converges to `(∫ ω in E, lam ω (t, s) ∂P) / P.real E` as
`(Δt, Δs) → (0⁺, 0⁺)`. -/
theorem tendsto_conditionalIntensity_of_hasCausalConditionalIntensity {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : Ω → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Ω → Measure (ℝ × EuclideanSpace ℝ (Fin d))}
    {E : Set Ω} {t : ℝ} {s : EuclideanSpace ℝ (Fin d)}
    (hInt : HasCausalConditionalIntensity Prod.fst volume P N lam)
    (hE_meas : MeasurableSet E) (hPE_pos : 0 < P E)
    (hE_causal : ∀ ω₁ ω₂,
      (N ω₁).restrict {q | q.1 < t} = (N ω₂).restrict {q | q.1 < t} → (ω₁ ∈ E ↔ ω₂ ∈ E))
    (hlam_int_ts : IntegrableOn (fun ω ↦ lam ω (t, s)) E P)
    (hlam_int_nhds : ∀ᶠ q in nhdsWithin (t, s) {q | t ≤ q.1},
      IntegrableOn (fun ω ↦ lam ω q) E P)
    (hlam_tendsto : Tendsto (fun q ↦ ∫ ω in E, |lam ω q - lam ω (t, s)| ∂P)
      (nhdsWithin (t, s) {q | t ≤ q.1}) (𝓝 0)) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        ((∫ ω in E, (N ω).real (Set.Icc t (t + p.1) ×ˢ Metric.ball s p.2) ∂P) / P.real E) /
          (p.1 * (volume (Metric.ball s p.2)).toReal))
      (nhdsWithin (0, 0) (Set.Ioi 0 ×ˢ Set.Ioi 0))
      (𝓝 ((∫ ω in E, lam ω (t, s) ∂P) / P.real E)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hPE_real_pos : 0 < P.real E :=
    ENNReal.toReal_pos hPE_pos.ne' (measure_ne_top P E)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lim⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlam_tendsto
    ((ε / 2) * P.real E) (mul_pos (half_pos hε) hPE_real_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_int⟩ :=
    Metric.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hlam_int_nhds)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun ⟨Δt, Δs⟩ ⟨hΔt, hΔs⟩ hdist ↦ ?_⟩
  have hdist₁ : dist (Δt, Δs) (0, 0) < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₂ : dist (Δt, Δs) (0, 0) < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
  rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_of_nonneg hΔt.le,
    Real.norm_of_nonneg hΔs.le] at hdist₁ hdist₂
  let Q : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc t (t + Δt) ×ˢ Metric.ball s Δs
  have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_ball
  have hvol_ball_pos : 0 < (volume (Metric.ball s Δs)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume s hΔs).ne' measure_ball_lt_top.ne
  have hden_pos : 0 < Δt * (volume (Metric.ball s Δs)).toReal := mul_pos hΔt hvol_ball_pos
  have hvol_Q_enn :
      volume Q = ENNReal.ofReal (Δt * (volume (Metric.ball s Δs)).toReal) := by
    change (volume.prod volume) (Set.Icc t (t + Δt) ×ˢ Metric.ball s Δs) = _
    rw [Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left,
      ENNReal.ofReal_mul hΔt.le,
      ENNReal.ofReal_toReal (measure_ball_lt_top (x := s) (r := Δs)).ne]
  have hvol_Q : (volume Q).toReal = Δt * (volume (Metric.ball s Δs)).toReal := by
    rw [hvol_Q_enn, ENNReal.toReal_ofReal hden_pos.le]
  have hQ_vol_lt : volume Q < ∞ := by
    rw [hvol_Q_enn]; exact ENNReal.ofReal_lt_top
  have hQ_int : ∀ q ∈ Q, IntegrableOn (fun ω ↦ lam ω q) E P := by
    rintro ⟨τ, ν⟩ ⟨hτ, hν⟩
    have hq_dist : dist (τ, ν) (t, s) < δ₂ := by
      rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
      exact max_lt ((sub_le_iff_le_add'.2 hτ.2).trans_lt ((le_max_left _ _).trans_lt hdist₂))
        (lt_trans (Metric.mem_ball.1 hν) ((le_max_right _ _).trans_lt hdist₂))
    exact hδ₂_int (Metric.mem_ball.2 hq_dist) hτ.1
  have hQ_diff : ∀ q ∈ Q, ∫ ω in E, |lam ω q - lam ω (t, s)| ∂P ≤ (ε / 2) * P.real E := by
    rintro ⟨τ, ν⟩ ⟨hτ, hν⟩
    have hq_dist : dist (τ, ν) (t, s) < δ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1)]
      exact max_lt ((sub_le_iff_le_add'.2 hτ.2).trans_lt ((le_max_left _ _).trans_lt hdist₁))
        (lt_trans (Metric.mem_ball.1 hν) ((le_max_right _ _).trans_lt hdist₁))
    have hlt := hδ₁_lim hτ.1 hq_dist
    rw [Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  rw [hasCausalConditionalIntensity_iff] at hInt
  rcases hInt with ⟨hN_meas, hlam_meas, _, hlam_nn, hcomp⟩
  let H : Ω → ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun ω q ↦ (E ×ˢ Q).indicator 1 (ω, q)
  have hH_meas : Measurable (Function.uncurry H) :=
    measurable_const.indicator (hE_meas.prod hQ_meas)
  have hH_causal : IsCausalProcess Prod.fst N H := by
    intro ω₁ ω₂ q hrest
    by_cases hq : q ∈ Q
    · have hsub : {q' : ℝ × EuclideanSpace ℝ (Fin d) | q'.1 < t} ⊆ {q' | q'.1 < q.1} :=
        fun q' hq' ↦ lt_of_lt_of_le hq' hq.1.1
      have hrest_t : (N ω₁).restrict {q' | q'.1 < t} = (N ω₂).restrict {q' | q'.1 < t} := by
        rw [← Measure.restrict_restrict_of_subset hsub, hrest,
          Measure.restrict_restrict_of_subset hsub]
      have hE_iff := hE_causal ω₁ ω₂ hrest_t
      by_cases hω₁ : ω₁ ∈ E
      · have hω₂ : ω₂ ∈ E := hE_iff.1 hω₁
        simp [H, hω₁, hω₂, hq]
      · have hω₂ : ω₂ ∉ E := fun h ↦ hω₁ (hE_iff.2 h)
        simp [H, hω₁, hω₂, hq]
    · simp [H, hq]
  have hH_eq := hcomp H hH_meas hH_causal
  have hlhs_H : (∫⁻ ω, ∫⁻ q, H ω q ∂(N ω) ∂P) = ∫⁻ ω in E, N ω Q ∂P := by
    rw [← lintegral_indicator hE_meas]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ E
    · have h1 : H ω = Q.indicator (fun _ ↦ 1) := by
        ext q
        by_cases hq : q ∈ Q <;> simp [H, hω, hq]
      rw [h1, lintegral_indicator hQ_meas, setLIntegral_one, Set.indicator_of_mem hω]
    · have h0 : H ω = fun _ ↦ 0 := by ext q; simp [H, hω]
      rw [h0, lintegral_zero, Set.indicator_of_notMem hω]
  have hrhs_H :
      (∫⁻ ω, ∫⁻ q, H ω q * ENNReal.ofReal (lam ω q) ∂volume ∂P) =
        ∫⁻ ω in E, ∫⁻ q in Q, ENNReal.ofReal (lam ω q) ∂volume ∂P := by
    have hinner : ∀ ω,
        (∫⁻ q, H ω q * ENNReal.ofReal (lam ω q)) =
          E.indicator (fun ω ↦ ∫⁻ q in Q, ENNReal.ofReal (lam ω q)) ω := by
      intro ω
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω, ← lintegral_indicator hQ_meas]
        refine lintegral_congr fun q ↦ ?_
        by_cases hq : q ∈ Q <;> simp [H, hω, hq]
      · rw [Set.indicator_of_notMem hω]
        have h0 : (fun q ↦ H ω q * ENNReal.ofReal (lam ω q)) = fun _ ↦ 0 := by
          ext q; simp [H, hω]
        rw [h0, lintegral_zero]
    simp_rw [hinner]
    rw [lintegral_indicator hE_meas]
  have hvolQ_fin : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hQ_vol_lt⟩
  let C₀ : ℝ≥0∞ := ENNReal.ofReal ((ε / 2) * P.real E) + ∫⁻ ω in E, ‖lam ω (t, s)‖ₑ ∂P
  have hC₀_lt : C₀ < ∞ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hlam_int_ts.hasFiniteIntegral⟩
  have hlam_meas_at : ∀ q, Measurable (fun ω ↦ lam ω q) := fun q ↦
    hlam_meas.comp (Measurable.prodMk measurable_id measurable_const)
  have hprod_enorm_lt :
      (∫⁻ p in E ×ˢ Q, ‖Function.uncurry lam p‖ₑ ∂(P.prod volume)) < ∞ := by
    rw [← Measure.prod_restrict, lintegral_prod_symm _ hlam_meas.eNorm.aemeasurable]
    have hq_le : ∀ q ∈ Q,
        (∫⁻ ω in E, ‖lam ω q‖ₑ ∂P) ≤ C₀ := fun q hq ↦ by
      have hdiff_le :
          (∫⁻ ω in E, ‖lam ω q - lam ω (t, s)‖ₑ ∂P) ≤ ENNReal.ofReal ((ε / 2) * P.real E) := by
        have hint_diff : IntegrableOn (fun ω ↦ |lam ω q - lam ω (t, s)|) E P :=
          ((hQ_int q hq).sub hlam_int_ts).abs
        have heq_ofReal :
            (∫⁻ ω in E, ‖lam ω q - lam ω (t, s)‖ₑ ∂P) =
              ENNReal.ofReal (∫ ω in E, |lam ω q - lam ω (t, s)| ∂P) := by
          rw [integral_eq_lintegral_of_nonneg_ae
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            hint_diff.aestronglyMeasurable]
          have hcongr : (fun ω ↦ ‖lam ω q - lam ω (t, s)‖ₑ) =
              fun ω ↦ ENNReal.ofReal |lam ω q - lam ω (t, s)| := by
            ext ω; rw [Real.eNorm_eq_ofReal_abs]
          rw [hcongr, ENNReal.ofReal_toReal]
          have hfin_diff : (∫⁻ ω in E, ENNReal.ofReal |lam ω q - lam ω (t, s)| ∂P) < ∞ := by
            rw [← hcongr]
            exact ((hQ_int q hq).sub hlam_int_ts).hasFiniteIntegral
          exact hfin_diff.ne
        rw [heq_ofReal]
        exact ENNReal.ofReal_le_ofReal (hQ_diff q hq)
      calc (∫⁻ ω in E, ‖lam ω q‖ₑ ∂P)
          ≤ ∫⁻ ω in E, (‖lam ω q - lam ω (t, s)‖ₑ + ‖lam ω (t, s)‖ₑ) ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            calc ‖lam ω q‖ₑ = ‖(lam ω q - lam ω (t, s)) + lam ω (t, s)‖ₑ := by ring_nf
              _ ≤ ‖lam ω q - lam ω (t, s)‖ₑ + ‖lam ω (t, s)‖ₑ := eNorm_add_le _ _
        _ = (∫⁻ ω in E, ‖lam ω q - lam ω (t, s)‖ₑ ∂P) + ∫⁻ ω in E, ‖lam ω (t, s)‖ₑ ∂P :=
            lintegral_add_left ((hlam_meas_at q).sub (hlam_meas_at (t, s))).eNorm _
        _ ≤ C₀ := add_le_add hdiff_le le_rfl
    calc (∫⁻ q in Q, ∫⁻ ω in E, ‖lam ω q‖ₑ ∂P ∂volume)
        ≤ ∫⁻ _ in Q, C₀ ∂volume :=
          setLIntegral_mono measurable_const fun q hq ↦ hq_le q hq
      _ = C₀ * volume Q := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top hC₀_lt hQ_vol_lt
  have hprod_int : Integrable (Function.uncurry lam) ((P.restrict E).prod (volume.restrict Q)) := by
    refine ⟨hlam_meas.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, Measure.prod_restrict] using hprod_enorm_lt
  have hrhs_eq_prod :
      (∫⁻ ω in E, ∫⁻ q in Q, ENNReal.ofReal (lam ω q) ∂volume ∂P) =
        ∫⁻ p in E ×ˢ Q, ‖Function.uncurry lam p‖ₑ ∂(P.prod volume) := by
    have hae_nn : (fun ω ↦ ∫⁻ q in Q, ENNReal.ofReal (lam ω q) ∂volume) =ᵐ[P.restrict E]
        fun ω ↦ ∫⁻ q in Q, ‖lam ω q‖ₑ ∂volume := by
      filter_upwards [ae_restrict_of_ae hlam_nn] with ω hω
      refine lintegral_congr fun q ↦ ?_
      rw [Real.eNorm_of_nonneg (hω q)]
    rw [lintegral_congr_ae hae_nn, ← Measure.prod_restrict,
      lintegral_prod _ hlam_meas.eNorm.aemeasurable]
    rfl
  have hE_NQ_lt : (∫⁻ ω in E, N ω Q ∂P) < ∞ := by
    rw [← hlhs_H, hH_eq, hrhs_H, hrhs_eq_prod]
    exact hprod_enorm_lt
  have hae_fin : ∀ᵐ ω ∂(P.restrict E), N ω Q < ∞ :=
    ae_lt_top ((Measure.measurable_coe hQ_meas).comp hN_meas) hE_NQ_lt.ne
  have hmeas_real : Measurable (fun ω ↦ (N ω).real Q) :=
    ((Measure.measurable_coe hQ_meas).comp hN_meas).ennreal_toReal
  have hexp_E :
      ∫ ω in E, (N ω).real Q ∂P = ∫ q in Q, (∫ ω in E, lam ω q ∂P) ∂volume := by
    have hprod_nn : ∀ᵐ p ∂((P.restrict E).prod (volume.restrict Q)),
        0 ≤ Function.uncurry lam p := by
      rw [Measure.prod_restrict]
      have hset : MeasurableSet
          {p : Ω × ℝ × EuclideanSpace ℝ (Fin d) | 0 ≤ Function.uncurry lam p} :=
        measurableSet_le measurable_const hlam_meas
      have hprod_ae : ∀ᵐ p ∂(P.prod volume), 0 ≤ Function.uncurry lam p :=
        (Measure.ae_prod_iff_ae_ae hset).2 (by
          filter_upwards [hlam_nn] with ω hω
          exact Filter.Eventually.of_forall fun q ↦ hω q)
      exact ae_restrict_of_ae hprod_ae
    have hlhs_ofReal :
        ENNReal.ofReal (∫ ω in E, (N ω).real Q ∂P) = ∫⁻ ω in E, N ω Q ∂P := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
        hmeas_real.aestronglyMeasurable.restrict]
      have hae_ofReal : (fun ω ↦ ENNReal.ofReal ((N ω).real Q)) =ᵐ[P.restrict E]
          fun ω ↦ N ω Q := by
        filter_upwards [hae_fin] with ω hω
        rw [measureReal_def, ENNReal.ofReal_toReal hω.ne]
      rw [lintegral_congr_ae hae_ofReal, ENNReal.ofReal_toReal hE_NQ_lt.ne]
    have hrhs_ofReal :
        ENNReal.ofReal (∫ p in E ×ˢ Q, Function.uncurry lam p ∂(P.prod volume)) =
          ∫⁻ ω in E, N ω Q ∂P := by
      have hcongr : (fun p ↦ ENNReal.ofReal (Function.uncurry lam p)) =ᵐ[
          (P.restrict E).prod (volume.restrict Q)] fun p ↦ ‖Function.uncurry lam p‖ₑ := by
        filter_upwards [hprod_nn] with p hp
        exact (Real.eNorm_of_nonneg hp).symm
      have hfin_ofReal :
          (∫⁻ p, ENNReal.ofReal (Function.uncurry lam p)
            ∂((P.restrict E).prod (volume.restrict Q))) ≠ ∞ := by
        rw [lintegral_congr_ae hcongr]
        exact hprod_int.hasFiniteIntegral.ne
      rw [← Measure.prod_restrict, integral_eq_lintegral_of_nonneg_ae hprod_nn
        hlam_meas.aestronglyMeasurable, ENNReal.ofReal_toReal hfin_ofReal,
        lintegral_congr_ae hcongr, Measure.prod_restrict, ← hrhs_eq_prod, ← hrhs_H, ← hH_eq,
        hlhs_H]
    have heq_prod :
        ∫ ω in E, (N ω).real Q ∂P =
          ∫ p in E ×ˢ Q, Function.uncurry lam p ∂(P.prod volume) := by
      refine (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun _ ↦ measureReal_nonneg) ?_).1 (hlhs_ofReal.trans hrhs_ofReal.symm)
      rw [← Measure.prod_restrict]
      exact integral_nonneg_of_ae hprod_nn
    rw [heq_prod, ← Measure.prod_restrict, integral_prod_symm _ hprod_int]
    rfl
  have hint_q : IntegrableOn (fun q ↦ ∫ ω in E, lam ω q ∂P) Q volume :=
    hprod_int.integral_prod_right
  let μE : ℝ := ∫ ω in E, lam ω (t, s) ∂P
  have hconst_q : IntegrableOn (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ μE) Q volume :=
    integrableOn_const hQ_vol_lt.ne
  have hden_total_pos : 0 < P.real E * (Δt * (volume (Metric.ball s Δs)).toReal) :=
    mul_pos hPE_real_pos hden_pos
  have hint_diff :
      ((∫ ω in E, (N ω).real Q ∂P) / P.real E) / (Δt * (volume (Metric.ball s Δs)).toReal) -
          μE / P.real E =
        (∫ q in Q, ((∫ ω in E, lam ω q ∂P) - μE)) /
          (P.real E * (Δt * (volume (Metric.ball s Δs)).toReal)) := by
    have hconst_eq :
        ∫ _ in Q, μE = (Δt * (volume (Metric.ball s Δs)).toReal) * μE := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol_Q]
    rw [hexp_E, div_div, integral_sub hint_q hconst_q, hconst_eq, sub_div,
      mul_comm (Δt * (volume (Metric.ball s Δs)).toReal) μE,
      mul_div_mul_right μE (P.real E) hden_pos.ne']
  have hint_norm :
      ‖∫ q in Q, ((∫ ω in E, lam ω q ∂P) - μE)‖ ≤
        (volume Q).toReal * ((ε / 2) * P.real E) := by
    have hbd : ∀ q ∈ Q, ‖(∫ ω in E, lam ω q ∂P) - μE‖ ≤ (ε / 2) * P.real E := fun q hq ↦ by
      rw [show (∫ ω in E, lam ω q ∂P) - μE = ∫ ω in E, (lam ω q - lam ω (t, s)) ∂P from
        (integral_sub (hQ_int q hq) hlam_int_ts).symm]
      calc ‖∫ ω in E, (lam ω q - lam ω (t, s)) ∂P‖
          ≤ ∫ ω in E, ‖lam ω q - lam ω (t, s)‖ ∂P := norm_integral_le_integral_norm _
        _ = ∫ ω in E, |lam ω q - lam ω (t, s)| ∂P := by simp only [Real.norm_eq_abs]
        _ ≤ (ε / 2) * P.real E := hQ_diff q hq
    calc ‖∫ q in Q, ((∫ ω in E, lam ω q ∂P) - μE)‖
        ≤ ∫ q in Q, ‖(∫ ω in E, lam ω q ∂P) - μE‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Q, ((ε / 2) * P.real E) ∂volume :=
        setIntegral_mono_on (hint_q.sub hconst_q).norm
          (integrableOn_const hQ_vol_lt.ne) hQ_meas hbd
      _ = (volume Q).toReal * ((ε / 2) * P.real E) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def]
  rw [dist_eq_norm, hint_diff, norm_div, Real.norm_of_nonneg hden_total_pos.le,
    div_lt_iff₀ hden_total_pos]
  calc ‖∫ q in Q, ((∫ ω in E, lam ω q ∂P) - μE)‖
      ≤ (volume Q).toReal * ((ε / 2) * P.real E) := hint_norm
    _ = (ε / 2) * (P.real E * (Δt * (volume (Metric.ball s Δs)).toReal)) := by
      rw [hvol_Q]; ring
    _ < ε * (P.real E * (Δt * (volume (Metric.ball s Δs)).toReal)) :=
      mul_lt_mul_of_pos_right (half_lt_self hε) hden_total_pos

/-- Specialization of `tendsto_conditionalIntensity_of_hasCausalConditionalIntensity` when the
conditional intensity at the evaluation point `(t, s)` equals a deterministic value `lam₀` on the
causal history event `E` (without constraining `lam ω q` at future times `q.1 > t`). -/
theorem tendsto_conditionalIntensity_of_hasCausalConditionalIntensity_eq {d : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : Ω → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {N : Ω → Measure (ℝ × EuclideanSpace ℝ (Fin d))}
    {E : Set Ω} {t : ℝ} {s : EuclideanSpace ℝ (Fin d)} {lam₀ : ℝ}
    (hInt : HasCausalConditionalIntensity Prod.fst volume P N lam)
    (hE_meas : MeasurableSet E) (hPE_pos : 0 < P E)
    (hE_causal : ∀ ω₁ ω₂,
      (N ω₁).restrict {q | q.1 < t} = (N ω₂).restrict {q | q.1 < t} → (ω₁ ∈ E ↔ ω₂ ∈ E))
    (hlam_at : ∀ ω ∈ E, lam ω (t, s) = lam₀)
    (hlam_int_nhds : ∀ᶠ q in nhdsWithin (t, s) {q | t ≤ q.1},
      IntegrableOn (fun ω ↦ lam ω q) E P)
    (hlam_tendsto : Tendsto (fun q ↦ ∫ ω in E, |lam ω q - lam₀| ∂P)
      (nhdsWithin (t, s) {q | t ≤ q.1}) (𝓝 0)) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        ((∫ ω in E, (N ω).real (Set.Icc t (t + p.1) ×ˢ Metric.ball s p.2) ∂P) / P.real E) /
          (p.1 * (volume (Metric.ball s p.2)).toReal))
      (nhdsWithin (0, 0) (Set.Ioi 0 ×ˢ Set.Ioi 0))
      (𝓝 lam₀) := by
  have hPE_real_pos : 0 < P.real E :=
    ENNReal.toReal_pos hPE_pos.ne' (measure_ne_top P E)
  have hlam_int_ts : IntegrableOn (fun ω ↦ lam ω (t, s)) E P :=
    (integrableOn_const (measure_ne_top P E) (C := lam₀)).congr_fun
      (fun ω hω ↦ (hlam_at ω hω).symm) hE_meas
  have hlim_eq : (∫ ω in E, lam ω (t, s) ∂P) / P.real E = lam₀ := by
    rw [setIntegral_congr_fun hE_meas hlam_at, setIntegral_const, smul_eq_mul,
      mul_div_cancel_left₀ _ hPE_real_pos.ne']
  have htend_congr :
      (fun q ↦ ∫ ω in E, |lam ω q - lam ω (t, s)| ∂P) =
        fun q ↦ ∫ ω in E, |lam ω q - lam₀| ∂P := by
    ext q
    exact setIntegral_congr_fun hE_meas fun ω hω ↦ by rw [hlam_at ω hω]
  rw [← hlim_eq]
  exact tendsto_conditionalIntensity_of_hasCausalConditionalIntensity hd hInt hE_meas hPE_pos
    hE_causal hlam_int_ts hlam_int_nhds (htend_congr ▸ hlam_tendsto)


private abbrev S1 := EuclideanSpace ℝ (Fin 1)
private abbrev Q1 := ℝ × S1
private abbrev Ω4 := ℝ × ℝ × ℝ × ℝ

private def mkS1 (y : ℝ) : S1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ y)
private def mkQ1 (u y : ℝ) : Q1 := (u, mkS1 y)

private def expMeasure (r : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (r * Real.exp (-r * t)))

private def unif01 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
private def P4 : Measure Ω4 := (expMeasure 1).prod (unif01.prod ((expMeasure 2).prod unif01))

private lemma expMeasure_Ioi (r : ℝ) (hr : 0 < r) (a : ℝ) (ha : 0 ≤ a) :
    expMeasure r (Set.Ioi a) = ENNReal.ofReal (Real.exp (-r * a)) := by
  unfold expMeasure
  rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (fun _ hx ↦ lt_of_le_of_lt ha hx)]
  have hnn : ∀ x ∈ Set.Ioi a, 0 ≤ r * Real.exp (-r * x) := fun _ _ ↦ by positivity
  have hd : ∀ x ∈ Set.Ioi a,
      HasDerivAt (fun u ↦ -Real.exp (-r * u)) (r * Real.exp (-r * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun u ↦ -r * u) (-r) x := by simpa using (hasDerivAt_id x).const_mul (-r)
    have h2 : HasDerivAt (fun u ↦ -Real.exp (-r * u)) (-(Real.exp (-r * x) * -r)) x := (h1.exp).neg
    rwa [show -(Real.exp (-r * x) * -r) = r * Real.exp (-r * x) by ring] at h2
  have htend : Tendsto (fun u ↦ -Real.exp (-r * u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_id)).neg
  have hcont : ContinuousWithinAt (fun u ↦ -Real.exp (-r * u)) (Set.Ici a) a :=
    (by fun_prop : ContinuousAt (fun u ↦ -Real.exp (-r * u)) a).continuousWithinAt
  rw [← ofReal_integral_eq_lintegral_ofReal
      (MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont hd hnn htend)
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn),
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont hd hnn htend]; simp

private lemma isProbExp (r : ℝ) (hr : 0 < r) : IsProbabilityMeasure (expMeasure r) := ⟨by
  have h := expMeasure_Ioi r hr 0 le_rfl
  unfold expMeasure at h ⊢
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_self] at h
  simpa using h⟩

private lemma isProbUnif : IsProbabilityMeasure unif01 := ⟨by simp [unif01, Real.volume_Ioo]⟩

private lemma isProbP4 : IsProbabilityMeasure P4 := by
  have := isProbExp 1 one_pos; have := isProbExp 2 (by norm_num); have := isProbUnif
  unfold P4; infer_instance

private def ev1 (ω : Ω4) : Prop := 0 < ω.1 ∧ ω.1 < 1 ∧ 0 < ω.2.1 ∧ ω.2.1 < 1
private def ev2 (ω : Ω4) : Prop :=
  ev1 ω ∧ 0 < ω.2.2.1 ∧ ω.1 + ω.2.2.1 < 1 ∧ 0 < ω.2.2.2 ∧ ω.2.2.2 < 1

private def N1 (ω : Ω4) : Measure Q1 := by
  classical
  exact if ev1 ω then Measure.dirac (mkQ1 ω.1 ω.2.1) else 0
private def N2 (ω : Ω4) : Measure Q1 := by
  classical
  exact if ev2 ω then Measure.dirac (mkQ1 (ω.1 + ω.2.2.1) ω.2.2.2) else 0
private def N4 (ω : Ω4) : Measure Q1 := N1 ω + N2 ω

private def inBox (q : Q1) : Prop := q.1 ∈ Set.Icc (0 : ℝ) 1 ∧ q.2 0 ∈ Set.Icc (0 : ℝ) 1

private def lam4 (ω : Ω4) (q : Q1) : ℝ := by
  classical
  exact if inBox q then
    if (N4 ω).restrict {q' : Q1 | q'.1 < q.1} Set.univ = 0 then 1
    else if (N4 ω).restrict {q' : Q1 | q'.1 < q.1} Set.univ = 1 then 2 else 0
  else 0

private lemma lam4_causal : IsCausalProcess Prod.fst N4 lam4 := by
  rw [isCausalProcess_iff]; intro ω₁ ω₂ q hres; simp only [lam4, hres]

private lemma lam4_nonneg (ω : Ω4) (q : Q1) : 0 ≤ lam4 ω q := by unfold lam4; split_ifs <;> norm_num
private lemma lam4_le_two (ω : Ω4) (q : Q1) : lam4 ω q ≤ 2 := by unfold lam4; split_ifs <;> norm_num

private lemma N4_past_cnt (ω : Ω4) (q : Q1) [Decidable (ev1 ω ∧ ω.1 < q.1)]
    [Decidable (ev2 ω ∧ ω.1 + ω.2.2.1 < q.1)] :
    (N4 ω).restrict {q' : Q1 | q'.1 < q.1} Set.univ =
      (if ev1 ω ∧ ω.1 < q.1 then (1 : ℝ≥0∞) else 0) +
      (if ev2 ω ∧ ω.1 + ω.2.2.1 < q.1 then (1 : ℝ≥0∞) else 0) := by
  classical
  have hm : MeasurableSet {q' : Q1 | q'.1 < q.1} := measurableSet_lt measurable_fst measurable_const
  simp only [N4, N1, N2, Measure.restrict_add, add_apply, Measure.restrict_apply_univ]
  congr 1
  · by_cases he1 : ev1 ω
    · simp only [he1, ↓reduceIte, Measure.dirac_apply' _ hm]
      by_cases hl : ω.1 < q.1 <;> simp [mkQ1, Set.indicator, hl]
    · simp [he1]
  · by_cases he2 : ev2 ω
    · simp only [he2, ↓reduceIte, Measure.dirac_apply' _ hm]
      by_cases hl : ω.1 + ω.2.2.1 < q.1 <;> simp [mkQ1, Set.indicator, hl]
    · simp [he2]

private lemma lam4_at_zero (ω : Ω4) : lam4 ω (mkQ1 0 (1 / 2)) = 1 := by
  classical
  have hbox : inBox (mkQ1 0 (1 / 2)) := by
    simp only [inBox, mkQ1, mkS1, Set.mem_Icc, EuclideanSpace.equiv, ContinuousLinearEquiv.symm]
    norm_num
  have h1 : ¬ (ev1 ω ∧ ω.1 < (mkQ1 0 (1 / 2)).1) := fun ⟨he, hl⟩ ↦ by
    simp [mkQ1] at hl; linarith [he.1]
  have h2 : ¬ (ev2 ω ∧ ω.1 + ω.2.2.1 < (mkQ1 0 (1 / 2)).1) := fun ⟨he, hl⟩ ↦ by
    simp [mkQ1] at hl; linarith [he.1.1, he.2.1]
  have hcnt : (N4 ω).restrict {q' : Q1 | q'.1 < (mkQ1 0 (1 / 2)).1} Set.univ = 0 := by
    rw [N4_past_cnt]; simp only [h1, h2, ↓reduceIte, add_zero]
  simp only [lam4, hbox, hcnt, ↓reduceIte]

private lemma lam4_jumps_up (Δt : ℝ) (hΔ0 : 0 < Δt) (hΔ1 : Δt ≤ 1) :
    let ω_jump : Ω4 := (Δt / 2, 1 / 2, 1, 1 / 2)
    let ω_quiet : Ω4 := (2, 1 / 2, 1, 1 / 2)
    lam4 ω_jump (mkQ1 Δt (1 / 2)) = 2 ∧ lam4 ω_quiet (mkQ1 Δt (1 / 2)) = 1 := by
  classical
  intro ω_jump ω_quiet
  have hbox : inBox (mkQ1 Δt (1 / 2)) := by
    simp only [inBox, mkQ1, mkS1, Set.mem_Icc, EuclideanSpace.equiv, ContinuousLinearEquiv.symm]
    exact ⟨⟨hΔ0.le, hΔ1⟩, by norm_num, by norm_num⟩
  have he1 : ev1 ω_jump := by simp only [ev1, ω_jump]; norm_num; constructor <;> linarith
  have h1 : ω_jump.1 < (mkQ1 Δt (1 / 2)).1 := by dsimp [ω_jump, mkQ1]; linarith
  have hne2 : ¬ ev2 ω_jump := fun h ↦ by simp only [ev2, ω_jump] at h; linarith [h.2.2.1]
  have hnq1 : ¬ ev1 ω_quiet := by simp [ev1, ω_quiet]
  have hnq2 : ¬ ev2 ω_quiet := fun h ↦ hnq1 h.1
  have hcj : (N4 ω_jump).restrict {q' : Q1 | q'.1 < (mkQ1 Δt (1 / 2)).1} Set.univ = 1 := by
    rw [N4_past_cnt]; simp only [he1, h1, and_self, hne2, false_and, ↓reduceIte, add_zero]
  have hcq : (N4 ω_quiet).restrict {q' : Q1 | q'.1 < (mkQ1 Δt (1 / 2)).1} Set.univ = 0 := by
    rw [N4_past_cnt]; simp only [hnq1, hnq2, false_and, ↓reduceIte, add_zero]
  exact ⟨by simp only [lam4, hbox, hcj, ↓reduceIte, one_ne_zero],
    by simp only [lam4, hbox, hcq, ↓reduceIte]⟩

private lemma measurableSet_ev1 : MeasurableSet {ω : Ω4 | ev1 ω} := by
  rw [show {ω : Ω4 | ev1 ω} = ({ω : Ω4 | 0 < ω.1} ∩ {ω : Ω4 | ω.1 < 1}) ∩
      ({ω : Ω4 | 0 < ω.2.1} ∩ {ω : Ω4 | ω.2.1 < 1}) by ext ω; simp [ev1, and_assoc]]
  exact ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst measurable_const)).inter
    ((measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) measurable_const))

private lemma measurableSet_ev2 : MeasurableSet {ω : Ω4 | ev2 ω} := by
  rw [show {ω : Ω4 | ev2 ω} = {ω : Ω4 | ev1 ω} ∩
      ({ω : Ω4 | 0 < ω.2.2.1} ∩ {ω : Ω4 | ω.1 + ω.2.2.1 < 1}) ∩
      ({ω : Ω4 | 0 < ω.2.2.2} ∩ {ω : Ω4 | ω.2.2.2 < 1}) by ext ω; simp [ev2, and_assoc]]
  exact (measurableSet_ev1.inter ((measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) measurable_const))).inter
    ((measurableSet_lt measurable_const (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) measurable_const))

private lemma measurableSet_inBox : MeasurableSet {q : Q1 | inBox q} :=
  (measurableSet_Icc.preimage measurable_fst).inter (measurableSet_Icc.preimage
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable.comp measurable_snd))

private lemma measurableSet_past1 : MeasurableSet {p : Ω4 × Q1 | ev1 p.1 ∧ p.1.1 < p.2.1} :=
  (measurableSet_ev1.preimage measurable_fst).inter
    (measurableSet_lt (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd))

private lemma measurableSet_past2 :
    MeasurableSet {p : Ω4 × Q1 | ev2 p.1 ∧ p.1.1 + p.1.2.2.1 < p.2.1} :=
  (measurableSet_ev2.preimage measurable_fst).inter
    (measurableSet_lt (by fun_prop) (measurable_fst.comp measurable_snd))

@[fun_prop]
private lemma measurable_mkQ1 : Measurable (fun p : ℝ × ℝ ↦ mkQ1 p.1 p.2) :=
  Measurable.prodMk measurable_fst (((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_id)).measurable.comp measurable_snd)

private lemma measurable_uncurry_app {α : Type*} [MeasurableSpace α] {H : Ω4 → Q1 → ℝ≥0∞}
    (hH : Measurable (Function.uncurry H)) {f : α → Ω4} {g : α → Q1}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ H (f a) (g a)) :=
  hH.comp (hf.prodMk hg)

private lemma measurable_N4 : Measurable N4 :=
  (Measurable.ite measurableSet_ev1
    (Measure.measurable_dirac.comp (measurable_mkQ1.comp (by fun_prop :
      Measurable (fun ω : Ω4 ↦ (ω.1, ω.2.1))))) measurable_const).add
  (Measurable.ite measurableSet_ev2
    (Measure.measurable_dirac.comp (measurable_mkQ1.comp (by fun_prop :
      Measurable (fun ω : Ω4 ↦ (ω.1 + ω.2.2.1, ω.2.2.2))))) measurable_const)

private lemma measurable_uncurry_lam4 : Measurable (Function.uncurry lam4) := by
  classical
  have heq : Function.uncurry lam4 = fun p : Ω4 × Q1 ↦ if inBox p.2 then
      if ¬ (ev1 p.1 ∧ p.1.1 < p.2.1) then 1
      else if ¬ (ev2 p.1 ∧ p.1.1 + p.1.2.2.1 < p.2.1) then 2 else 0 else 0 := by
    funext ⟨ω, q⟩; simp only [Function.uncurry, lam4, N4_past_cnt]
    by_cases hb : inBox q
    · simp only [hb, ↓reduceIte]
      by_cases c1 : ev1 ω ∧ ω.1 < q.1
      · by_cases c2 : ev2 ω ∧ ω.1 + ω.2.2.1 < q.1 <;> simp [c1, c2]
      · have nc2 : ¬ (ev2 ω ∧ ω.1 + ω.2.2.1 < q.1) := fun ⟨he2, hl⟩ ↦
          c1 ⟨he2.1, lt_trans (lt_add_of_pos_right _ he2.2.1) hl⟩
        simp [c1, nc2]
    · simp only [hb, ↓reduceIte]
  rw [heq]
  exact Measurable.ite (measurableSet_inBox.preimage measurable_snd)
    (Measurable.ite measurableSet_past1.compl measurable_const
      (Measurable.ite measurableSet_past2.compl measurable_const measurable_const)) measurable_const

private lemma lintegral_S1_Icc (g : S1 → ℝ≥0∞) :
    ∫⁻ y : S1 in {y : S1 | y 0 ∈ Set.Icc (0 : ℝ) 1}, g y ∂volume =
      ∫⁻ y in Set.Ioo (0 : ℝ) 1, g (mkS1 y) ∂volume := by
  have hcomp : MeasurePreserving mkS1 volume volume :=
    ((PiLp.volume_preserving_ofLp (ι := Fin 1)).symm
      (e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm)).comp
      (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hemb : MeasurableEmbedding mkS1 :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding.comp
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
  rw [← hcomp.setLIntegral_comp_preimage_emb hemb g {y : S1 | y 0 ∈ Set.Icc (0 : ℝ) 1},
    show mkS1 ⁻¹' {y : S1 | y 0 ∈ Set.Icc (0 : ℝ) 1} = Set.Icc (0 : ℝ) 1 by ext y; simp [mkS1]]
  exact setLIntegral_congr Ioo_ae_eq_Icc.symm

private lemma lintegral_exp1_Ioo {F G : ℝ → ℝ≥0∞} (hG : Measurable G)
    (hFG : ∀ u, F u = if 0 < u ∧ u < 1 then G u else 0) :
    ∫⁻ u, F u ∂expMeasure 1 =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, G u * ENNReal.ofReal (Real.exp (-u)) ∂volume := by
  have hF : Measurable F := by
    rw [show F = fun u ↦ if 0 < u ∧ u < 1 then G u else 0 from funext hFG]
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)) hG measurable_const
  unfold expMeasure
  rw [lintegral_withDensity_eq_lintegral_mul
    (f := fun t : ℝ ↦ ENNReal.ofReal (1 * Real.exp (-1 * t))) _ (by fun_prop) hF]
  simp only [Pi.mul_apply]
  have hc : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ENNReal.ofReal (1 * Real.exp (-1 * u)) * F u =
        (Set.Ioo (0 : ℝ) 1).indicator (fun u ↦ G u * ENNReal.ofReal (Real.exp (-u))) u := by
    refine Eventually.of_forall fun u ↦ ?_; rw [hFG u]
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simp [hu, hu.1, hu.2, mul_comm]
    · have hnot : ¬ (0 < u ∧ u < 1) := hu; simp [hu, hnot]
  have hinter : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 :=
    Set.inter_eq_left.mpr (fun _ hx ↦ hx.1)
  rw [lintegral_congr_ae hc, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, hinter]

private lemma lintegral_exp_tail (r : ℝ) (hr : 0 < r) (a b : ℝ) (hab : a ≤ b) (c : ℝ≥0∞) :
    (∫⁻ t, (if 0 < t ∧ a + t < b then 0 else c) ∂expMeasure r) =
      c * ENNReal.ofReal (Real.exp (-r * (b - a))) := by
  have hm : Measurable (fun t : ℝ ↦ if 0 < t ∧ a + t < b then (0 : ℝ≥0∞) else c) :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt (measurable_const.add measurable_id) measurable_const))
      measurable_const measurable_const
  unfold expMeasure
  rw [lintegral_withDensity_eq_lintegral_mul
    (f := fun t : ℝ ↦ ENNReal.ofReal (r * Real.exp (-r * t))) _ (by fun_prop) hm]
  simp only [Pi.mul_apply]
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ b - a := ae_iff.2 (by simp)
  have hc : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ENNReal.ofReal (r * Real.exp (-r * t)) * (if 0 < t ∧ a + t < b then 0 else c) =
        (Set.Ioi (b - a)).indicator (fun t ↦ c * ENNReal.ofReal (r * Real.exp (-r * t))) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hae] with t ht hneq
    by_cases hgt : b - a < t
    · have hnot : ¬ (0 < t ∧ a + t < b) := fun ⟨_, hl⟩ ↦ by linarith
      simp [hgt, hnot, mul_comm]
    · have hcond : 0 < t ∧ a + t < b := ⟨ht, by linarith [lt_of_le_of_ne (not_lt.mp hgt) hneq]⟩
      simp [hgt, hcond]
  have hinter : Set.Ioi (b - a) ∩ Set.Ioi (0 : ℝ) = Set.Ioi (b - a) :=
    Set.inter_eq_left.mpr (fun _ hx ↦ lt_of_le_of_lt (sub_nonneg.mpr hab) hx)
  rw [lintegral_congr_ae hc, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, hinter, lintegral_const_mul _ (by fun_prop)]
  have hexp := expMeasure_Ioi r hr (b - a) (sub_nonneg.mpr hab)
  unfold expMeasure at hexp
  rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    hinter] at hexp
  rw [hexp]

private lemma lintegral_exp2_shift (u₁ : ℝ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ u₂, (if 0 < u₂ ∧ u₁ + u₂ < 1 then G (u₁ + u₂) else 0) ∂expMeasure 2) =
      ∫⁻ u in Set.Ioo u₁ 1, G u * ENNReal.ofReal (2 * Real.exp (-2 * (u - u₁))) ∂volume := by
  have hm : Measurable (fun u₂ : ℝ ↦ if 0 < u₂ ∧ u₁ + u₂ < 1 then G (u₁ + u₂) else 0) :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt (measurable_const.add measurable_id) measurable_const))
      (hG.comp (measurable_const.add measurable_id)) measurable_const
  unfold expMeasure
  rw [lintegral_withDensity_eq_lintegral_mul
    (f := fun t : ℝ ↦ ENNReal.ofReal (2 * Real.exp (-2 * t))) _ (by fun_prop) hm]
  simp only [Pi.mul_apply]
  have hc : ∀ u₂ : ℝ, ENNReal.ofReal (2 * Real.exp (-2 * u₂)) *
      (if 0 < u₂ ∧ u₁ + u₂ < 1 then G (u₁ + u₂) else 0) =
      (Set.Ioo (0 : ℝ) (1 - u₁)).indicator
        (fun u₂ ↦ G (u₁ + u₂) * ENNReal.ofReal (2 * Real.exp (-2 * u₂))) u₂ := fun u₂ ↦ by
    by_cases hmem : u₂ ∈ Set.Ioo (0 : ℝ) (1 - u₁)
    · have h1 : 0 < u₂ ∧ u₁ + u₂ < 1 := ⟨hmem.1, by linarith [hmem.2]⟩
      simp [hmem, h1, mul_comm]
    · have h1 : ¬ (0 < u₂ ∧ u₁ + u₂ < 1) := fun ⟨a, b⟩ ↦ hmem ⟨a, by linarith⟩
      simp [hmem, h1]
  simp_rw [hc]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) (1 - u₁)) ↦ hx.1)]
  have htrans := lintegral_add_left_eq_self (μ := volume) (fun u ↦ (Set.Ioo u₁ 1).indicator
    (fun u ↦ G u * ENNReal.ofReal (2 * Real.exp (-2 * (u - u₁)))) u) u₁
  rw [lintegral_indicator measurableSet_Ioo] at htrans
  rw [← htrans, ← lintegral_indicator measurableSet_Ioo]; congr 1; funext u₂
  by_cases hmem : u₂ ∈ Set.Ioo (0 : ℝ) (1 - u₁)
  · have hm' : u₁ + u₂ ∈ Set.Ioo u₁ 1 := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    simp [hmem, hm']
  · have hm' : u₁ + u₂ ∉ Set.Ioo u₁ 1 := fun ⟨a, b⟩ ↦ hmem ⟨by linarith, by linarith⟩
    simp [hmem, hm']

private lemma lintegral_P4_ev1_strip {F : Ω4 → ℝ≥0∞} (hF : Measurable F)
    (hsupp : ∀ ω, ¬ (0 < ω.1 ∧ ω.1 < 1) → F ω = 0) :
    ∫⁻ ω, F ω ∂P4 = ∫⁻ u₁ in Set.Ioo (0 : ℝ) 1,
      (∫⁻ s₁ in Set.Ioo (0 : ℝ) 1, ∫⁻ w, F (u₁, s₁, w) ∂((expMeasure 2).prod unif01) ∂volume) *
        ENNReal.ofReal (Real.exp (-u₁)) ∂volume := by
  have := isProbExp 1 one_pos; have := isProbExp 2 (by norm_num); have := isProbUnif
  rw [P4, lintegral_prod _ hF.aemeasurable]
  have h1 : ∀ u₁ : ℝ, ∫⁻ z, F (u₁, z) ∂(unif01.prod ((expMeasure 2).prod unif01)) =
      if 0 < u₁ ∧ u₁ < 1 then
        ∫⁻ s₁ in Set.Ioo (0 : ℝ) 1, ∫⁻ w, F (u₁, s₁, w) ∂((expMeasure 2).prod unif01) ∂volume
      else 0 := fun u₁ ↦ by
    by_cases hu : 0 < u₁ ∧ u₁ < 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
      have hm_z : Measurable (fun z : ℝ × ℝ × ℝ ↦ F (u₁, z)) :=
        hF.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hm_z.aemeasurable]; rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
      simp_rw [fun z ↦ hsupp (u₁, z) hu, lintegral_zero]
  simp_rw [h1]
  have hm_4 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ F (p.1.1, p.1.2, p.2)) :=
    hF.comp (by fun_prop)
  exact lintegral_exp1_Ioo
    (Measurable.lintegral_prod_right' (Measurable.lintegral_prod_right' hm_4)) (fun _ ↦ rfl)

private lemma lintegral_Q1_box {a : ℝ} (ha : 0 ≤ a) {g : Q1 → ℝ≥0∞} (hg : Measurable g)
    [DecidablePred fun q : Q1 ↦ inBox q ∧ a < q.1] :
    (∫⁻ q : Q1, if inBox q ∧ a < q.1 then g q else 0 ∂volume) =
      ∫⁻ u in Set.Ioo a 1, ∫⁻ s in Set.Ioo (0 : ℝ) 1, g (mkQ1 u s) ∂volume ∂volume := by
  classical
  rw [Measure.volume_eq_prod, lintegral_prod]
  swap; · exact (Measurable.ite (measurableSet_inBox.inter
    (measurableSet_lt measurable_const measurable_fst)) hg measurable_const).aemeasurable
  have hu_ae : ∀ᵐ u ∂volume,
      (∫⁻ y : S1, (if inBox (u, y) ∧ a < u then g (u, y) else 0) ∂volume) =
        (Set.Ioo a 1).indicator (fun u ↦ ∫⁻ s in Set.Ioo (0 : ℝ) 1, g (mkQ1 u s) ∂volume) u := by
    filter_upwards [ae_iff.2 (by simp : volume {u : ℝ | ¬ u ≠ 1} = 0)] with u hu_ne
    by_cases hu : u ∈ Set.Ioo a 1
    · rw [Set.indicator_of_mem hu]
      have hind : (fun y : S1 ↦ if inBox (u, y) ∧ a < u then g (u, y) else 0) =
          ({y : S1 | y 0 ∈ Set.Icc (0 : ℝ) 1}).indicator (fun y ↦ g (u, y)) := by
        ext y; simp [inBox, ha.trans hu.1.le, hu.2.le, hu.1, Set.indicator_apply]
      have hmS : MeasurableSet {y : S1 | y 0 ∈ Set.Icc (0 : ℝ) 1} :=
        measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
      rw [hind, lintegral_indicator hmS, lintegral_S1_Icc]; rfl
    · rw [Set.indicator_of_notMem hu]
      have hnot : ¬ (u ∈ Set.Icc (0 : ℝ) 1 ∧ a < u) :=
        fun ⟨hcc, hlt⟩ ↦ hu ⟨hlt, lt_of_le_of_ne hcc.2 hu_ne⟩
      have hz : ∀ y : S1, (if inBox (u, y) ∧ a < u then g (u, y) else 0) = 0 := fun y ↦ by
        rw [ite_eq_right_iff]; rintro ⟨hin, hlt⟩; exact absurd ⟨hin.1, hlt⟩ hnot
      simp [hz]
  rw [lintegral_congr_ae hu_ae, lintegral_indicator measurableSet_Ioo]

private lemma lintegral_Q1_box0 {g : Q1 → ℝ≥0∞} (hg : Measurable g) [DecidablePred inBox] :
    (∫⁻ q : Q1, if inBox q then g q else 0 ∂volume) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1, ∫⁻ s in Set.Ioo (0 : ℝ) 1, g (mkQ1 u s) ∂volume ∂volume := by
  classical
  have hae : (fun q : Q1 ↦ if inBox q then g q else 0) =ᵐ[volume]
      fun q : Q1 ↦ if inBox q ∧ 0 < q.1 then g q else 0 := by
    rw [Measure.volume_eq_prod]
    have hae0 : ∀ᵐ u : ℝ ∂volume, u ≠ (0 : ℝ) := ae_iff.2 (by simp)
    have h0 : ∀ᵐ q : ℝ × S1 ∂(volume.prod volume), q.1 ≠ (0 : ℝ) :=
      (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton (0 : ℝ)).compl.preimage
        measurable_fst)).2 (by
          filter_upwards [ae_iff.2 (by simp : volume {u : ℝ | ¬ u ≠ 0} = 0)] with u hu
          exact Eventually.of_forall fun _ ↦ hu)
    filter_upwards [h0] with q hq
    by_cases h : inBox q
    · simp [h, lt_of_le_of_ne h.1.1 hq.symm]
    · simp [h]
  rw [lintegral_congr_ae hae, lintegral_Q1_box le_rfl hg]

private lemma hasCI_N4 : HasCausalConditionalIntensity Prod.fst volume P4 N4 lam4 := by
  classical
  rw [hasCausalConditionalIntensity_iff]
  refine ⟨measurable_N4, measurable_uncurry_lam4, lam4_causal, Eventually.of_forall lam4_nonneg, ?_⟩
  intro H hH_meas hH_causal
  have := isProbExp 1 one_pos; have := isProbExp 2 (by norm_num)
  have := isProbUnif; have := isProbP4
  let ω₀ : Ω4 := (2, 0, 2, 0)
  have hN0 : N4 ω₀ = 0 := by simp [N4, N1, N2, ev1, ev2, ω₀]
  have hH0 : ∀ ω q, ¬ (ev1 ω ∧ ω.1 < q.1) → H ω q = H ω₀ q := fun ω q hnot ↦ by
    apply (isCausalProcess_iff.mp hH_causal) ω ω₀ q
    rw [hN0, Measure.restrict_zero]; ext s hs; rw [Measure.restrict_apply hs]
    have hm : MeasurableSet (s ∩ {q' : Q1 | q'.1 < q.1}) :=
      hs.inter (measurableSet_lt measurable_fst measurable_const)
    have hne2 : ¬ (ev2 ω ∧ ω.1 + ω.2.2.1 < q.1) := fun ⟨he2, hl⟩ ↦
      hnot ⟨he2.1, lt_trans (lt_add_of_pos_right _ he2.2.1) hl⟩
    simp only [N4, N1, N2, add_apply, FunLike.coe_zero, Pi.zero_apply, add_eq_zero]
    constructor
    · split_ifs with he1
      · rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem]; rintro ⟨_, h⟩; exact hnot ⟨he1, h⟩
      · rfl
    · split_ifs with he2
      · rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem]; rintro ⟨_, h⟩; exact hne2 ⟨he2, h⟩
      · rfl
  have hH1 : ∀ ω q, ev1 ω → ω.1 < q.1 → ¬ (ev2 ω ∧ ω.1 + ω.2.2.1 < q.1) →
      H ω q = H (ω.1, ω.2.1, 2, 0) q := fun ω q he1 _ hnot2 ↦ by
    apply (isCausalProcess_iff.mp hH_causal) ω (ω.1, ω.2.1, 2, 0) q
    ext s hs; rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    have hm : MeasurableSet (s ∩ {q' : Q1 | q'.1 < q.1}) :=
      hs.inter (measurableSet_lt measurable_fst measurable_const)
    have he1' : ev1 (ω.1, ω.2.1, 2, 0) := he1
    have hne2' : ¬ ev2 (ω.1, ω.2.1, 2, 0) := fun h ↦ by linarith [h.1.1, h.2.2.1]
    simp only [N4, N1, N2, add_apply, he1, he1', hne2', ↓reduceIte]
    have hz : (if ev2 ω then Measure.dirac (mkQ1 (ω.1 + ω.2.2.1) ω.2.2.2) else (0 : Measure Q1))
        (s ∩ {q' : Q1 | q'.1 < q.1}) = 0 := by
      split_ifs with he2
      · rw [Measure.dirac_apply' _ hm, Set.indicator_of_notMem]; rintro ⟨_, h⟩; exact hnot2 ⟨he2, h⟩
      · rfl
    simp [hz]
  have hLHS : (∫⁻ ω, ∫⁻ q, H ω q ∂(N4 ω) ∂P4) =
      (∫⁻ ω, ∫⁻ q, H ω q ∂(N1 ω) ∂P4) + (∫⁻ ω, ∫⁻ q, H ω q ∂(N2 ω) ∂P4) := by
    have hpt : ∀ ω, ∫⁻ q, H ω q ∂(N4 ω) = (∫⁻ q, H ω q ∂(N1 ω)) + (∫⁻ q, H ω q ∂(N2 ω)) :=
      fun ω ↦ by simp only [N4]; exact lintegral_add_measure (H ω) (N1 ω) (N2 ω)
    simp_rw [hpt]
    have hm1 : Measurable (fun ω ↦ ∫⁻ q, H ω q ∂(N1 ω)) := by
      rw [show (fun ω ↦ ∫⁻ q, H ω q ∂(N1 ω)) = fun ω ↦ if ev1 ω then H ω (mkQ1 ω.1 ω.2.1) else 0
        from funext fun ω ↦ by
          unfold N1; split_ifs; exacts [lintegral_dirac _ (H ω), lintegral_zero_measure _]]
      exact Measurable.ite measurableSet_ev1
        (measurable_uncurry_app hH_meas measurable_id (by fun_prop)) measurable_const
    exact lintegral_add_left hm1 _
  have hL1 : (∫⁻ ω, ∫⁻ q, H ω q ∂(N1 ω) ∂P4) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        (∫⁻ s in Set.Ioo (0 : ℝ) 1, H ω₀ (mkQ1 u s) ∂volume) * ENNReal.ofReal (Real.exp (-u))
        ∂volume := by
    have hpt : ∀ ω, ∫⁻ q, H ω q ∂(N1 ω) = if ev1 ω then H ω₀ (mkQ1 ω.1 ω.2.1) else 0 := fun ω ↦ by
      unfold N1; split_ifs with h
      · rw [lintegral_dirac _ (H ω)]; exact hH0 ω (mkQ1 ω.1 ω.2.1) (fun ⟨_, hl⟩ ↦ lt_irrefl _ hl)
      · simp
    simp_rw [hpt]
    have hL1m : Measurable (fun ω : Ω4 ↦ if ev1 ω then H ω₀ (mkQ1 ω.1 ω.2.1) else 0) :=
      Measurable.ite measurableSet_ev1
        (measurable_uncurry_app hH_meas measurable_const (by fun_prop)) measurable_const
    rw [lintegral_P4_ev1_strip hL1m
      (fun ω h ↦ by have : ¬ ev1 ω := fun he ↦ h ⟨he.1, he.2.1⟩; simp [this])]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ ?_)
    congr 1; unfold unif01
    refine setLIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ ?_)
    have hprob : ((expMeasure 2).prod unif01) Set.univ = 1 := measure_univ
    rw [unif01] at hprob
    rw [show (fun w : ℝ × ℝ ↦ if ev1 (u, s, w) then H ω₀ (mkQ1 u s) else 0) =
        fun _ ↦ H ω₀ (mkQ1 u s) from funext fun _ ↦ by simp [ev1, hu.1, hu.2, hs.1, hs.2],
      lintegral_const, hprob, mul_one]
  have hL2 : (∫⁻ ω, ∫⁻ q, H ω q ∂(N2 ω) ∂P4) =
      ∫⁻ u₁ in Set.Ioo (0 : ℝ) 1, (∫⁻ s₁ in Set.Ioo (0 : ℝ) 1,
        (∫⁻ u in Set.Ioo u₁ 1, (∫⁻ s₂ in Set.Ioo (0 : ℝ) 1, H (u₁, s₁, 2, 0) (mkQ1 u s₂) ∂volume) *
          ENNReal.ofReal (2 * Real.exp (-2 * (u - u₁))) ∂volume) ∂volume) *
          ENNReal.ofReal (Real.exp (-u₁)) ∂volume := by
    have hpt : ∀ ω, ∫⁻ q, H ω q ∂(N2 ω) =
        if ev2 ω then H (ω.1, ω.2.1, 2, 0) (mkQ1 (ω.1 + ω.2.2.1) ω.2.2.2) else 0 := fun ω ↦ by
      unfold N2; split_ifs with h
      · rw [lintegral_dirac _ (H ω)]
        exact hH1 ω (mkQ1 (ω.1 + ω.2.2.1) ω.2.2.2) h.1
          (lt_add_of_pos_right _ h.2.1) (fun ⟨_, hl⟩ ↦ lt_irrefl _ hl)
      · simp
    simp_rw [hpt]
    have hFm : Measurable (fun ω : Ω4 ↦
        if ev2 ω then H (ω.1, ω.2.1, 2, 0) (mkQ1 (ω.1 + ω.2.2.1) ω.2.2.2) else 0) :=
      Measurable.ite measurableSet_ev2
        (measurable_uncurry_app hH_meas (by fun_prop) (by fun_prop)) measurable_const
    rw [lintegral_P4_ev1_strip hFm
      (fun ω h ↦ by have : ¬ ev2 ω := fun he ↦ h ⟨he.1.1, he.1.2.1⟩; simp [this])]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun u₁ hu1 ↦ ?_)
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioo (fun s₁ hs₁ ↦ ?_)
    have hFm_w : Measurable (fun w : ℝ × ℝ ↦
        if ev2 (u₁, s₁, w) then H (u₁, s₁, 2, 0) (mkQ1 (u₁ + w.1) w.2) else 0) :=
      hFm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [lintegral_prod _ hFm_w.aemeasurable]
    trans (∫⁻ u₂, (if 0 < u₂ ∧ u₁ + u₂ < 1 then
        ∫⁻ s₂ in Set.Ioo (0 : ℝ) 1, H (u₁, s₁, 2, 0) (mkQ1 (u₁ + u₂) s₂) ∂volume else 0)
        ∂expMeasure 2)
    · congr 1; funext u₂; by_cases hu2 : 0 < u₂ ∧ u₁ + u₂ < 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hu2)]; unfold unif01
        refine setLIntegral_congr_fun measurableSet_Ioo (fun s₂ hs₂ ↦ ?_)
        simp [ev2, ev1, hu1.1, hu1.2, hs₁.1, hs₁.2, hu2.1, hu2.2, hs₂.1, hs₂.2]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hu2)]
        have hz : ∀ s₂ : ℝ, (if ev2 (u₁, s₁, u₂, s₂) then
            H (u₁, s₁, 2, 0) (mkQ1 (u₁ + u₂) s₂) else 0) = 0 := fun s₂ ↦ by
          have : ¬ ev2 (u₁, s₁, u₂, s₂) := fun h ↦ hu2 ⟨h.2.1, h.2.2.1⟩; simp [this]
        simp_rw [hz]; rw [lintegral_zero]
    · have hmG : Measurable (fun u ↦ ∫⁻ s₂ in Set.Ioo (0 : ℝ) 1,
          H (u₁, s₁, 2, 0) (mkQ1 u s₂) ∂volume) :=
        Measurable.lintegral_prod_right'
          (measurable_uncurry_app hH_meas measurable_const measurable_mkQ1)
      exact lintegral_exp2_shift u₁ hmG
  have hbox_m : MeasurableSet {p : Ω4 × Q1 | inBox p.2} :=
    measurableSet_inBox.preimage measurable_snd
  have hm1 : Measurable (fun p : Ω4 × Q1 ↦
      if inBox p.2 ∧ ¬ (ev1 p.1 ∧ p.1.1 < p.2.1) then H ω₀ p.2 else 0) :=
    Measurable.ite (hbox_m.inter measurableSet_past1.compl)
      (measurable_uncurry_app hH_meas measurable_const measurable_snd) measurable_const
  have hf2 : Measurable (fun p : Ω4 × Q1 ↦ (p.1.1, p.1.2.1, (2 : ℝ), (0 : ℝ))) := by fun_prop
  have hm2 : Measurable (fun p : Ω4 × Q1 ↦
      if inBox p.2 ∧ (ev1 p.1 ∧ p.1.1 < p.2.1) ∧ ¬ (ev2 p.1 ∧ p.1.1 + p.1.2.2.1 < p.2.1) then
        H (p.1.1, p.1.2.1, 2, 0) p.2 * 2 else 0) :=
    Measurable.ite (hbox_m.inter (measurableSet_past1.inter measurableSet_past2.compl))
      ((measurable_uncurry_app hH_meas hf2 measurable_snd).mul measurable_const) measurable_const
  have hRHS_split : ∀ ω q, H ω q * ENNReal.ofReal (lam4 ω q) =
      (if inBox q ∧ ¬ (ev1 ω ∧ ω.1 < q.1) then H ω₀ q else 0) +
      (if inBox q ∧ (ev1 ω ∧ ω.1 < q.1) ∧ ¬ (ev2 ω ∧ ω.1 + ω.2.2.1 < q.1) then
        H (ω.1, ω.2.1, 2, 0) q * 2 else 0) := fun ω q ↦ by
    unfold lam4; rw [N4_past_cnt]
    by_cases hb : inBox q
    · by_cases c1 : ev1 ω ∧ ω.1 < q.1
      · by_cases c2 : ev2 ω ∧ ω.1 + ω.2.2.1 < q.1 <;> simp [hb, c1, c2, hH1 ω q c1.1 c1.2]
      · have nc2 : ¬ (ev2 ω ∧ ω.1 + ω.2.2.1 < q.1) := fun ⟨he2, hl⟩ ↦
          c1 ⟨he2.1, lt_trans (lt_add_of_pos_right _ he2.2.1) hl⟩
        simp [hb, c1, nc2, hH0 ω q c1]
    · simp [hb]
  have hRHS : (∫⁻ ω, ∫⁻ q, H ω q * ENNReal.ofReal (lam4 ω q) ∂volume ∂P4) =
      (∫⁻ ω, ∫⁻ q, (if inBox q ∧ ¬ (ev1 ω ∧ ω.1 < q.1) then H ω₀ q else 0) ∂volume ∂P4) +
      (∫⁻ ω, ∫⁻ q, (if inBox q ∧ (ev1 ω ∧ ω.1 < q.1) ∧ ¬ (ev2 ω ∧ ω.1 + ω.2.2.1 < q.1) then
        H (ω.1, ω.2.1, 2, 0) q * 2 else 0) ∂volume ∂P4) := by
    have hpt : ∀ ω, ∫⁻ q, H ω q * ENNReal.ofReal (lam4 ω q) ∂volume =
        (∫⁻ q, (if inBox q ∧ ¬ (ev1 ω ∧ ω.1 < q.1) then H ω₀ q else 0) ∂volume) +
        (∫⁻ q, (if inBox q ∧ (ev1 ω ∧ ω.1 < q.1) ∧ ¬ (ev2 ω ∧ ω.1 + ω.2.2.1 < q.1) then
          H (ω.1, ω.2.1, 2, 0) q * 2 else 0) ∂volume) := fun ω ↦ by
      simp_rw [hRHS_split]
      exact lintegral_add_left (hm1.comp (measurable_const.prodMk measurable_id)) _
    simp_rw [hpt]; exact lintegral_add_left (Measurable.lintegral_prod_right' hm1) _
  have hR1 : (∫⁻ ω, ∫⁻ q, (if inBox q ∧ ¬ (ev1 ω ∧ ω.1 < q.1) then H ω₀ q else 0) ∂volume ∂P4) =
      ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        (∫⁻ s in Set.Ioo (0 : ℝ) 1, H ω₀ (mkQ1 u s) ∂volume) * ENNReal.ofReal (Real.exp (-u))
        ∂volume := by
    rw [lintegral_lintegral_swap hm1.aemeasurable]
    have hq : ∀ q : Q1,
        (∫⁻ ω, (if inBox q ∧ ¬ (ev1 ω ∧ ω.1 < q.1) then H ω₀ q else 0) ∂P4) =
        if inBox q then H ω₀ q * ENNReal.ofReal (Real.exp (-q.1)) else 0 := fun q ↦ by
      by_cases hb : inBox q
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        have hm1_ω : Measurable (fun ω : Ω4 ↦ if inBox q ∧ ¬ (ev1 ω ∧ ω.1 < q.1) then
            H ω₀ q else 0) := hm1.comp (measurable_id.prodMk measurable_const)
        rw [P4, lintegral_prod _ hm1_ω.aemeasurable]
        have hinner : ∀ u₁ : ℝ, ∫⁻ z, (if inBox q ∧ ¬ (ev1 (u₁, z) ∧ u₁ < q.1) then H ω₀ q else 0)
            ∂(unif01.prod ((expMeasure 2).prod unif01)) =
            if 0 < u₁ ∧ u₁ < q.1 then 0 else H ω₀ q := fun u₁ ↦ by
          have hm1_z : Measurable (fun z : ℝ × ℝ × ℝ ↦
              if inBox q ∧ ¬ (ev1 (u₁, z) ∧ u₁ < q.1) then H ω₀ q else 0) :=
            hm1_ω.comp (measurable_const.prodMk measurable_id)
          rw [lintegral_prod _ hm1_z.aemeasurable]
          have hprob : ∀ x : ℝ, (∫⁻ y : ℝ × ℝ, (if inBox q ∧ ¬ (ev1 (u₁, x, y) ∧ u₁ < q.1)
              then H ω₀ q else 0) ∂((expMeasure 2).prod unif01)) =
              if ¬ (ev1 (u₁, x, 0, 0) ∧ u₁ < q.1) then H ω₀ q else 0 := fun x ↦ by
            rw [show (fun y : ℝ × ℝ ↦ if inBox q ∧ ¬ (ev1 (u₁, x, y) ∧ u₁ < q.1) then H ω₀ q else 0)
              = fun _ ↦ if ¬ (ev1 (u₁, x, 0, 0) ∧ u₁ < q.1) then H ω₀ q else 0 from
                funext fun _ ↦ by simp [hb, ev1], lintegral_const, measure_univ, mul_one]
          simp_rw [hprob]
          by_cases hu : 0 < u₁ ∧ u₁ < q.1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]; unfold unif01
            have h0 : ∀ s₁ ∈ Set.Ioo (0 : ℝ) 1,
                (if ¬ (ev1 (u₁, s₁, 0, 0) ∧ u₁ < q.1) then H ω₀ q else 0) = 0 := fun s₁ hs₁ ↦ by
              simp [ev1, hu.1, hu.2.trans_le hb.1.2, hs₁.1, hs₁.2, hu.2]
            rw [setLIntegral_congr_fun measurableSet_Ioo h0, lintegral_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
            rw [show (fun s₁ : ℝ ↦ if ¬ (ev1 (u₁, s₁, 0, 0) ∧ u₁ < q.1) then H ω₀ q else 0) =
                fun _ ↦ H ω₀ q from funext fun s₁ ↦ by
                  have hnot : ¬ (ev1 (u₁, s₁, 0, 0) ∧ u₁ < q.1) := fun ⟨he, hl⟩ ↦ hu ⟨he.1, hl⟩
                  simp [hnot], lintegral_const, measure_univ, mul_one]
        simp_rw [hinner]
        simpa [sub_zero, mul_one] using lintegral_exp_tail 1 one_pos 0 q.1 hb.1.1 (H ω₀ q)
      · simp [hb]
    simp_rw [hq]
    rw [lintegral_Q1_box0 (g := fun q : Q1 ↦ H ω₀ q * ENNReal.ofReal (Real.exp (-q.1)))
      ((hH_meas.comp (measurable_const.prodMk measurable_id)).mul
        (ENNReal.measurable_ofReal.comp measurable_fst.neg.exp))]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun u _ ↦ ?_); simp only [mkQ1]
    exact lintegral_mul_const _ ((hH_meas.comp (measurable_const.prodMk measurable_id)).comp
      (measurable_mkQ1.comp (measurable_const.prodMk measurable_id)))
  have hR2 : (∫⁻ ω, ∫⁻ q, (if inBox q ∧ (ev1 ω ∧ ω.1 < q.1) ∧
        ¬ (ev2 ω ∧ ω.1 + ω.2.2.1 < q.1) then H (ω.1, ω.2.1, 2, 0) q * 2 else 0) ∂volume ∂P4) =
      ∫⁻ u₁ in Set.Ioo (0 : ℝ) 1, (∫⁻ s₁ in Set.Ioo (0 : ℝ) 1,
        (∫⁻ u in Set.Ioo u₁ 1, (∫⁻ s₂ in Set.Ioo (0 : ℝ) 1, H (u₁, s₁, 2, 0) (mkQ1 u s₂) ∂volume) *
          ENNReal.ofReal (2 * Real.exp (-2 * (u - u₁))) ∂volume) ∂volume) *
          ENNReal.ofReal (Real.exp (-u₁)) ∂volume := by
    rw [lintegral_P4_ev1_strip (Measurable.lintegral_prod_right' hm2)
      (fun ω h ↦ by have hne : ¬ ev1 ω := fun he ↦ h ⟨he.1, he.2.1⟩; simp [hne])]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun u₁ hu1 ↦ ?_)
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioo (fun s₁ hs₁ ↦ ?_)
    have hm2_w : Measurable (fun p : (ℝ × ℝ) × Q1 ↦ if inBox p.2 ∧ (ev1 (u₁, s₁, p.1) ∧
        u₁ < p.2.1) ∧ ¬ (ev2 (u₁, s₁, p.1) ∧ u₁ + p.1.1 < p.2.1) then
        H (u₁, s₁, 2, 0) p.2 * 2 else 0) :=
      hm2.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd)
    rw [lintegral_lintegral_swap hm2_w.aemeasurable]
    have hq : ∀ q : Q1, (∫⁻ w : ℝ × ℝ, (if inBox q ∧ (ev1 (u₁, s₁, w) ∧ u₁ < q.1) ∧
          ¬ (ev2 (u₁, s₁, w) ∧ u₁ + w.1 < q.1) then H (u₁, s₁, 2, 0) q * 2 else 0)
          ∂((expMeasure 2).prod unif01)) =
        if inBox q ∧ u₁ < q.1 then
          H (u₁, s₁, 2, 0) q * ENNReal.ofReal (2 * Real.exp (-2 * (q.1 - u₁))) else 0 := fun q ↦ by
      by_cases hq_in : inBox q ∧ u₁ < q.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hq_in)]
        have hm2_wq : Measurable (fun w : ℝ × ℝ ↦ if inBox q ∧ (ev1 (u₁, s₁, w) ∧ u₁ < q.1) ∧
            ¬ (ev2 (u₁, s₁, w) ∧ u₁ + w.1 < q.1) then H (u₁, s₁, 2, 0) q * 2 else 0) :=
          hm2_w.comp (measurable_id.prodMk measurable_const)
        rw [lintegral_prod _ hm2_wq.aemeasurable]
        trans (∫⁻ u₂, (if 0 < u₂ ∧ u₁ + u₂ < q.1 then 0 else H (u₁, s₁, 2, 0) q * 2)
            ∂expMeasure 2)
        · congr 1; funext u₂; by_cases hc : 0 < u₂ ∧ u₁ + u₂ < q.1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; unfold unif01
            have h0 : ∀ s₂ ∈ Set.Ioo (0 : ℝ) 1, (if inBox q ∧ (ev1 (u₁, s₁, u₂, s₂) ∧ u₁ < q.1) ∧
                ¬ (ev2 (u₁, s₁, u₂, s₂) ∧ u₁ + u₂ < q.1) then
                H (u₁, s₁, 2, 0) q * 2 else 0) = 0 := fun s₂ hs₂ ↦ by
              simp [ev2, ev1, hu1.1, hu1.2, hs₁.1, hs₁.2, hq_in.1, hq_in.2, hc.1,
                hc.2.trans_le hq_in.1.1.2, hs₂.1, hs₂.2, hc.2]
            rw [setLIntegral_congr_fun measurableSet_Ioo h0, lintegral_zero]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
            rw [show (fun s₂ : ℝ ↦ if inBox q ∧ (ev1 (u₁, s₁, u₂, s₂) ∧ u₁ < q.1) ∧
                ¬ (ev2 (u₁, s₁, u₂, s₂) ∧ u₁ + u₂ < q.1) then H (u₁, s₁, 2, 0) q * 2 else 0) =
                fun _ ↦ H (u₁, s₁, 2, 0) q * 2 from funext fun s₂ ↦ by
                  have : ¬ (ev2 (u₁, s₁, u₂, s₂) ∧ u₁ + u₂ < q.1) := fun ⟨he, hl⟩ ↦ hc ⟨he.2.1, hl⟩
                  simp [hq_in.1, hq_in.2, ev1, hu1.1, hu1.2, hs₁.1, hs₁.2, this],
              lintegral_const, measure_univ, mul_one]
        · rw [lintegral_exp_tail 2 (by norm_num) u₁ q.1 hq_in.2.le (H (u₁, s₁, 2, 0) q * 2),
            mul_assoc, show (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * (q.1 - u₁))) =
              ENNReal.ofReal (2 * Real.exp (-2 * (q.1 - u₁))) from by
            rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hq_in)]
        have hz : ∀ w : ℝ × ℝ, (if inBox q ∧ (ev1 (u₁, s₁, w) ∧ u₁ < q.1) ∧
            ¬ (ev2 (u₁, s₁, w) ∧ u₁ + w.1 < q.1) then H (u₁, s₁, 2, 0) q * 2 else 0) = 0 :=
          fun w ↦ by rw [ite_eq_right_iff]; rintro ⟨h1, ⟨_, h2⟩, _⟩; exact absurd ⟨h1, h2⟩ hq_in
        simp_rw [hz]; rw [lintegral_zero]
    trans (∫⁻ q, (if inBox q ∧ u₁ < q.1 then
        H (u₁, s₁, 2, 0) q * ENNReal.ofReal (2 * Real.exp (-2 * (q.1 - u₁))) else 0) ∂volume)
    · congr 1; funext q; exact hq q
    rw [lintegral_Q1_box hu1.1.le
      (g := fun q : Q1 ↦ H (u₁, s₁, 2, 0) q * ENNReal.ofReal (2 * Real.exp (-2 * (q.1 - u₁))))
      ((hH_meas.comp (measurable_const.prodMk measurable_id)).mul (by fun_prop))]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun u _ ↦ ?_); simp only [mkQ1]
    exact lintegral_mul_const _ ((hH_meas.comp (measurable_const.prodMk measurable_id)).comp
      (measurable_mkQ1.comp (measurable_const.prodMk measurable_id)))
  rw [hLHS, hRHS, hL1, hL2, hR1, hR2]

/-- Non-vacuity witness for `tendsto_conditionalIntensity_of_hasCausalConditionalIntensity` and
`_eq`: a genuine continuous-time self-exciting 2-arrival point process on `[0, 1]^2` whose causal
intensity jumps from `1` to `2` upon an arrival inside `(0, Δt)`. -/
theorem tendsto_conditionalIntensity_selfExciting_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → Measure (ℝ × EuclideanSpace ℝ (Fin 1)))
      (lam : Ω → (ℝ × EuclideanSpace ℝ (Fin 1)) → ℝ) (s : EuclideanSpace ℝ (Fin 1)),
      HasCausalConditionalIntensity Prod.fst volume P N lam ∧ (∀ ω, lam ω (0, s) = 1) ∧
      (∀ Δt, 0 < Δt → Δt ≤ 1 → ∃ ω₁ ω₂, lam ω₁ (Δt, s) ≠ lam ω₂ (Δt, s)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ ((∫ ω in Set.univ,
          (N ω).real (Set.Icc 0 (0 + p.1) ×ˢ Metric.ball s p.2) ∂P) / P.real Set.univ) /
          (p.1 * (volume (Metric.ball s p.2)).toReal))
        (nhdsWithin (0, 0) (Set.Ioi 0 ×ˢ Set.Ioi 0)) (𝓝 1) := by
  classical
  have : IsProbabilityMeasure P4 := isProbP4
  refine ⟨Ω4, inferInstance, P4, isProbP4, N4, lam4, mkS1 (1 / 2), hasCI_N4, lam4_at_zero, ?_, ?_⟩
  · intro Δt hΔ0 hΔ1; have hjp := lam4_jumps_up Δt hΔ0 hΔ1
    refine ⟨(Δt / 2, 1 / 2, 1, 1 / 2), (2, 1 / 2, 1, 1 / 2), fun h ↦ ?_⟩
    rw [mkQ1] at hjp; rw [hjp.1, hjp.2] at h; norm_num at h
  · have hPE_pos : (0 : ℝ≥0∞) < P4 Set.univ := by simp
    have hlam_int_nhds : ∀ᶠ q in nhdsWithin (mkQ1 0 (1 / 2)) {q | 0 ≤ q.1},
        IntegrableOn (fun ω ↦ lam4 ω q) Set.univ P4 := Filter.Eventually.of_forall fun q ↦
      IntegrableOn.of_bound (measure_lt_top P4 _)
        ((measurable_uncurry_lam4.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict) 2
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (lam4_nonneg ω q)]; exact lam4_le_two ω q)
    have hlam_tendsto : Tendsto (fun q ↦ ∫ ω in Set.univ, |lam4 ω q - 1| ∂P4)
        (nhdsWithin (mkQ1 0 (1 / 2)) {q | 0 ≤ q.1}) (𝓝 0) := by
      have hc0 : Continuous (fun q : Q1 ↦ 1 - Real.exp (-q.1)) := by fun_prop
      have h1 : Tendsto (fun q : Q1 ↦ 1 - Real.exp (-q.1))
          (nhdsWithin (mkQ1 0 (1 / 2)) {q | 0 ≤ q.1}) (𝓝 0) := by
        simpa [mkQ1] using hc0.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : nhdsWithin (mkQ1 0 (1 / 2)) {q | 0 ≤ q.1} ≤ 𝓝 (mkQ1 0 (1 / 2)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
      have hball : ∀ᶠ q in nhdsWithin (mkQ1 0 (1 / 2)) {q | 0 ≤ q.1},
          q ∈ Metric.ball (mkQ1 0 (1 / 2)) (1 / 2) ∧ q ∈ {q | 0 ≤ q.1} :=
        (Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Metric.ball_mem_nhds (mkQ1 0 (1 / 2)) (by norm_num))).and self_mem_nhdsWithin
      filter_upwards [hball] with q ⟨hq_ball, hq_nn⟩
      have hq1_le : q.1 ≤ 1 := by
        have h1' : dist q.1 0 ≤ dist q (mkQ1 0 (1 / 2)) := le_max_left _ _
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hq_nn] at h1'
        linarith [Metric.mem_ball.1 hq_ball]
      have hqs_box : q.2 0 ∈ Set.Icc (0 : ℝ) 1 := by
        have h1' : dist (q.2 0) (1 / 2) ≤ dist q.2 (mkS1 (1 / 2)) := by
          rw [dist_eq_norm, dist_eq_norm]
          simpa [mkS1, Real.dist_eq] using PiLp.norm_apply_le (q.2 - mkS1 (1 / 2)) 0
        have hd : |q.2 0 - 1 / 2| < 1 / 2 := by
          rw [← Real.dist_eq]
          exact lt_of_le_of_lt (h1'.trans (le_max_right _ _)) (Metric.mem_ball.1 hq_ball)
        rw [abs_sub_lt_iff] at hd; exact ⟨by linarith, by linarith⟩
      have hbox_q : inBox q := ⟨⟨hq_nn, hq1_le⟩, hqs_box⟩
      let S : Set Ω4 := {ω : Ω4 | 0 < ω.1 ∧ ω.1 < q.1}
      have hS_meas : MeasurableSet S := (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
      have hbd_fn : ∀ ω, |lam4 ω q - 1| ≤ S.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
        by_cases hω : ω ∈ S
        · rw [Set.indicator_of_mem hω, abs_sub_le_iff]
          constructor <;> linarith [lam4_nonneg ω q, lam4_le_two ω q]
        · rw [Set.indicator_of_notMem hω]
          have hnot : ¬ (ev1 ω ∧ ω.1 < q.1) := fun ⟨he1, hl⟩ ↦ hω ⟨he1.1, hl⟩
          have hne2 : ¬ (ev2 ω ∧ ω.1 + ω.2.2.1 < q.1) := fun ⟨he2, hl⟩ ↦
            hnot ⟨he2.1, lt_trans (lt_add_of_pos_right _ he2.2.1) hl⟩
          have hlam1 : lam4 ω q = 1 := by rw [lam4, N4_past_cnt]; simp [hbox_q, hnot, hne2]
          simp [hlam1]
      have hint_lhs : Integrable (fun ω ↦ |lam4 ω q - 1|) P4 := Integrable.of_bound
        ((continuous_abs.measurable.comp ((measurable_uncurry_lam4.comp
          (measurable_id.prodMk measurable_const)).sub measurable_const)).aestronglyMeasurable)
        1 (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_sub_le_iff]
          constructor <;> linarith [lam4_nonneg ω q, lam4_le_two ω q])
      calc ∫ ω in Set.univ, |lam4 ω q - 1| ∂P4
          = ∫ ω, |lam4 ω q - 1| ∂P4 := by simp
        _ ≤ ∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂P4 :=
            integral_mono hint_lhs ((integrable_const (1 : ℝ)).indicator hS_meas) hbd_fn
        _ = P4.real S := by simp [integral_indicator hS_meas]
        _ ≤ 1 - Real.exp (-q.1) := by
          have := isProbExp 2 (by norm_num); have := isProbUnif
          have hsub : S ⊆ (Set.Ioi (0 : ℝ) \ Set.Ioi q.1) ×ˢ Set.univ :=
            fun ω ⟨h0, hq1⟩ ↦ ⟨⟨h0, not_lt.mpr hq1.le⟩, trivial⟩
          have hP_diff : P4 ((Set.Ioi (0 : ℝ) \ Set.Ioi q.1) ×ˢ Set.univ) =
              1 - ENNReal.ofReal (Real.exp (-q.1)) := by
            rw [P4, Measure.prod_prod, measure_univ, mul_one,
              measure_sdiff (Set.Ioi_subset_Ioi hq_nn) measurableSet_Ioi.nullMeasurableSet
                (by have := isProbExp 1 one_pos; exact measure_ne_top _ _),
              expMeasure_Ioi 1 one_pos 0 le_rfl, expMeasure_Ioi 1 one_pos q.1 hq_nn]; simp
          have htoReal := ENNReal.toReal_mono (by simp) ((measure_mono hsub).trans hP_diff.le)
          rw [← measureReal_def, ENNReal.toReal_sub_of_le
            (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hq_nn))) (by simp),
            ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htoReal
          exact htoReal
    exact tendsto_conditionalIntensity_of_hasCausalConditionalIntensity_eq le_rfl
      hasCI_N4 MeasurableSet.univ hPE_pos (fun _ _ _ ↦ Iff.rfl)
      (fun ω _ ↦ lam4_at_zero ω) hlam_int_nhds hlam_tendsto

end Papers.arxiv_2504_06364
