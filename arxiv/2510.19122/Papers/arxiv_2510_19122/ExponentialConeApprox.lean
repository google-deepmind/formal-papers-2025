module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19122.Formulation
public import PaperLib.Optimization.Conic.ExponentialCone
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Exponential Cone Approximation and Convex Relaxation for Recommend-to-Match

This module formalizes the log-sum-exp convex relaxation, optimal smoothing-parameter existence,
and mixed-integer exponential cone reformulation (`[A-SP]` / `[ECA-SP]`) of the recommend-to-match
stochastic program (`[SP]`) from Liu, Liu, and Qi (`arXiv:2510.19122v3`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `logSumExp_temp_bounds`: temperature-scaled log-sum-exp sandwich bounds (`Lemma 2`, `(6)`).
- `ecpUpperBound`, `objE_le_ecpUpperBound`: convex log-sum-exp upper bound on `objE` without
  requiring independence across suppliers (`Corollary 2`).
- `Assumption1`, `tightnessFun`, `convexOn_tightnessFun`, `tendsto_deriv_tightnessFun_atTop`,
  `tendsto_deriv_tightnessFun_nhdsGT_zero`, `exists_isMinOn_tightnessFun`: convexity, endpoint
  derivative asymptotics, and existence of a tightness-optimal temperature `τ★ > 0`
  (`Assumption 1`, `Proposition 3`).
- `valA`, `objA`, `IsFeasibleASPEps`, `IsOptimalASP`, `IsFeasibleECASP`, `objECASP`,
  `IsOptimalECASP`, `isOptimalECASP_iff_isOptimalASP`, `exists_isOptimalECASP`: exponential-cone
  equivalence for `[A-SP]` `(7a)` and `[ECA-SP]` `(8a)`–`(8c)` (`Proposition 4`), noting that
  `ProperCone.exponentialCone` places the epigraph variable last (`(Z i, 1, Y i)`), corresponding
  to Boyd/ECOS's `(Y i, 1, Z i)` and enforcing `0 < Y i`.
- `valAShift`, `objAShift`, `IsOptimalASPShift`, `IsFeasibleECASPShift`, `IsOptimalECASPShift`,
  `isOptimalECASPShift_iff_isOptimalASPShift`, `exists_isOptimalECASPShift`: `ε`-shifted
  formulation from Remark 2, unconditional over all finite recommendation instances.

## Source correspondence

- Section 3.3: Lemma 2 (`(6)`), Corollary 2, Assumption 1, Proposition 3, `[A-SP]` (`(7a)`),
  Proposition 4 (`[ECA-SP]`, `(8a)`–`(8c)`), and Remark 2 (`ε`-shift).
- Sections EC.1.5–EC.1.7: proofs of Corollary 2, Proposition 3, and Proposition 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ProbabilityTheory unitInterval Topology

namespace Papers.arxiv_2510_19122

/-! ### Log-sum-exp temperature bounds (Lemma 2) -/

section LogSumExpBounds

/-- **Lemma 2 (`(6)`, Section 3.3)**: for any nonempty finite set `T`, real values `z : α → ℝ`, and
temperature `τ > 0`,
`max_{i ∈ T} z i ≤ τ * log (∑ i ∈ T, exp (z i / τ)) ≤ max_{i ∈ T} z i + τ * log |T|`. -/
theorem logSumExp_temp_bounds {α : Type*} (T : Finset α) (hT : T.Nonempty) (z : α → ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    T.sup' hT z ≤ τ * Real.log (∑ i ∈ T, Real.exp (z i / τ)) ∧
      τ * Real.log (∑ i ∈ T, Real.exp (z i / τ)) ≤ T.sup' hT z + τ * Real.log T.card := by
  have hsup_eq : T.sup' hT (fun i ↦ z i / τ) = T.sup' hT z / τ := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le hT _ fun i hi ↦ div_le_div_of_nonneg_right (Finset.le_sup' z hi) hτ.le
    · rw [div_le_iff₀ hτ]
      refine Finset.sup'_le hT z fun i hi ↦ ?_
      exact (div_le_iff₀ hτ).mp (Finset.le_sup' (fun j ↦ z j / τ) hi)
  have hlo := Finset.sup'_le_logSumExp hT (fun i ↦ z i / τ)
  have hhi := Finset.logSumExp_le_sup'_add_log_card hT (fun i ↦ z i / τ)
  rw [Finset.logSumExp_def, hsup_eq] at hlo hhi
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlo hτ.le
    rwa [mul_div_cancel₀ _ hτ.ne'] at hmul
  · have hmul := mul_le_mul_of_nonneg_left hhi hτ.le
    rwa [mul_add, mul_div_cancel₀ _ hτ.ne'] at hmul

end LogSumExpBounds

/-! ### Convex upper bound on `[SP]` without independence (Corollary 2) -/

section ConvexUpperBound

variable {D S Ω : Type*}

/-- Temperature-parameterized log-sum-exp upper bound on the expected `[SP]` objective:
`τ * ∑ i, log (∑ j, ((exp (u i j / τ) - 1) * p i j + 1) * x i j)`. -/
noncomputable def ecpUpperBound [Fintype D] [Fintype S] (τ : ℝ) (u p x : D → S → ℝ) : ℝ :=
  τ * ∑ i : D, Real.log (∑ j : S, ((Real.exp (u i j / τ) - 1) * p i j + 1) * x i j)

lemma ecpUpperBound_def [Fintype D] [Fintype S] (τ : ℝ) (u p x : D → S → ℝ) :
    ecpUpperBound τ u p x =
      τ * ∑ i : D, Real.log (∑ j : S, ((Real.exp (u i j / τ) - 1) * p i j + 1) * x i j) := rfl

private lemma sum_ecp_term_eq_activeSupSet [Fintype S] {θ : ℕ} [Fintype D] {x : D → S → ℝ}
    (hx : IsFeasibleRec θ x) (τ : ℝ) (u : D → S → ℝ) (p : D → S → unitInterval) (i : D) :
    ∑ j : S, ((Real.exp (u i j / τ) - 1) * (p i j : ℝ) + 1) * x i j =
      ∑ j ∈ activeSupSet x i, ((1 - (p i j : ℝ)) + (p i j : ℝ) * Real.exp (u i j / τ)) := by
  classical
  have hzero :
      ∑ j ∈ Finset.univ \ activeSupSet x i,
        ((Real.exp (u i j / τ) - 1) * (p i j : ℝ) + 1) * x i j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_not : j ∉ activeSupSet x i := (Finset.mem_sdiff.mp hj).2
    have hxj : x i j = 0 := by
      rcases hx.1 i j with h0 | h1
      · exact h0
      · exact absurd (mem_activeSupSet_iff.mpr h1) hj_not
    simp [hxj]
  rw [← Finset.sum_sdiff (Finset.subset_univ (activeSupSet x i)), hzero, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hxj : x i j = 1 := mem_activeSupSet_iff.mp hj
  rw [hxj, mul_one]
  ring

private lemma bernoulli_exp_integral [MeasurableSpace Ω] {μ : Measure Ω} {ξ : Ω → ℝ}
    {q : unitInterval} (hξ : HasLaw ξ Ber((1 : ℝ), 0, q) μ) (c : ℝ) :
    ∫ ω, Real.exp (c * ξ ω) ∂μ = (1 - (q : ℝ)) + (q : ℝ) * Real.exp c := by
  let g : ℝ → ℝ := fun y ↦ Real.exp (c * y)
  have hg_cont : Continuous g := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  change ∫ ω, g (ξ ω) ∂μ = _
  rw [← integral_map hξ.aemeasurable hg_cont.aestronglyMeasurable, hξ.map_eq,
    integral_bernoulliMeasure]
  simp only [g, smul_eq_mul, mul_one, mul_zero, Real.exp_zero]
  ring

private lemma bernoulli_exp_integrable [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {ξ : Ω → ℝ} {q : unitInterval}
    (hξ : HasLaw ξ Ber((1 : ℝ), 0, q) μ) (c : ℝ) :
    Integrable (fun ω ↦ Real.exp (c * ξ ω)) μ := by
  have hm : AEMeasurable (fun ω ↦ Real.exp (c * ξ ω)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp_aemeasurable
      hξ.aemeasurable
  refine Integrable.of_bound hm.aestronglyMeasurable (max 1 (Real.exp c)) ?_
  filter_upwards [ae_zero_or_one_of_hasLaw_bernoulli hξ] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  rcases hω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Corollary 2**: for any `τ > 0`, nonnegative utilities `u`, binary feasible recommendation
`x` with nonempty active supplier set `activeSupSet x i` for every demand `i` (so every `Real.log`
argument is strictly positive), and arbitrary (possibly correlated across suppliers and demands)
Bernoulli acceptance variables `ξ i j ~ Ber(p i j)`, `objE u ξ μ x ≤ ecpUpperBound τ u p x`. -/
theorem objE_le_ecpUpperBound [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {τ : ℝ} {u : D → S → ℝ} {p : D → S → unitInterval}
    {ξ : D → S → Ω → ℝ} {μ : Measure Ω} {x : D → S → ℝ}
    (hτ : 0 < τ) (hu : ∀ i j, 0 ≤ u i j) (hx : IsFeasibleRec θ x)
    (hT : ∀ i : D, (activeSupSet x i).Nonempty)
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ) :
    objE u ξ μ x ≤ ecpUpperBound τ u (fun i j ↦ (p i j : ℝ)) x := by
  rw [objE_def, ecpUpperBound_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sum_ecp_term_eq_activeSupSet hx τ u p i]
  set T : Finset S := activeSupSet x i
  have hTi : T.Nonempty := hT i
  obtain ⟨j₀, hj₀⟩ := hT i
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [← Set.preimage_univ (f := ξ i j₀),
      ← Measure.map_apply_of_aemeasurable (hLaw i j₀).aemeasurable MeasurableSet.univ,
      (hLaw i j₀).map_eq, measure_univ]⟩
  let Z : Ω → ℝ := fun ω ↦ ∑ j ∈ T, Real.exp (u i j * ξ i j ω / τ)
  let E : ℝ := ∑ j ∈ T, ((1 - (p i j : ℝ)) + (p i j : ℝ) * Real.exp (u i j / τ))
  have hZ_pos : ∀ ω, 0 < Z ω := fun ω ↦
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) hTi
  have hterm_pos : ∀ j : S, 0 < (1 - (p i j : ℝ)) + (p i j : ℝ) * Real.exp (u i j / τ) := by
    intro j
    have hp0 : 0 ≤ (p i j : ℝ) := (p i j).2.1
    have hp1 : 0 ≤ 1 - (p i j : ℝ) := sub_nonneg.mpr (p i j).2.2
    rcases eq_or_lt_of_le hp0 with hpz | hpp
    · rw [← hpz, sub_zero, zero_mul, add_zero]
      exact zero_lt_one
    · exact add_pos_of_nonneg_of_pos hp1 (mul_pos hpp (Real.exp_pos _))
  have hE_pos : 0 < E := Finset.sum_pos (fun j _ ↦ hterm_pos j) hTi
  have heq_exp : ∀ j : S, (fun ω ↦ Real.exp (u i j * ξ i j ω / τ)) =
      fun ω ↦ Real.exp ((u i j / τ) * ξ i j ω) := fun j ↦ by
    ext ω
    congr 1
    ring
  have hZ_int : Integrable Z μ :=
    integrable_finsetSum T fun j _ ↦ by
      rw [heq_exp j]
      exact bernoulli_exp_integrable (hLaw i j) (u i j / τ)
  have hZ_integral : ∫ ω, Z ω ∂μ = E := by
    rw [integral_finsetSum T fun j _ ↦ by
      rw [heq_exp j]
      exact bernoulli_exp_integrable (hLaw i j) (u i j / τ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [heq_exp j, bernoulli_exp_integral (hLaw i j) (u i j / τ)]
  have hZ_meas : AEMeasurable Z μ :=
    Finset.aemeasurable_fun_sum T fun j _ ↦
      (Real.continuous_exp.comp
        ((continuous_const.mul continuous_id).div_const τ)).measurable.comp_aemeasurable
        (hLaw i j).aemeasurable
  have hlogZ_int : Integrable (fun ω ↦ Real.log (Z ω)) μ := by
    have hm : AEMeasurable (fun ω ↦ Real.log (Z ω)) μ :=
      Real.measurable_log.comp_aemeasurable hZ_meas
    let B : ℝ := |Real.log (∑ j ∈ T, (1 + Real.exp (u i j / τ)))| + 1
    have hall : ∀ᵐ ω ∂μ, ∀ j ∈ T, ξ i j ω = 0 ∨ ξ i j ω = 1 :=
      (ae_ball_iff T.countable_toSet).mpr fun j _ ↦
        ae_zero_or_one_of_hasLaw_bernoulli (hLaw i j)
    refine Integrable.of_bound hm.aestronglyMeasurable B ?_
    filter_upwards [hall] with ω hω
    have hZ_ge1 : 1 ≤ Z ω := by
      have h1 : Real.exp (u i j₀ * ξ i j₀ ω / τ) ≤ Z ω :=
        Finset.single_le_sum (f := fun j ↦ Real.exp (u i j * ξ i j ω / τ))
          (fun j _ ↦ Real.exp_nonneg _) hj₀
      have hj0_ge1 : 1 ≤ Real.exp (u i j₀ * ξ i j₀ ω / τ) := by
        rw [Real.one_le_exp_iff]
        rcases hω j₀ hj₀ with h0 | h1ξ
        · simp [h0]
        · simp [h1ξ, div_nonneg (hu i j₀) hτ.le]
      exact hj0_ge1.trans h1
    have hZ_le : Z ω ≤ ∑ j ∈ T, (1 + Real.exp (u i j / τ)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rcases hω j hj with h0 | h1ξ
      · simp [h0, (Real.exp_pos _).le]
      · simp [h1ξ]
    have hlog_nn : 0 ≤ Real.log (Z ω) := Real.log_nonneg hZ_ge1
    rw [Real.norm_of_nonneg hlog_nn]
    have hlog_le := Real.log_le_log (hZ_pos ω) hZ_le
    exact hlog_le.trans
      (by linarith [le_abs_self (Real.log (∑ j ∈ T, (1 + Real.exp (u i j / τ))))])
  have hae_le : ∀ᵐ ω ∂μ, demandMaxUtil u ξ x i ω ≤ τ * Real.log (Z ω) := by
    have hall : ∀ᵐ ω ∂μ, ∀ j ∈ T, ξ i j ω = 0 ∨ ξ i j ω = 1 :=
      (ae_ball_iff T.countable_toSet).mpr fun j _ ↦
        ae_zero_or_one_of_hasLaw_bernoulli (hLaw i j)
    filter_upwards [hall] with ω hω
    have hsup_nn : 0 ≤ T.sup' hTi (fun j ↦ u i j * ξ i j ω) := by
      have hj0_nn : 0 ≤ u i j₀ * ξ i j₀ ω := by
        rcases hω j₀ hj₀ with h0 | h1ξ
        · simp [h0]
        · simp [h1ξ, hu i j₀]
      exact hj0_nn.trans (Finset.le_sup' (fun j ↦ u i j * ξ i j ω) hj₀)
    have hdm : demandMaxUtil u ξ x i ω ≤ T.sup' hTi (fun j ↦ u i j * ξ i j ω) := by
      rw [demandMaxUtil_def, subsetMaxUtil_le_iff]
      exact ⟨hsup_nn, fun j hj ↦ Finset.le_sup' (fun k ↦ u i k * ξ i k ω) hj⟩
    exact hdm.trans (logSumExp_temp_bounds T hTi (fun j ↦ u i j * ξ i j ω) hτ).1
  have hdem_int : Integrable (fun ω ↦ demandMaxUtil u ξ x i ω) μ := by
    simpa only [demandMaxUtil_def] using integrable_subsetMaxUtil (fun j ↦ hLaw i j) T
  have hpt_log : ∀ ω, Real.log (Z ω) ≤ Real.log E + (Z ω / E - 1) := fun ω ↦ by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hZ_pos ω) hE_pos)
    rw [Real.log_div (hZ_pos ω).ne' hE_pos.ne'] at h1
    linarith
  have hrhs_int : Integrable (fun ω ↦ Real.log E + (Z ω / E - 1)) μ :=
    (integrable_const _).add ((hZ_int.div_const E).sub (integrable_const 1))
  have hlog_int_le : ∫ ω, Real.log (Z ω) ∂μ ≤ Real.log E := by
    calc
      ∫ ω, Real.log (Z ω) ∂μ ≤ ∫ ω, (Real.log E + (Z ω / E - 1)) ∂μ :=
        integral_mono hlogZ_int hrhs_int hpt_log
      _ = Real.log E + ((∫ ω, Z ω ∂μ) / E - 1) := by
        rw [integral_add (g := fun ω ↦ Z ω / E - 1) (integrable_const _)
            ((hZ_int.div_const E).sub (integrable_const 1)),
          integral_sub (f := fun ω ↦ Z ω / E) (g := fun _ ↦ (1 : ℝ))
            (hZ_int.div_const E) (integrable_const 1),
          integral_div, integral_const, integral_const, smul_eq_mul, smul_eq_mul,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, one_mul]
      _ = Real.log E := by rw [hZ_integral, div_self hE_pos.ne', sub_self, add_zero]
  rw [valE_def]
  calc
    ∫ ω, demandMaxUtil u ξ x i ω ∂μ ≤ ∫ ω, τ * Real.log (Z ω) ∂μ :=
      integral_mono_ae hdem_int (hlogZ_int.const_mul τ) hae_le
    _ = τ * ∫ ω, Real.log (Z ω) ∂μ := integral_const_mul τ _
    _ ≤ τ * Real.log E := mul_le_mul_of_nonneg_left hlog_int_le hτ.le

end ConvexUpperBound

/-! ### Assumption 1 and existence of optimal `τ` (Proposition 3) -/

section TightnessMinimizer

variable {D S : Type*}

/-- **Assumption 1 (Section 3.3)**: for each demand `i`, distinct suppliers have strictly distinct
utilities, and every acceptance probability `p i j` is strictly less than `1`. -/
def Assumption1 (u : D → S → ℝ) (p : D → S → unitInterval) : Prop :=
  (∀ i j₁ j₂, j₁ ≠ j₂ → u i j₁ ≠ u i j₂) ∧ (∀ i j, (p i j : ℝ) < 1)

lemma assumption1_def (u : D → S → ℝ) (p : D → S → unitInterval) :
    Assumption1 u p =
      ((∀ i j₁ j₂, j₁ ≠ j₂ → u i j₁ ≠ u i j₂) ∧ (∀ i j, (p i j : ℝ) < 1)) := rfl

@[simp]
lemma assumption1_iff {u : D → S → ℝ} {p : D → S → unitInterval} :
    Assumption1 u p ↔
      (∀ i j₁ j₂, j₁ ≠ j₂ → u i j₁ ≠ u i j₂) ∧ (∀ i j, (p i j : ℝ) < 1) := .rfl

/-- Per-demand inner sum `S_i(τ) = ∑_{j ∈ A_i} ((1 - p_{ij}) + p_{ij} exp(u_{ij} / τ))`. -/
noncomputable def tightnessSum [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) (τ : ℝ) : ℝ :=
  ∑ j ∈ activeSupSet x i, ((1 - (p i j : ℝ)) + (p i j : ℝ) * Real.exp (u i j / τ))

lemma tightnessSum_def [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) (τ : ℝ) :
    tightnessSum u p x i τ =
      ∑ j ∈ activeSupSet x i, ((1 - (p i j : ℝ)) + (p i j : ℝ) * Real.exp (u i j / τ)) := rfl

/-- First-moment numerator `N_i(τ) = ∑_{j ∈ A_i} p_{ij} u_{ij} exp(u_{ij} / τ)`. -/
noncomputable def tightnessNum [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) (τ : ℝ) : ℝ :=
  ∑ j ∈ activeSupSet x i, (p i j : ℝ) * u i j * Real.exp (u i j / τ)

lemma tightnessNum_def [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) (τ : ℝ) :
    tightnessNum u p x i τ =
      ∑ j ∈ activeSupSet x i, (p i j : ℝ) * u i j * Real.exp (u i j / τ) := rfl

/-- Second-moment numerator `Q_i(τ) = ∑_{j ∈ A_i} p_{ij} u_{ij}^2 exp(u_{ij} / τ)`. -/
noncomputable def tightnessQuad [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) (τ : ℝ) : ℝ :=
  ∑ j ∈ activeSupSet x i, (p i j : ℝ) * u i j ^ 2 * Real.exp (u i j / τ)

lemma tightnessQuad_def [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) (τ : ℝ) :
    tightnessQuad u p x i τ =
      ∑ j ∈ activeSupSet x i, (p i j : ℝ) * u i j ^ 2 * Real.exp (u i j / τ) := rfl

/-- Per-demand tightness function `f_i(τ) = τ * log S_i(τ)`. -/
noncomputable def tightnessDemand [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) (τ : ℝ) : ℝ :=
  τ * Real.log (tightnessSum u p x i τ)

lemma tightnessDemand_def [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) (τ : ℝ) :
    tightnessDemand u p x i τ = τ * Real.log (tightnessSum u p x i τ) := rfl

/-- First derivative formula `f'_i(τ) = log S_i(τ) - N_i(τ) / (τ * S_i(τ))`. -/
noncomputable def tightnessDemandDeriv [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) (τ : ℝ) : ℝ :=
  Real.log (tightnessSum u p x i τ) -
    tightnessNum u p x i τ / (τ * tightnessSum u p x i τ)

lemma tightnessDemandDeriv_def [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) (τ : ℝ) :
    tightnessDemandDeriv u p x i τ =
      Real.log (tightnessSum u p x i τ) -
        tightnessNum u p x i τ / (τ * tightnessSum u p x i τ) := rfl

/-- Tightness relaxation objective `f(τ) = τ * ∑ i, log S_i(τ)` as a function of `τ`. -/
noncomputable def tightnessFun [Fintype D] [Fintype S] (u : D → S → ℝ)
    (p : D → S → unitInterval) (x : D → S → ℝ) (τ : ℝ) : ℝ :=
  τ * ∑ i : D,
    Real.log (∑ j ∈ activeSupSet x i,
      ((1 - (p i j : ℝ)) + (p i j : ℝ) * Real.exp (u i j / τ)))

lemma tightnessFun_def [Fintype D] [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (τ : ℝ) :
    tightnessFun u p x τ =
      τ * ∑ i : D,
        Real.log (∑ j ∈ activeSupSet x i,
          ((1 - (p i j : ℝ)) + (p i j : ℝ) * Real.exp (u i j / τ))) := rfl

theorem tightnessFun_eq_sum_tightnessDemand [Fintype D] [Fintype S] (u : D → S → ℝ)
    (p : D → S → unitInterval) (x : D → S → ℝ) (τ : ℝ) :
    tightnessFun u p x τ = ∑ i : D, tightnessDemand u p x i τ := by
  rw [tightnessFun_def, Finset.mul_sum]
  rfl

theorem ecpUpperBound_eq_tightnessFun [Fintype D] [Fintype S] {θ : ℕ} {x : D → S → ℝ}
    (hx : IsFeasibleRec θ x) (u : D → S → ℝ) (p : D → S → unitInterval) (τ : ℝ) :
    ecpUpperBound τ u (fun i j ↦ (p i j : ℝ)) x = tightnessFun u p x τ := by
  rw [ecpUpperBound_def, tightnessFun_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_ecp_term_eq_activeSupSet hx τ u p i]

theorem tightnessSum_pos [Fintype S] {u : D → S → ℝ} {p : D → S → unitInterval}
    {x : D → S → ℝ} {i : D} (hT : (activeSupSet x i).Nonempty) (τ : ℝ) :
    0 < tightnessSum u p x i τ := by
  refine Finset.sum_pos (fun j _ ↦ ?_) hT
  have hp0 : 0 ≤ (p i j : ℝ) := (p i j).2.1
  have hp1 : 0 ≤ 1 - (p i j : ℝ) := sub_nonneg.mpr (p i j).2.2
  rcases eq_or_lt_of_le hp0 with hpz | hpp
  · rw [← hpz, sub_zero, zero_mul, add_zero]
    exact zero_lt_one
  · exact add_pos_of_nonneg_of_pos hp1 (mul_pos hpp (Real.exp_pos _))

private lemma hasDerivAt_exp_div (c : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c / t)) (-c / τ ^ 2 * Real.exp (c / τ)) τ := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ c / t) (-c / τ ^ 2) τ := by
    convert (hasDerivAt_inv hτ).const_mul c using 1
    · ext t; simp [div_eq_mul_inv]
    · ring
  simpa [mul_comm] using hdiv.exp

private lemma hasDerivAt_tightnessSum [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (tightnessSum u p x i) (-tightnessNum u p x i τ / τ ^ 2) τ := by
  have hsum :
      HasDerivAt (tightnessSum u p x i)
        (∑ j ∈ activeSupSet x i,
          (p i j : ℝ) * (-u i j / τ ^ 2 * Real.exp (u i j / τ))) τ := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact ((hasDerivAt_exp_div (u i j) hτ).const_mul (p i j : ℝ)).const_add (1 - (p i j : ℝ))
  have heq :
      ∑ j ∈ activeSupSet x i, (p i j : ℝ) * (-u i j / τ ^ 2 * Real.exp (u i j / τ)) =
        -tightnessNum u p x i τ / τ ^ 2 := by
    rw [tightnessNum_def, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rwa [heq] at hsum

private lemma hasDerivAt_tightnessNum [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (tightnessNum u p x i) (-tightnessQuad u p x i τ / τ ^ 2) τ := by
  have hsum :
      HasDerivAt (tightnessNum u p x i)
        (∑ j ∈ activeSupSet x i,
          ((p i j : ℝ) * u i j) * (-u i j / τ ^ 2 * Real.exp (u i j / τ))) τ := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    simpa only [mul_assoc] using (hasDerivAt_exp_div (u i j) hτ).const_mul ((p i j : ℝ) * u i j)
  have heq :
      ∑ j ∈ activeSupSet x i, ((p i j : ℝ) * u i j) * (-u i j / τ ^ 2 * Real.exp (u i j / τ)) =
        -tightnessQuad u p x i τ / τ ^ 2 := by
    rw [tightnessQuad_def, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rwa [heq] at hsum

theorem hasDerivAt_tightnessDemand [Fintype S] {u : D → S → ℝ} {p : D → S → unitInterval}
    {x : D → S → ℝ} {i : D} (hT : (activeSupSet x i).Nonempty) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (tightnessDemand u p x i) (tightnessDemandDeriv u p x i τ) τ := by
  have hS_ne : tightnessSum u p x i τ ≠ 0 := (tightnessSum_pos hT τ).ne'
  have hS := hasDerivAt_tightnessSum u p x i hτ
  have hlog :
      HasDerivAt (fun t ↦ Real.log (tightnessSum u p x i t))
        ((-tightnessNum u p x i τ / τ ^ 2) / tightnessSum u p x i τ) τ :=
    hS.log hS_ne
  have hmul := (hasDerivAt_id' τ).mul hlog
  have heq :
      1 * Real.log (tightnessSum u p x i τ) +
          τ * ((-tightnessNum u p x i τ / τ ^ 2) / tightnessSum u p x i τ) =
        tightnessDemandDeriv u p x i τ := by
    rw [tightnessDemandDeriv_def]
    field_simp [hτ, hS_ne]
    ring
  simpa only [tightnessDemand, id_eq] using heq ▸ hmul

theorem hasDerivAt_tightnessDemandDeriv [Fintype S] {u : D → S → ℝ} {p : D → S → unitInterval}
    {x : D → S → ℝ} {i : D} (hT : (activeSupSet x i).Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (tightnessDemandDeriv u p x i)
      ((tightnessQuad u p x i τ / tightnessSum u p x i τ -
          (tightnessNum u p x i τ / tightnessSum u p x i τ) ^ 2) / τ ^ 3) τ := by
  have hS_pos : 0 < tightnessSum u p x i τ := tightnessSum_pos hT τ
  have hS_ne : tightnessSum u p x i τ ≠ 0 := hS_pos.ne'
  have hden_ne : τ * tightnessSum u p x i τ ≠ 0 := (mul_pos hτ hS_pos).ne'
  have hS := hasDerivAt_tightnessSum u p x i hτ.ne'
  have hN := hasDerivAt_tightnessNum u p x i hτ.ne'
  have hlog :
      HasDerivAt (fun t ↦ Real.log (tightnessSum u p x i t))
        ((-tightnessNum u p x i τ / τ ^ 2) / tightnessSum u p x i τ) τ :=
    hS.log hS_ne
  have hden :
      HasDerivAt (fun t ↦ t * tightnessSum u p x i t)
        (1 * tightnessSum u p x i τ + τ * (-tightnessNum u p x i τ / τ ^ 2)) τ :=
    (hasDerivAt_id' τ).mul hS
  have hquot := hN.div hden hden_ne
  have hsub := hlog.sub hquot
  have heq :
      (-tightnessNum u p x i τ / τ ^ 2) / tightnessSum u p x i τ -
          ((-tightnessQuad u p x i τ / τ ^ 2) * (τ * tightnessSum u p x i τ) -
            tightnessNum u p x i τ *
              (1 * tightnessSum u p x i τ + τ * (-tightnessNum u p x i τ / τ ^ 2))) /
            (τ * tightnessSum u p x i τ) ^ 2 =
        (tightnessQuad u p x i τ / tightnessSum u p x i τ -
            (tightnessNum u p x i τ / tightnessSum u p x i τ) ^ 2) / τ ^ 3 := by
    field_simp [hτ.ne', hS_ne]
    ring
  simpa only [tightnessDemandDeriv] using heq ▸ hsub

theorem tightnessDemand_secondDeriv_nonneg [Fintype S] {u : D → S → ℝ} {p : D → S → unitInterval}
    {x : D → S → ℝ} {i : D} (hT : (activeSupSet x i).Nonempty) {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ (tightnessQuad u p x i τ / tightnessSum u p x i τ -
      (tightnessNum u p x i τ / tightnessSum u p x i τ) ^ 2) / τ ^ 3 := by
  set T := activeSupSet x i
  set S_i := tightnessSum u p x i τ
  have hS_pos : 0 < S_i := tightnessSum_pos hT τ
  let w : S → ℝ := fun j ↦ (p i j : ℝ) * Real.exp (u i j / τ) / S_i
  have hw_nn : ∀ j, 0 ≤ w j := fun j ↦
    div_nonneg (mul_nonneg (p i j).2.1 (Real.exp_nonneg _)) hS_pos.le
  have hsum_w_le : ∑ j ∈ T, w j ≤ 1 := by
    have hle : ∑ j ∈ T, (p i j : ℝ) * Real.exp (u i j / τ) ≤ S_i := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      linarith [sub_nonneg.mpr (p i j).2.2]
    calc
      ∑ j ∈ T, w j = (∑ j ∈ T, (p i j : ℝ) * Real.exp (u i j / τ)) / S_i := by
        simp_rw [w, ← Finset.sum_div]
      _ ≤ S_i / S_i := div_le_div_of_nonneg_right hle hS_pos.le
      _ = 1 := div_self hS_pos.ne'
  have hQ_eq : tightnessQuad u p x i τ / S_i = ∑ j ∈ T, w j * u i j ^ 2 := by
    rw [tightnessQuad_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [w]
    ring
  have hN_eq : tightnessNum u p x i τ / S_i = ∑ j ∈ T, w j * u i j := by
    rw [tightnessNum_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [w]
    ring
  have hvar_id :
      ∑ j ∈ T, w j * u i j ^ 2 - (∑ j ∈ T, w j * u i j) ^ 2 =
        (1 - ∑ j ∈ T, w j) * (∑ j ∈ T, w j * u i j ^ 2) +
          (1 / 2 : ℝ) * ∑ j ∈ T, ∑ k ∈ T, w j * w k * (u i j - u i k) ^ 2 := by
    have hdbl :
        ∑ j ∈ T, ∑ k ∈ T, w j * w k * (u i j - u i k) ^ 2 =
          2 * (∑ j ∈ T, w j) * (∑ j ∈ T, w j * u i j ^ 2) - 2 * (∑ j ∈ T, w j * u i j) ^ 2 := by
      have hexp : ∀ j k : S,
          w j * w k * (u i j - u i k) ^ 2 =
            (w j * u i j ^ 2) * w k + w j * (w k * u i k ^ 2) -
              2 * ((w j * u i j) * (w k * u i k)) := fun j k ↦ by ring
      have hs1 :
          ∑ j ∈ T, ∑ k ∈ T, (w j * u i j ^ 2) * w k =
            (∑ j ∈ T, w j * u i j ^ 2) * ∑ k ∈ T, w k := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hs2 :
          ∑ j ∈ T, ∑ k ∈ T, w j * (w k * u i k ^ 2) =
            (∑ j ∈ T, w j) * ∑ k ∈ T, w k * u i k ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hs3 :
          ∑ j ∈ T, ∑ k ∈ T, 2 * ((w j * u i j) * (w k * u i k)) =
            2 * (∑ j ∈ T, w j * u i j) * ∑ k ∈ T, w k * u i k := by
        calc
          ∑ j ∈ T, ∑ k ∈ T, 2 * ((w j * u i j) * (w k * u i k))
            = ∑ j ∈ T, 2 * (w j * u i j) * ∑ k ∈ T, w k * u i k := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 2 * (∑ j ∈ T, w j * u i j) * ∑ k ∈ T, w k * u i k := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs1, hs2, hs3]
      ring
    linarith
  have hnonneg_num : 0 ≤ tightnessQuad u p x i τ / S_i - (tightnessNum u p x i τ / S_i) ^ 2 := by
    rw [hQ_eq, hN_eq, hvar_id]
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr hsum_w_le)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn j) (sq_nonneg _))) ?_
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hw_nn j) (hw_nn k)) (sq_nonneg _))
  exact div_nonneg hnonneg_num (pow_nonneg hτ.le 3)

theorem convexOn_tightnessDemand [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) (i : D) :
    ConvexOn ℝ (Set.Ioi 0) (tightnessDemand u p x i) := by
  by_cases hT : (activeSupSet x i).Nonempty
  · have hf_cont : ContinuousOn (tightnessDemand u p x i) (Set.Ioi 0) := by
      intro τ hτ
      exact (hasDerivAt_tightnessDemand hT hτ.ne').continuousAt.continuousWithinAt
    let f'' : ℝ → ℝ := fun t ↦
      (tightnessQuad u p x i t / tightnessSum u p x i t -
        (tightnessNum u p x i t / tightnessSum u p x i t) ^ 2) / t ^ 3
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
      (f' := tightnessDemandDeriv u p x i) (f'' := f'') hf_cont ?_ ?_ ?_
    · intro τ hτ
      rw [interior_Ioi] at hτ
      exact (hasDerivAt_tightnessDemand hT hτ.ne').hasDerivWithinAt
    · intro τ hτ
      rw [interior_Ioi] at hτ
      exact (hasDerivAt_tightnessDemandDeriv hT hτ).hasDerivWithinAt
    · intro τ hτ
      rw [interior_Ioi] at hτ
      exact tightnessDemand_secondDeriv_nonneg hT hτ
  · have hT_empty : activeSupSet x i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    have hzero : tightnessDemand u p x i = 0 := by
      ext τ
      simp [tightnessDemand_def, tightnessSum_def, hT_empty]
    rw [hzero]
    exact convexOn_const 0 (convex_Ioi 0)

private lemma convexOn_finsetSum {α : Type*} (s : Finset α) (g : α → ℝ → ℝ)
    (hg : ∀ a ∈ s, ConvexOn ℝ (Set.Ioi 0) (g a)) :
    ConvexOn ℝ (Set.Ioi 0) (fun τ ↦ ∑ a ∈ s, g a τ) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using convexOn_const (0 : ℝ) (convex_Ioi 0)
  | insert a t ha ih =>
    have h1 := hg a (Finset.mem_insert_self a t)
    have h2 := ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    have heq : (fun τ ↦ ∑ b ∈ insert a t, g b τ) = g a + fun τ ↦ ∑ b ∈ t, g b τ := by
      ext τ
      simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

theorem convexOn_tightnessFun [Fintype D] [Fintype S] (u : D → S → ℝ) (p : D → S → unitInterval)
    (x : D → S → ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (tightnessFun u p x) := by
  have heq : tightnessFun u p x = fun τ ↦ ∑ i ∈ Finset.univ, tightnessDemand u p x i τ :=
    funext (tightnessFun_eq_sum_tightnessDemand u p x)
  rw [heq]
  exact convexOn_finsetSum Finset.univ _ fun i _ ↦ convexOn_tightnessDemand u p x i

theorem hasDerivAt_tightnessFun [Fintype D] [Fintype S] {u : D → S → ℝ}
    {p : D → S → unitInterval} {x : D → S → ℝ}
    (hcard1 : ∀ i : D, 1 ≤ (activeSupSet x i).card) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (tightnessFun u p x) (∑ i : D, tightnessDemandDeriv u p x i τ) τ := by
  have heq : tightnessFun u p x = fun t ↦ ∑ i : D, tightnessDemand u p x i t :=
    funext (tightnessFun_eq_sum_tightnessDemand u p x)
  rw [heq]
  exact HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_tightnessDemand (Finset.card_pos.mp (hcard1 i)) hτ.ne'

theorem deriv_tightnessFun_eq [Fintype D] [Fintype S] {u : D → S → ℝ}
    {p : D → S → unitInterval} {x : D → S → ℝ}
    (hcard1 : ∀ i : D, 1 ≤ (activeSupSet x i).card) {τ : ℝ} (hτ : 0 < τ) :
    deriv (tightnessFun u p x) τ = ∑ i : D, tightnessDemandDeriv u p x i τ :=
  (hasDerivAt_tightnessFun hcard1 hτ).deriv

private lemma continuousOn_deriv_tightnessFun [Fintype D] [Fintype S] {u : D → S → ℝ}
    {p : D → S → unitInterval} {x : D → S → ℝ}
    (hcard1 : ∀ i : D, 1 ≤ (activeSupSet x i).card) :
    ContinuousOn (deriv (tightnessFun u p x)) (Set.Ioi 0) := by
  have heq : Set.EqOn (deriv (tightnessFun u p x))
      (fun τ ↦ ∑ i : D, tightnessDemandDeriv u p x i τ) (Set.Ioi 0) :=
    fun τ hτ ↦ deriv_tightnessFun_eq hcard1 hτ
  refine ContinuousOn.congr ?_ heq
  intro τ hτ
  refine ContinuousAt.continuousWithinAt ?_
  exact (HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_tightnessDemandDeriv (Finset.card_pos.mp (hcard1 i)) hτ).continuousAt

theorem tendsto_tightnessDemandDeriv_atTop [Fintype S] {u : D → S → ℝ}
    {p : D → S → unitInterval} {x : D → S → ℝ} {i : D}
    (hcard1 : 1 ≤ (activeSupSet x i).card) :
    Filter.Tendsto (tightnessDemandDeriv u p x i) Filter.atTop
      (nhds (Real.log ((activeSupSet x i).card : ℝ))) := by
  set T := activeSupSet x i
  have hcard_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hcard1
  have hexp_lim : ∀ j : S,
      Filter.Tendsto (fun τ : ℝ ↦ Real.exp (u i j / τ)) Filter.atTop (nhds 1) := fun j ↦ by
    have hdiv : Filter.Tendsto (fun τ : ℝ ↦ u i j / τ) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hdiv
  have hS_lim : Filter.Tendsto (tightnessSum u p x i) Filter.atTop (nhds (T.card : ℝ)) := by
    have hsum :
        Filter.Tendsto (tightnessSum u p x i) Filter.atTop
          (nhds (∑ j ∈ T, ((1 - (p i j : ℝ)) + (p i j : ℝ) * 1))) :=
      tendsto_finsetSum T fun j _ ↦
        tendsto_const_nhds.add (tendsto_const_nhds.mul (hexp_lim j))
    simpa only [mul_one, sub_add_cancel, Finset.sum_const, nsmul_eq_mul] using hsum
  have hN_lim :
      Filter.Tendsto (tightnessNum u p x i) Filter.atTop
        (nhds (∑ j ∈ T, (p i j : ℝ) * u i j)) := by
    have hsum :
        Filter.Tendsto (tightnessNum u p x i) Filter.atTop
          (nhds (∑ j ∈ T, (p i j : ℝ) * u i j * 1)) :=
      tendsto_finsetSum T fun j _ ↦ tendsto_const_nhds.mul (hexp_lim j)
    simpa only [mul_one] using hsum
  have hlog_lim :
      Filter.Tendsto (fun τ ↦ Real.log (tightnessSum u p x i τ)) Filter.atTop
        (nhds (Real.log (T.card : ℝ))) :=
    (Real.continuousAt_log hcard_pos.ne').tendsto.comp hS_lim
  have hratio_lim :
      Filter.Tendsto (fun τ ↦ tightnessNum u p x i τ / (τ * tightnessSum u p x i τ))
        Filter.atTop (nhds 0) := by
    have heq : (fun τ ↦ tightnessNum u p x i τ / (τ * tightnessSum u p x i τ)) =
        fun τ ↦ τ⁻¹ * (tightnessNum u p x i τ / tightnessSum u p x i τ) := by
      ext τ
      ring
    rw [heq]
    simpa only [Pi.div_apply, zero_mul] using
      tendsto_inv_atTop_zero.mul (hN_lim.div hS_lim hcard_pos.ne')
  rw [show tightnessDemandDeriv u p x i =
      fun τ ↦ Real.log (tightnessSum u p x i τ) -
        tightnessNum u p x i τ / (τ * tightnessSum u p x i τ) from rfl]
  simpa only [sub_zero] using hlog_lim.sub hratio_lim

theorem tendsto_deriv_tightnessFun_atTop [Fintype D] [Fintype S] {u : D → S → ℝ}
    {p : D → S → unitInterval} {x : D → S → ℝ}
    (hcard1 : ∀ i : D, 1 ≤ (activeSupSet x i).card) :
    Filter.Tendsto (deriv (tightnessFun u p x)) Filter.atTop
      (nhds (∑ i : D, Real.log ((activeSupSet x i).card : ℝ))) := by
  have hev : ∀ᶠ τ in Filter.atTop,
      deriv (tightnessFun u p x) τ = ∑ i : D, tightnessDemandDeriv u p x i τ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    exact deriv_tightnessFun_eq hcard1 hτ
  refine (Filter.tendsto_congr' hev).mpr ?_
  exact tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_tightnessDemandDeriv_atTop (hcard1 i)

theorem exists_unique_max_activeSupSet [Fintype S] {u : D → S → ℝ} {x : D → S → ℝ}
    (huniq : ∀ i j₁ j₂, j₁ ≠ j₂ → u i j₁ ≠ u i j₂)
    {i : D} (hT : (activeSupSet x i).Nonempty) :
    ∃ jstar ∈ activeSupSet x i,
      (∀ j ∈ activeSupSet x i, u i j ≤ u i jstar) ∧
      (∀ j ∈ activeSupSet x i, j ≠ jstar → u i j < u i jstar) := by
  obtain ⟨jstar, hjstar, hmax⟩ := (activeSupSet x i).exists_max_image (u i) hT
  exact ⟨jstar, hjstar, hmax, fun j hj hne ↦
    lt_of_le_of_ne (hmax j hj) (huniq i j jstar hne)⟩

private lemma tendsto_exp_neg_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun τ : ℝ ↦ Real.exp (-c / τ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Filter.Tendsto (fun τ : ℝ ↦ -(c * τ⁻¹)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)
  have heq : (fun τ : ℝ ↦ Real.exp (-c / τ)) = fun τ ↦ Real.exp (-(c * τ⁻¹)) := by
    ext τ
    congr 1
    ring
  rw [heq]
  exact Real.tendsto_exp_atBot.comp h1

private lemma tendsto_exp_neg_div_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun τ : ℝ ↦ Real.exp (-c / τ) / τ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Filter.Tendsto (fun τ : ℝ ↦ c * τ⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
  have h3 := (tendsto_const_nhds (x := c⁻¹)).mul h2
  have heq : (fun τ : ℝ ↦ Real.exp (-c / τ) / τ) =
      fun τ : ℝ ↦ c⁻¹ * ((c * τ⁻¹) ^ 1 * Real.exp (-(c * τ⁻¹))) := by
    ext τ
    rw [pow_one]
    have he : -(c * τ⁻¹) = -c / τ := by ring
    rw [he]
    field_simp [hc.ne']
  rw [heq]
  simpa only [Function.comp_def, mul_zero] using h3

theorem tendsto_tightnessDemandDeriv_nhdsGT_zero [Fintype S] {u : D → S → ℝ}
    {p : D → S → unitInterval} {x : D → S → ℝ} {i : D} {jstar : S}
    (hjstar : jstar ∈ activeSupSet x i)
    (hstrict : ∀ j ∈ activeSupSet x i, j ≠ jstar → u i j < u i jstar)
    (humax : 0 < u i jstar) (hpstar : 0 < (p i jstar : ℝ)) :
    Filter.Tendsto (tightnessDemandDeriv u p x i) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.log (p i jstar : ℝ))) := by
  classical
  set T := activeSupSet x i
  set umax := u i jstar
  let Stilde : ℝ → ℝ := fun τ ↦
    ∑ j ∈ T, ((1 - (p i j : ℝ)) * Real.exp (-umax / τ) +
      (p i j : ℝ) * Real.exp ((u i j - umax) / τ))
  let Ntilde : ℝ → ℝ := fun τ ↦
    ∑ j ∈ T, (p i j : ℝ) * u i j * Real.exp ((u i j - umax) / τ)
  have hS_fact (τ : ℝ) : tightnessSum u p x i τ = Real.exp (umax / τ) * Stilde τ := by
    rw [tightnessSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp1 : Real.exp (umax / τ) * Real.exp (-umax / τ) = 1 := by
      rw [← Real.exp_add, show umax / τ + -umax / τ = 0 by ring, Real.exp_zero]
    have hexp2 : Real.exp (umax / τ) * Real.exp ((u i j - umax) / τ) = Real.exp (u i j / τ) := by
      rw [← Real.exp_add, show umax / τ + (u i j - umax) / τ = u i j / τ by ring]
    calc
      (1 - (p i j : ℝ)) + (p i j : ℝ) * Real.exp (u i j / τ)
        = (1 - (p i j : ℝ)) * (Real.exp (umax / τ) * Real.exp (-umax / τ)) +
            (p i j : ℝ) * (Real.exp (umax / τ) * Real.exp ((u i j - umax) / τ)) := by
          rw [hexp1, hexp2, mul_one]
      _ = Real.exp (umax / τ) * ((1 - (p i j : ℝ)) * Real.exp (-umax / τ) +
            (p i j : ℝ) * Real.exp ((u i j - umax) / τ)) := by ring
  have hN_fact (τ : ℝ) : tightnessNum u p x i τ = Real.exp (umax / τ) * Ntilde τ := by
    rw [tightnessNum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp2 : Real.exp (umax / τ) * Real.exp ((u i j - umax) / τ) = Real.exp (u i j / τ) := by
      rw [← Real.exp_add, show umax / τ + (u i j - umax) / τ = u i j / τ by ring]
    calc
      (p i j : ℝ) * u i j * Real.exp (u i j / τ)
        = (p i j : ℝ) * u i j * (Real.exp (umax / τ) * Real.exp ((u i j - umax) / τ)) := by
          rw [hexp2]
      _ = Real.exp (umax / τ) * ((p i j : ℝ) * u i j * Real.exp ((u i j - umax) / τ)) := by ring
  have hStilde_pos (τ : ℝ) : 0 < Stilde τ := by
    have hSpos := tightnessSum_pos (u := u) (p := p) (⟨jstar, hjstar⟩ : T.Nonempty) τ
    rw [hS_fact] at hSpos
    exact pos_of_mul_pos_right hSpos (Real.exp_nonneg _)
  have hStilde_lim : Filter.Tendsto Stilde (nhdsWithin 0 (Set.Ioi 0)) (nhds (p i jstar : ℝ)) := by
    have hterm : ∀ j ∈ T, Filter.Tendsto
        (fun τ ↦ (1 - (p i j : ℝ)) * Real.exp (-umax / τ) +
          (p i j : ℝ) * Real.exp ((u i j - umax) / τ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (if j = jstar then (p i jstar : ℝ) else 0)) := by
      intro j hj
      have h1 : Filter.Tendsto (fun τ ↦ (1 - (p i j : ℝ)) * Real.exp (-umax / τ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_exp_neg_div_nhdsGT_zero humax)
      by_cases hjj : j = jstar
      · subst hjj
        have h2 :
            (fun τ : ℝ ↦ (1 - (p i j : ℝ)) * Real.exp (-umax / τ) +
              (p i j : ℝ) * Real.exp ((u i j - umax) / τ)) =
            fun τ ↦ (1 - (p i j : ℝ)) * Real.exp (-umax / τ) + (p i j : ℝ) := by
          ext τ
          simp [umax]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h2]
        simpa only [zero_add] using h1.add tendsto_const_nhds
      · have hlt : 0 < umax - u i j := sub_pos.mpr (hstrict j hj hjj)
        have h2 : Filter.Tendsto (fun τ ↦ (p i j : ℝ) * Real.exp ((u i j - umax) / τ))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have heq : (fun τ ↦ (p i j : ℝ) * Real.exp ((u i j - umax) / τ)) =
              fun τ ↦ (p i j : ℝ) * Real.exp (-(umax - u i j) / τ) := by
            ext τ
            congr 2
            ring
          rw [heq]
          simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_exp_neg_div_nhdsGT_zero hlt)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjj)]
        simpa only [add_zero] using h1.add h2
    have hsum := tendsto_finsetSum T hterm
    simpa only [Finset.sum_ite_eq', hjstar, ↓reduceIte] using hsum
  have hrem_lim :
      Filter.Tendsto (fun τ ↦ (umax * Stilde τ - Ntilde τ) / τ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have heq : (fun τ ↦ (umax * Stilde τ - Ntilde τ) / τ) = fun τ ↦
        ∑ j ∈ T,
          (umax * (1 - (p i j : ℝ)) * (Real.exp (-umax / τ) / τ) +
            (p i j : ℝ) * (umax - u i j) * (Real.exp ((u i j - umax) / τ) / τ)) := by
      ext τ
      simp only [Stilde, Ntilde, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq]
    suffices Filter.Tendsto (fun τ ↦ ∑ j ∈ T,
        (umax * (1 - (p i j : ℝ)) * (Real.exp (-umax / τ) / τ) +
          (p i j : ℝ) * (umax - u i j) * (Real.exp ((u i j - umax) / τ) / τ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ _j ∈ T, (0 : ℝ))) by
      simpa only [Finset.sum_const_zero] using this
    refine tendsto_finsetSum T fun j hj ↦ ?_
    have h1 : Filter.Tendsto
        (fun τ ↦ umax * (1 - (p i j : ℝ)) * (Real.exp (-umax / τ) / τ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_exp_neg_div_div_nhdsGT_zero humax)
    by_cases hjj : j = jstar
    · subst hjj
      have h2zero :
          (fun τ ↦ umax * (1 - (p i j : ℝ)) * (Real.exp (-umax / τ) / τ) +
            (p i j : ℝ) * (umax - u i j) * (Real.exp ((u i j - umax) / τ) / τ)) =
          fun τ ↦ umax * (1 - (p i j : ℝ)) * (Real.exp (-umax / τ) / τ) + 0 := by
        ext τ
        simp [umax]
      rw [h2zero]
      simpa only [add_zero] using h1.add (tendsto_const_nhds (x := (0 : ℝ)))
    · have hlt : 0 < umax - u i j := sub_pos.mpr (hstrict j hj hjj)
      have h2 : Filter.Tendsto
          (fun τ ↦ (p i j : ℝ) * (umax - u i j) * (Real.exp ((u i j - umax) / τ) / τ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have heq2 :
            (fun τ ↦ (p i j : ℝ) * (umax - u i j) * (Real.exp ((u i j - umax) / τ) / τ)) =
            fun τ ↦ (p i j : ℝ) * (umax - u i j) * (Real.exp (-(umax - u i j) / τ) / τ) := by
          ext τ
          congr 3
          ring
        rw [heq2]
        simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_exp_neg_div_div_nhdsGT_zero hlt)
      simpa only [add_zero] using h1.add h2
  have hev_eq : ∀ᶠ τ in nhdsWithin 0 (Set.Ioi 0),
      tightnessDemandDeriv u p x i τ =
        Real.log (Stilde τ) + ((umax * Stilde τ - Ntilde τ) / τ) / Stilde τ := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [tightnessDemandDeriv_def, hS_fact, hN_fact,
      Real.log_mul (Real.exp_ne_zero _) (hStilde_pos τ).ne', Real.log_exp]
    have hSnz : Stilde τ ≠ 0 := (hStilde_pos τ).ne'
    have hexp_nz : Real.exp (umax / τ) ≠ 0 := Real.exp_ne_zero _
    field_simp [hτ.ne', hSnz, hexp_nz]
    ring
  refine (Filter.tendsto_congr' hev_eq).mpr ?_
  have hlog : Filter.Tendsto (fun τ ↦ Real.log (Stilde τ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.log (p i jstar : ℝ))) :=
    (Real.continuousAt_log hpstar.ne').tendsto.comp hStilde_lim
  have hq : Filter.Tendsto (fun τ ↦ ((umax * Stilde τ - Ntilde τ) / τ) / Stilde τ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    convert hrem_lim.div hStilde_lim hpstar.ne' using 1
    simp
  simpa only [add_zero] using hlog.add hq

theorem tendsto_deriv_tightnessFun_nhdsGT_zero [Fintype D] [Fintype S] {u : D → S → ℝ}
    {p : D → S → unitInterval} {x : D → S → ℝ}
    (hu : ∀ i j, 0 < u i j) (hp_pos : ∀ i j, 0 < (p i j : ℝ)) (hassu : Assumption1 u p)
    (hcard1 : ∀ i : D, 1 ≤ (activeSupSet x i).card)
    {jstar : D → S} (hjstar : ∀ i, jstar i ∈ activeSupSet x i ∧
      ∀ j ∈ activeSupSet x i, u i j ≤ u i (jstar i)) :
    Filter.Tendsto (deriv (tightnessFun u p x)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ i : D, Real.log (p i (jstar i) : ℝ))) := by
  have hev : ∀ᶠ τ in nhdsWithin 0 (Set.Ioi 0),
      deriv (tightnessFun u p x) τ = ∑ i : D, tightnessDemandDeriv u p x i τ := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact deriv_tightnessFun_eq hcard1 hτ
  refine (Filter.tendsto_congr' hev).mpr ?_
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  have hstrict : ∀ j ∈ activeSupSet x i, j ≠ jstar i → u i j < u i (jstar i) :=
    fun j hj hne ↦ lt_of_le_of_ne ((hjstar i).2 j hj) (hassu.1 i j (jstar i) hne)
  exact tendsto_tightnessDemandDeriv_nhdsGT_zero (hjstar i).1 hstrict
    (hu i (jstar i)) (hp_pos i (jstar i))

/-- **Proposition 3 (Section 3.3)**: under Assumption 1, positive
utilities and positive acceptance probabilities, if every demand is recommended to at least one
supplier and at least one demand is recommended to two or more suppliers, then `tightnessFun u p x`
attains its global minimum over `(0, ∞)` at some `τstar > 0`. -/
theorem exists_isMinOn_tightnessFun [Fintype D] [Fintype S] {u : D → S → ℝ}
    {p : D → S → unitInterval} {x : D → S → ℝ}
    (hu : ∀ i j, 0 < u i j) (hp_pos : ∀ i j, 0 < (p i j : ℝ)) (hassu : Assumption1 u p)
    (hcard1 : ∀ i : D, 1 ≤ (activeSupSet x i).card)
    (hcard2 : ∃ i₀ : D, 2 ≤ (activeSupSet x i₀).card) :
    ∃ τstar > 0, IsMinOn (tightnessFun u p x) (Set.Ioi 0) τstar := by
  obtain ⟨i₀, hi₀⟩ := hcard2
  have hmax_ex : ∀ i : D, ∃ j ∈ activeSupSet x i, ∀ k ∈ activeSupSet x i, u i k ≤ u i j :=
    fun i ↦ (activeSupSet x i).exists_max_image (u i) (Finset.card_pos.mp (hcard1 i))
  choose jstar hjstar_mem hjstar_max using hmax_ex
  have hjstar : ∀ i, jstar i ∈ activeSupSet x i ∧ ∀ j ∈ activeSupSet x i, u i j ≤ u i (jstar i) :=
    fun i ↦ ⟨hjstar_mem i, hjstar_max i⟩
  have hlim_top := tendsto_deriv_tightnessFun_atTop (u := u) (p := p) (x := x) hcard1
  have hlim_zero := tendsto_deriv_tightnessFun_nhdsGT_zero hu hp_pos hassu hcard1 hjstar
  have hLtop_pos : 0 < ∑ i : D, Real.log ((activeSupSet x i).card : ℝ) := by
    have hnn : ∀ i : D, 0 ≤ Real.log ((activeSupSet x i).card : ℝ) := fun i ↦
      Real.log_nonneg (by exact_mod_cast hcard1 i)
    have hpos0 : 0 < Real.log ((activeSupSet x i₀).card : ℝ) :=
      Real.log_pos (by exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two hi₀)
    exact Finset.sum_pos' (fun i _ ↦ hnn i) ⟨i₀, Finset.mem_univ i₀, hpos0⟩
  have hLzero_neg : ∑ i : D, Real.log (p i (jstar i) : ℝ) < 0 := by
    have hneg : ∀ i : D, Real.log (p i (jstar i) : ℝ) < 0 := fun i ↦
      Real.log_neg (hp_pos i (jstar i)) (hassu.2 i (jstar i))
    have hneg_sum : 0 < ∑ i : D, (-Real.log (p i (jstar i) : ℝ)) :=
      Finset.sum_pos (fun i _ ↦ neg_pos.mpr (hneg i)) ⟨i₀, Finset.mem_univ i₀⟩
    rw [Finset.sum_neg_distrib, neg_pos] at hneg_sum
    exact hneg_sum
  have hb_ev : ∀ᶠ b in Filter.atTop, 0 < deriv (tightnessFun u p x) b ∧ 0 < b :=
    ((tendsto_order.mp hlim_top).1 0 hLtop_pos).and (eventually_gt_atTop 0)
  obtain ⟨b, hb_deriv, hb_pos⟩ := hb_ev.exists
  have hIoo_mem : Set.Ioo 0 b ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT hb_pos
  have ha_ev : ∀ᶠ a in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      deriv (tightnessFun u p x) a < 0 ∧ a ∈ Set.Ioo 0 b :=
    ((tendsto_order.mp hlim_zero).2 0 hLzero_neg).and hIoo_mem
  obtain ⟨a, ha_deriv, ha_mem⟩ := ha_ev.exists
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioi 0 := fun t ht ↦ lt_of_lt_of_le ha_mem.1 ht.1
  have hcont_Icc : ContinuousOn (deriv (tightnessFun u p x)) (Set.Icc a b) :=
    (continuousOn_deriv_tightnessFun hcard1).mono hIcc_sub
  have h0_mem : (0 : ℝ) ∈ Set.Icc (deriv (tightnessFun u p x) a) (deriv (tightnessFun u p x) b) :=
    ⟨ha_deriv.le, hb_deriv.le⟩
  obtain ⟨τstar, hτstar_mem, hτstar_zero⟩ :=
    intermediate_value_Icc ha_mem.2.le hcont_Icc h0_mem
  have hτstar_pos : 0 < τstar := hIcc_sub hτstar_mem
  refine ⟨τstar, hτstar_pos, ?_⟩
  have hconv := convexOn_tightnessFun u p x
  have hdiff := hasDerivAt_tightnessFun (u := u) (p := p) hcard1 hτstar_pos
  have hrd : derivWithin (tightnessFun u p x) (Set.Ioi τstar) τstar = 0 := by
    rw [hdiff.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi τstar),
      ← deriv_tightnessFun_eq hcard1 hτstar_pos]
    exact hτstar_zero
  exact hconv.isMinOn_of_rightDeriv_eq_zero (by rwa [interior_Ioi]) hrd

/-- Corollary of Proposition 3 for binary feasible `x`: `τ ↦ ecpUpperBound τ u p x` attains its
minimum on `(0, ∞)`. -/
theorem exists_isMinOn_ecpUpperBound [Fintype D] [Fintype S] {θ : ℕ} {u : D → S → ℝ}
    {p : D → S → unitInterval} {x : D → S → ℝ}
    (hx : IsFeasibleRec θ x) (hu : ∀ i j, 0 < u i j) (hp_pos : ∀ i j, 0 < (p i j : ℝ))
    (hassu : Assumption1 u p) (hcard1 : ∀ i : D, 1 ≤ (activeSupSet x i).card)
    (hcard2 : ∃ i₀ : D, 2 ≤ (activeSupSet x i₀).card) :
    ∃ τstar > 0,
      IsMinOn (fun τ ↦ ecpUpperBound τ u (fun i j ↦ (p i j : ℝ)) x) (Set.Ioi 0) τstar := by
  obtain ⟨τstar, hpos, hmin⟩ := exists_isMinOn_tightnessFun hu hp_pos hassu hcard1 hcard2
  refine ⟨τstar, hpos, fun τ hτ ↦ ?_⟩
  simpa only [ecpUpperBound_eq_tightnessFun hx] using hmin hτ

end TightnessMinimizer

/-! ### `[A-SP]`, `[ECA-SP]`, Remark 2 (`+ ε`), and Proposition 4 (Section 3.3) -/

section ExponentialConeReformulation

variable {D S : Type*}

/-- Per-demand objective term `V_i^A(x) = τ * log (∑ j, exp (u i j / τ) * p i j * x i j)`
of `[A-SP]`. -/
noncomputable def valA [Fintype S] (τ : ℝ) (u p x : D → S → ℝ) (i : D) : ℝ :=
  τ * Real.log (∑ j : S, Real.exp (u i j / τ) * p i j * x i j)

lemma valA_def [Fintype S] (τ : ℝ) (u p x : D → S → ℝ) (i : D) :
    valA τ u p x i = τ * Real.log (∑ j : S, Real.exp (u i j / τ) * p i j * x i j) := rfl

/-- Total objective `Obj^A(x) = ∑ i, V_i^A(x)` of model `[A-SP]` (`(7a)`). -/
noncomputable def objA [Fintype D] [Fintype S] (τ : ℝ) (u p x : D → S → ℝ) : ℝ :=
  ∑ i : D, valA τ u p x i

lemma objA_def [Fintype D] [Fintype S] (τ : ℝ) (u p x : D → S → ℝ) :
    objA τ u p x = ∑ i : D, valA τ u p x i := rfl

/-- Strict-positivity feasibility for `[A-SP]` with optional shift `ε`: `IsFeasibleRec θ x` and
`0 < ∑ j, exp (u i j / τ) * p i j * x i j + ε` for every demand `i`.
At `ε = 0`, this captures the exact domain `0 < Y_i` enforced by `(Z_i, 1, Y_i) ∈ K_exp` in
`[ECA-SP]`; for `ε > 0` and `0 ≤ p`, it coincides with `IsFeasibleRec θ x`. -/
def IsFeasibleASPEps [Fintype D] [Fintype S] (ε : ℝ) (θ : ℕ) (u p x : D → S → ℝ)
    (τ : ℝ) : Prop :=
  IsFeasibleRec θ x ∧ ∀ i : D, 0 < ∑ j : S, Real.exp (u i j / τ) * p i j * x i j + ε

lemma isFeasibleASPEps_def [Fintype D] [Fintype S] (ε : ℝ) (θ : ℕ) (u p x : D → S → ℝ)
    (τ : ℝ) :
    IsFeasibleASPEps ε θ u p x τ =
      (IsFeasibleRec θ x ∧ ∀ i : D, 0 < ∑ j : S, Real.exp (u i j / τ) * p i j * x i j + ε) := rfl

@[simp]
lemma isFeasibleASPEps_iff [Fintype D] [Fintype S] {ε : ℝ} {θ : ℕ} {u p x : D → S → ℝ}
    {τ : ℝ} :
    IsFeasibleASPEps ε θ u p x τ ↔
      IsFeasibleRec θ x ∧ ∀ i : D, 0 < ∑ j : S, Real.exp (u i j / τ) * p i j * x i j + ε := .rfl

/-- Optimality predicate for the unshifted model `[A-SP]` (`(7a)`) over `PosY`-feasible
recommendations (`IsFeasibleASPEps 0`). -/
def IsOptimalASP [Fintype D] [Fintype S] (τ : ℝ) (θ : ℕ) (u p x : D → S → ℝ) : Prop :=
  IsFeasibleASPEps 0 θ u p x τ ∧
    ∀ x', IsFeasibleASPEps 0 θ u p x' τ → objA τ u p x' ≤ objA τ u p x

lemma isOptimalASP_def [Fintype D] [Fintype S] (τ : ℝ) (θ : ℕ) (u p x : D → S → ℝ) :
    IsOptimalASP τ θ u p x =
      (IsFeasibleASPEps 0 θ u p x τ ∧
        ∀ x', IsFeasibleASPEps 0 θ u p x' τ → objA τ u p x' ≤ objA τ u p x) := rfl

@[simp]
lemma isOptimalASP_iff [Fintype D] [Fintype S] {τ : ℝ} {θ : ℕ} {u p x : D → S → ℝ} :
    IsOptimalASP τ θ u p x ↔
      IsFeasibleASPEps 0 θ u p x τ ∧
        ∀ x', IsFeasibleASPEps 0 θ u p x' τ → objA τ u p x' ≤ objA τ u p x := .rfl

/-- Feasibility predicate for `[ECA-SP]` (`(8a)`–`(8c)`, Proposition 4).
`ProperCone.exponentialCone` places the epigraph variable last (`ProperCone.expTriple (Z i) 1
(Y i)`), equivalent to `exp (Z i) ≤ Y i` (and `Z i ≤ log (Y i)` with `0 < Y i`), matching
the Boyd/ECOS `(Y_i, 1, Z_i) ∈ K_exp` convention. -/
def IsFeasibleECASP [Fintype D] [Fintype S] (τ : ℝ) (θ : ℕ) (u p x : D → S → ℝ)
    (Y Z : D → ℝ) : Prop :=
  IsFeasibleRec θ x ∧
    (∀ i : D, Y i = ∑ j : S, Real.exp (u i j / τ) * p i j * x i j) ∧
    (∀ i : D, 0 ≤ Y i) ∧
    (∀ i : D, ProperCone.expTriple (Z i) 1 (Y i) ∈ ProperCone.exponentialCone)

lemma isFeasibleECASP_def [Fintype D] [Fintype S] (τ : ℝ) (θ : ℕ) (u p x : D → S → ℝ)
    (Y Z : D → ℝ) :
    IsFeasibleECASP τ θ u p x Y Z =
      (IsFeasibleRec θ x ∧
        (∀ i : D, Y i = ∑ j : S, Real.exp (u i j / τ) * p i j * x i j) ∧
        (∀ i : D, 0 ≤ Y i) ∧
        (∀ i : D, ProperCone.expTriple (Z i) 1 (Y i) ∈ ProperCone.exponentialCone)) := rfl

@[simp]
lemma isFeasibleECASP_iff [Fintype D] [Fintype S] {τ : ℝ} {θ : ℕ} {u p x : D → S → ℝ}
    {Y Z : D → ℝ} :
    IsFeasibleECASP τ θ u p x Y Z ↔
      IsFeasibleRec θ x ∧
        (∀ i : D, Y i = ∑ j : S, Real.exp (u i j / τ) * p i j * x i j) ∧
        (∀ i : D, 0 ≤ Y i) ∧
        (∀ i : D, ProperCone.expTriple (Z i) 1 (Y i) ∈ ProperCone.exponentialCone) := .rfl

/-- Objective `τ * ∑ i, Z i` of `[ECA-SP]`. -/
def objECASP [Fintype D] (τ : ℝ) (Z : D → ℝ) : ℝ :=
  τ * ∑ i : D, Z i

lemma objECASP_def [Fintype D] (τ : ℝ) (Z : D → ℝ) :
    objECASP τ Z = τ * ∑ i : D, Z i := rfl

/-- Optimality predicate for `[ECA-SP]`. -/
def IsOptimalECASP [Fintype D] [Fintype S] (τ : ℝ) (θ : ℕ) (u p x : D → S → ℝ)
    (Y Z : D → ℝ) : Prop :=
  IsFeasibleECASP τ θ u p x Y Z ∧
    ∀ x' Y' Z', IsFeasibleECASP τ θ u p x' Y' Z' → objECASP τ Z' ≤ objECASP τ Z

lemma isOptimalECASP_def [Fintype D] [Fintype S] (τ : ℝ) (θ : ℕ) (u p x : D → S → ℝ)
    (Y Z : D → ℝ) :
    IsOptimalECASP τ θ u p x Y Z =
      (IsFeasibleECASP τ θ u p x Y Z ∧
        ∀ x' Y' Z', IsFeasibleECASP τ θ u p x' Y' Z' → objECASP τ Z' ≤ objECASP τ Z) := rfl

@[simp]
lemma isOptimalECASP_iff [Fintype D] [Fintype S] {τ : ℝ} {θ : ℕ} {u p x : D → S → ℝ}
    {Y Z : D → ℝ} :
    IsOptimalECASP τ θ u p x Y Z ↔
      IsFeasibleECASP τ θ u p x Y Z ∧
        ∀ x' Y' Z', IsFeasibleECASP τ θ u p x' Y' Z' → objECASP τ Z' ≤ objECASP τ Z := .rfl

private lemma objECASP_le_sum_log [Fintype D] {G Y Z : D → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hY : ∀ i, Y i = G i)
    (hcone : ∀ i, ProperCone.expTriple (Z i) 1 (Y i) ∈ ProperCone.exponentialCone) :
    objECASP τ Z ≤ τ * ∑ i : D, Real.log (G i) := by
  rw [objECASP_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hYpos : 0 < Y i :=
    (Real.exp_pos (Z i)).trans_le
      (ProperCone.exp_le_iff_expTriple_mem_exponentialCone.mpr (hcone i))
  have hle : Z i ≤ Real.log (G i) := by
    rw [← hY i]
    exact (ProperCone.le_log_iff_expTriple_mem_exponentialCone hYpos).mpr (hcone i)
  exact mul_le_mul_of_nonneg_left hle hτ.le

private lemma isOptimalConeEpi_iff [Fintype D] {R : (D → S → ℝ) → Prop}
    {G : (D → S → ℝ) → D → ℝ} {τ : ℝ} (hτ : 0 < τ) {x : D → S → ℝ} {Y Z : D → ℝ} :
    ((R x ∧ (∀ i, Y i = G x i) ∧ (∀ i, 0 ≤ Y i) ∧
        (∀ i, ProperCone.expTriple (Z i) 1 (Y i) ∈ ProperCone.exponentialCone)) ∧
      ∀ (x' : D → S → ℝ) (Y' Z' : D → ℝ),
        (R x' ∧ (∀ i, Y' i = G x' i) ∧ (∀ i, 0 ≤ Y' i) ∧
          (∀ i, ProperCone.expTriple (Z' i) 1 (Y' i) ∈ ProperCone.exponentialCone)) →
        objECASP τ Z' ≤ objECASP τ Z) ↔
      ((R x ∧ ∀ i, 0 < G x i) ∧
        ∀ x', (R x' ∧ ∀ i, 0 < G x' i) →
          τ * ∑ i : D, Real.log (G x' i) ≤ τ * ∑ i : D, Real.log (G x i)) ∧
        (∀ i : D, Y i = G x i) ∧ (∀ i : D, Z i = Real.log (Y i)) := by
  constructor
  · rintro ⟨⟨hRx, hYeq, hYnn, hcone⟩, hmax⟩
    have hYpos : ∀ i, 0 < Y i := fun i ↦
      (Real.exp_pos (Z i)).trans_le
        (ProperCone.exp_le_iff_expTriple_mem_exponentialCone.mpr (hcone i))
    have hGpos : ∀ i, 0 < G x i := fun i ↦ by rw [← hYeq i]; exact hYpos i
    have hZlog : ∀ i, Z i ≤ Real.log (Y i) := fun i ↦
      (ProperCone.le_log_iff_expTriple_mem_exponentialCone (hYpos i)).mpr (hcone i)
    have hge_log : objECASP τ (fun i ↦ Real.log (Y i)) ≤ objECASP τ Z :=
      hmax x Y (fun i ↦ Real.log (Y i)) ⟨hRx, hYeq, hYnn, fun i ↦
        (ProperCone.le_log_iff_expTriple_mem_exponentialCone (hYpos i)).mp le_rfl⟩
    have hsum_le : ∑ i : D, Real.log (Y i) ≤ ∑ i : D, Z i :=
      (mul_le_mul_iff_right₀ hτ).mp hge_log
    have hsum_eq : ∑ i : D, (Real.log (Y i) - Z i) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hZlog k))
      rw [Finset.sum_sub_distrib]
      exact sub_nonpos.mpr hsum_le
    have hZeq : ∀ i : D, Z i = Real.log (Y i) := fun i ↦ by
      have hterm0 : Real.log (Y i) - Z i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (hZlog k)).mp hsum_eq
          i (Finset.mem_univ i)
      linarith
    have hobj_eq : objECASP τ Z = τ * ∑ i : D, Real.log (G x i) := by
      rw [objECASP_def]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hZeq i, hYeq i]
    refine ⟨⟨⟨hRx, hGpos⟩, fun x' ⟨hRx', hGpos'⟩ ↦ ?_⟩, hYeq, hZeq⟩
    let Y' : D → ℝ := G x'
    let Z' : D → ℝ := fun i ↦ Real.log (Y' i)
    have hobj' : objECASP τ Z' = τ * ∑ i : D, Real.log (G x' i) := rfl
    rw [← hobj', ← hobj_eq]
    exact hmax x' Y' Z' ⟨hRx', fun _ ↦ rfl, fun i ↦ (hGpos' i).le, fun i ↦
      (ProperCone.le_log_iff_expTriple_mem_exponentialCone (hGpos' i)).mp le_rfl⟩
  · rintro ⟨⟨⟨hRx, hGpos⟩, hxmax⟩, hYeq, hZeq⟩
    have hYpos : ∀ i, 0 < Y i := fun i ↦ by rw [hYeq i]; exact hGpos i
    have hfeas : R x ∧ (∀ i, Y i = G x i) ∧ (∀ i, 0 ≤ Y i) ∧
        (∀ i, ProperCone.expTriple (Z i) 1 (Y i) ∈ ProperCone.exponentialCone) :=
      ⟨hRx, hYeq, fun i ↦ (hYpos i).le, fun i ↦
        (ProperCone.le_log_iff_expTriple_mem_exponentialCone (hYpos i)).mp (hZeq i).le⟩
    have hobj_eq : objECASP τ Z = τ * ∑ i : D, Real.log (G x i) := by
      rw [objECASP_def]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hZeq i, hYeq i]
    refine ⟨hfeas, fun x' Y' Z' ⟨hRx', hYeq', _, hcone'⟩ ↦ ?_⟩
    have hGpos' : ∀ i, 0 < G x' i := fun i ↦ by
      rw [← hYeq' i]
      exact (Real.exp_pos (Z' i)).trans_le
        (ProperCone.exp_le_iff_expTriple_mem_exponentialCone.mpr (hcone' i))
    exact (objECASP_le_sum_log hτ hYeq' hcone').trans
      ((hxmax x' ⟨hRx', hGpos'⟩).trans_eq hobj_eq.symm)

theorem pos_of_isFeasibleECASP [Fintype D] [Fintype S] {τ : ℝ} {θ : ℕ} {u p x : D → S → ℝ}
    {Y Z : D → ℝ} (h : IsFeasibleECASP τ θ u p x Y Z) (i : D) :
    0 < Y i := by
  have hexp : Real.exp (Z i) ≤ Y i :=
    ProperCone.exp_le_iff_expTriple_mem_exponentialCone.mpr (h.2.2.2 i)
  exact (Real.exp_pos (Z i)).trans_le hexp

theorem isFeasibleASPEps_zero_iff_exists_isFeasibleECASP [Fintype D] [Fintype S] {τ : ℝ}
    {θ : ℕ} {u p x : D → S → ℝ} :
    IsFeasibleASPEps 0 θ u p x τ ↔ ∃ Y Z : D → ℝ, IsFeasibleECASP τ θ u p x Y Z := by
  constructor
  · rintro ⟨hx, hpos⟩
    let Y : D → ℝ := fun i ↦ ∑ j : S, Real.exp (u i j / τ) * p i j * x i j
    let Z : D → ℝ := fun i ↦ Real.log (Y i)
    have hYpos : ∀ i, 0 < Y i := fun i ↦ by simpa [Y] using hpos i
    refine ⟨Y, Z, hx, fun _ ↦ rfl, fun i ↦ (hYpos i).le, fun i ↦ ?_⟩
    exact (ProperCone.le_log_iff_expTriple_mem_exponentialCone (hYpos i)).mp le_rfl
  · rintro ⟨Y, Z, h⟩
    refine ⟨h.1, fun i ↦ ?_⟩
    rw [add_zero, ← h.2.1 i]
    exact pos_of_isFeasibleECASP h i

theorem objECASP_le_objA [Fintype D] [Fintype S] {τ : ℝ} {θ : ℕ} {u p x : D → S → ℝ}
    {Y Z : D → ℝ} (hτ : 0 < τ) (h : IsFeasibleECASP τ θ u p x Y Z) :
    objECASP τ Z ≤ objA τ u p x := by
  simpa only [objA_def, valA_def, Finset.mul_sum] using objECASP_le_sum_log hτ h.2.1 h.2.2.2

/-- **Proposition 4 (Section 3.3), unshifted exact form**: for any `τ > 0`, `(x, Y, Z)` is
optimal for `[ECA-SP]` if and only if `x` is optimal for `[A-SP]` on `PosY`-feasible
recommendations, `Y i = ∑ j, exp (u i j / τ) * p i j * x i j`, and `Z i = log (Y i)`. -/
theorem isOptimalECASP_iff_isOptimalASP [Fintype D] [Fintype S] {τ : ℝ} {θ : ℕ}
    {u p x : D → S → ℝ} {Y Z : D → ℝ} (hτ : 0 < τ) :
    IsOptimalECASP τ θ u p x Y Z ↔
      IsOptimalASP τ θ u p x ∧
        (∀ i : D, Y i = ∑ j : S, Real.exp (u i j / τ) * p i j * x i j) ∧
        (∀ i : D, Z i = Real.log (Y i)) := by
  let G : (D → S → ℝ) → D → ℝ := fun x' i ↦ ∑ j : S, Real.exp (u i j / τ) * p i j * x' i j
  have hobj : ∀ x', objA τ u p x' = τ * ∑ i : D, Real.log (G x' i) := fun x' ↦ by
    rw [objA_def, Finset.mul_sum]; rfl
  simpa only [IsOptimalECASP, IsFeasibleECASP, IsOptimalASP, IsFeasibleASPEps, add_zero, hobj]
    using isOptimalConeEpi_iff (R := IsFeasibleRec θ) (G := G) hτ

theorem exists_isOptimalECASP_iff_isOptimalASP [Fintype D] [Fintype S] {τ : ℝ} {θ : ℕ}
    {u p x : D → S → ℝ} (hτ : 0 < τ) :
    (∃ Y Z : D → ℝ, IsOptimalECASP τ θ u p x Y Z) ↔ IsOptimalASP τ θ u p x := by
  constructor
  · rintro ⟨Y, Z, hopt⟩
    exact ((isOptimalECASP_iff_isOptimalASP hτ).mp hopt).1
  · intro hopt
    let Y : D → ℝ := fun i ↦ ∑ j : S, Real.exp (u i j / τ) * p i j * x i j
    let Z : D → ℝ := fun i ↦ Real.log (Y i)
    exact ⟨Y, Z, (isOptimalECASP_iff_isOptimalASP hτ).mpr ⟨hopt, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

theorem objECASP_eq_objA_of_isOptimal [Fintype D] [Fintype S] {τ : ℝ} {θ : ℕ}
    {u p x₁ x₂ : D → S → ℝ} {Y₁ Z₁ : D → ℝ} (hτ : 0 < τ)
    (h1 : IsOptimalECASP τ θ u p x₁ Y₁ Z₁) (h2 : IsOptimalASP τ θ u p x₂) :
    objECASP τ Z₁ = objA τ u p x₂ := by
  obtain ⟨h1A, hY1, hZ1⟩ := (isOptimalECASP_iff_isOptimalASP hτ).mp h1
  have hobj1 : objECASP τ Z₁ = objA τ u p x₁ := by
    rw [objECASP_def, objA_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hZ1 i, valA_def, hY1 i]
  rw [hobj1]
  exact le_antisymm (h2.2 x₁ h1A.1) (h1A.2 x₂ h2.1)

theorem exists_isOptimalECASP_of_exists_feasible [Fintype D] [Fintype S] {τ : ℝ} (hτ : 0 < τ)
    (θ : ℕ) (u p : D → S → ℝ) (hex : ∃ x₀ : D → S → ℝ, IsFeasibleASPEps 0 θ u p x₀ τ) :
    ∃ x : D → S → ℝ, ∃ Y Z : D → ℝ, IsOptimalECASP τ θ u p x Y Z := by
  classical
  let F : Finset (D → S → Bool) :=
    Finset.univ.filter (fun b ↦ IsFeasibleASPEps 0 θ u p (boolToRealMat b) τ)
  obtain ⟨x₀, hx₀⟩ := hex
  have hFne : F.Nonempty := by
    refine ⟨realToBoolMat x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rwa [boolToRealMat_realToBoolMat hx₀.1.1]
  obtain ⟨bstar, hbstar, hmax⟩ :=
    Finset.exists_max_image F (fun b ↦ objA τ u p (boolToRealMat b)) hFne
  let xstar := boolToRealMat bstar
  have hxstar_opt : IsOptimalASP τ θ u p xstar := by
    refine ⟨(Finset.mem_filter.mp hbstar).2, fun x' hx' ↦ ?_⟩
    let b' := realToBoolMat x'
    have hb'_eq : boolToRealMat b' = x' := boolToRealMat_realToBoolMat hx'.1.1
    have hb'_mem : b' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hb'_eq]⟩
    simpa [xstar, hb'_eq] using hmax b' hb'_mem
  obtain ⟨Y, Z, hopt⟩ := (exists_isOptimalECASP_iff_isOptimalASP hτ).mpr hxstar_opt
  exact ⟨xstar, Y, Z, hopt⟩

theorem exists_isOptimalECASP [Fintype D] [Fintype S] (hcard : Fintype.card D ≤ Fintype.card S)
    {θ : ℕ} (hθ : 1 ≤ θ) {τ : ℝ} (hτ : 0 < τ) (u p : D → S → ℝ) (hp : ∀ i j, 0 < p i j) :
    ∃ x : D → S → ℝ, ∃ Y Z : D → ℝ, IsOptimalECASP τ θ u p x Y Z := by
  classical
  let eD := Fintype.equivFin D
  let eS := Fintype.equivFin S
  let f : D → S := fun i ↦ eS.symm (Fin.castLE hcard (eD i))
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h
    exact eD.injective (Fin.castLE_injective hcard (eS.symm.injective h))
  let x₀ : D → S → ℝ := fun i j ↦ if j = f i then 1 else 0
  have hx₀_rec : IsFeasibleRec θ x₀ := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp [x₀]; split_ifs <;> simp
    · simp only [x₀, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact_mod_cast hθ
    · have hle : ∑ i : D, (if j = f i then (1 : ℝ) else 0) ≤
          ∑ i : D, (if f i = j then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases h : j = f i <;> simp [h, eq_comm]
      have hcard_le : (Finset.univ.filter fun i : D ↦ f i = j).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i₁ hi₁ i₂ hi₂
        exact hf_inj ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm)
      calc
        ∑ i : D, x₀ i j ≤ ∑ i : D, (if f i = j then (1 : ℝ) else 0) := hle
        _ = ((Finset.univ.filter fun i : D ↦ f i = j).card : ℝ) := by rw [Finset.sum_boole]
        _ ≤ 1 := by exact_mod_cast hcard_le
  have hx₀_pos : ∀ i : D, 0 < ∑ j : S, Real.exp (u i j / τ) * p i j * x₀ i j := by
    intro i
    have hsum : ∑ j : S, Real.exp (u i j / τ) * p i j * x₀ i j =
        Real.exp (u i (f i) / τ) * p i (f i) := by
      have hterm : ∀ j : S,
          Real.exp (u i j / τ) * p i j * x₀ i j =
            if j = f i then Real.exp (u i (f i) / τ) * p i (f i) else 0 := fun j ↦ by
        dsimp [x₀]
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hterm]
      simp
    rw [hsum]
    exact mul_pos (Real.exp_pos _) (hp i (f i))
  exact exists_isOptimalECASP_of_exists_feasible hτ θ u p
    ⟨x₀, hx₀_rec, fun i ↦ by simpa only [add_zero] using hx₀_pos i⟩

/-! ### Shifted Remark 2 formulation (`[A-SP]_ε` and `[ECA-SP]_ε`) -/

/-- Shifted per-demand objective term
`V_i^{A,ε}(x) = τ * log (∑ j, exp (u i j / τ) * p i j * x i j + ε)` from Remark 2. -/
noncomputable def valAShift [Fintype S] (ε τ : ℝ) (u p x : D → S → ℝ) (i : D) : ℝ :=
  τ * Real.log (∑ j : S, Real.exp (u i j / τ) * p i j * x i j + ε)

lemma valAShift_def [Fintype S] (ε τ : ℝ) (u p x : D → S → ℝ) (i : D) :
    valAShift ε τ u p x i =
      τ * Real.log (∑ j : S, Real.exp (u i j / τ) * p i j * x i j + ε) := rfl

/-- Shifted objective `Obj^{A,ε}(x) = ∑ i, V_i^{A,ε}(x)` from Remark 2. -/
noncomputable def objAShift [Fintype D] [Fintype S] (ε τ : ℝ) (u p x : D → S → ℝ) : ℝ :=
  ∑ i : D, valAShift ε τ u p x i

lemma objAShift_def [Fintype D] [Fintype S] (ε τ : ℝ) (u p x : D → S → ℝ) :
    objAShift ε τ u p x = ∑ i : D, valAShift ε τ u p x i := rfl

/-- Optimality predicate for the `ε`-shifted model `[A-SP]_ε` over all binary feasible
recommendations `IsFeasibleRec θ x`. -/
def IsOptimalASPShift [Fintype D] [Fintype S] (ε τ : ℝ) (θ : ℕ) (u p x : D → S → ℝ) : Prop :=
  IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objAShift ε τ u p x' ≤ objAShift ε τ u p x

lemma isOptimalASPShift_def [Fintype D] [Fintype S] (ε τ : ℝ) (θ : ℕ) (u p x : D → S → ℝ) :
    IsOptimalASPShift ε τ θ u p x =
      (IsFeasibleRec θ x ∧
        ∀ x', IsFeasibleRec θ x' → objAShift ε τ u p x' ≤ objAShift ε τ u p x) := rfl

@[simp]
lemma isOptimalASPShift_iff [Fintype D] [Fintype S] {ε τ : ℝ} {θ : ℕ} {u p x : D → S → ℝ} :
    IsOptimalASPShift ε τ θ u p x ↔
      IsFeasibleRec θ x ∧ ∀ x', IsFeasibleRec θ x' → objAShift ε τ u p x' ≤ objAShift ε τ u p x :=
  .rfl

/-- Feasibility predicate for the `ε`-shifted MIECP `[ECA-SP]_ε` (Remark 2), where
`Y i = ∑ j, exp (u i j / τ) * p i j * x i j + ε`. -/
def IsFeasibleECASPShift [Fintype D] [Fintype S] (ε τ : ℝ) (θ : ℕ) (u p x : D → S → ℝ)
    (Y Z : D → ℝ) : Prop :=
  IsFeasibleRec θ x ∧
    (∀ i : D, Y i = ∑ j : S, Real.exp (u i j / τ) * p i j * x i j + ε) ∧
    (∀ i : D, 0 ≤ Y i) ∧
    (∀ i : D, ProperCone.expTriple (Z i) 1 (Y i) ∈ ProperCone.exponentialCone)

lemma isFeasibleECASPShift_def [Fintype D] [Fintype S] (ε τ : ℝ) (θ : ℕ) (u p x : D → S → ℝ)
    (Y Z : D → ℝ) :
    IsFeasibleECASPShift ε τ θ u p x Y Z =
      (IsFeasibleRec θ x ∧
        (∀ i : D, Y i = ∑ j : S, Real.exp (u i j / τ) * p i j * x i j + ε) ∧
        (∀ i : D, 0 ≤ Y i) ∧
        (∀ i : D, ProperCone.expTriple (Z i) 1 (Y i) ∈ ProperCone.exponentialCone)) := rfl

@[simp]
lemma isFeasibleECASPShift_iff [Fintype D] [Fintype S] {ε τ : ℝ} {θ : ℕ} {u p x : D → S → ℝ}
    {Y Z : D → ℝ} :
    IsFeasibleECASPShift ε τ θ u p x Y Z ↔
      IsFeasibleRec θ x ∧
        (∀ i : D, Y i = ∑ j : S, Real.exp (u i j / τ) * p i j * x i j + ε) ∧
        (∀ i : D, 0 ≤ Y i) ∧
        (∀ i : D, ProperCone.expTriple (Z i) 1 (Y i) ∈ ProperCone.exponentialCone) := .rfl

/-- Optimality predicate for the `ε`-shifted MIECP `[ECA-SP]_ε`. -/
def IsOptimalECASPShift [Fintype D] [Fintype S] (ε τ : ℝ) (θ : ℕ) (u p x : D → S → ℝ)
    (Y Z : D → ℝ) : Prop :=
  IsFeasibleECASPShift ε τ θ u p x Y Z ∧
    ∀ x' Y' Z', IsFeasibleECASPShift ε τ θ u p x' Y' Z' → objECASP τ Z' ≤ objECASP τ Z

lemma isOptimalECASPShift_def [Fintype D] [Fintype S] (ε τ : ℝ) (θ : ℕ) (u p x : D → S → ℝ)
    (Y Z : D → ℝ) :
    IsOptimalECASPShift ε τ θ u p x Y Z =
      (IsFeasibleECASPShift ε τ θ u p x Y Z ∧
        ∀ x' Y' Z', IsFeasibleECASPShift ε τ θ u p x' Y' Z' → objECASP τ Z' ≤ objECASP τ Z) := rfl

@[simp]
lemma isOptimalECASPShift_iff [Fintype D] [Fintype S] {ε τ : ℝ} {θ : ℕ} {u p x : D → S → ℝ}
    {Y Z : D → ℝ} :
    IsOptimalECASPShift ε τ θ u p x Y Z ↔
      IsFeasibleECASPShift ε τ θ u p x Y Z ∧
        ∀ x' Y' Z', IsFeasibleECASPShift ε τ θ u p x' Y' Z' → objECASP τ Z' ≤ objECASP τ Z :=
  .rfl

private lemma shift_sum_pos [Fintype D] [Fintype S] {ε τ : ℝ} {θ : ℕ} {u p x : D → S → ℝ}
    (hε : 0 < ε) (hp : ∀ i j, 0 ≤ p i j) (hx : IsFeasibleRec θ x) (i : D) :
    0 < ∑ j : S, Real.exp (u i j / τ) * p i j * x i j + ε := by
  have hsum_nn : 0 ≤ ∑ j : S, Real.exp (u i j / τ) * p i j * x i j :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (hp i j)) (hx.nonneg i j)
  linarith

theorem isFeasibleRec_iff_exists_isFeasibleECASPShift [Fintype D] [Fintype S] {ε τ : ℝ}
    {θ : ℕ} {u p x : D → S → ℝ} (hε : 0 < ε) (hp : ∀ i j, 0 ≤ p i j) :
    IsFeasibleRec θ x ↔ ∃ Y Z : D → ℝ, IsFeasibleECASPShift ε τ θ u p x Y Z := by
  constructor
  · intro hx
    let Y : D → ℝ := fun i ↦ ∑ j : S, Real.exp (u i j / τ) * p i j * x i j + ε
    let Z : D → ℝ := fun i ↦ Real.log (Y i)
    have hYpos : ∀ i, 0 < Y i := shift_sum_pos hε hp hx
    refine ⟨Y, Z, hx, fun _ ↦ rfl, fun i ↦ (hYpos i).le, fun i ↦ ?_⟩
    exact (ProperCone.le_log_iff_expTriple_mem_exponentialCone (hYpos i)).mp le_rfl
  · rintro ⟨_, _, h⟩
    exact h.1

theorem objECASP_le_objAShift [Fintype D] [Fintype S] {ε τ : ℝ} {θ : ℕ} {u p x : D → S → ℝ}
    {Y Z : D → ℝ} (hτ : 0 < τ) (h : IsFeasibleECASPShift ε τ θ u p x Y Z) :
    objECASP τ Z ≤ objAShift ε τ u p x := by
  simpa only [objAShift_def, valAShift_def, Finset.mul_sum] using
    objECASP_le_sum_log hτ h.2.1 h.2.2.2

/-- **Proposition 4 (Section 3.3), shifted Remark 2 form**: for any `ε > 0`, `τ > 0`, and
`0 ≤ p`, `(x, Y, Z)` is optimal for `[ECA-SP]_ε` if and only if `x` is optimal for `[A-SP]_ε`,
`Y i = ∑ j, exp (u i j / τ) * p i j * x i j + ε`, and `Z i = log (Y i)`. -/
theorem isOptimalECASPShift_iff_isOptimalASPShift [Fintype D] [Fintype S] {ε τ : ℝ} {θ : ℕ}
    {u p x : D → S → ℝ} {Y Z : D → ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hp : ∀ i j, 0 ≤ p i j) :
    IsOptimalECASPShift ε τ θ u p x Y Z ↔
      IsOptimalASPShift ε τ θ u p x ∧
        (∀ i : D, Y i = ∑ j : S, Real.exp (u i j / τ) * p i j * x i j + ε) ∧
        (∀ i : D, Z i = Real.log (Y i)) := by
  let G : (D → S → ℝ) → D → ℝ := fun x' i ↦ ∑ j : S, Real.exp (u i j / τ) * p i j * x' i j + ε
  have hpos_iff : ∀ x', (IsFeasibleRec θ x' ∧ ∀ i, 0 < G x' i) ↔ IsFeasibleRec θ x' := fun x' ↦
    ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, shift_sum_pos hε hp hx⟩⟩
  have hobj : ∀ x', objAShift ε τ u p x' = τ * ∑ i : D, Real.log (G x' i) := fun x' ↦ by
    rw [objAShift_def, Finset.mul_sum]; rfl
  have hbase := isOptimalConeEpi_iff (R := IsFeasibleRec θ) (G := G) hτ (x := x) (Y := Y) (Z := Z)
  simpa only [IsOptimalECASPShift, IsFeasibleECASPShift, IsOptimalASPShift, hpos_iff, hobj]
    using hbase

theorem exists_isOptimalECASPShift_iff_isOptimalASPShift [Fintype D] [Fintype S] {ε τ : ℝ}
    {θ : ℕ} {u p x : D → S → ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hp : ∀ i j, 0 ≤ p i j) :
    (∃ Y Z : D → ℝ, IsOptimalECASPShift ε τ θ u p x Y Z) ↔ IsOptimalASPShift ε τ θ u p x := by
  constructor
  · rintro ⟨Y, Z, hopt⟩
    exact ((isOptimalECASPShift_iff_isOptimalASPShift hε hτ hp).mp hopt).1
  · intro hopt
    let Y : D → ℝ := fun i ↦ ∑ j : S, Real.exp (u i j / τ) * p i j * x i j + ε
    let Z : D → ℝ := fun i ↦ Real.log (Y i)
    exact ⟨Y, Z, (isOptimalECASPShift_iff_isOptimalASPShift hε hτ hp).mpr
      ⟨hopt, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

theorem objECASP_eq_objAShift_of_isOptimal [Fintype D] [Fintype S] {ε τ : ℝ} {θ : ℕ}
    {u p x₁ x₂ : D → S → ℝ} {Y₁ Z₁ : D → ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hp : ∀ i j, 0 ≤ p i j) (h1 : IsOptimalECASPShift ε τ θ u p x₁ Y₁ Z₁)
    (h2 : IsOptimalASPShift ε τ θ u p x₂) :
    objECASP τ Z₁ = objAShift ε τ u p x₂ := by
  obtain ⟨h1A, hY1, hZ1⟩ := (isOptimalECASPShift_iff_isOptimalASPShift hε hτ hp).mp h1
  have hobj1 : objECASP τ Z₁ = objAShift ε τ u p x₁ := by
    rw [objECASP_def, objAShift_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hZ1 i, valAShift_def, hY1 i]
  rw [hobj1]
  exact le_antisymm (h2.2 x₁ h1A.1) (h1A.2 x₂ h2.1)

theorem exists_isOptimalECASPShift [Fintype D] [Fintype S] {ε τ : ℝ} (hε : 0 < ε)
    (hτ : 0 < τ) (θ : ℕ) (u p : D → S → ℝ) (hp : ∀ i j, 0 ≤ p i j) :
    ∃ x : D → S → ℝ, ∃ Y Z : D → ℝ, IsOptimalECASPShift ε τ θ u p x Y Z := by
  obtain ⟨x, hx_rec, hx_max⟩ := exists_max_on_isFeasibleRec θ (objAShift ε τ u p)
  obtain ⟨Y, Z, hopt⟩ := (exists_isOptimalECASPShift_iff_isOptimalASPShift hε hτ hp).mpr
    ⟨hx_rec, hx_max⟩
  exact ⟨x, Y, Z, hopt⟩

end ExponentialConeReformulation

end Papers.arxiv_2510_19122
