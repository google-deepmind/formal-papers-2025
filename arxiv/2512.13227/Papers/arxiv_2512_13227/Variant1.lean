module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarit Khirirat, Abdurakhmon Sadiev, Yury
   Demidovich, Peter Richtárik, "Better LMO-based Momentum Methods with Second-Order
   Information", arXiv:2512.13227 (v1), https://arxiv.org/abs/2512.13227. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13227.Core

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Midpoint Hessian-Corrected LMO Momentum (`arXiv:2512.13227v1`)

## Main declarations

* `uniformUnitMeasure`, `IsIndependentSamplePairSeq`, `exists_independentSamplePairSeq`.
* `variant1BetaState`, `variant1State`, `variant1Iterates`, `variant1Momentum`.
* `integral_hessianOperator_segment_eq_sub`, `variant1_convergence`,
  `step5_reversed_jensen_counterexample`, `variant1_logisticWelsch_witness`.

## Source correspondence

* Algorithm 1 (`L356`, Variant 1) & Theorem 1 (`L381`): `variant1BetaState`,
  `variant1State`, `variant1_convergence`.

## Formalization notes

Proof Step 5 (`L902–904`) applies the reversed Jensen bound `√(E[X²]) ≤ E[X]` (refuted by
`step5_reversed_jensen_counterexample`); `variant1_convergence` proves the literal bound under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via conditional peel-back.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_13227

open Filter MeasureTheory NonsmoothOptimization Optimization ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 1: Uniform Midpoint Measure & Independent Sample Pairs -/

section UniformMidpoint

/-- Uniform probability measure on `[0, 1] ⊆ ℝ` for Variant 1 midpoint sampling. -/
@[nolint defsWithUnderscore]
def uniformUnitMeasure : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `uniformUnitMeasure`. -/
theorem uniformUnitMeasure_def : uniformUnitMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rfl

/-- `uniformUnitMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure :=
  ⟨by rw [uniformUnitMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one]⟩

/-- Integrating against `uniformUnitMeasure` equals the interval integral on `0..1`. -/
theorem integral_uniformUnitMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ → G) : ∫ b, g b ∂uniformUnitMeasure = ∫ b in (0 : ℝ)..1, g b := by
  rw [uniformUnitMeasure_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

/-- Samples from `uniformUnitMeasure` lie in `Set.Icc 0 1` almost everywhere. -/
theorem ae_mem_Icc_uniformUnitMeasure : ∀ᵐ b ∂uniformUnitMeasure, b ∈ Set.Icc (0 : ℝ) 1 := by
  rw [uniformUnitMeasure_def]; exact ae_restrict_mem measurableSet_Icc

variable {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [mΞ : MeasurableSpace Ξ]

/-- Adapted i.i.d. sample-pair sequence `(ξ_k, b_k) ~ μD × Uniform[0, 1]`. -/
@[nolint defsWithUnderscore]
def IsIndependentSamplePairSeq (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (μD : Measure Ξ)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) : Prop :=
  IsIndependentSampleSeq ℱ P (μD.prod uniformUnitMeasure) (fun k ω ↦ (ξ k ω, b k ω))

/-- Definitional unfolding of `IsIndependentSamplePairSeq`. -/
theorem isIndependentSamplePairSeq_def (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (μD : Measure Ξ)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) :
    IsIndependentSamplePairSeq ℱ P μD ξ b =
      IsIndependentSampleSeq ℱ P (μD.prod uniformUnitMeasure) (fun k ω ↦ (ξ k ω, b k ω)) := by
  rfl

/-- Equivalence characterization of `IsIndependentSamplePairSeq`. -/
@[simp, grind =] theorem isIndependentSamplePairSeq_iff {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {μD : Measure Ξ} {ξ : ℕ → Ω → Ξ} {b : ℕ → Ω → ℝ} :
    IsIndependentSamplePairSeq ℱ P μD ξ b ↔
      IsIndependentSampleSeq ℱ P (μD.prod uniformUnitMeasure) (fun k ω ↦ (ξ k ω, b k ω)) := by
  exact Iff.rfl

section SamplePairProj
variable {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {μD : Measure Ξ} {ξ : ℕ → Ω → Ξ}
  {b : ℕ → Ω → ℝ} (h : IsIndependentSamplePairSeq ℱ P μD ξ b)
include h

theorem IsIndependentSamplePairSeq.measurable_succ_ξ (k : ℕ) : Measurable[ℱ (k + 1)] (ξ k) :=
  measurable_fst.comp ((isIndependentSamplePairSeq_iff.mp h).measurable_succ k)

theorem IsIndependentSamplePairSeq.measurable_succ_b (k : ℕ) : Measurable[ℱ (k + 1)] (b k) :=
  measurable_snd.comp ((isIndependentSamplePairSeq_iff.mp h).measurable_succ k)

theorem IsIndependentSamplePairSeq.measurable_ξ (k : ℕ) : Measurable (ξ k) :=
  measurable_fst.comp ((isIndependentSamplePairSeq_iff.mp h).measurable k)

theorem IsIndependentSamplePairSeq.measurable_b (k : ℕ) : Measurable (b k) :=
  measurable_snd.comp ((isIndependentSamplePairSeq_iff.mp h).measurable k)

theorem IsIndependentSamplePairSeq.indep (k : ℕ) :
    Indep (ℱ k) ((inferInstance : MeasurableSpace (Ξ × ℝ)).comap (fun ω ↦ (ξ k ω, b k ω))) P :=
  (isIndependentSamplePairSeq_iff.mp h).indep k

theorem IsIndependentSamplePairSeq.map_eq_ξ (k : ℕ) : Measure.map (ξ k) P = μD := by
  have h1 := isIndependentSamplePairSeq_iff.mp h
  have : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  calc Measure.map (ξ k) P
      = Measure.map (Prod.fst ∘ fun ω ↦ (ξ k ω, b k ω)) P := rfl
    _ = Measure.map Prod.fst (Measure.map (fun ω ↦ (ξ k ω, b k ω)) P) :=
        (Measure.map_map measurable_fst (h1.measurable k)).symm
    _ = Measure.map Prod.fst (μD.prod uniformUnitMeasure) := by rw [h1.map_eq k]
    _ = μD := by rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem IsIndependentSamplePairSeq.map_eq_b [IsProbabilityMeasure μD] (k : ℕ) :
    Measure.map (b k) P = uniformUnitMeasure := by
  have h1 := isIndependentSamplePairSeq_iff.mp h
  have : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  calc Measure.map (b k) P
      = Measure.map (Prod.snd ∘ fun ω ↦ (ξ k ω, b k ω)) P := rfl
    _ = Measure.map Prod.snd (Measure.map (fun ω ↦ (ξ k ω, b k ω)) P) :=
        (Measure.map_map measurable_snd (h1.measurable k)).symm
    _ = Measure.map Prod.snd (μD.prod uniformUnitMeasure) := by rw [h1.map_eq k]
    _ = uniformUnitMeasure := by rw [Measure.map_snd_prod, measure_univ, one_smul]

theorem IsIndependentSamplePairSeq.indepFun [IsProbabilityMeasure μD] (k : ℕ) :
    IndepFun (ξ k) (b k) P := by
  have h1 := isIndependentSamplePairSeq_iff.mp h
  have : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  have hσξ : SigmaFinite (P.map (ξ k)) := by rw [h.map_eq_ξ k]; infer_instance
  have hσb : SigmaFinite (P.map (b k)) := by rw [h.map_eq_b k]; infer_instance
  refine (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map'
    (h.measurable_ξ k).aemeasurable (h.measurable_b k).aemeasurable hσξ hσb).mpr ?_
  rw [h.map_eq_ξ k, h.map_eq_b k, h1.map_eq k]

theorem IsIndependentSamplePairSeq.isIndependentSampleSeq_ξ :
    IsIndependentSampleSeq ℱ P μD ξ := by
  rw [isIndependentSampleSeq_iff]
  intro k
  have hle : mΞ.comap (ξ k) ≤
      (inferInstance : MeasurableSpace (Ξ × ℝ)).comap (fun ω ↦ (ξ k ω, b k ω)) := by
    change MeasurableSpace.comap (Prod.fst ∘ fun ω ↦ (ξ k ω, b k ω)) mΞ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  exact ⟨h.measurable_succ_ξ k, ProbabilityTheory.indep_of_indep_of_le_right (h.indep k) hle,
    h.map_eq_ξ k⟩

end SamplePairProj

/-- Canonical infinite-product realization of `IsIndependentSamplePairSeq`. -/
theorem exists_independentSamplePairSeq (μD : Measure Ξ) [IsProbabilityMeasure μD] :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Ξ × ℝ)))
      (P : Measure (ℕ → Ξ × ℝ)),
      IsProbabilityMeasure P ∧
      IsIndependentSamplePairSeq ℱ P μD (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) := by
  have : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  simpa [isIndependentSamplePairSeq_iff] using
    exists_independentSampleSeq (μD.prod uniformUnitMeasure)

end UniformMidpoint

/-! ### Section 2: Algorithm 1 Variant 1 -/

section AlgorithmVariant1

variable {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- General-`β` state trajectory `(x_k, m_k)` of midpoint Hessian-corrected LMO momentum. -/
@[nolint defsWithUnderscore]
def variant1BetaState (f_ξ : Ξ → E → ℝ) (_η α β : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) : ℕ → Ω → E × E
  | 0, ω => (x₀, m₀ ω)
  | k + 1, ω =>
    let st := variant1BetaState f_ξ _η α β lmo ξ b x₀ m₀ k ω
    let x_next := st.1 + lmo st.2
    let x_mid := b k ω • x_next + (1 - b k ω) • st.1
    (x_next, (1 - α) • (st.2 + (β / (1 - α)) •
      TauCeti.hessianOperator (f_ξ (ξ k ω)) x_mid (x_next - st.1)) +
      α • gradient (f_ξ (ξ k ω)) x_next)

@[simp, grind =] theorem variant1BetaState_zero (f_ξ : Ξ → E → ℝ) (η α β : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    variant1BetaState f_ξ η α β lmo ξ b x₀ m₀ 0 ω = (x₀, m₀ ω) := by rfl

@[simp, grind =] theorem variant1BetaState_succ (f_ξ : Ξ → E → ℝ) (η α β : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant1BetaState f_ξ η α β lmo ξ b x₀ m₀ (k + 1) ω =
      let st := variant1BetaState f_ξ η α β lmo ξ b x₀ m₀ k ω
      let x_next := st.1 + lmo st.2
      let x_mid := b k ω • x_next + (1 - b k ω) • st.1
      (x_next, (1 - α) • (st.2 + (β / (1 - α)) •
        TauCeti.hessianOperator (f_ξ (ξ k ω)) x_mid (x_next - st.1)) +
        α • gradient (f_ξ (ξ k ω)) x_next) := by rfl

/-- Midpoint Hessian-corrected LMO momentum `(x_k, m_k)` for `β = 1 - α`, avoiding division. -/
@[nolint defsWithUnderscore]
def variant1State (f_ξ : Ξ → E → ℝ) (_η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) : ℕ → Ω → E × E
  | 0, ω => (x₀, m₀ ω)
  | k + 1, ω =>
    let st := variant1State f_ξ _η α lmo ξ b x₀ m₀ k ω
    let x_next := st.1 + lmo st.2
    let x_mid := b k ω • x_next + (1 - b k ω) • st.1
    (x_next, (1 - α) • (st.2 +
      TauCeti.hessianOperator (f_ξ (ξ k ω)) x_mid (x_next - st.1)) +
      α • gradient (f_ξ (ξ k ω)) x_next)

@[simp, grind =] theorem variant1State_zero (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    variant1State f_ξ η α lmo ξ b x₀ m₀ 0 ω = (x₀, m₀ ω) := by rfl

@[simp, grind =] theorem variant1State_succ (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant1State f_ξ η α lmo ξ b x₀ m₀ (k + 1) ω =
      let st := variant1State f_ξ η α lmo ξ b x₀ m₀ k ω
      let x_next := st.1 + lmo st.2
      let x_mid := b k ω • x_next + (1 - b k ω) • st.1
      (x_next, (1 - α) • (st.2 +
        TauCeti.hessianOperator (f_ξ (ξ k ω)) x_mid (x_next - st.1)) +
        α • gradient (f_ξ (ξ k ω)) x_next) := by rfl

/-- When `α ≠ 1`, `variant1BetaState` with `β = 1 - α` equals `variant1State`. -/
theorem variant1BetaState_one_sub (f_ξ : Ξ → E → ℝ) (η : ℝ) {α : ℝ} (hα : α ≠ 1)
    (lmo : E → E) (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) :
    variant1BetaState f_ξ η α (1 - α) lmo ξ b x₀ m₀ =
      variant1State f_ξ η α lmo ξ b x₀ m₀ := by
  funext k ω
  have hsub : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  induction k with
  | zero => rfl
  | succ k ih => simp [variant1BetaState_succ, variant1State_succ, ih, div_self hsub]

/-- Iterate sequence `x_k` of midpoint Hessian-corrected LMO momentum (`β = 1 - α`). -/
@[nolint defsWithUnderscore]
def variant1Iterates (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) : E :=
  (variant1State f_ξ η α lmo ξ b x₀ m₀ k ω).1

theorem variant1Iterates_def (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant1Iterates f_ξ η α lmo ξ b x₀ m₀ k ω =
      (variant1State f_ξ η α lmo ξ b x₀ m₀ k ω).1 := by rfl

@[simp, grind =] theorem variant1Iterates_apply (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant1Iterates f_ξ η α lmo ξ b x₀ m₀ k ω =
      (variant1State f_ξ η α lmo ξ b x₀ m₀ k ω).1 := by rfl

/-- Momentum sequence `m_k` of midpoint Hessian-corrected LMO momentum (`β = 1 - α`). -/
@[nolint defsWithUnderscore]
def variant1Momentum (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) : E :=
  (variant1State f_ξ η α lmo ξ b x₀ m₀ k ω).2

theorem variant1Momentum_def (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant1Momentum f_ξ η α lmo ξ b x₀ m₀ k ω =
      (variant1State f_ξ η α lmo ξ b x₀ m₀ k ω).2 := by rfl

@[simp, grind =] theorem variant1Momentum_apply (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant1Momentum f_ξ η α lmo ξ b x₀ m₀ k ω =
      (variant1State f_ξ η α lmo ξ b x₀ m₀ k ω).2 := by rfl

@[grind =]
theorem variant1Iterates_zero (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    variant1Iterates f_ξ η α lmo ξ b x₀ m₀ 0 ω = x₀ := by rfl

theorem variant1Iterates_succ (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant1Iterates f_ξ η α lmo ξ b x₀ m₀ (k + 1) ω =
      variant1Iterates f_ξ η α lmo ξ b x₀ m₀ k ω +
        lmo (variant1Momentum f_ξ η α lmo ξ b x₀ m₀ k ω) := by rfl

@[grind =]
theorem variant1Momentum_zero (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (ω : Ω) :
    variant1Momentum f_ξ η α lmo ξ b x₀ m₀ 0 ω = m₀ ω := by rfl

theorem variant1Momentum_succ (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    variant1Momentum f_ξ η α lmo ξ b x₀ m₀ (k + 1) ω =
      (1 - α) • (variant1Momentum f_ξ η α lmo ξ b x₀ m₀ k ω +
        TauCeti.hessianOperator (f_ξ (ξ k ω))
          (b k ω • variant1Iterates f_ξ η α lmo ξ b x₀ m₀ (k + 1) ω +
            (1 - b k ω) • variant1Iterates f_ξ η α lmo ξ b x₀ m₀ k ω)
          (variant1Iterates f_ξ η α lmo ξ b x₀ m₀ (k + 1) ω -
            variant1Iterates f_ξ η α lmo ξ b x₀ m₀ k ω)) +
        α • gradient (f_ξ (ξ k ω)) (variant1Iterates f_ξ η α lmo ξ b x₀ m₀ (k + 1) ω) := by rfl

/-- Each iterate transition of `variant1Iterates` satisfies `IsLmoStep e η`. -/
theorem variant1Iterates_isLmoStep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace E] {e : E ≃L[ℝ] F} {η α : ℝ} {lmo : E → E}
    (hlmo : IsMeasurableLmo e η lmo) (f_ξ : Ξ → E → ℝ) (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    IsLmoStep e η (variant1Iterates f_ξ η α lmo ξ b x₀ m₀ k ω)
      (variant1Momentum f_ξ η α lmo ξ b x₀ m₀ k ω)
      (variant1Iterates f_ξ η α lmo ξ b x₀ m₀ (k + 1) ω) := by
  rw [variant1Iterates_succ]
  exact hlmo.isLmoStep _ _

/-- Consecutive `variant1Iterates` increments satisfy `‖e (x_{k+1} - x_k)‖ ≤ η`. -/
theorem variant1Iterates_norm_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace E] {e : E ≃L[ℝ] F} {η α : ℝ} {lmo : E → E}
    (hlmo : IsMeasurableLmo e η lmo) (f_ξ : Ξ → E → ℝ) (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ)
    (x₀ : E) (m₀ : Ω → E) (k : ℕ) (ω : Ω) :
    ‖e (variant1Iterates f_ξ η α lmo ξ b x₀ m₀ (k + 1) ω -
      variant1Iterates f_ξ η α lmo ξ b x₀ m₀ k ω)‖ ≤ η :=
  (variant1Iterates_isLmoStep hlmo f_ξ ξ b x₀ m₀ k ω).norm_sub_le

end AlgorithmVariant1

/-! ### Section 3: FTC for Differentiable Gradient & Integral Bounds -/

section CalculusBounds

/-- Fundamental theorem of calculus for `gradient f` along the segment `[x, x']`, requiring only
`IsRelaxedGradLipschitz` and everywhere differentiability of `gradient f` (no `ContDiff ℝ 2`). -/
theorem integral_hessianOperator_segment_eq_sub {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : E ≃L[ℝ] F} {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf_grad : IsRelaxedGradLipschitz e L₀ L₁ f) (hf_twice : Differentiable ℝ (gradient f))
    (x x' : E) :
    ∫ b in (0 : ℝ)..1, TauCeti.hessianOperator f (b • x' + (1 - b) • x) (x' - x) =
      gradient f x' - gradient f x := by
  let γ : ℝ → E := fun s ↦ s • x' + (1 - s) • x
  let G : ℝ → E := fun s ↦ gradient f (γ s)
  let H : ℝ → E := fun s ↦ TauCeti.hessianOperator f (γ s) (x' - x)
  have hγ_eq : ∀ s : ℝ, γ s = x + s • (x' - x) := fun s ↦ by dsimp [γ]; module
  have hderiv : ∀ s : ℝ, HasDerivAt G (H s) s := fun s ↦ by
    have hγ : HasDerivAt γ (x' - x) s := by
      rw [show γ = fun t ↦ x + t • (x' - x) from funext hγ_eq]
      simpa using ((hasDerivAt_id s).smul_const (x' - x)).const_add x
    have hfd : HasFDerivAt (gradient f) (TauCeti.hessianOperator f (γ s)) (γ s) := by
      rw [← TauCeti.fderiv_gradient]
      exact (hf_twice (γ s)).hasFDerivAt
    simpa only [Function.comp_def, G, H] using hfd.comp_hasDerivAt s hγ
  have hG_cont : Continuous G :=
    hf_twice.continuous.comp (by fun_prop : Continuous γ)
  let D : ℕ → ℝ → E := fun n s ↦ ((n : ℝ) + 1) • (G (s + 1 / ((n : ℝ) + 1)) - G s)
  have hD_meas : ∀ n : ℕ, AEStronglyMeasurable (D n) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun n ↦ (Continuous.smul continuous_const ((hG_cont.comp (continuous_id.add
      continuous_const)).sub hG_cont)).aestronglyMeasurable
  have hD_tendsto : ∀ s : ℝ, Tendsto (fun n : ℕ ↦ D n s) atTop (𝓝 (H s)) := fun s ↦ by
    have hslope := (hderiv s).tendsto_slope_zero_right
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat
        (.of_forall fun n : ℕ ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
    simpa [D, Function.comp_def, one_div] using hslope.comp ht
  have hH_meas : AEStronglyMeasurable H (volume.restrict (Ioc (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_tendsto_ae atTop hD_meas (.of_forall hD_tendsto)
  let C : ℝ := ‖(e : E →L[ℝ] F)‖ * ((L₀ + L₁ * ‖dualOfInner e (gradient f x)‖) *
    Real.exp (L₁ * ‖e (x' - x)‖)) * ‖e (x' - x)‖
  have hC_nn : 0 ≤ C := by
    have := hf_grad.nonneg_left; have := hf_grad.nonneg_right; positivity
  have hH_bound : ∀ s ∈ Ioc (0 : ℝ) 1, ‖H s‖ ≤ C := fun s hs ↦ by
    have h1 := norm_le_opNorm_mul_dualOfInner e (H s)
    have h2 := norm_dualOfInner_apply_le_dualOpCLM e (TauCeti.hessianOperator f (γ s)) (x' - x)
    have h34 := (hf_grad.dualOpNorm_hessian_le (hf_twice (γ s))).trans
      (hf_grad.localSmoothness_le_mul_exp (γ s) x)
    have h5 : ‖e (γ s - x)‖ ≤ ‖e (x' - x)‖ := by
      rw [show γ s - x = s • (x' - x) by rw [hγ_eq, add_sub_cancel_left], map_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hs.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have h6 : (L₀ + L₁ * ‖dualOfInner e (gradient f x)‖) * Real.exp (L₁ * ‖e (γ s - x)‖) ≤
        (L₀ + L₁ * ‖dualOfInner e (gradient f x)‖) * Real.exp (L₁ * ‖e (x' - x)‖) := by
      have := hf_grad.nonneg_left; have := hf_grad.nonneg_right; gcongr
    exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right
      (h34.trans h6) (norm_nonneg _))) (norm_nonneg _))).trans_eq (by dsimp [C]; ring)
  have hH_int : IntervalIntegrable H volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrableOn_const (C := C) measure_Ioc_lt_top.ne).mono' hH_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hH_bound s hs
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hH_int
  simpa only [G, γ, zero_smul, one_smul, sub_self, sub_zero, zero_add, add_zero] using hftc

/-- Integral bound `∫ b in 0..1, b^2 * exp(a * b) ≤ exp a / a` for `a > 0`. -/
theorem integral_sq_mul_exp_le {a : ℝ} (ha : 0 < a) :
    ∫ b in (0 : ℝ)..1, b ^ 2 * Real.exp (a * b) ≤ Real.exp a / a := by
  let F : ℝ → ℝ := fun b ↦ b ^ 2 * Real.exp (a * b) / a
  let F' : ℝ → ℝ := fun b ↦ b ^ 2 * Real.exp (a * b) + 2 * b * Real.exp (a * b) / a
  have hderiv : ∀ b : ℝ, HasDerivAt F (F' b) b := fun b ↦ by
    have hb2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * b) b := by simpa using hasDerivAt_pow 2 b
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * b)) b := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_exp (a * b)).comp b ((hasDerivAt_id b).const_mul a)
    convert (hb2.mul hexp).div_const a using 1
    simp only [F']; field_simp [ha.ne']; ring
  have hmono : ∀ b ∈ Icc (0 : ℝ) 1, b ^ 2 * Real.exp (a * b) ≤ F' b := fun b hb ↦ by
    dsimp [F']; have := hb.1; linarith [show 0 ≤ 2 * b * Real.exp (a * b) / a by positivity]
  have hi1 : IntervalIntegrable (fun b : ℝ ↦ b ^ 2 * Real.exp (a * b)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hi2 : IntervalIntegrable F' volume 0 1 := (Continuous.intervalIntegrable (by fun_prop) 0 1)
  refine (intervalIntegral.integral_mono_on zero_le_one hi1 hi2 hmono).trans_eq ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ ↦ hderiv b) hi2]; simp [F]

end CalculusBounds

/-! ### Section 4: Convergence of Algorithm 1 Variant 1 (Theorem 1) -/

section Theorem1

private lemma norm_add_three_sq_le {G : Type*} [NormedAddCommGroup G] (a b c : G) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma sq_add_le_two (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma variant1_coeff_lower_bound {u u_hat : ℝ} (hu0 : 0 ≤ u) (hu_le : u ≤ u_hat)
    (hu_hat : u_hat ≤ 1 / 80) :
    1 / 2 ≤ 1 - Real.exp u * (u / 2) -
      (3 / 40) * (Real.exp u_hat + Real.sqrt u_hat * Real.exp u_hat + 2) := by
  have hexp_neg : 1 - u_hat ≤ Real.exp (-u_hat) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-u_hat)
  have hexp_hat : Real.exp u_hat ≤ 80 / 79 := by
    rw [← neg_neg u_hat, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by nlinarith)
  have hexp_u : Real.exp u ≤ 80 / 79 := (Real.exp_le_exp.mpr hu_le).trans hexp_hat
  have hsqrt_hat : Real.sqrt u_hat ≤ 1 / 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hu_exp : Real.exp u * (u / 2) ≤ (80 / 79) * ((1 / 80) / 2) :=
    mul_le_mul hexp_u (by linarith) (by positivity) (by positivity)
  have hmul : Real.sqrt u_hat * Real.exp u_hat ≤ (1 / 8) * (80 / 79) :=
    mul_le_mul hsqrt_hat hexp_hat (Real.exp_pos _).le (by norm_num)
  linarith

private lemma variant1_sqrt_six_le {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt (6 * (Real.exp (2 * u) + u * Real.exp (2 * u) + 2)) ≤
      3 * (Real.exp u + Real.sqrt u * Real.exp u + 2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq1 : Real.exp u ^ 2 = Real.exp (2 * u) := by rw [two_mul, Real.exp_add, sq]
  have hsq2 : (Real.sqrt u * Real.exp u) ^ 2 = u * Real.exp (2 * u) := by
    rw [mul_pow, Real.sq_sqrt hu, hsq1]
  nlinarith [(Real.exp_pos (2 * u)).le, mul_nonneg (Real.exp_pos u).le
    (mul_nonneg (Real.sqrt_nonneg u) (Real.exp_pos u).le), (Real.exp_pos u).le,
    Real.sqrt_nonneg u]

private lemma caratheodory_grad_hess_surrogates {Ξ E : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μD : Measure Ξ} {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {σ_g σ_H : ℝ}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g)
    (hhess_var : IsUnbiasedBoundedVarHessian μD f f_ξ σ_H) :
    ∃ (Φ_g : E × Ξ → E) (Φ_H : (E × E) × Ξ → E),
      StronglyMeasurable Φ_g ∧ StronglyMeasurable Φ_H ∧
      (∀ᵐ ξ ∂μD, ∀ x : E, gradient (f_ξ ξ) x = Φ_g (x, ξ)) ∧
      (∀ᵐ ξ ∂μD, ∀ p : E × E, TauCeti.hessianOperator (f_ξ ξ) p.1 p.2 = Φ_H (p, ξ)) := by
  obtain ⟨Φ_g, hΦ_g_sm, hΦ_g_ae⟩ := caratheodory_stronglyMeasurable_ae_eq
    (g := fun ξ x ↦ gradient (f_ξ ξ) x) hgrad_var.continuous_grad hgrad_var.aestronglyMeasurable
  obtain ⟨Φ_H, hΦ_H_sm, hΦ_H_ae⟩ := caratheodory_stronglyMeasurable_ae_eq
    (g := fun ξ (p : E × E) ↦ TauCeti.hessianOperator (f_ξ ξ) p.1 p.2)
    (fun ξ ↦ ((hhess_var.continuous_hessian ξ).comp continuous_fst).clm_apply continuous_snd)
    (fun p ↦ (hhess_var.integrable p.1 p.2).aestronglyMeasurable)
  exact ⟨Φ_g, Φ_H, hΦ_g_sm, hΦ_H_sm, hΦ_g_ae, hΦ_H_ae⟩

private def surrogateState {Ω Ξ E : Type*} [Add E] [Sub E] [SMul ℝ E]
    (Φ_g : E × Ξ → E) (Φ_H : (E × E) × Ξ → E) (α : ℝ) (lmo : E → E)
    (ξ : ℕ → Ω → Ξ) (b : ℕ → Ω → ℝ) (x₀ : E) (m₀ : Ω → E) : ℕ → Ω → E × E
  | 0, ω => (x₀, m₀ ω)
  | k + 1, ω =>
    let st := surrogateState Φ_g Φ_H α lmo ξ b x₀ m₀ k ω
    let x_next := st.1 + lmo st.2
    let x_mid := b k ω • x_next + (1 - b k ω) • st.1
    (x_next, (1 - α) • (st.2 + Φ_H ((x_mid, x_next - st.1), ξ k ω)) +
      α • Φ_g (x_next, ξ k ω))

private lemma surrogateState_measurable {Ω Ξ E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {μD : Measure Ξ} {ξ : ℕ → Ω → Ξ} {b : ℕ → Ω → ℝ}
    (hpair : IsIndependentSamplePairSeq ℱ P μD ξ b)
    {Φ_g : E × Ξ → E} {Φ_H : (E × E) × Ξ → E}
    (hΦ_g : StronglyMeasurable Φ_g) (hΦ_H : StronglyMeasurable Φ_H)
    (α : ℝ) {lmo : E → E} (hlmo : Measurable lmo) (x₀ : E) {m₀ : Ω → E}
    (hm₀ : Measurable[ℱ 0] m₀) (k : ℕ) :
    Measurable[ℱ k] (surrogateState Φ_g Φ_H α lmo ξ b x₀ m₀ k) := by
  induction k with
  | zero => exact measurable_const.prodMk hm₀
  | succ k ih =>
    have ih' := ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl
    have hx := measurable_fst.comp ih'; have hm := measurable_snd.comp ih'
    have hx_next := hx.add (hlmo.comp hm)
    have hξk := hpair.measurable_succ_ξ k; have hbk := hpair.measurable_succ_b k
    have h1_sub : Measurable[ℱ (k + 1)] (fun ω ↦ (1 : ℝ) - b k ω) :=
      (measurable_const (a := (1 : ℝ))).sub hbk
    have hx_mid := (hbk.smul hx_next).add (h1_sub.smul hx)
    exact hx_next.prodMk (((hm.add (hΦ_H.measurable.comp
      ((hx_mid.prodMk (hx_next.sub hx)).prodMk hξk))).const_smul (1 - α)).add
      ((hΦ_g.measurable.comp (hx_next.prodMk hξk)).const_smul α))

private lemma ae_pullback_null_of_ae {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {μD : Measure Ξ}
    {ξ : ℕ → Ω → Ξ} {b : ℕ → Ω → ℝ} (hpair : IsIndependentSamplePairSeq ℱ P μD ξ b)
    {p : Ξ → Prop} (hp : ∀ᵐ z ∂μD, p z) (k : ℕ) : ∀ᵐ ω ∂P, p (ξ k ω) := by
  obtain ⟨N, hN_sub, hN_meas, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have hP0 : P ((ξ k) ⁻¹' N) = 0 := by
    rw [← Measure.map_apply (hpair.measurable_ξ k) hN_meas, hpair.map_eq_ξ k, hN0]
  have hNc : ((ξ k) ⁻¹' N)ᶜ ∈ ae P := mem_ae_iff.mpr (by simpa using hP0)
  filter_upwards [hNc] with ω hω
  exact by_contra fun hnp ↦ hω (hN_sub hnp)

private lemma surrogateState_ae_eq {Ω Ξ E : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {μD : Measure Ξ}
    {ξ : ℕ → Ω → Ξ} {b : ℕ → Ω → ℝ} (hpair : IsIndependentSamplePairSeq ℱ P μD ξ b)
    (f_ξ : Ξ → E → ℝ) (η α : ℝ) (lmo : E → E) (x₀ : E) (m₀ : Ω → E)
    {Φ_g : E × Ξ → E} {Φ_H : (E × E) × Ξ → E}
    (hΦ_g : ∀ᵐ z ∂μD, ∀ x : E, gradient (f_ξ z) x = Φ_g (x, z))
    (hΦ_H : ∀ᵐ z ∂μD, ∀ p : E × E, TauCeti.hessianOperator (f_ξ z) p.1 p.2 = Φ_H (p, z))
    (k : ℕ) :
    surrogateState Φ_g Φ_H α lmo ξ b x₀ m₀ k =ᵐ[P]
      variant1State f_ξ η α lmo ξ b x₀ m₀ k := by
  induction k with
  | zero => exact .of_forall fun _ ↦ rfl
  | succ k ih =>
    filter_upwards [ih, ae_pullback_null_of_ae hpair hΦ_g k,
      ae_pullback_null_of_ae hpair hΦ_H k] with ω hω hgω hHω
    simp only [surrogateState, variant1State_succ, hω, hgω]
    rw [hHω (_, _)]

private def hessNoise {Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (f_ξ : Ξ → E → ℝ) (z : Ξ × ℝ) (q : E × E) : E :=
  TauCeti.hessianOperator (f_ξ z.1) (z.2 • q.2 + (1 - z.2) • q.1) (q.2 - q.1) -
    (gradient f q.2 - gradient f q.1)

private def hessFactor (L₁ r : ℝ) : ℝ :=
  Real.exp (2 * L₁ * r) + L₁ * r * Real.exp (2 * L₁ * r) + 2

private def hessVarBound {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (f : E → ℝ)
    (L₀ L₁ σ_H ρ_low θ_low : ℝ) (q : E × E) : ℝ :=
  ((6 / ρ_low ^ 2) * L₀ ^ 2 * hessFactor L₁ ‖e (q.2 - q.1)‖ + 3 * σ_H ^ 2 / θ_low ^ 2 +
    (6 / ρ_low ^ 2) * L₁ ^ 2 * hessFactor L₁ ‖e (q.2 - q.1)‖ *
      ‖dualOfInner e (gradient f q.1)‖ ^ 2) * ‖e (q.2 - q.1)‖ ^ 2

private lemma hessian_segment_second_moment_le {Ξ E F : Type*} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μD : Measure Ξ} [IsProbabilityMeasure μD]
    {e : E ≃L[ℝ] F} {L₀ L₁ σ_H ρ_low ρ_high θ_low θ_high : ℝ}
    {f : E → ℝ} {f_ξ : Ξ → E → ℝ}
    (hgrad_lip : IsRelaxedGradLipschitz e L₀ L₁ f) (hL₁ : 0 < L₁)
    (hf_twice : Differentiable ℝ (gradient f))
    (hhess_var : IsUnbiasedBoundedVarHessian μD f f_ξ σ_H)
    (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high)
    {Φ_H : (E × E) × Ξ → E} (hΦ_H_sm : StronglyMeasurable Φ_H)
    (hΦ_H_ae : ∀ᵐ z ∂μD, ∀ p : E × E, TauCeti.hessianOperator (f_ξ z) p.1 p.2 = Φ_H (p, z))
    (a : E × E) :
    AEStronglyMeasurable (fun z : Ξ × ℝ ↦ hessNoise f f_ξ z a) (μD.prod uniformUnitMeasure) ∧
      Integrable (fun z : Ξ × ℝ ↦ ‖hessNoise f f_ξ z a‖ ^ 2) (μD.prod uniformUnitMeasure) ∧
      ∫ z, hessNoise f f_ξ z a ∂(μD.prod uniformUnitMeasure) = 0 ∧
      ∫ z, ‖hessNoise f f_ξ z a‖ ^ 2 ∂(μD.prod uniformUnitMeasure) ≤
        hessVarBound e f L₀ L₁ σ_H ρ_low θ_low a := by
  have : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
  obtain ⟨N, hN_sub, _, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hΦ_H_ae)
  have hprodN : (μD.prod uniformUnitMeasure) (N ×ˢ univ) = 0 := by
    rw [Measure.prod_prod, hN0, zero_mul]
  have hNc : (N ×ˢ univ)ᶜ ∈ ae (μD.prod uniformUnitMeasure) :=
    mem_ae_iff.mpr (by simpa using hprodN)
  have h_ae_Φ : (fun z : Ξ × ℝ ↦ hessNoise f f_ξ z a) =ᵐ[μD.prod uniformUnitMeasure]
      fun z : Ξ × ℝ ↦ Φ_H ((z.2 • a.2 + (1 - z.2) • a.1, a.2 - a.1), z.1) -
        (gradient f a.2 - gradient f a.1) := by
    filter_upwards [hNc] with z hz
    have hH : ∀ p : E × E, TauCeti.hessianOperator (f_ξ z.1) p.1 p.2 = Φ_H (p, z.1) :=
      by_contra fun h ↦ hz ⟨hN_sub h, mem_univ _⟩
    simp only [hessNoise, hH (z.2 • a.2 + (1 - z.2) • a.1, a.2 - a.1)]
  have hΦ_meas : StronglyMeasurable fun z : Ξ × ℝ ↦
      Φ_H ((z.2 • a.2 + (1 - z.2) • a.1, a.2 - a.1), z.1) -
        (gradient f a.2 - gradient f a.1) := by
    have hm : Measurable fun z : Ξ × ℝ ↦ ((z.2 • a.2 + (1 - z.2) • a.1, a.2 - a.1), z.1) :=
      (((measurable_snd.smul_const a.2).add
        ((measurable_const.sub measurable_snd).smul_const a.1)).prodMk measurable_const).prodMk
        measurable_fst
    exact (hΦ_H_sm.comp_measurable hm).sub stronglyMeasurable_const
  have h_asm : AEStronglyMeasurable (fun z : Ξ × ℝ ↦ hessNoise f f_ξ z a)
      (μD.prod uniformUnitMeasure) :=
    hΦ_meas.aestronglyMeasurable.congr h_ae_Φ.symm
  let x_mid : ℝ → E := fun b ↦ b • a.2 + (1 - b) • a.1
  let T₂ : ℝ → E := fun b ↦ TauCeti.hessianOperator f (x_mid b) (a.2 - a.1)
  let r : ℝ := ‖e (a.2 - a.1)‖
  let G₀ : ℝ := ‖dualOfInner e (gradient f a.1)‖
  let C_H : ℝ := (L₀ + L₁ * G₀) * Real.exp (L₁ * r) * r / ρ_low
  have hnn_LG : 0 ≤ L₀ + L₁ * G₀ :=
    add_nonneg hgrad_lip.nonneg_left (mul_nonneg hgrad_lip.nonneg_right (norm_nonneg _))
  have hT₂_bound : ∀ b ∈ Icc (0 : ℝ) 1, ‖T₂ b‖ ≤ C_H := fun b hb ↦ by
    have h1 : ‖T₂ b‖ ≤ ‖dualOfInner e (T₂ b)‖ / ρ_low := hnc.norm_le_dual_div _
    have h2 : ‖dualOfInner e (T₂ b)‖ ≤
        ‖dualOpCLM e (TauCeti.hessianOperator f (x_mid b))‖ * r :=
      norm_dualOfInner_apply_le_dualOpCLM e _ _
    have h3 := hgrad_lip.dualOpNorm_hessian_le (hf_twice (x_mid b))
    have h4 := hgrad_lip.localSmoothness_le_mul_exp (x_mid b) a.1
    have h5 : ‖e (x_mid b - a.1)‖ ≤ r := by
      rw [show x_mid b - a.1 = b • (a.2 - a.1) by dsimp [x_mid]; module, map_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
    have h6 := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h5 hL₁.le)) hnn_LG
    exact h1.trans (div_le_div_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right
      (h3.trans (h4.trans h6)) (norm_nonneg _))) hnc.rho_low_pos.le)
  let V : ℝ → Ξ → ℝ := fun b ξ' ↦ ‖(TauCeti.hessianOperator (f_ξ ξ') (x_mid b) -
    TauCeti.hessianOperator f (x_mid b)) (a.2 - a.1)‖ ^ 2
  let c12 : ℝ → ℝ := fun b ↦ 3 * ‖gradient f a.2 - gradient f a.1‖ ^ 2 + 3 * ‖T₂ b‖ ^ 2
  have hpt_sq_le : ∀ z : Ξ × ℝ, ‖hessNoise f f_ξ z a‖ ^ 2 ≤ c12 z.2 + 3 * V z.2 z.1 :=
    fun z ↦ by
      have heq : hessNoise f f_ξ z a = -(gradient f a.2 - gradient f a.1) + T₂ z.2 +
          (TauCeti.hessianOperator (f_ξ z.1) (x_mid z.2) -
            TauCeti.hessianOperator f (x_mid z.2)) (a.2 - a.1) := by
        simp only [hessNoise, T₂, x_mid, sub_apply]; abel
      rw [heq]
      have hle := norm_add_three_sq_le (-(gradient f a.2 - gradient f a.1)) (T₂ z.2)
        ((TauCeti.hessianOperator (f_ξ z.1) (x_mid z.2) -
          TauCeti.hessianOperator f (x_mid z.2)) (a.2 - a.1))
      rwa [norm_neg] at hle
  have h_bd_int : ∀ b, Integrable (fun ξ' ↦ c12 b + 3 * V b ξ') μD := fun b ↦
    (integrable_const (c12 b)).add
      ((hhess_var.integrable_sq_sub (x_mid b) (a.2 - a.1)).const_mul 3)
  let C_tot : ℝ := 3 * ‖gradient f a.2 - gradient f a.1‖ ^ 2 + 3 * C_H ^ 2 +
    3 * σ_H ^ 2 * ‖a.2 - a.1‖ ^ 2
  have hC_tot_nn : 0 ≤ C_tot := by have := hhess_var.nonneg; positivity
  have hint_sq : Integrable (fun z : Ξ × ℝ ↦ ‖hessNoise f f_ξ z a‖ ^ 2)
      (μD.prod uniformUnitMeasure) := by
    refine ⟨h_asm.norm.pow 2, ?_⟩
    have h_aem : AEMeasurable (fun z : Ξ × ℝ ↦ ‖‖hessNoise f f_ξ z a‖ ^ 2‖ₑ)
        (μD.prod uniformUnitMeasure) := (h_asm.norm.pow 2).eNorm
    rw [HasFiniteIntegral, lintegral_prod_symm _ h_aem]
    have h_b_le : (fun b : ℝ ↦ ∫⁻ ξ' : Ξ, ‖‖hessNoise f f_ξ (ξ', b) a‖ ^ 2‖ₑ ∂μD)
        ≤ᵐ[uniformUnitMeasure] fun _ ↦ ENNReal.ofReal C_tot := by
      filter_upwards [ae_mem_Icc_uniformUnitMeasure] with b hb
      have h_mono : ∫⁻ ξ' : Ξ, ‖‖hessNoise f f_ξ (ξ', b) a‖ ^ 2‖ₑ ∂μD ≤
          ∫⁻ ξ' : Ξ, ENNReal.ofReal (c12 b + 3 * V b ξ') ∂μD := lintegral_mono fun ξ' ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hpt_sq_le (ξ', b))
      refine h_mono.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (h_bd_int b) (.of_forall fun _ ↦ by
        dsimp [c12, V]; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_add (integrable_const (c12 b))
        ((hhess_var.integrable_sq_sub (x_mid b) (a.2 - a.1)).const_mul 3),
        integral_const, probReal_univ, one_smul, integral_const_mul]
      have hTb := pow_le_pow_left₀ (norm_nonneg _) (hT₂_bound b hb) 2
      linarith [hhess_var.var_le (x_mid b) (a.2 - a.1)]
    exact (lintegral_mono_ae h_b_le).trans_lt (by simp [measure_univ])
  have hint_g : Integrable (fun z : Ξ × ℝ ↦ hessNoise f f_ξ z a)
      (μD.prod uniformUnitMeasure) :=
    ((memLp_two_iff_integrable_sq_norm h_asm).mpr hint_sq).integrable one_le_two
  have hint_zero : ∫ z, hessNoise f f_ξ z a ∂(μD.prod uniformUnitMeasure) = 0 := by
    rw [integral_prod_symm _ hint_g]
    have h_inner : ∀ b : ℝ, ∫ ξ' : Ξ, hessNoise f f_ξ (ξ', b) a ∂μD =
        T₂ b - (gradient f a.2 - gradient f a.1) := fun b ↦ by
      calc ∫ ξ' : Ξ, hessNoise f f_ξ (ξ', b) a ∂μD
          = (∫ ξ' : Ξ, TauCeti.hessianOperator (f_ξ ξ') (x_mid b) (a.2 - a.1) ∂μD) -
              ∫ _ : Ξ, (gradient f a.2 - gradient f a.1) ∂μD :=
            integral_sub (hhess_var.integrable (x_mid b) (a.2 - a.1)) (integrable_const _)
        _ = T₂ b - (gradient f a.2 - gradient f a.1) := by
            rw [hhess_var.unbiased, integral_const, probReal_univ, one_smul]
    simp_rw [h_inner]
    have hint_T₂ : Integrable T₂ uniformUnitMeasure := by
      have hint_diff : Integrable (fun b : ℝ ↦ T₂ b - (gradient f a.2 - gradient f a.1))
          uniformUnitMeasure := by simpa only [h_inner] using hint_g.integral_prod_right
      exact (hint_diff.add (integrable_const _)).congr (.of_forall fun _ ↦ sub_add_cancel _ _)
    rw [integral_sub hint_T₂ (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_uniformUnitMeasure,
      integral_hessianOperator_segment_eq_sub hgrad_lip hf_twice a.1 a.2, sub_self]
  refine ⟨h_asm, hint_sq, hint_zero, ?_⟩
  rcases eq_or_ne r 0 with hr0 | hr_ne
  · have ha_eq : a.2 = a.1 := sub_eq_zero.mp (e.injective (by simpa [r] using hr0))
    have h0 : ∀ z : Ξ × ℝ, ‖hessNoise f f_ξ z a‖ ^ 2 = 0 := fun z ↦ by simp [hessNoise, ha_eq]
    simp_rw [h0, integral_zero]
    rw [hessVarBound, show ‖e (a.2 - a.1)‖ = 0 from hr0]; norm_num
  have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) hr_ne.symm
  rw [integral_prod_symm _ hint_sq]
  let c1 := (3 / ρ_low ^ 2) * (L₀ + L₁ * G₀) ^ 2 * Real.exp (2 * L₁ * r) * r ^ 2
  let c2 := (3 / ρ_low ^ 2) * (L₀ + L₁ * G₀) ^ 2 * r ^ 2
  let c3 := (3 * σ_H ^ 2 / θ_low ^ 2) * r ^ 2
  let rhs : ℝ → ℝ := fun b ↦
    c1 + c2 * (2 + 2 * (L₁ * r) ^ 2 * b ^ 2 * Real.exp (2 * L₁ * r * b)) + c3
  have h_b_le : (fun b : ℝ ↦ ∫ ξ' : Ξ, ‖hessNoise f f_ξ (ξ', b) a‖ ^ 2 ∂μD)
      ≤ᵐ[uniformUnitMeasure] rhs := by
    filter_upwards [ae_mem_Icc_uniformUnitMeasure] with b hb
    have h_g_int : Integrable (fun ξ' : Ξ ↦ ‖hessNoise f f_ξ (ξ', b) a‖ ^ 2) μD := by
      have ha1 : AEStronglyMeasurable (fun ξ' : Ξ ↦ hessNoise f f_ξ (ξ', b) a) μD := by
        have h_ae_b : (fun ξ' : Ξ ↦ hessNoise f f_ξ (ξ', b) a) =ᵐ[μD] fun ξ' : Ξ ↦
            Φ_H ((x_mid b, a.2 - a.1), ξ') - (gradient f a.2 - gradient f a.1) := by
          filter_upwards [hΦ_H_ae] with ξ' hξ'
          simp only [hessNoise, x_mid, hξ' (x_mid b, a.2 - a.1)]
        exact ((hΦ_H_sm.comp_measurable (measurable_const.prodMk measurable_id)).sub
          stronglyMeasurable_const).aestronglyMeasurable.congr h_ae_b.symm
      exact (h_bd_int b).mono' (ha1.norm.pow 2) (.of_forall fun ξ' ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_sq_le (ξ', b))
    have h_mono := integral_mono h_g_int (h_bd_int b) fun ξ' ↦ hpt_sq_le (ξ', b)
    rw [integral_add (integrable_const (c12 b))
      ((hhess_var.integrable_sq_sub (x_mid b) (a.2 - a.1)).const_mul 3),
      integral_const, probReal_univ, one_smul, integral_const_mul] at h_mono
    have hT1 : 3 * ‖gradient f a.2 - gradient f a.1‖ ^ 2 ≤ c1 := by
      have h1 := hnc.norm_sq_le_dual_sq_div (gradient f a.2 - gradient f a.1)
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (hgrad_lip.norm_dualOfInner_gradient_sub_le_exp a.2 a.1) 2
      have hexp2 : Real.exp (L₁ * r) ^ 2 = Real.exp (2 * L₁ * r) := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [mul_pow, mul_pow, hexp2] at h2
      refine (mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right h2
        (sq_nonneg ρ_low))) (by norm_num)).trans_eq ?_
      dsimp [c1]; ring
    have hT2 : 3 * ‖T₂ b‖ ^ 2 ≤
        c2 * (2 + 2 * (L₁ * r) ^ 2 * b ^ 2 * Real.exp (2 * L₁ * r * b)) := by
      have h1 : ‖T₂ b‖ ^ 2 ≤ ‖dualOfInner e (T₂ b)‖ ^ 2 / ρ_low ^ 2 :=
        hnc.norm_sq_le_dual_sq_div _
      have h2 : ‖dualOfInner e (T₂ b)‖ ≤
          (L₀ + L₁ * ‖dualOfInner e (gradient f (x_mid b))‖) * r :=
        (norm_dualOfInner_apply_le_dualOpCLM e _ _).trans (mul_le_mul_of_nonneg_right
          (hgrad_lip.dualOpNorm_hessian_le (hf_twice (x_mid b))) (norm_nonneg _))
      have htri : L₀ + L₁ * ‖dualOfInner e (gradient f (x_mid b))‖ ≤
          (L₀ + L₁ * G₀) + L₁ * ‖dualOfInner e (gradient f (x_mid b) - gradient f a.1)‖ := by
        have hadd : dualOfInner e (gradient f (x_mid b)) = dualOfInner e (gradient f a.1) +
            dualOfInner e (gradient f (x_mid b) - gradient f a.1) := by
          rw [← dualOfInner_add, add_sub_cancel]
        have := hadd ▸ norm_add_le (dualOfInner e (gradient f a.1))
          (dualOfInner e (gradient f (x_mid b) - gradient f a.1))
        nlinarith [hL₁.le]
      have hsq_loc : (L₀ + L₁ * ‖dualOfInner e (gradient f (x_mid b))‖) ^ 2 ≤
          (L₀ + L₁ * G₀) ^ 2 * (2 + 2 * (L₁ * r) ^ 2 * b ^ 2 * Real.exp (2 * L₁ * r * b)) := by
        have hloc_nn : 0 ≤ L₀ + L₁ * ‖dualOfInner e (gradient f (x_mid b))‖ := by
          have := hgrad_lip.nonneg_left; positivity
        have hsq1 := (pow_le_pow_left₀ hloc_nn htri 2).trans (sq_add_le_two _ _)
        have hdiff := hgrad_lip.norm_dualOfInner_gradient_sub_le_exp (x_mid b) a.1
        have he_mid : ‖e (x_mid b - a.1)‖ = b * r := by
          rw [show x_mid b - a.1 = b • (a.2 - a.1) by dsimp [x_mid]; module, map_smul, norm_smul,
            Real.norm_eq_abs, abs_of_nonneg hb.1]
        rw [he_mid] at hdiff
        have hexp2 : Real.exp (L₁ * (b * r)) ^ 2 = Real.exp (2 * L₁ * r * b) := by
          rw [sq, ← Real.exp_add]; ring_nf
        have hdiff_sq : ‖dualOfInner e (gradient f (x_mid b) - gradient f a.1)‖ ^ 2 ≤
            (L₀ + L₁ * G₀) ^ 2 * Real.exp (2 * L₁ * r * b) * (b ^ 2 * r ^ 2) := by
          simpa [mul_pow, hexp2, mul_assoc] using pow_le_pow_left₀ (norm_nonneg _) hdiff 2
        have hmul_sq := mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg L₁)
        rw [← mul_pow] at hmul_sq
        nlinarith [show L₁ ^ 2 * ((L₀ + L₁ * G₀) ^ 2 * Real.exp (2 * L₁ * r * b) *
          (b ^ 2 * r ^ 2)) = (L₀ + L₁ * G₀) ^ 2 *
          ((L₁ * r) ^ 2 * b ^ 2 * Real.exp (2 * L₁ * r * b)) by ring]
      have h2_sq : ‖dualOfInner e (T₂ b)‖ ^ 2 ≤
          (L₀ + L₁ * G₀) ^ 2 * (2 + 2 * (L₁ * r) ^ 2 * b ^ 2 * Real.exp (2 * L₁ * r * b)) *
            r ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq_loc (sq_nonneg r)
      have hT2_le := mul_le_mul_of_nonneg_left
        (h1.trans (div_le_div_of_nonneg_right h2_sq (sq_nonneg ρ_low)))
        (by norm_num : (0 : ℝ) ≤ 3)
      exact hT2_le.trans_eq (by dsimp [c2]; ring)
    have hT3 : 3 * ∫ ξ' : Ξ, V b ξ' ∂μD ≤ c3 := by
      have hv := hhess_var.var_le (x_mid b) (a.2 - a.1)
      have hn := hnc.norm_sq_le_primal_sq_div (a.2 - a.1)
      have h3 : 3 * ∫ ξ' : Ξ, V b ξ' ∂μD ≤ 3 * (σ_H ^ 2 * (r ^ 2 / θ_low ^ 2)) :=
        mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg _)))
          (by norm_num)
      exact h3.trans_eq (by dsimp [c3]; ring)
    dsimp [c12, rhs] at h_mono ⊢; linarith
  have hrhs_cont : Continuous rhs := by dsimp [rhs]; fun_prop
  have hrhs_int : Integrable rhs uniformUnitMeasure := by
    rw [uniformUnitMeasure_def]; exact hrhs_cont.continuousOn.integrableOn_Icc
  refine (integral_mono_ae hint_sq.integral_prod_right hrhs_int h_b_le).trans ?_
  rw [integral_uniformUnitMeasure]
  have hint_exp : IntervalIntegrable (fun b : ℝ ↦ b ^ 2 * Real.exp ((2 * L₁ * r) * b))
      volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  have hfun : rhs = fun b : ℝ ↦ (c1 + 2 * c2 + c3) + (2 * (L₁ * r) ^ 2 * c2) *
      (b ^ 2 * Real.exp ((2 * L₁ * r) * b)) := by ext b; dsimp [rhs]; ring
  rw [hfun, intervalIntegral.integral_add intervalIntegrable_const (hint_exp.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    sub_zero, one_mul]
  have hexp_int := integral_sq_mul_exp_le (a := 2 * L₁ * r) (by positivity)
  have hc2_nn : 0 ≤ c2 := by dsimp [c2]; positivity
  have h1 : 2 * (L₁ * r) ^ 2 * ∫ b in (0 : ℝ)..1, b ^ 2 * Real.exp ((2 * L₁ * r) * b) ≤
      L₁ * r * Real.exp (2 * L₁ * r) :=
    (mul_le_mul_of_nonneg_left hexp_int (by positivity : 0 ≤ 2 * (L₁ * r) ^ 2)).trans_eq
      (by field_simp [hL₁.ne', hr_pos.ne'])
  have h2 : (c1 + 2 * c2 + c3) + 2 * (L₁ * r) ^ 2 * c2 *
      ∫ b in (0 : ℝ)..1, b ^ 2 * Real.exp ((2 * L₁ * r) * b) ≤
      (3 / ρ_low ^ 2) * (L₀ + L₁ * G₀) ^ 2 * hessFactor L₁ r * r ^ 2 + c3 := by
    have hmul := mul_le_mul_of_nonneg_left h1 hc2_nn
    dsimp [hessFactor, c1, c2] at hmul ⊢; linarith
  have hsq_lg : (L₀ + L₁ * G₀) ^ 2 ≤ 2 * L₀ ^ 2 + 2 * L₁ ^ 2 * G₀ ^ 2 := by
    simpa [mul_pow, mul_assoc] using sq_add_le_two L₀ (L₁ * G₀)
  have hF_nn : 0 ≤ hessFactor L₁ r := by dsimp [hessFactor]; positivity
  have hmul2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsq_lg (by positivity : 0 ≤ 3 / ρ_low ^ 2))
    (mul_nonneg hF_nn (sq_nonneg r))
  refine h2.trans ?_
  calc (3 / ρ_low ^ 2) * (L₀ + L₁ * G₀) ^ 2 * hessFactor L₁ r * r ^ 2 + c3
      = (3 / ρ_low ^ 2) * (L₀ + L₁ * G₀) ^ 2 * (hessFactor L₁ r * r ^ 2) + c3 := by ring
    _ ≤ (3 / ρ_low ^ 2) * (2 * L₀ ^ 2 + 2 * L₁ ^ 2 * G₀ ^ 2) *
          (hessFactor L₁ r * r ^ 2) + c3 := add_le_add hmul2 le_rfl
    _ = hessVarBound e f L₀ L₁ σ_H ρ_low θ_low a := by dsimp [hessVarBound, c3, r, G₀]; ring

private lemma variant1_algebra_combine
    {K : ℕ} {f_x0 f_inf g_0 L₀ L₁ σ_g σ_H ρ_low ρ_high θ_low M_min S_g S_e : ℝ}
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁) (hρ_l : 0 < ρ_low) (hρ_h : 0 < ρ_high) (hθ_l : 0 < θ_low)
    (hρ_le : ρ_low ≤ ρ_high) (hS_g : 0 ≤ S_g)
    (havg : M_min ≤ ((K : ℝ) + 1)⁻¹ * S_g)
    (hdesc :
      let hat_eta := (1 / (80 * L₁)) * (ρ_high / ρ_low)⁻¹
      let η := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
      η * descentCoeff L₁ η * S_g ≤ (f_x0 - f_inf) + 2 * S_e +
        (L₀ / 2) * (((K : ℝ) + 1) * (Real.exp (L₁ * η) * η ^ 2)))
    (herr_sum :
      let hat_eta := (1 / (80 * L₁)) * (ρ_high / ρ_low)⁻¹
      let α := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
      let η := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
      let E_hat :=
        Real.exp (L₁ * hat_eta) + Real.sqrt (L₁ * hat_eta) * Real.exp (L₁ * hat_eta) + 2
      let cHat := (3 / ρ_low) * L₁ * E_hat
      let BHat := (3 / ρ_low) * L₀ * E_hat + 2 * σ_H / θ_low
      S_e ≤ (η / α) * g_0 +
        ((K : ℝ) + 1) * η * (ρ_high * (η / Real.sqrt α) * BHat + ρ_high * Real.sqrt α * σ_g) +
        (η * (ρ_high * cHat * (η / α))) * S_g) :
    let hat_eta := (1 / (80 * L₁)) * (ρ_high / ρ_low)⁻¹
    M_min ≤
      2 * (f_x0 - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
      4 * (g_0 + ρ_high * σ_g) / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
      hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
      12 * (ρ_high / ρ_low) * (hat_eta * L₀ / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) *
        (Real.exp (L₁ * hat_eta) + Real.sqrt (L₁ * hat_eta) * Real.exp (L₁ * hat_eta) + 2) +
      8 * (ρ_high / θ_low) * (hat_eta * σ_H / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) := by
  dsimp only at hdesc herr_sum ⊢
  set hat_eta := (1 / (80 * L₁)) * (ρ_high / ρ_low)⁻¹
  set α := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
  set η := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
  set E_hat := Real.exp (L₁ * hat_eta) + Real.sqrt (L₁ * hat_eta) * Real.exp (L₁ * hat_eta) + 2
  set cHat := (3 / ρ_low) * L₁ * E_hat
  set BHat := (3 / ρ_low) * L₀ * E_hat + 2 * σ_H / θ_low
  have hhat_pos : 0 < hat_eta := by dsimp [hat_eta]; positivity
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hK23_ge1 : 1 ≤ ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hK_ge1 (by norm_num)
  have hK23_pos : 0 < ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) := by positivity
  have hK13_pos : 0 < ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by positivity
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hu_hat_le : L₁ * hat_eta ≤ 1 / 80 := by
    dsimp [hat_eta]
    rw [show L₁ * (1 / (80 * L₁) * (ρ_high / ρ_low)⁻¹) = (1 / 80) * (ρ_low / ρ_high) by
      field_simp [hL₁.ne', hρ_l.ne', hρ_h.ne']]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one hρ_h).mpr hρ_le)
  have hu_le : L₁ * η ≤ L₁ * hat_eta :=
    mul_le_mul_of_nonneg_left (div_le_self hhat_pos.le hK23_ge1) hL₁.le
  have hη_div_α : η / α = hat_eta := by dsimp [η, α]; field_simp [hK23_pos.ne']
  have hcoeff_ge : 1 / 2 ≤ descentCoeff L₁ η - 2 * (ρ_high * cHat * (η / α)) := by
    rw [descentCoeff_apply, hη_div_α, show 2 * (ρ_high * cHat * hat_eta) = (3 / 40) * E_hat by
      dsimp [cHat, hat_eta]; field_simp [hL₁.ne', hρ_l.ne', hρ_h.ne']; ring]
    exact variant1_coeff_lower_bound (by positivity) hu_le hu_hat_le
  have h1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoeff_ge hη_pos.le) hS_g).trans_eq (by ring :
      η * (descentCoeff L₁ η - 2 * (ρ_high * cHat * (η / α))) * S_g =
        (η * descentCoeff L₁ η * S_g - 2 * ((η * (ρ_high * cHat * (η / α))) * S_g)))
  have h_lhs_le : (η / 2) * S_g ≤ (f_x0 - f_inf) + 2 * ((η / α) * g_0) +
      2 * ((K : ℝ) + 1) * η * (ρ_high * (η / Real.sqrt α) * BHat + ρ_high * Real.sqrt α * σ_g) +
      (L₀ / 2) * (((K : ℝ) + 1) * (Real.exp (L₁ * η) * η ^ 2)) := by linarith
  have hden_pos : 0 < (η / 2) * ((K : ℝ) + 1) := by positivity
  have havg_le : M_min ≤
      ((f_x0 - f_inf) + 2 * ((η / α) * g_0) +
        2 * ((K : ℝ) + 1) * η * (ρ_high * (η / Real.sqrt α) * BHat + ρ_high * Real.sqrt α * σ_g) +
        (L₀ / 2) * (((K : ℝ) + 1) * (Real.exp (L₁ * η) * η ^ 2))) / (η / 2 * ((K : ℝ) + 1)) := by
    refine havg.trans ?_
    rw [inv_mul_eq_div, div_le_div_iff₀ hK_pos hden_pos,
      show S_g * (η / 2 * ((K : ℝ) + 1)) = (η / 2 * S_g) * ((K : ℝ) + 1) by ring]
    exact mul_le_mul_of_nonneg_right h_lhs_le hK_pos.le
  have hK23_eq : ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) =
      ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add hK_pos, show (1 : ℝ) / 3 + 1 / 3 = 2 / 3 by norm_num]
  have hsqrt_α : Real.sqrt α = 1 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
    dsimp [α]; rw [one_div, Real.sqrt_inv, one_div]; congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), hK23_eq]
  have hη_mul_K : η * ((K : ℝ) + 1) = hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
    have hpow : (K : ℝ) + 1 = ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hK_pos, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
    dsimp [η]; conv_lhs => rhs; rw [hpow]
    field_simp [hK23_pos.ne']
  have hden_eq : η / 2 * ((K : ℝ) + 1) = hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) / 2 := by
    rw [show η / 2 * ((K : ℝ) + 1) = η * ((K : ℝ) + 1) / 2 by ring, hη_mul_K]
  have h_eq1 : (f_x0 - f_inf) / (η / 2 * ((K : ℝ) + 1)) =
      2 * (f_x0 - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) := by rw [hden_eq]; ring
  have h_eq2 : 2 * ((η / α) * g_0) / (η / 2 * ((K : ℝ) + 1)) =
      4 * g_0 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
    rw [hden_eq, hη_div_α]; field_simp [hhat_pos.ne', hK13_pos.ne']; ring
  have h_eq3 : 2 * ((K : ℝ) + 1) * η * (ρ_high * Real.sqrt α * σ_g) / (η / 2 * ((K : ℝ) + 1)) =
      4 * (ρ_high * σ_g) / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
    rw [show 2 * ((K : ℝ) + 1) * η = 2 * (η * ((K : ℝ) + 1)) by ring, hden_eq, hη_mul_K, hsqrt_α]
    field_simp [hhat_pos.ne', hK13_pos.ne']; ring
  have h_eq4 : 2 * ((K : ℝ) + 1) * η * (ρ_high * (η / Real.sqrt α) * BHat) /
      (η / 2 * ((K : ℝ) + 1)) =
      12 * (ρ_high / ρ_low) * (hat_eta * L₀ / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) * E_hat +
      8 * (ρ_high / θ_low) * (hat_eta * σ_H / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) := by
    have hη_div_sqrt : η / Real.sqrt α = hat_eta / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
      dsimp [η]; rw [hsqrt_α, hK23_eq]; field_simp [hK13_pos.ne']
    rw [show 2 * ((K : ℝ) + 1) * η = 2 * (η * ((K : ℝ) + 1)) by ring, hden_eq, hη_mul_K,
      hη_div_sqrt]
    dsimp [BHat]; field_simp [hhat_pos.ne', hK13_pos.ne', hρ_l.ne', hθ_l.ne']; ring
  have h_le5 : L₀ / 2 * (((K : ℝ) + 1) * (Real.exp (L₁ * η) * η ^ 2)) / (η / 2 * ((K : ℝ) + 1)) ≤
      hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) := by
    rw [show L₀ / 2 * (((K : ℝ) + 1) * (Real.exp (L₁ * η) * η ^ 2)) / (η / 2 * ((K : ℝ) + 1)) =
      L₀ * Real.exp (L₁ * η) * η by field_simp [hη_pos.ne', hK_pos.ne']]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu_le) hL₀)
      hη_pos.le).trans_eq (by dsimp [η]; ring)
  have hrew : ((f_x0 - f_inf) + 2 * ((η / α) * g_0) +
      2 * ((K : ℝ) + 1) * η * (ρ_high * (η / Real.sqrt α) * BHat + ρ_high * Real.sqrt α * σ_g) +
      L₀ / 2 * (((K : ℝ) + 1) * (Real.exp (L₁ * η) * η ^ 2))) / (η / 2 * ((K : ℝ) + 1)) =
      (f_x0 - f_inf) / (η / 2 * ((K : ℝ) + 1)) + 2 * ((η / α) * g_0) / (η / 2 * ((K : ℝ) + 1)) +
      2 * ((K : ℝ) + 1) * η * (ρ_high * Real.sqrt α * σ_g) / (η / 2 * ((K : ℝ) + 1)) +
      L₀ / 2 * (((K : ℝ) + 1) * (Real.exp (L₁ * η) * η ^ 2)) / (η / 2 * ((K : ℝ) + 1)) +
      2 * ((K : ℝ) + 1) * η * (ρ_high * (η / Real.sqrt α) * BHat) /
        (η / 2 * ((K : ℝ) + 1)) := by
    simp only [mul_add, add_div]; ring
  refine havg_le.trans ?_
  rw [hrew, h_eq1, h_eq2, h_eq3, h_eq4]; dsimp [E_hat]
  have h24 : 4 * g_0 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
      4 * (ρ_high * σ_g) / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) =
      4 * (g_0 + ρ_high * σ_g) / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) := by ring
  linarith

/-- `O((K + 1)^{-1/3})` expected dual-gradient-norm convergence bound for midpoint
Hessian-corrected LMO momentum (`β = 1 - α`) under `(L₀, L₁)` relaxed gradient smoothness. -/
theorem variant1_convergence
    {Ω Ξ E F : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {μD : Measure Ξ} [IsProbabilityMeasure μD]
    {f : E → ℝ} {f_ξ : Ξ → E → ℝ} {e : E ≃L[ℝ] F}
    {σ_g σ_H f_inf L₀ L₁ ρ_low ρ_high θ_low θ_high : ℝ}
    (hgrad_var : IsUnbiasedBoundedVarGrad μD f f_ξ σ_g)
    (hhess_var : IsUnbiasedBoundedVarHessian μD f f_ξ σ_H)
    (hbdd : IsBoundedBelowBy f f_inf)
    (hgrad_lip : IsRelaxedGradLipschitz e L₀ L₁ f)
    (hL₁ : 0 < L₁)
    (hf_twice : Differentiable ℝ (gradient f))
    (hnc : IsNormComparison e ρ_low ρ_high θ_low θ_high)
    {ξ : ℕ → Ω → Ξ} {b : ℕ → Ω → ℝ}
    (hpair : IsIndependentSamplePairSeq ℱ P μD ξ b)
    (lmo : E → E) (x₀ : E) (m₀ : Ω → E) (hm₀_meas : Measurable[ℱ 0] m₀)
    (hm₀_int : Integrable (fun ω ↦ ‖dualOfInner e (m₀ ω - gradient f x₀)‖) P) (K : ℕ) :
    let hat_eta : ℝ := (1 / (80 * L₁)) * (ρ_high / ρ_low)⁻¹
    let α : ℝ := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
    let η : ℝ := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
    IsMeasurableLmo e η lmo →
      minExpectedGradNorm P e f (variant1Iterates f_ξ η α lmo ξ b x₀ m₀) K ≤
        2 * (f x₀ - f_inf) / (hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
        4 * ((∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) + ρ_high * σ_g) /
          ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
        hat_eta * L₀ * Real.exp (L₁ * hat_eta) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
        12 * (ρ_high / ρ_low) * (hat_eta * L₀ / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) *
          (Real.exp (L₁ * hat_eta) + Real.sqrt (L₁ * hat_eta) * Real.exp (L₁ * hat_eta) + 2) +
        8 * (ρ_high / θ_low) * (hat_eta * σ_H / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) := by
  classical
  intro hat_eta α η hlmo
  have hρ_l := hnc.rho_low_pos; have hρ_h := hnc.rho_high_pos; have hθ_l := hnc.theta_low_pos
  have hL₀ := hgrad_lip.nonneg_left; have hσ_g := hgrad_var.nonneg; have hσ_H := hhess_var.nonneg
  have hhat_pos : 0 < hat_eta := by dsimp [hat_eta]; positivity
  have hK23_ge1 : 1 ≤ ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by norm_num)
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have hterm0 : ∫ ω, ‖dualOfInner e (gradient f
        (variant1Iterates f_ξ η α lmo ξ b x₀ m₀ 0 ω))‖ ∂P = 0 := by
      simp_rw [show ∀ ω, ‖dualOfInner e (gradient f
        (variant1Iterates f_ξ η α lmo ξ b x₀ m₀ 0 ω))‖ = 0 from fun ω ↦ by
          rw [Subsingleton.elim (gradient f _) (0 : E), dualOfInner_zero, norm_zero],
        integral_zero]
    have hmin0 : minExpectedGradNorm P e f (variant1Iterates f_ξ η α lmo ξ b x₀ m₀) K = 0 :=
      le_antisymm ((Finset.inf'_le (fun k ↦ ∫ ω, ‖dualOfInner e (gradient f
        (variant1Iterates f_ξ η α lmo ξ b x₀ m₀ k ω))‖ ∂P)
        (Finset.mem_range.mpr (Nat.zero_lt_succ K))).trans_eq hterm0)
        (Finset.le_inf' Finset.nonempty_range_add_one _ fun _ _ ↦
          integral_nonneg fun _ ↦ norm_nonneg _)
    rw [hmin0]; have hΔ : 0 ≤ f x₀ - f_inf := sub_nonneg.mpr (hbdd.le x₀)
    have hg₀ : 0 ≤ ∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P :=
      integral_nonneg fun _ ↦ norm_nonneg _
    positivity
  have hρ_le := hnc.rho_le; have hα0 : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := div_le_one_of_le₀ hK23_ge1 (by positivity)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hu0 : 0 ≤ L₁ * η := by positivity
  have hu_le : L₁ * η ≤ L₁ * hat_eta :=
    mul_le_mul_of_nonneg_left (div_le_self hhat_pos.le hK23_ge1) hL₁.le
  obtain ⟨Φ_g, Φ_H, hΦ_g_sm, hΦ_H_sm, hΦ_g_ae, hΦ_H_ae⟩ :=
    caratheodory_grad_hess_surrogates hgrad_var hhess_var
  let st := surrogateState Φ_g Φ_H α lmo ξ b x₀ m₀
  let x_tilde : ℕ → Ω → E := fun k ω ↦ (st k ω).1
  let m_tilde : ℕ → Ω → E := fun k ω ↦ (st k ω).2
  have hst_meas : ∀ k, Measurable[ℱ k] (st k) := fun k ↦
    surrogateState_measurable hpair hΦ_g_sm hΦ_H_sm α hlmo.measurable x₀ hm₀_meas k
  have hx_tilde_meas : ∀ k, Measurable[ℱ k] (x_tilde k) := fun k ↦
    measurable_fst.comp (hst_meas k)
  have hx_next_meas : ∀ k, Measurable[ℱ k] (fun ω ↦ x_tilde k ω + lmo (m_tilde k ω)) := fun k ↦
    (hx_tilde_meas k).add (hlmo.measurable.comp (measurable_snd.comp (hst_meas k)))
  have hx_tilde_step : ∀ j ω, ‖e (x_tilde (j + 1) ω - x_tilde j ω)‖ ≤ η := fun j ω ↦ by
    rw [show x_tilde (j + 1) ω - x_tilde j ω = lmo (m_tilde j ω) by
      change (x_tilde j ω + lmo (m_tilde j ω)) - x_tilde j ω = _; rw [add_sub_cancel_left]]
    exact (hlmo.2 (m_tilde j ω)).1
  have hx_tilde_grad_bdd : ∀ k, ∃ C : ℝ, ∀ ω,
      ‖dualOfInner e (gradient f (x_tilde k ω))‖ ≤ C := fun k ↦
    ⟨‖dualOfInner e (gradient f x₀)‖ + (L₀ + L₁ * ‖dualOfInner e (gradient f x₀)‖) *
      Real.exp (L₁ * ((k : ℝ) * η)) * ((k : ℝ) * η),
      fun ω ↦ norm_dualOfInner_gradient_iterate_le (x := fun j ↦ x_tilde j ω)
        hgrad_lip (fun j ↦ hx_tilde_step j ω) k⟩
  have hst_ae : ∀ k, st k =ᵐ[P] variant1State f_ξ η α lmo ξ b x₀ m₀ k := fun k ↦
    surrogateState_ae_eq hpair f_ξ η α lmo x₀ m₀ hΦ_g_ae hΦ_H_ae k
  have hx_ae : ∀ k, x_tilde k =ᵐ[P] variant1Iterates f_ξ η α lmo ξ b x₀ m₀ k := fun k ↦
    (hst_ae k).mono fun ω hω ↦ by simp [x_tilde, variant1Iterates_apply, hω]
  have hm_ae : ∀ k, m_tilde k =ᵐ[P] variant1Momentum f_ξ η α lmo ξ b x₀ m₀ k := fun k ↦
    (hst_ae k).mono fun ω hω ↦ by simp [m_tilde, variant1Momentum_apply, hω]
  let X_W : ℕ → Ω → E × E := fun k ω ↦ (x_tilde k ω, x_tilde k ω + lmo (m_tilde k ω))
  have hX_W_meas : ∀ k, Measurable[ℱ k] (X_W k) := fun k ↦
    (hx_tilde_meas k).prodMk (hx_next_meas k)
  have h_gW_cont : ∀ z : Ξ × ℝ, Continuous (hessNoise f f_ξ z) := fun z ↦
    ((((hhess_var.continuous_hessian z.1).comp ((continuous_const.smul continuous_snd).add
      (continuous_const.smul continuous_fst))).clm_apply (continuous_snd.sub continuous_fst)).sub
      ((hf_twice.continuous.comp continuous_snd).sub (hf_twice.continuous.comp continuous_fst)))
  have hψ_W_int : ∀ k, Integrable (fun ω ↦
      hessVarBound e f L₀ L₁ σ_H ρ_low θ_low (X_W k ω)) P := fun k ↦ by
    obtain ⟨Cg, hCg⟩ := hx_tilde_grad_bdd k
    have h_meas : Measurable (fun ω ↦ hessVarBound e f L₀ L₁ σ_H ρ_low θ_low (X_W k ω)) := by
      have hψ_cont : Continuous (hessVarBound e f L₀ L₁ σ_H ρ_low θ_low) := by
        have hr : Continuous fun q : E × E ↦ ‖e (q.2 - q.1)‖ :=
          (e.continuous.comp (continuous_snd.sub continuous_fst)).norm
        have hg : Continuous fun q : E × E ↦ ‖dualOfInner e (gradient f q.1)‖ :=
          ((NonsmoothOptimization.continuous_dualOfInner e).comp
            (hf_twice.continuous.comp continuous_fst)).norm
        have hF : Continuous fun q : E × E ↦ hessFactor L₁ ‖e (q.2 - q.1)‖ := by
          unfold hessFactor; fun_prop
        unfold hessVarBound; fun_prop
      exact hψ_cont.measurable.comp ((hX_W_meas k).mono (ℱ.le k) le_rfl)
    refine (integrable_const (((6 / ρ_low ^ 2) * L₀ ^ 2 * hessFactor L₁ η +
      3 * σ_H ^ 2 / θ_low ^ 2 +
      (6 / ρ_low ^ 2) * L₁ ^ 2 * hessFactor L₁ η * Cg ^ 2) * η ^ 2)).mono'
      h_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hr_le : ‖e ((X_W k ω).2 - (X_W k ω).1)‖ ≤ η := by
      simpa [X_W] using (hlmo.2 (m_tilde k ω)).1
    have hF_nn : 0 ≤ hessFactor L₁ η := by unfold hessFactor; positivity
    have hF_le : hessFactor L₁ ‖e ((X_W k ω).2 - (X_W k ω).1)‖ ≤ hessFactor L₁ η := by
      unfold hessFactor; gcongr
    rw [Real.norm_of_nonneg (by unfold hessVarBound hessFactor; positivity)]; unfold hessVarBound
    have hg_sq : ‖dualOfInner e (gradient f (X_W k ω).1)‖ ^ 2 ≤ Cg ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hCg ω) 2
    have h1 : (6 / ρ_low ^ 2) * L₀ ^ 2 * hessFactor L₁ ‖e ((X_W k ω).2 - (X_W k ω).1)‖ +
        3 * σ_H ^ 2 / θ_low ^ 2 + (6 / ρ_low ^ 2) * L₁ ^ 2 *
        hessFactor L₁ ‖e ((X_W k ω).2 - (X_W k ω).1)‖ *
        ‖dualOfInner e (gradient f (X_W k ω).1)‖ ^ 2 ≤
        (6 / ρ_low ^ 2) * L₀ ^ 2 * hessFactor L₁ η + 3 * σ_H ^ 2 / θ_low ^ 2 +
        (6 / ρ_low ^ 2) * L₁ ^ 2 * hessFactor L₁ η * Cg ^ 2 := by gcongr
    exact mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hr_le 2) (sq_nonneg _) (by positivity)
  have hW_step : ∀ k, ∃ Φ : (E × E) × (Ξ × ℝ) → E, StronglyMeasurable Φ ∧
      (∀ᵐ ω ∂P, ∀ q : E × E, hessNoise f f_ξ (ξ k ω, b k ω) q = Φ (q, (ξ k ω, b k ω))) ∧
      MemLp (fun ω ↦ Φ (X_W k ω, (ξ k ω, b k ω))) 2 P ∧
      P[fun ω ↦ Φ (X_W k ω, (ξ k ω, b k ω)) | ℱ k] =ᵐ[P] 0 ∧
      P[fun ω ↦ ‖Φ (X_W k ω, (ξ k ω, b k ω))‖ ^ 2 | ℱ k] ≤ᵐ[P]
        (fun ω ↦ hessVarBound e f L₀ L₁ σ_H ρ_low θ_low (X_W k ω)) := fun k ↦ by
    have : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
    have h_all : ∀ q : E × E, AEStronglyMeasurable (fun z : Ξ × ℝ ↦ hessNoise f f_ξ z q)
        (μD.prod uniformUnitMeasure) ∧
        Integrable (fun z : Ξ × ℝ ↦ ‖hessNoise f f_ξ z q‖ ^ 2) (μD.prod uniformUnitMeasure) ∧
        ∫ z, hessNoise f f_ξ z q ∂(μD.prod uniformUnitMeasure) = 0 ∧
        ∫ z, ‖hessNoise f f_ξ z q‖ ^ 2 ∂(μD.prod uniformUnitMeasure) ≤
          hessVarBound e f L₀ L₁ σ_H ρ_low θ_low q := fun q ↦
      hessian_segment_second_moment_le hgrad_lip hL₁ hf_twice hhess_var hnc hΦ_H_sm hΦ_H_ae q
    obtain ⟨Φ, hΦ_sm, hΦ_ae, hΦ_L2, hΦ_ce, hΦ_csq, _⟩ := caratheodory_freezing_L2
      (isIndependentSamplePairSeq_iff.mp hpair) (hX_W_meas k) h_gW_cont
      (fun q ↦ (h_all q).1) (fun q ↦ (h_all q).2.1) (hψ_W_int k) (fun q ↦ (h_all q).2.2.2)
    exact ⟨Φ, hΦ_sm, hΦ_ae, hΦ_L2, hΦ_ce.trans (.of_forall fun ω ↦ (h_all (X_W k ω)).2.2.1),
      hΦ_csq⟩
  choose Φ_W hΦ_W_sm hΦ_W_ae hW_L2 hW_ce hW_csq using hW_step
  let W_meas : ℕ → Ω → E := fun k ω ↦ Φ_W k (X_W k ω, (ξ k ω, b k ω))
  have hW_mds : IsMartingaleDifference W_meas ℱ P :=
    isMartingaleDifference_iff.mpr
      ⟨fun k ↦ (hΦ_W_sm k).comp_measurable (((hX_W_meas k).mono (ℱ.mono (Nat.le_succ k))
        le_rfl).prodMk ((isIndependentSamplePairSeq_iff.mp hpair).measurable_succ k)),
        fun k ↦ (hW_L2 k).integrable one_le_two, hW_ce⟩
  let g_V : Ξ → E → E := fun z x ↦ gradient (f_ξ z) x - gradient f x
  let X_V : ℕ → Ω → E := fun k ω ↦ x_tilde k ω + lmo (m_tilde k ω)
  have hV_step : ∀ k, ∃ Φ : E × Ξ → E, StronglyMeasurable Φ ∧
      (∀ᵐ ω ∂P, ∀ x : E, g_V (ξ k ω) x = Φ (x, ξ k ω)) ∧
      MemLp (fun ω ↦ Φ (X_V k ω, ξ k ω)) 2 P ∧
      P[fun ω ↦ Φ (X_V k ω, ξ k ω) | ℱ k] =ᵐ[P] 0 ∧
      ∫ ω, ‖Φ (X_V k ω, ξ k ω)‖ ^ 2 ∂P ≤ σ_g ^ 2 := fun k ↦ by
    obtain ⟨Φ, hΦ_sm, hΦ_ae, hΦ_L2, hΦ_ce, _, hΦ_int⟩ := caratheodory_freezing_L2
      (g := g_V) hpair.isIndependentSampleSeq_ξ (hx_next_meas k)
      (fun z ↦ (hgrad_var.continuous_grad z).sub hf_twice.continuous)
      (fun x ↦ (hgrad_var.aestronglyMeasurable x).sub aestronglyMeasurable_const)
      hgrad_var.integrable_sq_sub (integrable_const (σ_g ^ 2)) hgrad_var.var_le
    refine ⟨Φ, hΦ_sm, hΦ_ae, hΦ_L2, hΦ_ce.trans (.of_forall fun ω ↦ ?_),
      hΦ_int.trans_eq (by rw [integral_const, probReal_univ, one_smul])⟩
    dsimp only [g_V]
    rw [integral_sub (hgrad_var.integrable (X_V k ω)) (integrable_const _),
      hgrad_var.unbiased, integral_const, probReal_univ, one_smul, sub_self]; rfl
  choose Φ_V hΦ_V_sm hΦ_V_ae hV_L2 hV_ce hV_var using hV_step
  let V_meas : ℕ → Ω → E := fun k ω ↦ Φ_V k (X_V k ω, ξ k ω)
  have hV_mds : IsMartingaleDifference V_meas ℱ P :=
    isMartingaleDifference_iff.mpr
      ⟨fun k ↦ (hΦ_V_sm k).comp_measurable (((hx_next_meas k).mono (ℱ.mono (Nat.le_succ k))
        le_rfl).prodMk (hpair.measurable_succ_ξ k)),
        fun k ↦ (hV_L2 k).integrable one_le_two, hV_ce⟩
  let W_sum : ℕ → Ω → E := fun k ω ↦ ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) • W_meas t ω
  let V_sum : ℕ → Ω → E := fun k ω ↦
    ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • V_meas t ω
  let e_tilde : ℕ → Ω → E := fun k ω ↦ m_tilde k ω - gradient f (x_tilde k ω)
  let e_unroll : ℕ → Ω → E := fun k ω ↦
    (1 - α) ^ k • (m₀ ω - gradient f x₀) + W_sum k ω + V_sum k ω
  have he_unroll : ∀ k, e_tilde k =ᵐ[P] e_unroll k := fun k ↦ by
    induction k with
    | zero =>
      exact .of_forall fun ω ↦ by simp [e_tilde, e_unroll, W_sum, V_sum,
        show x_tilde 0 ω = x₀ from rfl, show m_tilde 0 ω = m₀ ω from rfl]
    | succ k ih =>
      filter_upwards [ih, ae_pullback_null_of_ae hpair hΦ_g_ae k,
        ae_pullback_null_of_ae hpair hΦ_H_ae k, hΦ_W_ae k, hΦ_V_ae k] with
          ω hω hgω hHω hWω hVω
      have hW_eq : W_meas k ω = Φ_H ((b k ω • X_V k ω + (1 - b k ω) • x_tilde k ω,
          X_V k ω - x_tilde k ω), ξ k ω) -
          (gradient f (X_V k ω) - gradient f (x_tilde k ω)) := by
        dsimp only [W_meas, X_W, X_V]; rw [← hWω (x_tilde k ω, x_tilde k ω + lmo (m_tilde k ω))]
        dsimp only [hessNoise]
        rw [hHω (b k ω • (x_tilde k ω + lmo (m_tilde k ω)) + (1 - b k ω) • x_tilde k ω,
          (x_tilde k ω + lmo (m_tilde k ω)) - x_tilde k ω)]
      have hV_eq : V_meas k ω = Φ_g (X_V k ω, ξ k ω) - gradient f (X_V k ω) := by
        dsimp only [V_meas]; rw [← hVω (X_V k ω)]; dsimp only [g_V]; rw [hgω (X_V k ω)]
      have hstep : e_tilde (k + 1) ω =
          (1 - α) • e_tilde k ω + (1 - α) • W_meas k ω + α • V_meas k ω := by
        dsimp only [e_tilde]
        change (m_tilde (k + 1) ω - gradient f (X_V k ω)) = _
        rw [show m_tilde (k + 1) ω = (1 - α) • (m_tilde k ω + Φ_H ((b k ω • X_V k ω +
            (1 - b k ω) • x_tilde k ω, X_V k ω - x_tilde k ω), ξ k ω)) +
            α • Φ_g (X_V k ω, ξ k ω) from rfl, hW_eq, hV_eq]; module
      rw [hstep, hω]; dsimp only [e_unroll, W_sum, V_sum]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one,
        show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul]
      have hs1 : (1 - α) • ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) • W_meas t ω =
          ∑ t ∈ Finset.range k, (1 - α) ^ (k + 1 - t) • W_meas t ω := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
        have := Finset.mem_range.mp ht
        rw [smul_smul, show k + 1 - t = (k - t) + 1 by omega, pow_succ']
      have hs2 : (1 - α) • ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) • V_meas t ω =
          ∑ t ∈ Finset.range k, ((1 - α) ^ (k + 1 - 1 - t) * α) • V_meas t ω := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
        have := Finset.mem_range.mp ht
        rw [smul_smul, show k + 1 - 1 - t = (k - 1 - t) + 1 by omega, pow_succ']; congr 1; ring
      rw [smul_add, smul_add, smul_smul, ← pow_succ', hs1, hs2]; module
  let A_peel : ℝ := η *
    Real.sqrt (6 / ρ_low ^ 2 * L₀ ^ 2 * hessFactor L₁ η + 3 * σ_H ^ 2 / θ_low ^ 2)
  let B_peel : ℕ → Ω → ℝ := fun t ω ↦ (Real.sqrt (6 * hessFactor L₁ η) / ρ_low) *
    L₁ * η * ‖dualOfInner e (gradient f (x_tilde t ω))‖
  have hB_nn : ∀ t ω, 0 ≤ B_peel t ω := fun t ω ↦ by dsimp [B_peel]; unfold hessFactor; positivity
  have hB_int : ∀ t, Integrable (B_peel t) P := fun t ↦ by
    obtain ⟨Cg, hCg⟩ := hx_tilde_grad_bdd t
    have hm : Measurable (B_peel t) := by
      have : Continuous (fun y : E ↦ (Real.sqrt (6 * hessFactor L₁ η) / ρ_low) * L₁ * η *
          ‖dualOfInner e (gradient f y)‖) := by
        have := (NonsmoothOptimization.continuous_dualOfInner e).comp hf_twice.continuous
        fun_prop
      exact this.measurable.comp ((hx_tilde_meas t).mono (ℱ.le t) le_rfl)
    refine (integrable_const ((Real.sqrt (6 * hessFactor L₁ η) / ρ_low) * L₁ * η * Cg)).mono'
      hm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hB_nn t ω)]
    exact mul_le_mul_of_nonneg_left (hCg ω) (by unfold hessFactor; positivity)
  have hW_peel : ∀ t, P[fun ω ↦ ‖W_meas t ω‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ A_peel ^ 2 + (B_peel t ω) ^ 2 := fun t ↦ by
    filter_upwards [hW_csq t] with ω hω; refine hω.trans ?_
    have hr_le : ‖e (x_tilde t ω + lmo (m_tilde t ω) - x_tilde t ω)‖ ≤ η := by
      simpa using (hlmo.2 (m_tilde t ω)).1
    have hF_nn : 0 ≤ hessFactor L₁ η := by unfold hessFactor; positivity
    have hF_le : hessFactor L₁ ‖e (x_tilde t ω + lmo (m_tilde t ω) - x_tilde t ω)‖ ≤
        hessFactor L₁ η := by unfold hessFactor; gcongr
    have h1 : (6 / ρ_low ^ 2) * L₀ ^ 2 *
          hessFactor L₁ ‖e (x_tilde t ω + lmo (m_tilde t ω) - x_tilde t ω)‖ +
        3 * σ_H ^ 2 / θ_low ^ 2 + (6 / ρ_low ^ 2) * L₁ ^ 2 *
        hessFactor L₁ ‖e (x_tilde t ω + lmo (m_tilde t ω) - x_tilde t ω)‖ *
        ‖dualOfInner e (gradient f (x_tilde t ω))‖ ^ 2 ≤
        (6 / ρ_low ^ 2) * L₀ ^ 2 * hessFactor L₁ η + 3 * σ_H ^ 2 / θ_low ^ 2 +
        (6 / ρ_low ^ 2) * L₁ ^ 2 * hessFactor L₁ η *
        ‖dualOfInner e (gradient f (x_tilde t ω))‖ ^ 2 := by gcongr
    have hmul := mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) hr_le 2) (sq_nonneg _)
      (by positivity)
    dsimp [hessVarBound, X_W] at hmul ⊢
    rw [show A_peel ^ 2 = (6 / ρ_low ^ 2 * L₀ ^ 2 * hessFactor L₁ η +
        3 * σ_H ^ 2 / θ_low ^ 2) * η ^ 2 by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring,
      show (B_peel t ω) ^ 2 = (6 / ρ_low ^ 2) * L₁ ^ 2 * hessFactor L₁ η *
        ‖dualOfInner e (gradient f (x_tilde t ω))‖ ^ 2 * η ^ 2 by
        rw [mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring]
    linarith
  let E_hat : ℝ :=
    Real.exp (L₁ * hat_eta) + Real.sqrt (L₁ * hat_eta) * Real.exp (L₁ * hat_eta) + 2
  let cHat : ℝ := (3 / ρ_low) * L₁ * E_hat
  let BHat : ℝ := (3 / ρ_low) * L₀ * E_hat + 2 * σ_H / θ_low
  have hE_u_le : Real.sqrt (6 * hessFactor L₁ η) ≤ 3 * E_hat := by
    have hs1 := variant1_sqrt_six_le hu0
    have hE_mono : Real.exp (L₁ * η) + Real.sqrt (L₁ * η) * Real.exp (L₁ * η) + 2 ≤ E_hat := by
      have := Real.sqrt_le_sqrt hu_le; have := Real.exp_le_exp.mpr hu_le; dsimp [E_hat]; gcongr
    rw [show hessFactor L₁ η = Real.exp (2 * (L₁ * η)) + (L₁ * η) * Real.exp (2 * (L₁ * η)) + 2
      by unfold hessFactor; ring_nf]
    exact hs1.trans (by linarith)
  have hA_le_BHat : Real.sqrt (6 / ρ_low ^ 2 * L₀ ^ 2 * hessFactor L₁ η +
      3 * σ_H ^ 2 / θ_low ^ 2) ≤ BHat := by
    have h1 := Real.sqrt_add_le_add_sqrt (6 / ρ_low ^ 2 * L₀ ^ 2 * hessFactor L₁ η)
      (3 * σ_H ^ 2 / θ_low ^ 2)
    have hF_nn : 0 ≤ hessFactor L₁ η := by unfold hessFactor; positivity
    have h2 : Real.sqrt (6 / ρ_low ^ 2 * L₀ ^ 2 * hessFactor L₁ η) =
        (Real.sqrt (6 * hessFactor L₁ η) / ρ_low) * L₀ := by
      rw [show 6 / ρ_low ^ 2 * L₀ ^ 2 * hessFactor L₁ η =
        (6 * hessFactor L₁ η) * (L₀ / ρ_low) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
    have h3 : Real.sqrt (3 * σ_H ^ 2 / θ_low ^ 2) = Real.sqrt 3 * (σ_H / θ_low) := by
      rw [show 3 * σ_H ^ 2 / θ_low ^ 2 = 3 * (σ_H / θ_low) ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have hsqrt3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hp1 : (Real.sqrt (6 * hessFactor L₁ η) / ρ_low) * L₀ ≤ (3 / ρ_low) * L₀ * E_hat :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hE_u_le hρ_l.le) hL₀).trans_eq
        (by ring)
    have hp2 : Real.sqrt 3 * (σ_H / θ_low) ≤ 2 * σ_H / θ_low :=
      (mul_le_mul_of_nonneg_right hsqrt3 (by positivity)).trans_eq (by ring)
    dsimp [BHat]; linarith
  let x := variant1Iterates f_ξ η α lmo ξ b x₀ m₀
  let m := variant1Momentum f_ξ η α lmo ξ b x₀ m₀
  have hW_int : ∀ k, Integrable (fun ω ↦ ‖W_sum k ω‖) P := fun k ↦
    (integrable_finsetSum _ fun t _ ↦ (hW_mds.integrable t).smul _).norm
  have hV_int : ∀ k, Integrable (fun ω ↦ ‖V_sum k ω‖) P := fun k ↦
    (integrable_finsetSum _ fun t _ ↦ (hV_mds.integrable t).smul _).norm
  have he_pt : ∀ k ω, ‖dualOfInner e (e_unroll k ω)‖ ≤
      (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ +
        ρ_high * ‖W_sum k ω‖ + ρ_high * ‖V_sum k ω‖ := fun k ω ↦ by
    rw [show e_unroll k ω = (1 - α) ^ k • (m₀ ω - gradient f x₀) + W_sum k ω + V_sum k ω
      from rfl, dualOfInner_add, dualOfInner_add, dualOfInner_smul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_
      (hnc.dual_le_rho_high_mul _))) (hnc.dual_le_rho_high_mul _))
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr hα1) _)]
  have he_sm : ∀ k, StronglyMeasurable (fun ω ↦ ‖dualOfInner e (e_unroll k ω)‖) := fun k ↦ by
    have hm₀_sm : StronglyMeasurable (fun ω ↦ (1 - α) ^ k • (m₀ ω - gradient f x₀)) :=
      (((hm₀_meas.mono (ℱ.le 0) le_rfl).sub measurable_const).stronglyMeasurable.const_smul _)
    have hW_sm : StronglyMeasurable (W_sum k) := by
      rw [show W_sum k = ∑ t ∈ Finset.range k, fun ω ↦ (1 - α) ^ (k - t) • W_meas t ω from
        funext fun ω ↦ by simp [W_sum, Finset.sum_apply]]
      exact Finset.stronglyMeasurable_sum _ fun t _ ↦
        ((hW_mds.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))).const_smul _
    have hV_sm : StronglyMeasurable (V_sum k) := by
      rw [show V_sum k = ∑ t ∈ Finset.range k,
          fun ω ↦ ((1 - α) ^ (k - 1 - t) * α) • V_meas t ω from
        funext fun ω ↦ by simp [V_sum, Finset.sum_apply]]
      exact Finset.stronglyMeasurable_sum _ fun t _ ↦
        ((hV_mds.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))).const_smul _
    exact ((NonsmoothOptimization.continuous_dualOfInner e).comp_stronglyMeasurable
      ((hm₀_sm.add hW_sm).add hV_sm)).norm
  have he_int : ∀ k, Integrable (fun ω ↦ ‖dualOfInner e (e_unroll k ω)‖) P := fun k ↦
    (((hm₀_int.const_mul ((1 - α) ^ k)).add ((hW_int k).const_mul ρ_high)).add
      ((hV_int k).const_mul ρ_high)).mono' (he_sm k).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact he_pt k ω)
  have herr_k_bound : ∀ k : ℕ, ∫ ω, ‖dualOfInner e (m k ω - gradient f (x k ω))‖ ∂P ≤
      (1 - α) ^ k * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
      ρ_high * (η / Real.sqrt α) * BHat + ρ_high * Real.sqrt α * σ_g +
      ρ_high * cHat * η * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) *
        ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P := fun k ↦ by
    have hae_eq : (fun ω ↦ ‖dualOfInner e (m k ω - gradient f (x k ω))‖) =ᵐ[P]
        fun ω ↦ ‖dualOfInner e (e_unroll k ω)‖ := by
      filter_upwards [hx_ae k, hm_ae k, he_unroll k] with ω hxω hmω heω
      rw [show m k ω - gradient f (x k ω) = e_tilde k ω by simp [e_tilde, x, m, hxω, hmω], heω]
    rw [integral_congr_ae hae_eq]
    have hi1 := hm₀_int.const_mul ((1 - α) ^ k)
    have hi2 := (hW_int k).const_mul ρ_high; have hi3 := (hV_int k).const_mul ρ_high
    have hi12 : Integrable (fun ω ↦
        (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ + ρ_high * ‖W_sum k ω‖) P :=
      hi1.add hi2
    have hi123 : Integrable (fun ω ↦
        (1 - α) ^ k * ‖dualOfInner e (m₀ ω - gradient f x₀)‖ + ρ_high * ‖W_sum k ω‖ +
          ρ_high * ‖V_sum k ω‖) P := hi12.add hi3
    have hmono : ∫ ω, ‖dualOfInner e (e_unroll k ω)‖ ∂P ≤
        (1 - α) ^ k * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
          ρ_high * ∫ ω, ‖W_sum k ω‖ ∂P + ρ_high * ∫ ω, ‖V_sum k ω‖ ∂P := by
      refine (integral_mono (he_int k) hi123 (he_pt k)).trans_eq ?_
      rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
        integral_const_mul, integral_const_mul]
    have hW_peel_bound : ∫ ω, ‖W_sum k ω‖ ∂P ≤ (η / Real.sqrt α) * BHat +
        cHat * η * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) *
          ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P := by
      have hp := expected_norm_peelback_mds_le hW_mds hW_L2 (fun t ↦ (1 - α) ^ (k - t))
        (fun _ ↦ A_peel) B_peel hB_nn hB_int hW_peel k
      have h_first : Real.sqrt (∑ t ∈ Finset.range k, ((1 - α) ^ (k - t)) ^ 2 * A_peel ^ 2) ≤
          (η / Real.sqrt α) * BHat := by
        rw [← Finset.sum_mul]
        have hs : ∑ t ∈ Finset.range k, ((1 - α) ^ (k - t)) ^ 2 ≤ 1 / α := by
          simpa [← pow_mul, mul_comm 2] using sum_one_sub_sq_pow_shift_le hα0 hα1 k
        have hA_nn : 0 ≤ A_peel := by dsimp [A_peel]; unfold hessFactor; positivity
        refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hs (sq_nonneg _))).trans ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hA_nn, one_div, Real.sqrt_inv,
          show (Real.sqrt α)⁻¹ * A_peel = (η / Real.sqrt α) * Real.sqrt
            (6 / ρ_low ^ 2 * L₀ ^ 2 * hessFactor L₁ η + 3 * σ_H ^ 2 / θ_low ^ 2) by
            dsimp [A_peel]; ring]
        exact mul_le_mul_of_nonneg_left hA_le_BHat (by positivity)
      have h_second : ∑ t ∈ Finset.range k, |(1 - α) ^ (k - t)| * ∫ ω, B_peel t ω ∂P ≤
          cHat * η * ∑ t ∈ Finset.range k, (1 - α) ^ (k - t) *
            ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
        have hint_x : ∫ ω, ‖dualOfInner e (gradient f (x_tilde t ω))‖ ∂P =
            ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P :=
          integral_congr_ae ((hx_ae t).mono fun ω hω ↦ by simp [x, hω])
        have hc : (Real.sqrt (6 * hessFactor L₁ η) / ρ_low) * L₁ ≤ cHat := by
          dsimp [cHat]
          exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hE_u_le hρ_l.le)
            hL₁.le).trans_eq (by ring)
        have hnn : 0 ≤ (1 - α) ^ (k - t) * ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P :=
          mul_nonneg (pow_nonneg (sub_nonneg.mpr hα1) _) (integral_nonneg fun _ ↦ norm_nonneg _)
        rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hα1) _),
          show ∫ ω, B_peel t ω ∂P = (Real.sqrt (6 * hessFactor L₁ η) / ρ_low) * L₁ * η *
            ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P by
              dsimp [B_peel]; rw [integral_const_mul, hint_x]]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hη_pos.le)
          hnn).trans_eq' (by ring)
      exact hp.trans (add_le_add h_first h_second)
    have hV_bound : ∫ ω, ‖V_sum k ω‖ ∂P ≤ Real.sqrt α * σ_g := by
      have hv := expected_norm_weighted_mds_le hV_mds hV_L2
        (fun t ↦ (1 - α) ^ (k - 1 - t) * α) (fun _ ↦ σ_g ^ 2) hV_var k
      have h_sum_v : ∑ t ∈ Finset.range k, ((1 - α) ^ (k - 1 - t) * α) ^ 2 * σ_g ^ 2 ≤
          α * σ_g ^ 2 := by
        rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        simpa [mul_pow, ← pow_mul, mul_comm 2] using sum_one_sub_sq_pow_mul_sq_le hα0 hα1 k
      exact hv.trans ((Real.sqrt_le_sqrt h_sum_v).trans_eq
        (by rw [Real.sqrt_mul hα0.le, Real.sqrt_sq hσ_g]))
    refine hmono.trans ((add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hW_peel_bound
      hρ_h.le)) (mul_le_mul_of_nonneg_left hV_bound hρ_h.le)).trans_eq (by ring))
  have hint_grad : ∀ k ≤ K, Integrable (fun ω ↦ ‖dualOfInner e (gradient f (x k ω))‖) P := by
    intro k _; obtain ⟨Cg, hCg⟩ := hx_tilde_grad_bdd k
    have hm := ((((NonsmoothOptimization.continuous_dualOfInner e).comp
      hf_twice.continuous).norm).measurable.comp ((hx_tilde_meas k).mono (ℱ.le k) le_rfl))
    refine (integrable_const Cg).mono' (hm.aestronglyMeasurable.congr
      ((hx_ae k).mono fun ω hω ↦ by simp [x, hω])) ?_
    filter_upwards [hx_ae k] with ω hω
    simpa [x, hω, Real.norm_of_nonneg (norm_nonneg _)] using hCg ω
  have hint_err : ∀ k ≤ K,
      Integrable (fun ω ↦ ‖dualOfInner e (m k ω - gradient f (x k ω))‖) P := fun k _ ↦ by
    refine (he_int k).congr ?_
    filter_upwards [hx_ae k, hm_ae k, he_unroll k] with ω hxω hmω heω
    rw [← heω, show e_tilde k ω = m k ω - gradient f (x k ω) by simp [e_tilde, x, m, hxω, hmω]]
  have hdesc := lmo_expected_sum_descent_le (η := fun _ ↦ η) (x := x) (m := m) hgrad_lip hbdd
    (fun _ ↦ hη_pos.le) (fun k ω ↦ variant1Iterates_isLmoStep hlmo f_ξ ξ b x₀ m₀ k ω) K
    (by simp only [x, variant1Iterates_zero]; exact integrable_const _) hint_grad hint_err
  rw [show ∫ ω, f (x 0 ω) - f_inf ∂P = f x₀ - f_inf by
    simp only [x, variant1Iterates_zero, integral_const, probReal_univ, one_smul]] at hdesc
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    at hdesc
  rw [← Finset.mul_sum] at hdesc
  have herr_sum : ∑ k ∈ Finset.range (K + 1), η * ∫ ω, ‖dualOfInner e (m k ω -
        gradient f (x k ω))‖ ∂P ≤
      (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) +
      ((K : ℝ) + 1) * η * (ρ_high * (η / Real.sqrt α) * BHat + ρ_high * Real.sqrt α * σ_g) +
      (η * (ρ_high * cHat * (η / α))) *
        ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖dualOfInner e (gradient f (x k ω))‖ ∂P := by
    have hsum1 := Finset.sum_le_sum (s := Finset.range (K + 1)) fun k _ ↦
      mul_le_mul_of_nonneg_left (herr_k_bound k) hη_pos.le
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum1
    have h1 : η * ∑ k ∈ Finset.range (K + 1), (1 - α) ^ k *
        (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) ≤
        (η / α) * (∫ ω, ‖dualOfInner e (m₀ ω - gradient f x₀)‖ ∂P) := by
      have hm := mul_le_mul_of_nonneg_right (sum_one_sub_pow_le hα0 hα1 (K + 1))
        (integral_nonneg (μ := P) fun ω ↦ norm_nonneg (dualOfInner e (m₀ ω - gradient f x₀)))
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_left hm hη_pos.le).trans_eq (by rw [div_eq_mul_inv]; ring)
    have h2 : η * (ρ_high * cHat * η * ∑ k ∈ Finset.range (K + 1), ∑ t ∈ Finset.range k,
        (1 - α) ^ (k - t) * ∫ ω, ‖dualOfInner e (gradient f (x t ω))‖ ∂P) ≤
        (η * (ρ_high * cHat * (η / α))) *
          ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖dualOfInner e (gradient f (x k ω))‖ ∂P := by
      have hc_nn : 0 ≤ η * (ρ_high * cHat * η) := by dsimp [cHat, E_hat]; positivity
      have hm := mul_le_mul_of_nonneg_left (double_sum_one_sub_pow_le hα0 hα1
        (a := fun k ↦ ∫ ω, ‖dualOfInner e (gradient f (x k ω))‖ ∂P)
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) K) hc_nn
      rw [← mul_assoc]; exact hm.trans_eq (by ring)
    have h_mid := add_le_add (add_le_add (add_le_add h1 (le_refl
      (η * (ρ_high * (η / Real.sqrt α) * (((K : ℝ) + 1) * BHat)))))
      (le_refl (η * (ρ_high * Real.sqrt α * (((K : ℝ) + 1) * σ_g))))) h2
    rw [← Finset.mul_sum]; exact hsum1.trans (h_mid.trans_eq (by ring))
  exact variant1_algebra_combine hL₀ hL₁ hρ_l hρ_h hθ_l hρ_le
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (minExpectedGradNorm_le_avg P e f x K) hdesc herr_sum

end Theorem1

/-! ### Section 5: Reversed-Jensen Counterexample & Intended-Domain Witness -/

section CounterexampleAndWitness

/-- **Reversed-Jensen Counterexample**: on `fairBoolMeasure`, `X b := if b then 2 else 0 ≥ 0`
satisfies `E[X] = 1 < √2 = √(E[X²])`, and `w₀ E[X] + w₁ E[X] < √(w₀² E[X²] + w₁² E[X²])` for
unequal nonnegative weights `w₀ ≠ w₁`. -/
theorem step5_reversed_jensen_counterexample :
    let X : Bool → ℝ := fun b ↦ if b then (2 : ℝ) else 0
    (∀ b : Bool, 0 ≤ X b) ∧
      ∫ b, X b ∂fairBoolMeasure < Real.sqrt (∫ b, (X b) ^ 2 ∂fairBoolMeasure) ∧
      ∀ w₀ w₁ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → w₀ ≠ w₁ →
        w₀ * (∫ b, X b ∂fairBoolMeasure) + w₁ * (∫ b, X b ∂fairBoolMeasure) <
          Real.sqrt (w₀ ^ 2 * ∫ b, (X b) ^ 2 ∂fairBoolMeasure +
            w₁ ^ 2 * ∫ b, (X b) ^ 2 ∂fairBoolMeasure) := by
  dsimp only
  have h1 : ∫ b, (if b then (2 : ℝ) else 0) ∂fairBoolMeasure = 1 := by
    rw [fairBoolMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]; norm_num
  have h2 : ∫ b, (if b then (2 : ℝ) else 0) ^ 2 ∂fairBoolMeasure = 2 := by
    rw [fairBoolMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]; norm_num
  refine ⟨fun b ↦ by cases b <;> norm_num, ?_, ?_⟩
  · rw [h1, h2, Real.lt_sqrt (by norm_num)]; norm_num
  · intro w₀ w₁ hw₀ hw₁ hne
    rw [h1, h2, Real.lt_sqrt (by linarith)]
    have hdiff : 0 < (w₀ - w₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith

/-- **Concrete Intended-Domain Witness**: instantiates `variant1_convergence` on
`exists_logisticWelsch_witness` for both `ℓ₂` and `ℓ_∞` norms simultaneously. -/
theorem variant1_logisticWelsch_witness :
    let μD := fairBoolMeasure
    let f_ξ := logisticWelschSample 1
    let f := logisticWelschObj 1
    let e₂ := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
    let e_inf := PiLp.idCLE ℝ (Fin 2) 2 ⊤
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool × ℝ)))
      (P : Measure (ℕ → Bool × ℝ)),
      IsProbabilityMeasure P ∧
      IsIndependentSamplePairSeq ℱ P μD (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) ∧
      ∀ (x₀ m₀ : EuclideanSpace ℝ (Fin 2)) (K : ℕ),
        (let hat_eta : ℝ := (1 / (80 * 1)) * (1 / 1 : ℝ)⁻¹
         let α : ℝ := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
         let η : ℝ := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
         let lmo₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
           fun u ↦ (-η / ‖u‖) • u
         minExpectedGradNorm P e₂ f (variant1Iterates f_ξ η α lmo₂
           (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) x₀ (fun _ ↦ m₀)) K ≤
           2 * (f x₀ - 0) / (hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
           4 * (‖dualOfInner e₂ (m₀ - gradient f x₀)‖ + 1 * 1) /
             ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
           hat_eta * 5 * Real.exp (1 * hat_eta) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
           12 * (1 / 1 : ℝ) * (hat_eta * 5 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) *
             (Real.exp (1 * hat_eta) + Real.sqrt (1 * hat_eta) * Real.exp (1 * hat_eta) + 2) +
           8 * (1 / 1 : ℝ) * (hat_eta * 1 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3))) ∧
        (let hat_eta : ℝ := (1 / (80 * 1)) * (Real.sqrt 2 / 1)⁻¹
         let α : ℝ := 1 / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
         let η : ℝ := hat_eta / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3)
         let lmo_inf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
           fun u ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ -η * Real.sign (u i))
         minExpectedGradNorm P e_inf f (variant1Iterates f_ξ η α lmo_inf
           (fun k ω ↦ (ω k).1) (fun k ω ↦ (ω k).2) x₀ (fun _ ↦ m₀)) K ≤
           2 * (f x₀ - 0) / (hat_eta * ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) +
           4 * (‖dualOfInner e_inf (m₀ - gradient f x₀)‖ + Real.sqrt 2 * 1) /
             ((K : ℝ) + 1) ^ ((1 : ℝ) / 3) +
           hat_eta * 10 * Real.exp (1 * hat_eta) / ((K : ℝ) + 1) ^ ((2 : ℝ) / 3) +
           12 * (Real.sqrt 2 / 1) * (hat_eta * 10 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3)) *
             (Real.exp (1 * hat_eta) + Real.sqrt (1 * hat_eta) * Real.exp (1 * hat_eta) + 2) +
           8 * (Real.sqrt 2 / (Real.sqrt 2)⁻¹) *
             (hat_eta * 1 / ((K : ℝ) + 1) ^ ((1 : ℝ) / 3))) := by
  dsimp only
  obtain ⟨hprob_μ, _, hsmooth, hbdd, hgrad_var, hhess_var, _, _, hnc₂, hnc_inf,
    hgrad_lip₂, _, _, hgrad_lip_inf, _, _⟩ := exists_logisticWelsch_witness
  have htwice : Differentiable ℝ (gradient (logisticWelschObj 1)) := fun x ↦
    ((hsmooth.of_le le_top).contDiffAt (n := 2) (x := x)).hasFDerivAt_gradient.differentiableAt
  obtain ⟨ℱ, P, hprob_P, hpair⟩ := exists_independentSamplePairSeq fairBoolMeasure
  refine ⟨ℱ, P, hprob_P, hpair, fun x₀ m₀ K ↦ ⟨?_, ?_⟩⟩
  · simpa only [integral_const, probReal_univ, one_smul] using variant1_convergence
      hgrad_var hhess_var hbdd hgrad_lip₂ one_pos htwice hnc₂ hpair
      _ x₀ (fun _ ↦ m₀) measurable_const (integrable_const _) K (isMeasurableLmo_l2 (by positivity))
  · simpa only [integral_const, probReal_univ, one_smul] using variant1_convergence
      hgrad_var hhess_var hbdd hgrad_lip_inf one_pos htwice hnc_inf hpair
      _ x₀ (fun _ ↦ m₀) measurable_const (integrable_const _) K
      (isMeasurableLmo_linfty_fin2 (by positivity))

end CounterexampleAndWitness

end Papers.arxiv_2512_13227
end
