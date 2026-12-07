/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2508_07142.Convergence
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Intended-Domain Joint Satisfiability Witness for Low-Precision SGD

Constructs a concrete, non-degenerate stochastic optimization instance on
`EuclideanSpace ℝ (Fin 2)` with genuine quantization shrinkage `0 < q_min < q_max < 1`, distinct
random trajectories over `Bool`, `c`-strong convexity (`c = 1`), `L`-smoothness (`L = 1`), and
non-zero initial suboptimality (`F(w_1) - F_* = 1 / 2`), verifying that all hypotheses of
Theorem 1 (`theorem1_fixed_stepsize`) and Theorem 2 (`theorem2_diminishing_stepsize`) are
jointly satisfiable.

## Main declarations

* `Papers.arxiv_2508_07142.witnessObj`, `Papers.arxiv_2508_07142.witnessGrad`: quadratic
  objective `F(x) = ‖x‖ ^ 2 / 2` and gradient `id` on `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2508_07142.witnessIterate`: 1-indexed stochastic quantized SGD trajectory on
  `EuclideanSpace ℝ (Fin 2)` over `Bool`.
* `Papers.arxiv_2508_07142.exists_nontrivial_quantized_sgd_witness`: joint satisfiability
  witness for both fixed-stepsize (Theorem 1) and diminishing-stepsize (Theorem 2) bounds.

## Source correspondence

Companion intended-domain non-vacuity check for `contents/4-theory.tex` (`\label{theory1}`,
`arXiv:2508.07142v4`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory InnerProductSpace

namespace Papers.arxiv_2508_07142

section Witness

/-- Concrete quadratic objective `F(x) = ‖x‖ ^ 2 / 2` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖x‖ ^ 2 / 2

/-- Definitional unfolding of `witnessObj`. -/
theorem witnessObj_def (x : EuclideanSpace ℝ (Fin 2)) : witnessObj x = ‖x‖ ^ 2 / 2 := rfl

/-- Gradient `∇F(x) = x` of `witnessObj`. -/
def witnessGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := x

/-- Definitional unfolding of `witnessGrad`. -/
theorem witnessGrad_def (x : EuclideanSpace ℝ (Fin 2)) : witnessGrad x = x := rfl

/-- `witnessObj` has `1`-Lipschitz gradient `witnessGrad`. -/
theorem witnessObj_hasLipschitzGrad :
    TauCeti.HasLipschitzGrad 1 witnessObj witnessGrad :=
  TauCeti.hasLipschitzGrad_half_norm_sq

/-- `witnessObj` is `1`-strongly convex on `Set.univ`. -/
theorem witnessObj_strongConvexOn :
    StrongConvexOn univ (1 : ℝ) witnessObj := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ witnessObj x - 1 / 2 * ‖x‖ ^ 2) =
      fun _ ↦ (0 : ℝ) := by
    ext x
    rw [witnessObj_def]
    ring
  rw [heq]
  exact convexOn_const 0 convex_univ

/-- `0` is the global minimizer of `witnessObj` with value `0`. -/
theorem witnessObj_isMinOn_zero :
    IsMinOn witnessObj univ (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro x _
  change witnessObj 0 ≤ witnessObj x
  rw [witnessObj_def, witnessObj_def, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  positivity

/-- Uniform probability measure on `Bool` used for the concrete quantized SGD witness. -/
noncomputable def witnessMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `witnessMeasure`. -/
theorem witnessMeasure_def :
    witnessMeasure = (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false :=
  rfl

/-- `witnessMeasure` is a probability measure. -/
theorem witnessMeasure_isProbability : IsProbabilityMeasure witnessMeasure := by
  refine ⟨?_⟩
  rw [witnessMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [mem_univ, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- Constant top filtration `ℱ k = ⊤` on `Bool`. -/
def witnessFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq _ := ⊤
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

private lemma stronglyMeasurable_top_bool {α : Type*} [TopologicalSpace α] (f : Bool → α) :
    StronglyMeasurable[(⊤ : MeasurableSpace Bool)] f := by
  have heq : f = fun ω : Bool ↦ if ω then f true else f false := by
    ext ω; cases ω <;> rfl
  rw [heq]
  exact StronglyMeasurable.ite trivial stronglyMeasurable_const stronglyMeasurable_const

private lemma condExp_witness_eq {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (k : ℕ) (f : Bool → α) :
    have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProbability
    condExp (witnessFiltration k) witnessMeasure f = f := by
  have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProbability
  have hfin : IsFiniteMeasure witnessMeasure :=
    ⟨by rw [witnessMeasure_isProbability.measure_univ]; exact ENNReal.one_lt_top⟩
  have hsf : SigmaFinite (witnessMeasure.trim (witnessFiltration.le k)) := by
    have heq : witnessMeasure.trim (witnessFiltration.le k) = witnessMeasure := trim_eq_self
    rw [heq]
    exact @IsFiniteMeasure.toSigmaFinite Bool _ witnessMeasure hfin
  exact @condExp_of_stronglyMeasurable Bool α (witnessFiltration k) _ witnessMeasure
    _ _ (witnessFiltration.le k) hsf f (stronglyMeasurable_top_bool f) Integrable.of_finite

/-- Multiplicative shrinkage factor `q_k(ω) = 1 / 2 ∈ [1 / 2, 3 / 4]`. -/
noncomputable def witnessShrinkage (_ : ℕ) (_ : Bool) : ℝ := 1 / 2

/-- State-dependent quantization perturbation `ε_k(true) = (1 / 4) • w`,
`ε_k(false) = -(1 / 4) • w`. -/
noncomputable def witnessNoise (w : EuclideanSpace ℝ (Fin 2)) (ω : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  if ω then (1 / 4 : ℝ) • w else -(1 / 4 : ℝ) • w

/-- Quantized stochastic gradient `g̃_k = (1 / 2) • w + ε_k(ω)`. -/
noncomputable def witnessQuantizedGrad (w : EuclideanSpace ℝ (Fin 2)) (ω : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  witnessShrinkage 1 ω • w + witnessNoise w ω

/-- 1-indexed quantized SGD iterate sequence starting at `w_1 = EuclideanSpace.single 0 1`. -/
noncomputable def witnessIterate (α : ℕ → ℝ) : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, _ => EuclideanSpace.single 0 1
  | 1, _ => EuclideanSpace.single 0 1
  | k + 2, ω =>
      witnessIterate α (k + 1) ω - α (k + 1) • witnessQuantizedGrad (witnessIterate α (k + 1) ω) ω

/-- `witnessIterate α` satisfies `isQuantizedSgdIterates` for every schedule `α`. -/
theorem witnessIterate_isQuantizedSgdIterates (α : ℕ → ℝ) :
    isQuantizedSgdIterates (witnessIterate α) α
      (fun k ω ↦ witnessQuantizedGrad (witnessIterate α k ω) ω) := by
  intro k hk ω
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- `witnessQuantizedGrad` satisfies `isShrinkageGradient` with `q_min = 1 / 2`,
`q_max = 3 / 4`. -/
theorem witnessQuantizedGrad_isShrinkage (α : ℕ → ℝ) :
    isShrinkageGradient
      (fun k ω ↦ witnessIterate α k ω)
      (fun k ω ↦ witnessQuantizedGrad (witnessIterate α k ω) ω)
      witnessShrinkage
      (fun k ω ↦ witnessNoise (witnessIterate α k ω) ω)
      (1 / 2) (3 / 4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun k _ ω ↦ ⟨?_, rfl⟩⟩
  rw [witnessShrinkage, mem_Icc]
  constructor <;> norm_num

/-- `witnessIterate α` satisfies `HasQuantizedMomentBounds` on `witnessMeasure` with
`F_inf = 0`, `μ = 1 / 2`, `μ_G = 1`, `q_min = 1 / 2`, `q_max = 3 / 4`, `M = 0`, `M_V = 0`,
`M_ε = 0`, `M_{ε,V} = 1 / 4`. -/
theorem witnessIterate_hasMomentBounds (α : ℕ → ℝ) :
    have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProbability
    HasQuantizedMomentBounds witnessMeasure witnessFiltration witnessObj witnessGrad
      (witnessIterate α) (fun k ω ↦ witnessQuantizedGrad (witnessIterate α k ω) ω)
      (witnessObj 0) (1 / 2) 1 (1 / 2) (3 / 4) 0 0 0 (1 / 4) := by
  have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProbability
  refine ⟨⟨univ, isOpen_univ, fun x _ ↦ witnessObj_isMinOn_zero (mem_univ x),
    fun _ _ _ ↦ mem_univ _⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ?_, ?_, ⟨le_rfl, le_rfl, le_rfl, by norm_num⟩, ?_⟩
  · intro k _
    refine ae_of_all witnessMeasure fun ω ↦ ?_
    rw [condExp_witness_eq]
    cases ω <;>
      simp [witnessGrad_def, witnessQuantizedGrad, witnessShrinkage, witnessNoise,
        inner_add_right, inner_neg_right, real_inner_smul_right] <;>
      nlinarith [sq_nonneg ‖witnessIterate α k false‖, sq_nonneg ‖witnessIterate α k true‖]
  · intro k _
    refine ae_of_all witnessMeasure fun ω ↦ ?_
    rw [condExp_witness_eq]
    dsimp only
    cases ω
    · have hvec : witnessQuantizedGrad (witnessIterate α k false) false =
          (1 / 4 : ℝ) • witnessIterate α k false := by
        simp [witnessQuantizedGrad, witnessShrinkage, witnessNoise]
        module
      rw [hvec, witnessGrad_def, norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [norm_nonneg (witnessIterate α k false)]
    · have hvec : witnessQuantizedGrad (witnessIterate α k true) true =
          (3 / 4 : ℝ) • witnessIterate α k true := by
        simp [witnessQuantizedGrad, witnessShrinkage, witnessNoise]
        module
      rw [hvec, witnessGrad_def, norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith [norm_nonneg (witnessIterate α k true)]
  · intro k _
    refine ae_of_all witnessMeasure fun ω ↦ ?_
    rw [condExp_witness_eq, condExp_witness_eq, sub_self, tildeM_def, tildeMV_def, witnessGrad_def]
    positivity

/-- **Intended-domain joint non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)` with
`c = 1`, `L = 1`, `q_min = 1 / 2`, `q_max = 3 / 4`, and initial suboptimality `1 / 2 > 0`,
all hypotheses of both Theorem 1 (fixed stepsize `ᾱ = 1 / 4`) and Theorem 2 (diminishing
stepsizes `β = 9`, `γ = 35`) hold simultaneously, yielding explicit quantitative bounds
for every `k ≥ 1`. -/
theorem exists_nontrivial_quantized_sgd_witness :
    have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProbability
    ∃ (αBar β γ : ℝ),
      0 < αBar ∧
      1 / (1 * effectiveStepCoeff (1 / 2) (1 / 2)) < β ∧
      0 < γ ∧
      (∀ k ≥ 1,
        ∫ ω, (witnessObj (witnessIterate (fun _ ↦ αBar) k ω) - witnessObj 0)
            ∂witnessMeasure ≤
          (1 - αBar * 1 * effectiveStepCoeff (1 / 2) (1 / 2)) ^ (k - 1) * (1 / 2)) ∧
      (∀ k ≥ 1,
        ∫ ω, (witnessObj (witnessIterate (diminishingStep β γ) k ω) - witnessObj 0)
            ∂witnessMeasure ≤
          diminishingRateConst β γ 1 1 (1 / 2) (1 / 2) (tildeM (3 / 4) 0 0) (1 / 2) /
            (γ + (k : ℝ))) := by
  have : IsProbabilityMeasure witnessMeasure := witnessMeasure_isProbability
  have hinit :
      witnessObj (WithLp.toLp 2 (Pi.single 0 1)) - witnessObj 0 = 1 / 2 := by
    rw [witnessObj_def, witnessObj_def, norm_zero, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  refine ⟨1 / 4, 9, 35, by norm_num, ?_, by norm_num, ?_, ?_⟩
  · rw [effectiveStepCoeff_def]
    norm_num
  · intro k hk
    have hthm1 := theorem1_fixed_stepsize_deterministic_init
      witnessObj_hasLipschitzGrad zero_lt_one witnessObj_strongConvexOn
      (witnessIterate_isQuantizedSgdIterates (fun _ ↦ 1 / 4))
      (witnessIterate_hasMomentBounds (fun _ ↦ 1 / 4))
      (fun _ ↦ rfl) (by norm_num)
      (by
        rw [effectiveStepCoeff_def, tildeMG_def, tildeMV_def]
        norm_num)
      (fun j _ ↦ stronglyMeasurable_top_bool _)
      (fun j _ ↦ Integrable.of_finite)
      (fun j _ ↦ Integrable.of_finite)
      (fun j _ ↦ Integrable.of_finite)
      (fun j _ ↦ Integrable.of_finite)
      (fun j _ ↦ Integrable.of_finite) hk
    have hlim : fixedStepLimit (1 / 4) 1 1 (1 / 2) (1 / 2) (tildeM (3 / 4) 0 0) = 0 := by
      rw [fixedStepLimit_def, tildeM_def]
      ring
    rw [hinit, hlim] at hthm1
    linarith [show 0 + (1 - (1 / 4 : ℝ) * 1 * effectiveStepCoeff (1 / 2) (1 / 2)) ^ (k - 1) *
      (1 / 2 - 0) =
      (1 - (1 / 4 : ℝ) * 1 * effectiveStepCoeff (1 / 2) (1 / 2)) ^ (k - 1) * (1 / 2) by ring]
  · intro k hk
    have hthm2 := theorem2_diminishing_stepsize_deterministic_init
      witnessObj_hasLipschitzGrad zero_lt_one witnessObj_strongConvexOn
      (witnessIterate_isQuantizedSgdIterates (diminishingStep 9 35))
      (witnessIterate_hasMomentBounds (diminishingStep 9 35))
      (fun _ ↦ rfl)
      (by rw [effectiveStepCoeff_def]; norm_num)
      (by norm_num)
      (by
        rw [diminishingStep_def, effectiveStepCoeff_def, tildeMG_def, tildeMV_def, Nat.cast_one]
        norm_num)
      (fun j _ ↦ stronglyMeasurable_top_bool _)
      (fun j _ ↦ Integrable.of_finite)
      (fun j _ ↦ Integrable.of_finite)
      (fun j _ ↦ Integrable.of_finite)
      (fun j _ ↦ Integrable.of_finite)
      (fun j _ ↦ Integrable.of_finite) hk
    rwa [hinit] at hthm2

end Witness

end Papers.arxiv_2508_07142
