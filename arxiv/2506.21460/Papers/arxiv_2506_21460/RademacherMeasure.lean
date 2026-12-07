module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Wainwright, "Wild refitting for
   black box prediction", arXiv:2506.21460 (v1), https://arxiv.org/abs/2506.21460. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib
public import PaperLib.Probability.Concentration.RademacherConvex

/-!
# Rademacher Measure, Sign-Symmetry, and Independent Symmetric Noise Infrastructure

This module develops the Rademacher product probability space, joint noise-and-wild Rademacher
measure, coordinatewise sign-multiplication symmetry, single linear-form Hoeffding bounds, and the
general independent symmetric noise model (with conditional sign-randomization probability lifts)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_21460.RademacherVec`,
  `Papers.arxiv_2506_21460.rademacherMeasure`,
  `Papers.arxiv_2506_21460.jointRademacherMeasure`:
  Rademacher sign configurations `Fin n → Bool`, the marginal uniform Rademacher measure, and the
  joint product measure on noise signs and wild bootstrap signs.
- `Papers.arxiv_2506_21460.rademacherMul`,
  `Papers.arxiv_2506_21460.rademacherSign_beq`,
  `Papers.arxiv_2506_21460.measurePreserving_rademacherMul_left`,
  `Papers.arxiv_2506_21460.integral_rademacherMul_left`,
  `Papers.arxiv_2506_21460.measureReal_jointRademacherMeasure_rademacherMul`:
  coordinatewise sign multiplication, involution properties, and measure-preservation under
  `rademacherMeasure`.
- `Papers.arxiv_2506_21460.rademacherLinear`,
  `Papers.arxiv_2506_21460.mgf_rademacherLinear_le`,
  `Papers.arxiv_2506_21460.measureReal_rademacherLinear_gt_sqrt_two_le`,
  `Papers.arxiv_2506_21460.measureReal_rademacherLinear_gt_two_le`:
  single linear-form Hoeffding exponential moment and Gaussian tail bounds.
- `Papers.arxiv_2506_21460.IsIndepSymmetricNoise`,
  `Papers.arxiv_2506_21460.one_sub_le_measureReal_of_compl_subset`,
  `Papers.arxiv_2506_21460.measurePreserving_signMul_map_of_isIndepSymmetricNoise`,
  `Papers.arxiv_2506_21460.measureReal_le_of_isIndepSymmetricNoise`,
  `Papers.arxiv_2506_21460.measureReal_prod_rademacher_le_of_isIndepSymmetricNoise`,
  `Papers.arxiv_2506_21460.isIndepSymmetricNoise_rademacherSign_mul`:
  the general independent symmetric noise assumption, coordinatewise sign-flip invariance of the
  noise law, Fubini randomization lifts from fixed-magnitude Rademacher tail bounds to arbitrary
  independent symmetric noise, and instantiation on scaled Rademacher vectors.

## Source correspondence

- `arXiv:2506.21460v2`, Section 3.1.1: independent symmetric observation
  noise assumption on $(w_1, \dots, w_n)$.
- `arXiv:2506.21460v2`, Section 5.1 and Section 5.2 (`\label{SecLemOptBound}`, Lemma 2,
  Equations (21a)--(21b)): conditioning on noise magnitudes via Rademacher sign randomization and
  single linear-form Hoeffding concentration.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_21460

/-! ### 1. Rademacher probability space, joint measure, and sign-multiplication symmetry -/

/-- A Rademacher sign configuration of length `n`, represented as a Boolean vector
`Fin n → Bool` mapped to `{-1, 1}` via `ProbabilityTheory.rademacherSign`. -/
abbrev RademacherVec (n : ℕ) := Fin n → Bool

/-- The uniform product Rademacher probability measure on `RademacherVec n`. -/
noncomputable def rademacherMeasure (n : ℕ) : Measure (RademacherVec n) :=
  ProbabilityTheory.rademacherPiMeasure (Fin n)

/-- Definitional unfolding of `rademacherMeasure`. -/
theorem rademacherMeasure_def (n : ℕ) :
    rademacherMeasure n = ProbabilityTheory.rademacherPiMeasure (Fin n) := rfl

private lemma rademacherMeasure_eq_pi (n : ℕ) :
    rademacherMeasure n = Measure.pi (fun _ : Fin n ↦ Measure.fairCoinBool) := by
  rw [rademacherMeasure_def, ProbabilityTheory.rademacherPiMeasure_def]

/-- `rademacherMeasure n` is a probability measure on `RademacherVec n`. -/
instance isProbabilityMeasure_rademacherMeasure (n : ℕ) :
    IsProbabilityMeasure (rademacherMeasure n) := by
  rw [rademacherMeasure_def]
  infer_instance

/-- The joint product probability measure on pairs `(ε_w, ε)` of independent Rademacher sign
vectors of length `n` (representing noise signs and wild bootstrap signs). -/
noncomputable def jointRademacherMeasure (n : ℕ) :
    Measure (RademacherVec n × RademacherVec n) :=
  (rademacherMeasure n).prod (rademacherMeasure n)

/-- Definitional unfolding of `jointRademacherMeasure`. -/
theorem jointRademacherMeasure_def (n : ℕ) :
    jointRademacherMeasure n = (rademacherMeasure n).prod (rademacherMeasure n) := rfl

/-- `jointRademacherMeasure n` is a probability measure on `RademacherVec n × RademacherVec n`. -/
instance isProbabilityMeasure_jointRademacherMeasure (n : ℕ) :
    IsProbabilityMeasure (jointRademacherMeasure n) := by
  rw [jointRademacherMeasure_def]
  infer_instance

private lemma measurableSet_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (s : Set Ω) : MeasurableSet s :=
  (Set.toFinite s).measurableSet

private lemma measureReal_eq_integral_indicator {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) (A : Set Ω) :
    μ.real A = ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  rw [integral_indicator_const (1 : ℝ) (measurableSet_of_finite A), smul_eq_mul, mul_one]

/-- Every real-valued function on the finite discrete space `RademacherVec n` is integrable with
respect to `rademacherMeasure n`. -/
theorem integrable_of_rademacherMeasure {n : ℕ} (f : RademacherVec n → ℝ) :
    Integrable f (rademacherMeasure n) :=
  Integrable.of_finite

/-- Every real-valued function on `RademacherVec n × RademacherVec n` is integrable with respect
to `jointRademacherMeasure n`. -/
theorem integrable_of_jointRademacherMeasure {n : ℕ}
    (f : RademacherVec n × RademacherVec n → ℝ) :
    Integrable f (jointRademacherMeasure n) :=
  Integrable.of_finite

private lemma fairCoinBool_singleton (b : Bool) :
    Measure.fairCoinBool ({b} : Set Bool) = (2⁻¹ : ℝ≥0∞) := by
  cases b <;> simp

/-- Every singleton sign configuration `{ε}` has uniform mass `2⁻ⁿ` under
`rademacherMeasure n`. -/
theorem rademacherMeasure_singleton {n : ℕ} (ε : RademacherVec n) :
    rademacherMeasure n {ε} = (2⁻¹ : ℝ≥0∞) ^ n := by
  rw [rademacherMeasure_eq_pi, Measure.pi_singleton]
  simp only [fairCoinBool_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Coordinatewise sign multiplication on `RademacherVec n`, implemented via Boolean equality
(`b₁ == b₂`) so that `rademacherSign` is multiplicative. -/
def rademacherMul {n : ℕ} (ε₁ ε₂ : RademacherVec n) : RademacherVec n :=
  fun i ↦ ε₁ i == ε₂ i

/-- Definitional unfolding of `rademacherMul`. -/
theorem rademacherMul_def {n : ℕ} (ε₁ ε₂ : RademacherVec n) :
    rademacherMul ε₁ ε₂ = fun i ↦ ε₁ i == ε₂ i := rfl

/-- Coordinate evaluation of `rademacherMul`. -/
@[simp, grind =]
theorem rademacherMul_apply {n : ℕ} (ε₁ ε₂ : RademacherVec n) (i : Fin n) :
    rademacherMul ε₁ ε₂ i = (ε₁ i == ε₂ i) := rfl

/-- `ProbabilityTheory.rademacherSign` converts Boolean equality `b₁ == b₂` into real
multiplication `rademacherSign b₁ * rademacherSign b₂`. -/
@[scoped simp]
theorem rademacherSign_beq (b₁ b₂ : Bool) :
    ProbabilityTheory.rademacherSign (b₁ == b₂) =
      ProbabilityTheory.rademacherSign b₁ * ProbabilityTheory.rademacherSign b₂ := by
  cases b₁ <;> cases b₂ <;> simp

private lemma setOf_lt_subset_setOf_le {α : Type*} {f g : α → ℝ} :
    {x | f x < g x} ⊆ {x | f x ≤ g x} :=
  fun x (h : f x < g x) ↦ (le_of_lt h : f x ≤ g x)

/-- Coordinatewise `rademacherSign` of `rademacherMul ε₁ ε₂` is the product of the individual
Rademacher signs. -/
@[grind =]
theorem rademacherSign_rademacherMul {n : ℕ} (ε₁ ε₂ : RademacherVec n) (i : Fin n) :
    ProbabilityTheory.rademacherSign (rademacherMul ε₁ ε₂ i) =
      ProbabilityTheory.rademacherSign (ε₁ i) * ProbabilityTheory.rademacherSign (ε₂ i) :=
  rademacherSign_beq (ε₁ i) (ε₂ i)

/-- Coordinatewise sign multiplication `rademacherMul` is commutative. -/
theorem rademacherMul_comm {n : ℕ} (ε₁ ε₂ : RademacherVec n) :
    rademacherMul ε₁ ε₂ = rademacherMul ε₂ ε₁ := by
  ext i
  simp only [rademacherMul_apply]
  cases ε₁ i <;> cases ε₂ i <;> rfl

/-- Left multiplication by `ε₁` on `RademacherVec n` is an involution. -/
@[simp, grind =]
theorem rademacherMul_self_left {n : ℕ} (ε₁ ε₂ : RademacherVec n) :
    rademacherMul ε₁ (rademacherMul ε₁ ε₂) = ε₂ := by
  ext i
  simp only [rademacherMul_apply]
  cases ε₁ i <;> cases ε₂ i <;> rfl

/-- Right multiplication by `ε₂` on `RademacherVec n` is an involution. -/
@[simp, grind =]
theorem rademacherMul_self_right {n : ℕ} (ε₁ ε₂ : RademacherVec n) :
    rademacherMul (rademacherMul ε₁ ε₂) ε₂ = ε₁ := by
  ext i
  simp only [rademacherMul_apply]
  cases ε₁ i <;> cases ε₂ i <;> rfl

/-- Multiplying a Rademacher sign configuration by itself yields the all-`true` configuration. -/
@[simp, grind =]
theorem rademacherMul_self {n : ℕ} (ε : RademacherVec n) :
    rademacherMul ε ε = fun _ ↦ true := by
  ext i
  simp only [rademacherMul_apply]
  cases ε i <;> rfl

private lemma measurePreserving_equiv_rademacherMeasure {n : ℕ}
    (e : RademacherVec n ≃ RademacherVec n) :
    MeasurePreserving e (rademacherMeasure n) (rademacherMeasure n) := by
  refine ⟨measurable_of_finite _, Measure.ext_iff_singleton.mpr fun ε ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton ε)]
  have hpre : e ⁻¹' {ε} = {e.symm ε} := by
    ext x
    simp [Equiv.eq_symm_apply]
  rw [hpre, rademacherMeasure_singleton, rademacherMeasure_singleton]

/-- Left multiplication `rademacherMul ε₁` preserves `rademacherMeasure n`. -/
theorem measurePreserving_rademacherMul_left {n : ℕ} (ε₁ : RademacherVec n) :
    MeasurePreserving (rademacherMul ε₁) (rademacherMeasure n) (rademacherMeasure n) :=
  measurePreserving_equiv_rademacherMeasure
    { toFun := rademacherMul ε₁
      invFun := rademacherMul ε₁
      left_inv := rademacherMul_self_left ε₁
      right_inv := rademacherMul_self_left ε₁ }

/-- Right multiplication `fun ε₁ ↦ rademacherMul ε₁ ε₂` preserves `rademacherMeasure n`. -/
theorem measurePreserving_rademacherMul_right {n : ℕ} (ε₂ : RademacherVec n) :
    MeasurePreserving (fun ε₁ ↦ rademacherMul ε₁ ε₂)
      (rademacherMeasure n) (rademacherMeasure n) :=
  measurePreserving_equiv_rademacherMeasure
    { toFun := fun ε₁ ↦ rademacherMul ε₁ ε₂
      invFun := fun ε₁ ↦ rademacherMul ε₁ ε₂
      left_inv := fun ε₁ ↦ rademacherMul_self_right ε₁ ε₂
      right_inv := fun ε₁ ↦ rademacherMul_self_right ε₁ ε₂ }

/-- Invariance of integrals under left sign multiplication `rademacherMul ε₁`. -/
theorem integral_rademacherMul_left {n : ℕ} (ε₁ : RademacherVec n)
    (F : RademacherVec n → ℝ) :
    ∫ ε, F (rademacherMul ε₁ ε) ∂(rademacherMeasure n) =
      ∫ ε, F ε ∂(rademacherMeasure n) := by
  have hmp := measurePreserving_rademacherMul_left ε₁
  calc
    ∫ ε, F (rademacherMul ε₁ ε) ∂(rademacherMeasure n)
        = ∫ ε, F ε ∂((rademacherMeasure n).map (rademacherMul ε₁)) :=
          (integral_map hmp.measurable.aemeasurable
            (measurable_of_finite _).aestronglyMeasurable).symm
    _ = ∫ ε, F ε ∂(rademacherMeasure n) := by rw [hmp.map_eq]

/-- Invariance of integrals under right sign multiplication `fun ε ↦ rademacherMul ε ε₂`. -/
theorem integral_rademacherMul_right {n : ℕ} (ε₂ : RademacherVec n)
    (F : RademacherVec n → ℝ) :
    ∫ ε, F (rademacherMul ε ε₂) ∂(rademacherMeasure n) =
      ∫ ε, F ε ∂(rademacherMeasure n) := by
  have hmp := measurePreserving_rademacherMul_right ε₂
  calc
    ∫ ε, F (rademacherMul ε ε₂) ∂(rademacherMeasure n)
        = ∫ ε, F ε ∂((rademacherMeasure n).map (fun ε ↦ rademacherMul ε ε₂)) :=
          (integral_map hmp.measurable.aemeasurable
            (measurable_of_finite _).aestronglyMeasurable).symm
    _ = ∫ ε, F ε ∂(rademacherMeasure n) := by rw [hmp.map_eq]

/-- Invariance of real-valued probabilities under left sign multiplication `rademacherMul ε₁`. -/
theorem measureReal_rademacherMul_preimage_left {n : ℕ} (ε₁ : RademacherVec n)
    (s : Set (RademacherVec n)) :
    (rademacherMeasure n).real (rademacherMul ε₁ ⁻¹' s) =
      (rademacherMeasure n).real s := by
  simp only [measureReal_def, (measurePreserving_rademacherMul_left ε₁).measure_preimage
    (measurableSet_of_finite s).nullMeasurableSet]

/-- Invariance of real-valued probabilities under right sign multiplication
`fun ε ↦ rademacherMul ε ε₂`. -/
theorem measureReal_rademacherMul_preimage_right {n : ℕ} (ε₂ : RademacherVec n)
    (s : Set (RademacherVec n)) :
    (rademacherMeasure n).real ((fun ε ↦ rademacherMul ε ε₂) ⁻¹' s) =
      (rademacherMeasure n).real s := by
  simp only [measureReal_def, (measurePreserving_rademacherMul_right ε₂).measure_preimage
    (measurableSet_of_finite s).nullMeasurableSet]

/-! ### 2. Fubini decompositions and probability lifts on `jointRademacherMeasure` -/

/-- Fubini decomposition of `(jointRademacherMeasure n).real s` by conditioning on the first
sign vector `εw`. -/
theorem measureReal_jointRademacherMeasure_eq_integral_fst {n : ℕ}
    (s : Set (RademacherVec n × RademacherVec n)) :
    (jointRademacherMeasure n).real s =
      ∫ εw, (rademacherMeasure n).real {ε | (εw, ε) ∈ s} ∂(rademacherMeasure n) := by
  rw [measureReal_eq_integral_indicator (jointRademacherMeasure n) s,
    jointRademacherMeasure_def,
    integral_prod (s.indicator (fun _ ↦ (1 : ℝ))) Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun εw ↦ ?_)
  dsimp only
  rw [measureReal_eq_integral_indicator (rademacherMeasure n) {ε | (εw, ε) ∈ s}]
  refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
  by_cases h : (εw, ε) ∈ s <;> simp [h]

/-- Fubini decomposition of `(jointRademacherMeasure n).real s` by conditioning on the second
sign vector `ε`. -/
theorem measureReal_jointRademacherMeasure_eq_integral_snd {n : ℕ}
    (s : Set (RademacherVec n × RademacherVec n)) :
    (jointRademacherMeasure n).real s =
      ∫ ε, (rademacherMeasure n).real {εw | (εw, ε) ∈ s} ∂(rademacherMeasure n) := by
  rw [measureReal_jointRademacherMeasure_eq_integral_fst]
  simp_rw [measureReal_eq_integral_indicator (rademacherMeasure n)]
  rw [integral_integral_swap (f := fun εw ε ↦
    {ε' | (εw, ε') ∈ s}.indicator (fun _ ↦ (1 : ℝ)) ε) Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun ε ↦
    integral_congr_ae (ae_of_all _ fun εw ↦ ?_))
  by_cases h : (εw, ε) ∈ s <;> simp [h]

/-- Marginal probability of an event depending only on the first factor `ω.1`. -/
@[simp]
theorem measureReal_jointRademacherMeasure_fst {n : ℕ} (s : Set (RademacherVec n)) :
    (jointRademacherMeasure n).real {ω | ω.1 ∈ s} = (rademacherMeasure n).real s := by
  rw [measureReal_jointRademacherMeasure_eq_integral_snd]
  simp only [Set.mem_ofPred_eq, integral_const, probReal_univ, one_smul]
  rfl

/-- Marginal probability of an event depending only on the second factor `ω.2`. -/
@[simp]
theorem measureReal_jointRademacherMeasure_snd {n : ℕ} (s : Set (RademacherVec n)) :
    (jointRademacherMeasure n).real {ω | ω.2 ∈ s} = (rademacherMeasure n).real s := by
  rw [measureReal_jointRademacherMeasure_eq_integral_fst]
  simp only [Set.mem_ofPred_eq, integral_const, probReal_univ, one_smul]
  rfl

/-- Under `jointRademacherMeasure n`, the product sign vector `rademacherMul ω.1 ω.2` has the
exact same distribution as a single Rademacher vector under `rademacherMeasure n`. -/
@[simp]
theorem measureReal_jointRademacherMeasure_rademacherMul {n : ℕ}
    (s : Set (RademacherVec n)) :
    (jointRademacherMeasure n).real {ω | rademacherMul ω.1 ω.2 ∈ s} =
      (rademacherMeasure n).real s := by
  rw [measureReal_jointRademacherMeasure_eq_integral_fst]
  have hslice : ∀ εw : RademacherVec n,
      (rademacherMeasure n).real {ε | rademacherMul εw ε ∈ s} =
        (rademacherMeasure n).real s := fun εw ↦
    measureReal_rademacherMul_preimage_left εw s
  simp_rw [Set.mem_ofPred_eq, hslice, integral_const, probReal_univ, one_smul]

/-- Pointwise conditional upper bounds over `ε` for each `εw` lift to
`jointRademacherMeasure n`. -/
theorem measureReal_jointRademacherMeasure_le_of_forall_fst {n : ℕ}
    {P : RademacherVec n → RademacherVec n → Prop} {p : ℝ}
    (h : ∀ εw : RademacherVec n, (rademacherMeasure n).real {ε | P εw ε} ≤ p) :
    (jointRademacherMeasure n).real {ω | P ω.1 ω.2} ≤ p := by
  rw [measureReal_jointRademacherMeasure_eq_integral_fst]
  have hint : Integrable (fun εw ↦ (rademacherMeasure n).real {ε | P εw ε})
      (rademacherMeasure n) := Integrable.of_finite
  simpa using integral_mono hint (integrable_const p) h

/-- Pointwise conditional lower bounds over `ε` for each `εw` lift to
`jointRademacherMeasure n`. -/
theorem measureReal_jointRademacherMeasure_ge_of_forall_fst {n : ℕ}
    {P : RademacherVec n → RademacherVec n → Prop} {p : ℝ}
    (h : ∀ εw : RademacherVec n, p ≤ (rademacherMeasure n).real {ε | P εw ε}) :
    p ≤ (jointRademacherMeasure n).real {ω | P ω.1 ω.2} := by
  rw [measureReal_jointRademacherMeasure_eq_integral_fst]
  have hint : Integrable (fun εw ↦ (rademacherMeasure n).real {ε | P εw ε})
      (rademacherMeasure n) := Integrable.of_finite
  simpa using integral_mono (integrable_const p) hint h

/-- Pointwise conditional upper bounds over `εw` for each `ε` lift to
`jointRademacherMeasure n`. -/
theorem measureReal_jointRademacherMeasure_le_of_forall_snd {n : ℕ}
    {P : RademacherVec n → RademacherVec n → Prop} {p : ℝ}
    (h : ∀ ε : RademacherVec n, (rademacherMeasure n).real {εw | P εw ε} ≤ p) :
    (jointRademacherMeasure n).real {ω | P ω.1 ω.2} ≤ p := by
  rw [measureReal_jointRademacherMeasure_eq_integral_snd]
  have hint : Integrable (fun ε ↦ (rademacherMeasure n).real {εw | P εw ε})
      (rademacherMeasure n) := Integrable.of_finite
  simpa using integral_mono hint (integrable_const p) h

/-- Pointwise conditional lower bounds over `εw` for each `ε` lift to
`jointRademacherMeasure n`. -/
theorem measureReal_jointRademacherMeasure_ge_of_forall_snd {n : ℕ}
    {P : RademacherVec n → RademacherVec n → Prop} {p : ℝ}
    (h : ∀ ε : RademacherVec n, p ≤ (rademacherMeasure n).real {εw | P εw ε}) :
    p ≤ (jointRademacherMeasure n).real {ω | P ω.1 ω.2} := by
  rw [measureReal_jointRademacherMeasure_eq_integral_snd]
  have hint : Integrable (fun ε ↦ (rademacherMeasure n).real {εw | P εw ε})
      (rademacherMeasure n) := Integrable.of_finite
  simpa using integral_mono (integrable_const p) hint h

/-- Complement probability equivalence on any probability space. -/
theorem measureReal_compl_le_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) {p : ℝ} :
    μ.real sᶜ ≤ p ↔ 1 - p ≤ μ.real s := by
  rw [measureReal_compl hs, probReal_univ]
  constructor <;> intro h <;> linarith

/-- Union-bound lower estimate for the intersection of two events on a probability space. -/
theorem measureReal_inter_ge_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s₁ s₂ : Set Ω} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    {p₁ p₂ : ℝ} (h₁ : μ.real s₁ᶜ ≤ p₁) (h₂ : μ.real s₂ᶜ ≤ p₂) :
    1 - (p₁ + p₂) ≤ μ.real (s₁ ∩ s₂) := by
  refine (measureReal_compl_le_iff (μ := μ) (hs₁.inter hs₂)).mp ?_
  rw [Set.compl_inter]
  exact (measureReal_union_le s₁ᶜ s₂ᶜ).trans (add_le_add h₁ h₂)

/-! ### 3. Single linear-form Hoeffding MGF and Gaussian tail bounds -/

/-- The Rademacher linear form `∑ i, rademacherSign (ε i) * v i` associated with a coefficient
vector `v : Fin n → ℝ`. -/
def rademacherLinear {n : ℕ} (v : Fin n → ℝ) (ε : RademacherVec n) : ℝ :=
  ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v i

/-- Definitional unfolding of `rademacherLinear`. -/
theorem rademacherLinear_def {n : ℕ} (v : Fin n → ℝ) (ε : RademacherVec n) :
    rademacherLinear v ε = ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v i := rfl

private lemma integral_fairCoinBool (f : Bool → ℝ) :
    ∫ b, f b ∂Measure.fairCoinBool = (f true + f false) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.fairCoinBool_def, measureReal_def]
  ring

private lemma integral_rademacherSign_fairCoinBool :
    ∫ b, ProbabilityTheory.rademacherSign b ∂Measure.fairCoinBool = 0 := by
  rw [integral_fairCoinBool]
  norm_num

/-- Every Rademacher linear form has mean zero under `rademacherMeasure n`. -/
@[simp]
theorem integral_rademacherLinear {n : ℕ} (v : Fin n → ℝ) :
    ∫ ε, rademacherLinear v ε ∂(rademacherMeasure n) = 0 := by
  simp_rw [rademacherLinear_def]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_mul_const]
  have hmp : MeasurePreserving (Function.eval i) (rademacherMeasure n) Measure.fairCoinBool := by
    rw [rademacherMeasure_eq_pi]
    exact measurePreserving_eval (fun _ : Fin n ↦ Measure.fairCoinBool) i
  have heval : ∫ ε : RademacherVec n, ProbabilityTheory.rademacherSign (ε i)
      ∂(rademacherMeasure n) =
      ∫ b : Bool, ProbabilityTheory.rademacherSign b ∂Measure.fairCoinBool := by
    calc
      ∫ ε : RademacherVec n, ProbabilityTheory.rademacherSign (ε i) ∂(rademacherMeasure n)
          = ∫ b : Bool, ProbabilityTheory.rademacherSign b
              ∂((rademacherMeasure n).map (Function.eval i)) :=
            (integral_map hmp.measurable.aemeasurable
              (measurable_of_finite _).aestronglyMeasurable).symm
      _ = ∫ b : Bool, ProbabilityTheory.rademacherSign b ∂Measure.fairCoinBool := by
            rw [hmp.map_eq]
  rw [heval, integral_rademacherSign_fairCoinBool, zero_mul]

/-- Sub-Gaussian exponential bound `(exp a + exp (-a)) / 2 ≤ exp (a ^ 2 / 2)` for all `a : ℝ`. -/
theorem half_exp_add_exp_neg_le (a : ℝ) :
    (Real.exp a + Real.exp (-a)) / 2 ≤ Real.exp (a ^ 2 / 2) := by
  have hsubG := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := Measure.fairCoinBool) (X := ProbabilityTheory.rademacherSign) (a := -1) (b := 1)
    (measurable_of_finite _).aemeasurable
    (ae_of_all _ fun b ↦ by cases b <;> simp)
    integral_rademacherSign_fairCoinBool
  have hmgf := hsubG.mgf_le a
  rw [mgf, integral_fairCoinBool] at hmgf
  simp only [ProbabilityTheory.rademacherSign_true, mul_one,
    ProbabilityTheory.rademacherSign_false, mul_neg_one] at hmgf
  refine hmgf.trans_eq ?_
  congr 1
  push_cast
  have hnorm : ‖(1 : ℝ) - -1‖ = 2 := by norm_num
  rw [hnorm]
  ring

/-- Hyperbolic cosine sub-Gaussian bound `cosh a ≤ exp (a ^ 2 / 2)` for all `a : ℝ`. -/
theorem cosh_le_exp_half_sq (a : ℝ) :
    Real.cosh a ≤ Real.exp (a ^ 2 / 2) := by
  rw [Real.cosh_eq]
  exact half_exp_add_exp_neg_le a

private lemma measurePreserving_prod_rademacherMeasure (n : ℕ) :
    MeasurePreserving
      (MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm)
      ((rademacherMeasure n).prod Measure.fairCoinBool)
      (rademacherMeasure (n + 1)) := by
  rw [rademacherMeasure_eq_pi n, rademacherMeasure_eq_pi (n + 1)]
  exact (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ Measure.fairCoinBool) 0).symm.comp Measure.measurePreserving_swap

/-- Exact Hoeffding MGF bound for a Rademacher linear form:
`∫ ε, exp (lam * rademacherLinear v ε) ≤ exp (lam ^ 2 * (∑ i, (v i) ^ 2) / 2)`. -/
theorem mgf_rademacherLinear_le {n : ℕ} (v : Fin n → ℝ) (lam : ℝ) :
    ∫ ε, Real.exp (lam * rademacherLinear v ε) ∂(rademacherMeasure n) ≤
      Real.exp (lam ^ 2 * (∑ i : Fin n, (v i) ^ 2) / 2) := by
  induction n with
  | zero =>
    simp [rademacherLinear]
  | succ n ih =>
    let P' := rademacherMeasure n
    let μ₀ := Measure.fairCoinBool
    let e : RademacherVec n × Bool ≃ᵐ RademacherVec (n + 1) :=
      MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0).symm
    have hmp : MeasurePreserving e (P'.prod μ₀) (rademacherMeasure (n + 1)) :=
      measurePreserving_prod_rademacherMeasure n
    let v' : Fin n → ℝ := fun k ↦ v k.succ
    have hlin : ∀ (x' : RademacherVec n) (b : Bool),
        rademacherLinear v (e (x', b)) =
          ProbabilityTheory.rademacherSign b * v 0 + rademacherLinear v' x' := fun x' b ↦ by
      rw [rademacherLinear_def, rademacherLinear_def, Fin.sum_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm, v']
    rw [← hmp.integral_comp' (fun ε ↦ Real.exp (lam * rademacherLinear v ε)),
      integral_prod _ Integrable.of_finite]
    have hinner : ∀ x' : RademacherVec n,
        ∫ b, Real.exp (lam * rademacherLinear v (e (x', b))) ∂μ₀ ≤
          Real.exp ((lam * v 0) ^ 2 / 2) * Real.exp (lam * rademacherLinear v' x') := fun x' ↦ by
      have hfactor : (fun b : Bool ↦ Real.exp (lam * rademacherLinear v (e (x', b)))) =
          fun b : Bool ↦ Real.exp (ProbabilityTheory.rademacherSign b * (lam * v 0)) *
            Real.exp (lam * rademacherLinear v' x') := by
        ext b
        rw [hlin x' b, ← Real.exp_add]
        congr 1
        ring
      rw [hfactor, integral_mul_const]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      rw [integral_fairCoinBool]
      simpa using half_exp_add_exp_neg_le (lam * v 0)
    calc
      ∫ x', ∫ b, Real.exp (lam * rademacherLinear v (e (x', b))) ∂μ₀ ∂P'
          ≤ ∫ x', Real.exp ((lam * v 0) ^ 2 / 2) *
              Real.exp (lam * rademacherLinear v' x') ∂P' :=
            integral_mono Integrable.of_finite Integrable.of_finite hinner
      _ = Real.exp ((lam * v 0) ^ 2 / 2) *
            ∫ x', Real.exp (lam * rademacherLinear v' x') ∂P' :=
          integral_const_mul _ _
      _ ≤ Real.exp ((lam * v 0) ^ 2 / 2) *
            Real.exp (lam ^ 2 * (∑ k : Fin n, (v' k) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (ih v') (Real.exp_nonneg _)
      _ = Real.exp (lam ^ 2 * (∑ i : Fin (n + 1), (v i) ^ 2) / 2) := by
          rw [← Real.exp_add, Fin.sum_univ_succ]
          congr 1
          dsimp [v']
          ring

/-- Hoeffding MGF bound for a Rademacher linear form with $\ell_2$-norm bounded by `L`:
`∫ ε, exp (lam * rademacherLinear v ε) ≤ exp (lam ^ 2 * L ^ 2 / 2)`. -/
theorem mgf_rademacherLinear_le_of_sum_sq_le {n : ℕ} {v : Fin n → ℝ} {L : ℝ}
    (hL : ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (lam : ℝ) :
    ∫ ε, Real.exp (lam * rademacherLinear v ε) ∂(rademacherMeasure n) ≤
      Real.exp (lam ^ 2 * L ^ 2 / 2) := by
  refine (mgf_rademacherLinear_le v lam).trans (Real.exp_le_exp.mpr ?_)
  have hmul := mul_le_mul_of_nonneg_left hL (sq_nonneg lam)
  linarith

private lemma rademacherLinear_eq_zero_of_sum_sq_le_zero {n : ℕ} {v : Fin n → ℝ}
    (h0 : ∑ i : Fin n, (v i) ^ 2 ≤ 0) (ε : RademacherVec n) :
    rademacherLinear v ε = 0 := by
  have hv0 : ∀ i : Fin n, v i = 0 := fun i ↦ by
    have hi : (v i) ^ 2 ≤ ∑ k : Fin n, (v k) ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (hi.trans h0) (sq_nonneg _))
  simp [rademacherLinear, hv0]

/-- Sharp Gaussian tail bound (non-strict threshold) at scale `√2 * L * t` for a Rademacher
linear form with `0 < L` and `∑ i, (v i) ^ 2 ≤ L ^ 2`. -/
theorem measureReal_rademacherLinear_ge_sqrt_two_le {n : ℕ} {v : Fin n → ℝ} {L t : ℝ}
    (hL_pos : 0 < L) (hL : ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (ht : 0 ≤ t) :
    (rademacherMeasure n).real {ε | Real.sqrt 2 * L * t ≤ rademacherLinear v ε} ≤
      Real.exp (-(t ^ 2)) := by
  set lam : ℝ := Real.sqrt 2 * t / L
  have hlam : 0 ≤ lam := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht) hL_pos.le
  calc
    (rademacherMeasure n).real {ε | Real.sqrt 2 * L * t ≤ rademacherLinear v ε}
        ≤ Real.exp (-lam * (Real.sqrt 2 * L * t)) *
            mgf (rademacherLinear v) (rademacherMeasure n) lam :=
          measure_ge_le_exp_mul_mgf (Real.sqrt 2 * L * t) hlam Integrable.of_finite
    _ ≤ Real.exp (-lam * (Real.sqrt 2 * L * t)) * Real.exp (lam ^ 2 * L ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (mgf_rademacherLinear_le_of_sum_sq_le hL lam)
            (Real.exp_nonneg _)
    _ = Real.exp (-(t ^ 2)) := by
          rw [← Real.exp_add]
          congr 1
          have h1 : -lam * (Real.sqrt 2 * L * t) = -(2 * t ^ 2) := by
            dsimp [lam]
            calc
              -(Real.sqrt 2 * t / L) * (Real.sqrt 2 * L * t)
                  = -((Real.sqrt 2 ^ 2) * t ^ 2 * (L / L)) := by ring
              _ = -(2 * t ^ 2) := by
                  rw [Real.sq_sqrt (by norm_num), div_self hL_pos.ne']
                  ring
          have h2 : lam ^ 2 * L ^ 2 / 2 = t ^ 2 := by
            dsimp [lam]
            rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num),
              div_mul_cancel₀ _ (pow_ne_zero 2 hL_pos.ne')]
            ring
          linarith

/-- Sharp Gaussian tail bound (strict threshold) at scale `√2 * L * t` for a Rademacher linear
form, valid for all `0 ≤ L` (including `L = 0`) and `0 ≤ t`. -/
theorem measureReal_rademacherLinear_gt_sqrt_two_le {n : ℕ} {v : Fin n → ℝ} {L t : ℝ}
    (hL_nonneg : 0 ≤ L) (hL : ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (ht : 0 ≤ t) :
    (rademacherMeasure n).real {ε | Real.sqrt 2 * L * t < rademacherLinear v ε} ≤
      Real.exp (-(t ^ 2)) := by
  rcases hL_nonneg.eq_or_lt with rfl | hL_pos
  · have hzero : ∀ ε, rademacherLinear v ε = 0 :=
      rademacherLinear_eq_zero_of_sum_sq_le_zero (by simpa using hL)
    have hempty : {ε : RademacherVec n | Real.sqrt 2 * 0 * t < rademacherLinear v ε} = ∅ := by
      ext ε
      simp [hzero ε]
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  · exact (measureReal_mono setOf_lt_subset_setOf_le).trans
      (measureReal_rademacherLinear_ge_sqrt_two_le hL_pos hL ht)

/-- Gaussian tail bound (non-strict threshold) at scale `2 * L * t` for a Rademacher linear form
with `0 < L` and `∑ i, (v i) ^ 2 ≤ L ^ 2`, giving `exp (-2 * t ^ 2)`. -/
theorem measureReal_rademacherLinear_ge_two_le {n : ℕ} {v : Fin n → ℝ} {L t : ℝ}
    (hL_pos : 0 < L) (hL : ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (ht : 0 ≤ t) :
    (rademacherMeasure n).real {ε | 2 * L * t ≤ rademacherLinear v ε} ≤
      Real.exp (-2 * t ^ 2) := by
  set lam : ℝ := 2 * t / L
  have hlam : 0 ≤ lam := div_nonneg (mul_nonneg zero_le_two ht) hL_pos.le
  calc
    (rademacherMeasure n).real {ε | 2 * L * t ≤ rademacherLinear v ε}
        ≤ Real.exp (-lam * (2 * L * t)) *
            mgf (rademacherLinear v) (rademacherMeasure n) lam :=
          measure_ge_le_exp_mul_mgf (2 * L * t) hlam Integrable.of_finite
    _ ≤ Real.exp (-lam * (2 * L * t)) * Real.exp (lam ^ 2 * L ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (mgf_rademacherLinear_le_of_sum_sq_le hL lam)
            (Real.exp_nonneg _)
    _ = Real.exp (-2 * t ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [lam]
          field_simp [hL_pos.ne']
          ring

/-- Gaussian tail bound (strict threshold) at scale `2 * L * t` for a Rademacher linear form,
valid for all `0 ≤ L` (including `L = 0`) and `0 ≤ t`. -/
theorem measureReal_rademacherLinear_gt_two_le {n : ℕ} {v : Fin n → ℝ} {L t : ℝ}
    (hL_nonneg : 0 ≤ L) (hL : ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (ht : 0 ≤ t) :
    (rademacherMeasure n).real {ε | 2 * L * t < rademacherLinear v ε} ≤
      Real.exp (-(t ^ 2)) := by
  rcases hL_nonneg.eq_or_lt with rfl | hL_pos
  · have hzero : ∀ ε, rademacherLinear v ε = 0 :=
      rademacherLinear_eq_zero_of_sum_sq_le_zero (by simpa using hL)
    have hempty : {ε : RademacherVec n | 2 * 0 * t < rademacherLinear v ε} = ∅ := by
      ext ε
      simp [hzero ε]
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  · refine ((measureReal_mono setOf_lt_subset_setOf_le).trans
      (measureReal_rademacherLinear_ge_two_le hL_pos hL ht)).trans ?_
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])

/-- High-probability lower bound `1 - exp (-t ^ 2)` for `rademacherLinear v ε ≤ 2 * L * t`, valid
for all `0 ≤ L` and `0 ≤ t`. -/
theorem measureReal_rademacherLinear_le_two_ge {n : ℕ} {v : Fin n → ℝ} {L t : ℝ}
    (hL_nonneg : 0 ≤ L) (hL : ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2) (ht : 0 ≤ t) :
    1 - Real.exp (-(t ^ 2)) ≤
      (rademacherMeasure n).real {ε | rademacherLinear v ε ≤ 2 * L * t} := by
  refine (measureReal_compl_le_iff (μ := rademacherMeasure n) (measurableSet_of_finite _)).mp ?_
  have hcompl : {ε : RademacherVec n | rademacherLinear v ε ≤ 2 * L * t}ᶜ =
      {ε : RademacherVec n | 2 * L * t < rademacherLinear v ε} := by
    ext ε
    simp
  rw [hcompl]
  exact measureReal_rademacherLinear_gt_two_le hL_nonneg hL ht

/-! ### 4. General independent symmetric noise model and sign-randomization lifts

This section formalizes the general independent symmetric noise assumption
(`arXiv:2506.21460v2`) and the conditional sign-randomization principle lifting fixed-magnitude
Rademacher tail bounds to arbitrary independent
symmetric observation noise. -/

/-- Independent symmetric noise condition on an observation noise vector `w : Ω → Fin n → ℝ`:
the coordinates `ω ↦ w ω i` are measurable, mutually independent under `μ`, and each coordinate
marginal `μ.map (fun ω ↦ w ω i)` is invariant under negation (symmetric around zero). -/
def IsIndepSymmetricNoise {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (w : Ω → Fin n → ℝ) : Prop :=
  (∀ i : Fin n, Measurable (fun ω ↦ w ω i)) ∧
    ProbabilityTheory.iIndepFun (fun i ω ↦ w ω i) μ ∧
    ∀ i : Fin n, (μ.map (fun ω ↦ w ω i)).IsNegInvariant

/-- Unapplied definitional unfolding of `IsIndepSymmetricNoise`. -/
theorem isIndepSymmetricNoise_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ} :
    IsIndepSymmetricNoise μ (n := n) =
      fun w : Ω → Fin n → ℝ ↦
        (∀ i : Fin n, Measurable (fun ω ↦ w ω i)) ∧
          ProbabilityTheory.iIndepFun (fun i ω ↦ w ω i) μ ∧
          ∀ i : Fin n, (μ.map (fun ω ↦ w ω i)).IsNegInvariant := rfl

/-- Characterization of `IsIndepSymmetricNoise μ w`. -/
@[simp, grind =]
theorem isIndepSymmetricNoise_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {w : Ω → Fin n → ℝ} :
    IsIndepSymmetricNoise μ w ↔
      (∀ i : Fin n, Measurable (fun ω ↦ w ω i)) ∧
        ProbabilityTheory.iIndepFun (fun i ω ↦ w ω i) μ ∧
        ∀ i : Fin n, (μ.map (fun ω ↦ w ω i)).IsNegInvariant := Iff.rfl

/-- An independent symmetric noise vector `w : Ω → Fin n → ℝ` is measurable into `Fin n → ℝ`. -/
theorem IsIndepSymmetricNoise.measurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w) : Measurable w :=
  measurable_pi_iff.mpr hw.1

/-- Lower bound `1 - p ≤ μ.real s` on any probability space whenever `sᶜ ⊆ B` and `μ.real B ≤ p`,
requiring no measurability assumption on `s` or `B`. -/
theorem one_sub_le_measureReal_of_compl_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s B : Set Ω} {p : ℝ} (hsub : sᶜ ⊆ B) (hB : μ.real B ≤ p) :
    1 - p ≤ μ.real s := by
  have huniv : (1 : ℝ) ≤ μ.real s + μ.real sᶜ := by
    calc
      (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ = μ.real (s ∪ sᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real s + μ.real sᶜ := measureReal_union_le s sᶜ
  have hcompl : μ.real sᶜ ≤ p := (measureReal_mono hsub).trans hB
  linarith

/-- Under `IsIndepSymmetricNoise μ w` on a probability space, every coordinatewise sign flip
`u ↦ fun i ↦ rademacherSign (σ i) * u i` preserves the pushforward noise law `μ.map w`. -/
theorem measurePreserving_signMul_map_of_isIndepSymmetricNoise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {w : Ω → Fin n → ℝ}
    (hw : IsIndepSymmetricNoise μ w) (σ : RademacherVec n) :
    MeasurePreserving
      (fun (u : Fin n → ℝ) (i : Fin n) ↦ ProbabilityTheory.rademacherSign (σ i) * u i)
      (μ.map w) (μ.map w) := by
  rcases hw with ⟨hw_meas, hw_indep, hw_sym⟩
  let ν : Fin n → Measure ℝ := fun i ↦ μ.map (fun ω ↦ w ω i)
  have hν_prob : ∀ i : Fin n, IsProbabilityMeasure (ν i) := fun _ ↦ inferInstance
  have hmap : μ.map w = Measure.pi ν :=
    hw_indep.map_fun_eq_pi_map (fun i ↦ (hw_meas i).aemeasurable)
  have hcoord : ∀ i : Fin n,
      MeasurePreserving (fun z : ℝ ↦ ProbabilityTheory.rademacherSign (σ i) * z) (ν i) (ν i) := by
    intro i
    have hneg : (ν i).IsNegInvariant := hw_sym i
    cases hσ : σ i
    · have hfn : (fun z : ℝ ↦ ProbabilityTheory.rademacherSign false * z) = Neg.neg := by
        ext z
        simp
      rw [hfn]
      exact Measure.measurePreserving_neg (ν i)
    · have hfn : (fun z : ℝ ↦ ProbabilityTheory.rademacherSign true * z) = id := by
        ext z
        simp
      rw [hfn]
      exact MeasurePreserving.id (ν i)
  rw [hmap]
  exact MeasureTheory.measurePreserving_pi ν ν hcoord

private lemma measurable_signMul_uncurry (n : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × RademacherVec n ↦
      fun i : Fin n ↦ ProbabilityTheory.rademacherSign (p.2 i) * p.1 i) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact ((measurable_of_finite (fun σ : RademacherVec n ↦
    ProbabilityTheory.rademacherSign (σ i))).comp measurable_snd).mul
    ((measurable_pi_apply i).comp measurable_fst)

/-- Conditional sign-randomization probability bound: if `w` satisfies `IsIndepSymmetricNoise μ w`
on a probability space and a measurable bad event `B : Set (Fin n → ℝ)` has Rademacher probability
at most `p` along every fixed amplitude vector `wMag`, then `μ.real {ω | w ω ∈ B} ≤ p`. -/
theorem measureReal_le_of_isIndepSymmetricNoise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {w : Ω → Fin n → ℝ}
    (hw : IsIndepSymmetricNoise μ w) {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) {p : ℝ}
    (hcond : ∀ wMag : Fin n → ℝ,
      (rademacherMeasure n).real
        {εw | (fun i ↦ ProbabilityTheory.rademacherSign (εw i) * wMag i) ∈ B} ≤ p) :
    μ.real {ω | w ω ∈ B} ≤ p := by
  let ν : Measure (Fin n → ℝ) := μ.map w
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  let signFlip : RademacherVec n → (Fin n → ℝ) → (Fin n → ℝ) :=
    fun σ u i ↦ ProbabilityTheory.rademacherSign (σ i) * u i
  have hpre : μ.real {ω | w ω ∈ B} = ν.real B := by
    simp only [ν, measureReal_def, Measure.map_apply hw.measurable hB]
    rfl
  rw [hpre]
  let E : Set ((Fin n → ℝ) × RademacherVec n) := {q | signFlip q.2 q.1 ∈ B}
  have hE : MeasurableSet E := hB.preimage (measurable_signMul_uncurry n)
  let f : (Fin n → ℝ) × RademacherVec n → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f (ν.prod (rademacherMeasure n)) :=
    (integrable_const (1 : ℝ)).indicator hE
  have hleft : ν.real B = ∫ q, f q ∂(ν.prod (rademacherMeasure n)) := by
    rw [integral_prod_symm f hf]
    have hslice : ∀ σ : RademacherVec n, ∫ u, f (u, σ) ∂ν = ν.real B := fun σ ↦ by
      have hmp := measurePreserving_signMul_map_of_isIndepSymmetricNoise hw σ
      have hf_slice : (fun u ↦ f (u, σ)) = (signFlip σ ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) := by
        ext u
        by_cases h : signFlip σ u ∈ B <;> simp [f, E, h]
      rw [hf_slice, integral_indicator_const (1 : ℝ) (hB.preimage hmp.measurable),
        smul_eq_mul, mul_one]
      simp only [ν, measureReal_def, hmp.measure_preimage hB.nullMeasurableSet]
    simp_rw [hslice, integral_const, probReal_univ, one_smul]
  have hright : ∫ q, f q ∂(ν.prod (rademacherMeasure n)) ≤ p := by
    rw [integral_prod f hf]
    have hslice : ∀ u : Fin n → ℝ, ∫ σ, f (u, σ) ∂(rademacherMeasure n) ≤ p := fun u ↦ by
      have hf_slice : (fun σ ↦ f (u, σ)) =
          {σ | signFlip σ u ∈ B}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext σ
        by_cases h : signFlip σ u ∈ B <;> simp [f, E, h]
      rw [hf_slice, ← measureReal_eq_integral_indicator (rademacherMeasure n)]
      exact hcond u
    calc
      ∫ u, ∫ σ, f (u, σ) ∂(rademacherMeasure n) ∂ν
          ≤ ∫ _, p ∂ν := integral_mono hf.integral_prod_left (integrable_const p) hslice
      _ = p := by simp [probReal_univ]
  exact hleft.trans_le hright

/-- Joint noise-and-wild Rademacher randomization bound: if `w` satisfies
`IsIndepSymmetricNoise μ w` on a probability space and a measurable event
`B : Set ((Fin n → ℝ) × RademacherVec n)` has `jointRademacherMeasure n`-probability at most `p`
along every fixed amplitude vector `wMag`, then
`(μ.prod (rademacherMeasure n)).real {ω | (w ω.1, ω.2) ∈ B} ≤ p`. -/
theorem measureReal_prod_rademacher_le_of_isIndepSymmetricNoise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {w : Ω → Fin n → ℝ}
    (hw : IsIndepSymmetricNoise μ w) {B : Set ((Fin n → ℝ) × RademacherVec n)}
    (hB : MeasurableSet B) {p : ℝ}
    (hcond : ∀ wMag : Fin n → ℝ,
      (jointRademacherMeasure n).real
        {ω | ((fun i ↦ ProbabilityTheory.rademacherSign (ω.1 i) * wMag i), ω.2) ∈ B} ≤ p) :
    (μ.prod (rademacherMeasure n)).real {ω | (w ω.1, ω.2) ∈ B} ≤ p := by
  let ν : Measure (Fin n → ℝ) := μ.map w
  let Q : Measure (RademacherVec n) := rademacherMeasure n
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  let signFlip : RademacherVec n → (Fin n → ℝ) → (Fin n → ℝ) :=
    fun σ u i ↦ ProbabilityTheory.rademacherSign (σ i) * u i
  have hmap_prod : (μ.prod Q).map (Prod.map w id) = ν.prod Q := by
    have h := (Measure.map_prod_map μ Q hw.measurable measurable_id).symm
    simpa [ν, Measure.map_id] using h
  have hpre : (μ.prod Q).real {ω | (w ω.1, ω.2) ∈ B} = (ν.prod Q).real B := by
    have hmeas_prod : Measurable (Prod.map w (id : RademacherVec n → RademacherVec n)) :=
      hw.measurable.prodMap measurable_id
    rw [← hmap_prod]
    simp only [measureReal_def, Measure.map_apply hmeas_prod hB]
    rfl
  rw [hpre]
  let E : Set ((Fin n → ℝ) × (RademacherVec n × RademacherVec n)) :=
    {r | (signFlip r.2.1 r.1, r.2.2) ∈ B}
  have hE : MeasurableSet E := by
    refine hB.preimage ?_
    have h1 : Measurable (fun r : (Fin n → ℝ) × (RademacherVec n × RademacherVec n) ↦
        signFlip r.2.1 r.1) :=
      (measurable_signMul_uncurry n).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact h1.prodMk (measurable_snd.comp measurable_snd)
  let f : (Fin n → ℝ) × (RademacherVec n × RademacherVec n) → ℝ :=
    E.indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f (ν.prod (jointRademacherMeasure n)) :=
    (integrable_const (1 : ℝ)).indicator hE
  have hleft : (ν.prod Q).real B = ∫ r, f r ∂(ν.prod (jointRademacherMeasure n)) := by
    rw [integral_prod_symm f hf]
    have hslice : ∀ ω : RademacherVec n × RademacherVec n,
        ∫ u, f (u, ω) ∂ν = ν.real {u | (u, ω.2) ∈ B} := fun ω ↦ by
      have hmp := measurePreserving_signMul_map_of_isIndepSymmetricNoise hw ω.1
      have hB_ω : MeasurableSet {u : Fin n → ℝ | (u, ω.2) ∈ B} :=
        hB.preimage (measurable_id.prodMk measurable_const)
      have hf_ω : (fun u ↦ f (u, ω)) =
          (signFlip ω.1 ⁻¹' {u : Fin n → ℝ | (u, ω.2) ∈ B}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext u
        by_cases h : (signFlip ω.1 u, ω.2) ∈ B <;> simp [f, E, h]
      rw [hf_ω, integral_indicator_const (1 : ℝ) (hB_ω.preimage hmp.measurable),
        smul_eq_mul, mul_one]
      simp only [ν, measureReal_def, hmp.measure_preimage hB_ω.nullMeasurableSet]
    simp_rw [hslice]
    rw [jointRademacherMeasure_def,
      integral_prod (fun ω : RademacherVec n × RademacherVec n ↦ ν.real {u | (u, ω.2) ∈ B})
        Integrable.of_finite]
    simp only [integral_const, probReal_univ, one_smul]
    let g : (Fin n → ℝ) × RademacherVec n → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
    have hg : Integrable g (ν.prod Q) := (integrable_const (1 : ℝ)).indicator hB
    have hB_int : (ν.prod Q).real B = ∫ q, g q ∂(ν.prod Q) := by
      rw [integral_indicator_const (1 : ℝ) hB, smul_eq_mul, mul_one]
    rw [hB_int, integral_prod_symm g hg]
    refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
    dsimp only
    have hB_ε : MeasurableSet {u : Fin n → ℝ | (u, ε) ∈ B} :=
      hB.preimage (measurable_id.prodMk measurable_const)
    have hg_ε : (fun u ↦ g (u, ε)) = {u | (u, ε) ∈ B}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext u
      by_cases h : (u, ε) ∈ B <;> simp [g, h]
    rw [hg_ε, integral_indicator_const (1 : ℝ) hB_ε, smul_eq_mul, mul_one]
  have hright : ∫ r, f r ∂(ν.prod (jointRademacherMeasure n)) ≤ p := by
    rw [integral_prod f hf]
    have hslice : ∀ u : Fin n → ℝ, ∫ ω, f (u, ω) ∂(jointRademacherMeasure n) ≤ p := fun u ↦ by
      have hf_u : (fun ω ↦ f (u, ω)) =
          {ω : RademacherVec n × RademacherVec n | (signFlip ω.1 u, ω.2) ∈ B}.indicator
            (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases h : (signFlip ω.1 u, ω.2) ∈ B <;> simp [f, E, h]
      rw [hf_u, ← measureReal_eq_integral_indicator (jointRademacherMeasure n)]
      exact hcond u
    calc
      ∫ u, ∫ ω, f (u, ω) ∂(jointRademacherMeasure n) ∂ν
          ≤ ∫ _, p ∂ν := integral_mono hf.integral_prod_left (integrable_const p) hslice
      _ = p := by simp [probReal_univ]
  exact hleft.trans_le hright

private lemma fairCoinBool_map_not :
    Measure.fairCoinBool.map Bool.not = Measure.fairCoinBool := by
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
  have hpre : Bool.not ⁻¹' ({b} : Set Bool) = {!b} := by
    ext x
    cases x <;> cases b <;> simp
  rw [hpre, fairCoinBool_singleton, fairCoinBool_singleton]

/-- Any coordinatewise scaled Rademacher vector `εw ↦ fun i ↦ rademacherSign (εw i) * wMag i`
satisfies `IsIndepSymmetricNoise` under `rademacherMeasure n`. -/
theorem isIndepSymmetricNoise_rademacherSign_mul {n : ℕ} (wMag : Fin n → ℝ) :
    IsIndepSymmetricNoise (rademacherMeasure n)
      (fun εw i ↦ ProbabilityTheory.rademacherSign (εw i) * wMag i) := by
  refine ⟨fun _ ↦ measurable_of_finite _, ?_, ?_⟩
  · rw [rademacherMeasure_eq_pi]
    exact ProbabilityTheory.iIndepFun_pi
      (X := fun (i : Fin n) (b : Bool) ↦ ProbabilityTheory.rademacherSign b * wMag i)
      (fun _ ↦ (measurable_of_finite _).aemeasurable)
  · intro i
    let g : Bool → ℝ := fun b ↦ ProbabilityTheory.rademacherSign b * wMag i
    have heval :
        MeasurePreserving (Function.eval i) (rademacherMeasure n) Measure.fairCoinBool := by
      rw [rademacherMeasure_eq_pi]
      exact measurePreserving_eval (fun _ : Fin n ↦ Measure.fairCoinBool) i
    have hmap_g :
        (rademacherMeasure n).map (fun εw ↦ g (εw i)) = Measure.fairCoinBool.map g := by
      have hcomp : (fun εw : RademacherVec n ↦ g (εw i)) = g ∘ Function.eval i := rfl
      rw [hcomp, ← Measure.map_map (measurable_of_finite _) heval.measurable, heval.map_eq]
    change ((rademacherMeasure n).map (fun εw ↦ g (εw i))).IsNegInvariant
    rw [hmap_g]
    refine ⟨?_⟩
    rw [Measure.neg_def, Measure.map_map measurable_neg (measurable_of_finite _)]
    have hneg_g : Neg.neg ∘ g = g ∘ Bool.not := by
      ext b
      cases b <;> simp [g]
    rw [hneg_g, ← Measure.map_map (measurable_of_finite _) (measurable_of_finite _),
      fairCoinBool_map_not]

end Papers.arxiv_2506_21460
