module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Narimatsu, Tomoki Yamagami, "A
   study of the Antlion Random Walk", arXiv:2503.12775v3, https://arxiv.org/abs/2503.12775v3, DOI:
   https://doi.org/10.1088/1742-5468/ae0560. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Antlion Random Walk: Core Definitions and Foundational API (`arXiv:2503.12775`)

Foundational definitions, algebraic path-sum identities, canonical product-space realization,
measurability and probability bounds, reachability, positive-side residence time, standardization,
and Cramér–von Mises distances for Akihiro Narimatsu and Tomoki Yamagami,
*A study of the Antlion Random Walk* (`00_paper_antlion.tex`).

## Main declarations

- **Path sums and support**:
  `ProbabilityTheory.arwPathSum`, `ProbabilityTheory.arwPathSum_def`,
  `ProbabilityTheory.arwPathSum_zero`, `ProbabilityTheory.arwPathSum_succ`,
  `ProbabilityTheory.arwPathSum_neg`, `ProbabilityTheory.arwPathSum_congr`,
  `ProbabilityTheory.arwPathSum_const_one`, `ProbabilityTheory.arwPathSum_abs_le_geom`,
  `ProbabilityTheory.arwSignSum`, `ProbabilityTheory.arwSignSum_def`,
  `ProbabilityTheory.arwPathSum_eq_arwSignSum`, `ProbabilityTheory.arwSignSum_zero`,
  `ProbabilityTheory.arwSignSum_neg`, `ProbabilityTheory.arwSignSum_abs_le_geom`,
  `ProbabilityTheory.arwSupport`, `ProbabilityTheory.arwSupport_def`,
  `ProbabilityTheory.mem_arwSupport_iff`, `ProbabilityTheory.arwSupport_zero`,
  `ProbabilityTheory.arwSupport_finite`, `ProbabilityTheory.arwSupport_nonempty`,
  `ProbabilityTheory.arwSupport_subset_Icc`.
- **Antlion Random Walk predicate and probability API**:
  `ProbabilityTheory.IsAntlionRandomWalk`, `ProbabilityTheory.isAntlionRandomWalk_iff`,
  `ProbabilityTheory.IsAntlionRandomWalk.isProbabilityMeasure`,
  `ProbabilityTheory.IsAntlionRandomWalk.aemeasurable_step`,
  `ProbabilityTheory.IsAntlionRandomWalk.aemeasurable_walk`,
  `ProbabilityTheory.IsAntlionRandomWalk.ae_step_mem`,
  `ProbabilityTheory.IsAntlionRandomWalk.ae_forall_steps_mem`,
  `ProbabilityTheory.IsAntlionRandomWalk.eq_arwPathSum`,
  `ProbabilityTheory.IsAntlionRandomWalk.step_prob_neg_one`,
  `ProbabilityTheory.IsAntlionRandomWalk.step_prob_pos_one`,
  `ProbabilityTheory.IsAntlionRandomWalk.prob_steps_prefix_eq`,
  `ProbabilityTheory.IsAntlionRandomWalk.prob_steps_prefix_eq_of_mem`,
  `ProbabilityTheory.IsAntlionRandomWalk.prob_steps_prefix_eq_half`,
  `ProbabilityTheory.IsAntlionRandomWalk.prob_steps_prefix_pos`,
  `ProbabilityTheory.IsAntlionRandomWalk.prob_steps_prefix_subtype_eq`,
  `ProbabilityTheory.IsAntlionRandomWalk.prob_steps_prefix_subtype_pos`,
  `ProbabilityTheory.IsAntlionRandomWalk.ae_abs_walk_le`,
  `ProbabilityTheory.IsAntlionRandomWalk.ae_walk_mem_arwSupport`,
  `ProbabilityTheory.IsAntlionRandomWalk.prob_walk_le_eq_one_of_ae`,
  `ProbabilityTheory.IsAntlionRandomWalk.prob_le_walk_eq_one_of_ae`.
- **Canonical product-space realization and non-vacuity**:
  `ProbabilityTheory.arwSeqMeasure`, `ProbabilityTheory.arwSeqMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureArwSeqMeasure`,
  `ProbabilityTheory.arwSeqMeasure_map_eval`,
  `ProbabilityTheory.canonArwStep`, `ProbabilityTheory.canonArwStep_def`,
  `ProbabilityTheory.canonArwStep_apply`, `ProbabilityTheory.canonArwWalk`,
  `ProbabilityTheory.canonArwWalk_def`, `ProbabilityTheory.canonArwWalk_zero`,
  `ProbabilityTheory.canonArwWalk_succ`, `ProbabilityTheory.isAntlionRandomWalk_canonArwWalk`,
  `ProbabilityTheory.exists_antlionRandomWalk`,
  `ProbabilityTheory.exists_not_isAntlionRandomWalk`.
- **Reachability and bounds**:
  `ProbabilityTheory.IsArwReachable`, `ProbabilityTheory.isArwReachable_iff`,
  `ProbabilityTheory.IsArwUpperBound`, `ProbabilityTheory.isArwUpperBound_iff`,
  `ProbabilityTheory.IsArwLowerBound`, `ProbabilityTheory.isArwLowerBound_iff`.
- **Positive-side residence time and standardized process**:
  `ProbabilityTheory.arwPosResidenceTime`, `ProbabilityTheory.arwPosResidenceTime_def`,
  `ProbabilityTheory.arwPosResidenceTime_zero`, `ProbabilityTheory.arwPosResidenceTime_succ`,
  `ProbabilityTheory.arwPosResidenceTime_eq_sum`, `ProbabilityTheory.arwPosResidenceTime_le`,
  `ProbabilityTheory.arwPosResidenceTime_congr`,
  `ProbabilityTheory.aemeasurable_arwPosResidenceTime`,
  `ProbabilityTheory.IsAntlionRandomWalk.aemeasurable_arwPosResidenceTime`,
  `ProbabilityTheory.arwStandardized`, `ProbabilityTheory.arwStandardized_def`,
  `ProbabilityTheory.arwStandardized_apply`, `ProbabilityTheory.arwStandardized_zero`,
  `ProbabilityTheory.aemeasurable_arwStandardized`,
  `ProbabilityTheory.IsAntlionRandomWalk.ae_abs_arwStandardized_le_time`,
  `ProbabilityTheory.IsAntlionRandomWalk.ae_abs_arwStandardized_le`,
  `ProbabilityTheory.IsAntlionRandomWalk.prob_arwStandardized_lt_neg_eq_zero`.
- **Cramér–von Mises distances**:
  `ProbabilityTheory.measureCvmDist`, `ProbabilityTheory.measureCvmDist_def`,
  `ProbabilityTheory.measureCvmDist_nonneg`, `ProbabilityTheory.measureCvmDist_symm`,
  `ProbabilityTheory.measureCvmDist_self`, `ProbabilityTheory.approxCvmDist`,
  `ProbabilityTheory.approxCvmDist_def`, `ProbabilityTheory.approxCvmDist_nonneg`,
  `ProbabilityTheory.approxCvmDist_symm`, `ProbabilityTheory.approxCvmDist_self`,
  `ProbabilityTheory.asympCvmDist`, `ProbabilityTheory.asympCvmDist_def`,
  `ProbabilityTheory.asympCvmDist_eq_sum`, `ProbabilityTheory.asympCvmDist_nonneg`.

## Source correspondence

Specification file: `00_paper_antlion.tex`:
- `\label{model:sub:model}`, `\eqref{model:eq:xi}`, `\eqref{model:eq:arw}`:
  `ProbabilityTheory.IsAntlionRandomWalk`, `ProbabilityTheory.arwSeqMeasure`,
  `ProbabilityTheory.canonArwStep`, `ProbabilityTheory.canonArwWalk`,
  `ProbabilityTheory.isAntlionRandomWalk_canonArwWalk`,
  `ProbabilityTheory.exists_antlionRandomWalk`.
- `\eqref{model:eq:explicit}`:
  `ProbabilityTheory.arwPathSum`, `ProbabilityTheory.IsAntlionRandomWalk.eq_arwPathSum`.
- Section 3.2 (`\label{prp:pathuniq}`, `\label{cor:uniform}` setup):
  `ProbabilityTheory.arwSignSum`, `ProbabilityTheory.arwSupport`.
- Section 3.3 (`\label{analyses:sub:phase}`, `\eqref{eq:reachability}`):
  `ProbabilityTheory.IsArwReachable`, `ProbabilityTheory.IsArwUpperBound`,
  `ProbabilityTheory.IsArwLowerBound`.
- Section 3.4 (positive-side residence time):
  `ProbabilityTheory.arwPosResidenceTime`.
- Section 3.5 (`\label{analyses:sub:distance}`, `\eqref{analyses:eq:acvm}`):
  `ProbabilityTheory.arwStandardized`, `ProbabilityTheory.measureCvmDist`,
  `ProbabilityTheory.approxCvmDist`, `ProbabilityTheory.asympCvmDist`.

-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal unitInterval

namespace Papers.arxiv_2503_12775

namespace ProbabilityTheory

/-! ### 1. Path Sums, Sign Sums, and Support -/

section PathSums

/-- Finite discounted path sum `∑ s ∈ Icc 1 t, α ^ (t - s) * η s` for an Antlion Random Walk. -/
noncomputable def arwPathSum (α : ℝ) (t : ℕ) (η : ℕ → ℝ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t, α ^ (t - s) * η s

/-- Definitional unfolding of `ProbabilityTheory.arwPathSum`. -/
theorem arwPathSum_def (α : ℝ) (t : ℕ) (η : ℕ → ℝ) :
    arwPathSum α t η = ∑ s ∈ Finset.Icc 1 t, α ^ (t - s) * η s :=
  rfl

/-- At time `t = 0`, the Antlion Random Walk path sum vanishes. -/
@[simp, grind =]
theorem arwPathSum_zero (α : ℝ) (η : ℕ → ℝ) : arwPathSum α 0 η = 0 := by
  simp [arwPathSum_def]

/-- Recurrence relation `arwPathSum α (t + 1) η = α * arwPathSum α t η + η (t + 1)`. -/
@[simp, grind =]
theorem arwPathSum_succ (α : ℝ) (t : ℕ) (η : ℕ → ℝ) :
    arwPathSum α (t + 1) η = α * arwPathSum α t η + η (t + 1) := by
  rw [arwPathSum_def, arwPathSum_def]
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul, add_comm,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
  rw [Nat.sub_add_comm hst, pow_succ', mul_assoc]

/-- Negating every increment negates the Antlion Random Walk path sum. -/
@[simp]
theorem arwPathSum_neg (α : ℝ) (t : ℕ) (η : ℕ → ℝ) :
    arwPathSum α t (fun s ↦ -η s) = -arwPathSum α t η := by
  simp [arwPathSum_def, Finset.sum_neg_distrib]

/-- Congruence of `ProbabilityTheory.arwPathSum` on the active index interval `Finset.Icc 1 t`. -/
theorem arwPathSum_congr {α : ℝ} {t : ℕ} {η₁ η₂ : ℕ → ℝ}
    (h : ∀ s ∈ Finset.Icc 1 t, η₁ s = η₂ s) :
    arwPathSum α t η₁ = arwPathSum α t η₂ := by
  rw [arwPathSum_def, arwPathSum_def]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [h s hs]

/-- Geometric series identity for `arwPathSum` with all increments equal to `1`, for `α ≠ 1`. -/
theorem arwPathSum_const_one {α : ℝ} (hα : α ≠ 1) (t : ℕ) :
    arwPathSum α t (fun _ ↦ 1) = (1 - α ^ t) / (1 - α) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [arwPathSum_succ, ih]
    have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
    field_simp
    ring

/-- Geometric envelope bound `|arwPathSum α t η| ≤ (1 - α ^ t) / (1 - α)` for sign sequences in
`{-1, 1}` when `0 ≤ α < 1`. -/
theorem arwPathSum_abs_le_geom {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {t : ℕ} {η : ℕ → ℝ}
    (hη : ∀ s ∈ Finset.Icc 1 t, η s = -1 ∨ η s = 1) :
    |arwPathSum α t η| ≤ (1 - α ^ t) / (1 - α) := by
  rw [arwPathSum_def]
  calc
    |∑ s ∈ Finset.Icc 1 t, α ^ (t - s) * η s|
        ≤ ∑ s ∈ Finset.Icc 1 t, |α ^ (t - s) * η s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s ∈ Finset.Icc 1 t, α ^ (t - s) * 1 := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hη_abs : |η s| = 1 := by
          rcases hη s hs with h | h <;> simp [h]
        rw [abs_mul, abs_of_nonneg (pow_nonneg hα₀ _), hη_abs]
    _ = arwPathSum α t (fun _ ↦ 1) := (arwPathSum_def α t (fun _ ↦ 1)).symm
    _ = (1 - α ^ t) / (1 - α) := arwPathSum_const_one hα₁.ne t

/-- Discounted path sum indexed by the finite subtype `{s : ℕ // s ∈ Finset.Icc 1 t}`. -/
noncomputable def arwSignSum (α : ℝ) (t : ℕ) (η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ) : ℝ :=
  ∑ s, α ^ (t - s.1) * η s

/-- Definitional unfolding of `ProbabilityTheory.arwSignSum`. -/
theorem arwSignSum_def (α : ℝ) (t : ℕ) (η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ) :
    arwSignSum α t η = ∑ s, α ^ (t - s.1) * η s :=
  rfl

/-- Bridge expressing `ProbabilityTheory.arwPathSum` as `ProbabilityTheory.arwSignSum` restricted
to `Finset.Icc 1 t`. -/
theorem arwPathSum_eq_arwSignSum (α : ℝ) (t : ℕ) (η : ℕ → ℝ) :
    arwPathSum α t η = arwSignSum α t (fun s ↦ η s.1) := by
  rw [arwPathSum_def, arwSignSum_def, ← Finset.sum_coe_sort (Finset.Icc 1 t)]

/-- At time `t = 0`, the subtype-indexed path sum `ProbabilityTheory.arwSignSum` vanishes. -/
@[simp, grind =]
theorem arwSignSum_zero (α : ℝ) (η : {s : ℕ // s ∈ Finset.Icc 1 0} → ℝ) :
    arwSignSum α 0 η = 0 := by
  rw [arwSignSum_def]
  exact Finset.sum_eq_zero fun s _ ↦ False.elim (by simpa using s.2)

/-- Negating every coordinate negates `ProbabilityTheory.arwSignSum`. -/
@[simp]
theorem arwSignSum_neg (α : ℝ) (t : ℕ) (η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ) :
    arwSignSum α t (fun s ↦ -η s) = -arwSignSum α t η := by
  simp [arwSignSum_def, Finset.sum_neg_distrib]

private def extendSignVec (t : ℕ) (η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ) (s : ℕ) : ℝ :=
  if hs : s ∈ Finset.Icc 1 t then η ⟨s, hs⟩ else 1

private theorem extendSignVec_of_mem {t : ℕ} (η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ)
    {s : ℕ} (hs : s ∈ Finset.Icc 1 t) :
    extendSignVec t η s = η ⟨s, hs⟩ :=
  dite_eq_left hs

/-- Geometric envelope bound `|arwSignSum α t η| ≤ (1 - α ^ t) / (1 - α)` for `{-1, 1}`-valued
sign vectors when `0 ≤ α < 1`. -/
theorem arwSignSum_abs_le_geom {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {t : ℕ}
    {η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ} (hη : ∀ s, η s = -1 ∨ η s = 1) :
    |arwSignSum α t η| ≤ (1 - α ^ t) / (1 - α) := by
  have heq : arwSignSum α t η = arwPathSum α t (extendSignVec t η) := by
    rw [arwPathSum_eq_arwSignSum]
    congr 1
    ext s
    exact (extendSignVec_of_mem η s.2).symm
  rw [heq]
  refine arwPathSum_abs_le_geom hα₀ hα₁ fun s hs ↦ ?_
  rw [extendSignVec_of_mem η hs]
  exact hη ⟨s, hs⟩

/-- The finite set of possible arrival positions of an Antlion Random Walk with memory parameter `α`
after `t` steps. -/
def arwSupport (α : ℝ) (t : ℕ) : Set ℝ :=
  {x : ℝ | ∃ η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ,
    (∀ s, η s = -1 ∨ η s = 1) ∧ arwSignSum α t η = x}

/-- Definitional unfolding of `ProbabilityTheory.arwSupport`. -/
theorem arwSupport_def (α : ℝ) (t : ℕ) :
    arwSupport α t = {x : ℝ | ∃ η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ,
      (∀ s, η s = -1 ∨ η s = 1) ∧ arwSignSum α t η = x} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.arwSupport`. -/
@[simp, grind =]
theorem mem_arwSupport_iff {α : ℝ} {t : ℕ} {x : ℝ} :
    x ∈ arwSupport α t ↔
      ∃ η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ,
        (∀ s, η s = -1 ∨ η s = 1) ∧ arwSignSum α t η = x :=
  Iff.rfl

/-- At time `t = 0`, the support of any Antlion Random Walk is `{0}`. -/
@[simp, grind =]
theorem arwSupport_zero (α : ℝ) : arwSupport α 0 = {0} := by
  ext x
  simp only [mem_arwSupport_iff, arwSignSum_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, rfl⟩
    rfl
  · rintro rfl
    exact ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, rfl⟩

/-- The support `ProbabilityTheory.arwSupport α t` is finite for every `α` and `t`. -/
theorem arwSupport_finite (α : ℝ) (t : ℕ) : (arwSupport α t).Finite := by
  classical
  let f : ({s : ℕ // s ∈ Finset.Icc 1 t} → Bool) → ℝ :=
    fun b ↦ arwSignSum α t (fun s ↦ if b s then 1 else -1)
  refine (Set.finite_range f).subset fun x hx ↦ ?_
  rcases mem_arwSupport_iff.mp hx with ⟨η, hη, rfl⟩
  refine ⟨fun s ↦ decide (η s = 1), ?_⟩
  dsimp [f]
  congr 1
  ext s
  rcases hη s with h | h
  · simp [h]; norm_num
  · simp [h]

/-- The support `ProbabilityTheory.arwSupport α t` is always nonempty. -/
theorem arwSupport_nonempty (α : ℝ) (t : ℕ) : (arwSupport α t).Nonempty :=
  ⟨arwSignSum α t (fun _ ↦ 1), ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, rfl⟩⟩

/-- For `0 ≤ α < 1`, every point in `ProbabilityTheory.arwSupport α t` lies in the closed
interval `[-(1 - α ^ t) / (1 - α), (1 - α ^ t) / (1 - α)]`. -/
theorem arwSupport_subset_Icc {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (t : ℕ) :
    arwSupport α t ⊆ Set.Icc (-((1 - α ^ t) / (1 - α))) ((1 - α ^ t) / (1 - α)) := by
  rintro x hx
  rcases mem_arwSupport_iff.mp hx with ⟨η, hη, rfl⟩
  exact abs_le.mp (arwSignSum_abs_le_geom hα₀ hα₁ hη)

/-- A path sum `ProbabilityTheory.arwPathSum α t η` with increments in `{-1, 1}` belongs to
`ProbabilityTheory.arwSupport α t`. -/
theorem arwPathSum_mem_arwSupport {α : ℝ} {t : ℕ} {η : ℕ → ℝ}
    (hη : ∀ s ∈ Finset.Icc 1 t, η s = -1 ∨ η s = 1) :
    arwPathSum α t η ∈ arwSupport α t :=
  ⟨fun s ↦ η s.1, fun s ↦ hη s.1 s.2, (arwPathSum_eq_arwSignSum α t η).symm⟩

end PathSums

/-! ### 2. The Antlion Random Walk Predicate and Foundational API -/

section AntlionWalk

/-- Predicate characterizing an Antlion Random Walk `(X, ξ)` on `(Ω, P)` with memory parameter
`α : ℝ` and negative-step probability `p : unitInterval`: the steps `(ξ s)_{s ≥ 1}` are
independent `Ber(-1, 1, p)` random variables, `X 0 = 0`, and `X (t + 1) = α * X t + ξ (t + 1)`. -/
class IsAntlionRandomWalk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X ξ : ℕ → Ω → ℝ) (α : ℝ) (p : unitInterval) : Prop where
  /-- The step increments `(ξ s)_{s ∈ ℕ+}` are mutually independent under `P`. -/
  indep_steps : iIndepFun (fun s : ℕ+ ↦ ξ s) P
  /-- Each step increment `ξ s` (`s ∈ ℕ+`) has law `Ber(-1, 1, p)` under `P`. -/
  hasLaw_step : ∀ s : ℕ+, HasLaw (ξ s) Ber((-1 : ℝ), 1, p) P
  /-- The walk starts at the origin `X 0 ω = 0`. -/
  x_zero : ∀ ω, X 0 ω = 0
  /-- Each step satisfies the Antlion recurrence `X (t + 1) ω = α * X t ω + ξ (t + 1) ω`. -/
  step_recurrence : ∀ t ω, X (t + 1) ω = α * X t ω + ξ (t + 1) ω

/-- Characterization of `ProbabilityTheory.IsAntlionRandomWalk` by its defining fields. -/
@[simp, grind =]
theorem isAntlionRandomWalk_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval} :
    IsAntlionRandomWalk P X ξ α p ↔
      iIndepFun (fun s : ℕ+ ↦ ξ s) P ∧
        (∀ s : ℕ+, HasLaw (ξ s) Ber((-1 : ℝ), 1, p) P) ∧
        (∀ ω, X 0 ω = 0) ∧
        (∀ t ω, X (t + 1) ω = α * X t ω + ξ (t + 1) ω) :=
  ⟨fun h ↦ ⟨h.indep_steps, h.hasLaw_step, h.x_zero, h.step_recurrence⟩,
    fun ⟨hi, hl, hz, hr⟩ ↦ ⟨hi, hl, hz, hr⟩⟩

section API

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}

private theorem bernoulli_neg_one_singleton (q : unitInterval) :
    Ber((-1 : ℝ), 1, q) {-1} = ENNReal.ofReal (q : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton (-1)) rfl (by norm_num)]
  rw [ENNReal.ofReal_eq_coe_nnreal q.2.1]
  rfl

private theorem bernoulli_pos_one_singleton (q : unitInterval) :
    Ber((-1 : ℝ), 1, q) {1} = ENNReal.ofReal (1 - (q : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton 1) (by norm_num) rfl]
  rw [ENNReal.ofReal_eq_coe_nnreal (unitInterval.one_sub_nonneg q)]
  rfl

/-- The ambient measure `P` of an Antlion Random Walk is a probability measure. -/
theorem IsAntlionRandomWalk.isProbabilityMeasure (h : IsAntlionRandomWalk P X ξ α p) :
    IsProbabilityMeasure P :=
  (h.hasLaw_step 1).isProbabilityMeasure

/-- Each step increment `ξ s` (`s : ℕ+`) is almost everywhere measurable with respect to `P`. -/
theorem IsAntlionRandomWalk.aemeasurable_step (h : IsAntlionRandomWalk P X ξ α p) (s : ℕ+) :
    AEMeasurable (ξ s) P :=
  (h.hasLaw_step s).aemeasurable

/-- The position `X t` at every time `t : ℕ` is almost everywhere measurable with respect to `P`. -/
theorem IsAntlionRandomWalk.aemeasurable_walk (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) :
    AEMeasurable (X t) P := by
  induction t with
  | zero =>
    have h0 : X 0 = fun _ ↦ 0 := funext h.x_zero
    rw [h0]
    exact aemeasurable_const
  | succ t ih =>
    have hrec : X (t + 1) = fun ω ↦ α * X t ω + ξ (t + 1) ω := funext (h.step_recurrence t)
    rw [hrec]
    exact (ih.const_mul α).add (h.aemeasurable_step ⟨t + 1, Nat.succ_pos t⟩)

/-- Almost surely, the step increment `ξ s` lies in `{-1, 1}`. -/
theorem IsAntlionRandomWalk.ae_step_mem (h : IsAntlionRandomWalk P X ξ α p) (s : ℕ+) :
    ∀ᵐ ω ∂P, ξ s ω ∈ ({-1, 1} : Set ℝ) := by
  have hm : MeasurableSet ({(-1 : ℝ), 1} : Set ℝ) :=
    (measurableSet_singleton (1 : ℝ)).insert (-1)
  refine ae_of_ae_map (h.aemeasurable_step s) ?_
  rw [(h.hasLaw_step s).map_eq, ae_iff]
  exact bernoulliMeasure_apply_of_notMem_of_notMem p hm.compl
    (fun hc ↦ hc (Or.inl rfl)) (fun hc ↦ hc (Or.inr rfl))

/-- Almost surely, every step increment `ξ s` (`s : ℕ+`) lies in `{-1, 1}`. -/
theorem IsAntlionRandomWalk.ae_forall_steps_mem (h : IsAntlionRandomWalk P X ξ α p) :
    ∀ᵐ ω ∂P, ∀ s : ℕ+, ξ s ω ∈ ({-1, 1} : Set ℝ) :=
  ae_all_iff.mpr h.ae_step_mem

/-- Explicit path-sum representation `X t ω = arwPathSum α t (fun s ↦ ξ s ω)` at every `ω` and
time `t`. -/
theorem IsAntlionRandomWalk.eq_arwPathSum (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) (ω : Ω) :
    X t ω = arwPathSum α t (fun s ↦ ξ s ω) := by
  induction t with
  | zero => rw [h.x_zero, arwPathSum_zero]
  | succ t ih => rw [h.step_recurrence, ih, arwPathSum_succ]

/-- The probability that step `s : ℕ+` equals `-1` is `ENNReal.ofReal (p : ℝ)`. -/
theorem IsAntlionRandomWalk.step_prob_neg_one (h : IsAntlionRandomWalk P X ξ α p) (s : ℕ+) :
    P {ω | ξ s ω = -1} = ENNReal.ofReal (p : ℝ) := by
  rw [(h.hasLaw_step s).measure_eq (measurableSet_singleton (-1))]
  exact bernoulli_neg_one_singleton p

/-- The probability that step `s : ℕ+` equals `1` is `ENNReal.ofReal (1 - (p : ℝ))`. -/
theorem IsAntlionRandomWalk.step_prob_pos_one (h : IsAntlionRandomWalk P X ξ α p) (s : ℕ+) :
    P {ω | ξ s ω = 1} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [(h.hasLaw_step s).measure_eq (measurableSet_singleton 1)]
  exact bernoulli_pos_one_singleton p

/-- Exact product formula for the probability of realizing a prefix `(η 1, ..., η t)` of step
increments over `Finset.Icc 1 t`. -/
theorem IsAntlionRandomWalk.prob_steps_prefix_eq (h : IsAntlionRandomWalk P X ξ α p)
    (t : ℕ) (η : ℕ → ℝ) :
    P {ω | ∀ s ∈ Finset.Icc 1 t, ξ s ω = η s} =
      ∏ s ∈ Finset.Icc 1 t, Ber((-1 : ℝ), 1, p) {η s} := by
  let S : Finset ℕ+ := (Finset.Icc 1 t).preimage Subtype.val Subtype.coe_injective.injOn
  have hS_set : {ω | ∀ s ∈ Finset.Icc 1 t, ξ s ω = η s} =
      ⋂ s ∈ S, (fun ω ↦ ξ s ω) ⁻¹' ({η s.1} : Set ℝ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hω s hs ↦ hω s.1 (Finset.mem_preimage.mp hs),
      fun hω s hs ↦ hω ⟨s, (Finset.mem_Icc.mp hs).1⟩ (Finset.mem_preimage.mpr hs)⟩
  rw [hS_set, h.indep_steps.measure_inter_preimage_eq_mul S
    (fun s _ ↦ measurableSet_singleton (η s.1))]
  have hfactor : ∀ s : ℕ+, P ((fun ω ↦ ξ s ω) ⁻¹' {η s.1}) = Ber((-1 : ℝ), 1, p) {η s.1} :=
    fun s ↦ (h.hasLaw_step s).measure_eq (measurableSet_singleton (η s.1))
  simp_rw [hfactor]
  refine Finset.prod_bij (fun s _ ↦ s.1) (fun s hs ↦ Finset.mem_preimage.mp hs)
    (fun s₁ _ s₂ _ h12 ↦ Subtype.ext h12) ?_ (fun _ _ ↦ rfl)
  intro s hs
  exact ⟨⟨s, (Finset.mem_Icc.mp hs).1⟩, Finset.mem_preimage.mpr hs, rfl⟩

/-- Factorized product formula for the probability of a `{-1, 1}`-valued prefix
`(η 1, ..., η t)`. -/
theorem IsAntlionRandomWalk.prob_steps_prefix_eq_of_mem (h : IsAntlionRandomWalk P X ξ α p)
    (t : ℕ) {η : ℕ → ℝ} (hη : ∀ s ∈ Finset.Icc 1 t, η s = -1 ∨ η s = 1) :
    P {ω | ∀ s ∈ Finset.Icc 1 t, ξ s ω = η s} =
      ∏ s ∈ Finset.Icc 1 t,
        if η s = -1 then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [h.prob_steps_prefix_eq t η]
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  rcases hη s hs with h1 | h1
  · simp [h1, bernoulli_neg_one_singleton]
  · simp [h1, bernoulli_pos_one_singleton]; norm_num

/-- In the symmetric case `(p : ℝ) = 1 / 2`, every `{-1, 1}`-valued prefix of length `t` has
probability `(2⁻¹ : ℝ≥0∞) ^ t`. -/
theorem IsAntlionRandomWalk.prob_steps_prefix_eq_half (h : IsAntlionRandomWalk P X ξ α p)
    (hp : (p : ℝ) = 1 / 2) (t : ℕ) {η : ℕ → ℝ}
    (hη : ∀ s ∈ Finset.Icc 1 t, η s = -1 ∨ η s = 1) :
    P {ω | ∀ s ∈ Finset.Icc 1 t, ξ s ω = η s} = (2⁻¹ : ℝ≥0∞) ^ t := by
  rw [h.prob_steps_prefix_eq_of_mem t hη]
  have hterm : ∀ s ∈ Finset.Icc 1 t,
      (if η s = -1 then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) = 2⁻¹ := by
    intro s _
    have hsub : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
    split_ifs <;> simp [hp, hsub, ENNReal.ofReal_inv_of_pos]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Icc]
  simp

/-- Every `{-1, 1}`-valued finite prefix of steps has strictly positive probability when
`0 < (p : ℝ)` and `(p : ℝ) < 1`. -/
theorem IsAntlionRandomWalk.prob_steps_prefix_pos (h : IsAntlionRandomWalk P X ξ α p)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (t : ℕ) {η : ℕ → ℝ}
    (hη : ∀ s ∈ Finset.Icc 1 t, η s = -1 ∨ η s = 1) :
    0 < P {ω | ∀ s ∈ Finset.Icc 1 t, ξ s ω = η s} := by
  rw [h.prob_steps_prefix_eq_of_mem t hη, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro s _
  rw [← pos_iff_ne_zero]
  split_ifs
  · exact ENNReal.ofReal_pos.mpr hp₀
  · exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hp₁)

private theorem setOf_steps_subtype_eq {Ω : Type*} (ξ : ℕ → Ω → ℝ) (t : ℕ)
    (η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ) :
    {ω | ∀ s : {s : ℕ // s ∈ Finset.Icc 1 t}, ξ s.1 ω = η s} =
      {ω | ∀ s ∈ Finset.Icc 1 t, ξ s ω = extendSignVec t η s} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun hω s hs ↦ by rw [extendSignVec_of_mem η hs]; exact hω ⟨s, hs⟩,
    fun hω s ↦ by simpa [extendSignVec_of_mem η s.2] using hω s.1 s.2⟩

/-- Subtype-indexed product formula for the probability of realizing a finite sign vector
`η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ`. -/
theorem IsAntlionRandomWalk.prob_steps_prefix_subtype_eq (h : IsAntlionRandomWalk P X ξ α p)
    (t : ℕ) (η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ) :
    P {ω | ∀ s : {s : ℕ // s ∈ Finset.Icc 1 t}, ξ s.1 ω = η s} =
      ∏ s : {s : ℕ // s ∈ Finset.Icc 1 t}, Ber((-1 : ℝ), 1, p) {η s} := by
  rw [setOf_steps_subtype_eq, h.prob_steps_prefix_eq t (extendSignVec t η),
    ← Finset.prod_coe_sort (Finset.Icc 1 t)]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [extendSignVec_of_mem η s.2]

/-- Every `{-1, 1}`-valued subtype-indexed sign vector `η` has strictly positive probability when
`0 < (p : ℝ)` and `(p : ℝ) < 1`. -/
theorem IsAntlionRandomWalk.prob_steps_prefix_subtype_pos (h : IsAntlionRandomWalk P X ξ α p)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (t : ℕ)
    {η : {s : ℕ // s ∈ Finset.Icc 1 t} → ℝ} (hη : ∀ s, η s = -1 ∨ η s = 1) :
    0 < P {ω | ∀ s : {s : ℕ // s ∈ Finset.Icc 1 t}, ξ s.1 ω = η s} := by
  rw [setOf_steps_subtype_eq]
  refine h.prob_steps_prefix_pos hp₀ hp₁ t fun s hs ↦ ?_
  rw [extendSignVec_of_mem η hs]
  exact hη ⟨s, hs⟩

/-- Almost sure geometric envelope bound `|X t ω| ≤ (1 - α ^ t) / (1 - α)` for `0 ≤ α < 1`. -/
theorem IsAntlionRandomWalk.ae_abs_walk_le (h : IsAntlionRandomWalk P X ξ α p)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (t : ℕ) :
    ∀ᵐ ω ∂P, |X t ω| ≤ (1 - α ^ t) / (1 - α) := by
  filter_upwards [h.ae_forall_steps_mem] with ω hω
  rw [h.eq_arwPathSum t ω]
  refine arwPathSum_abs_le_geom hα₀ hα₁ fun s hs ↦ ?_
  have hs_pos : 0 < s := (Finset.mem_Icc.mp hs).1
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω ⟨s, hs_pos⟩

/-- Almost surely, the position `X t ω` lies in the finite support `arwSupport α t`. -/
theorem IsAntlionRandomWalk.ae_walk_mem_arwSupport (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) :
    ∀ᵐ ω ∂P, X t ω ∈ arwSupport α t := by
  filter_upwards [h.ae_forall_steps_mem] with ω hω
  rw [h.eq_arwPathSum t ω]
  refine arwPathSum_mem_arwSupport fun s hs ↦ ?_
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hω ⟨s, (Finset.mem_Icc.mp hs).1⟩

private theorem prob_eq_one_of_ae_nullMeasurable [IsProbabilityMeasure P] {s : Set Ω}
    (hs : NullMeasurableSet s P) (hae : ∀ᵐ ω ∂P, ω ∈ s) :
    P s = 1 := by
  have hcompl : P sᶜ = 0 := ae_iff.mp hae
  have hadd := measure_compl₀ hs (measure_ne_top P s)
  rw [hcompl, measure_univ] at hadd
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hadd.symm)

/-- If `X t ω ≤ x` holds almost surely, then `P {ω | X t ω ≤ x} = 1`. -/
theorem IsAntlionRandomWalk.prob_walk_le_eq_one_of_ae (h : IsAntlionRandomWalk P X ξ α p)
    {t : ℕ} {x : ℝ} (hae : ∀ᵐ ω ∂P, X t ω ≤ x) :
    P {ω | X t ω ≤ x} = 1 := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact prob_eq_one_of_ae_nullMeasurable
    ((h.aemeasurable_walk t).nullMeasurable measurableSet_Iic) hae

/-- If `x ≤ X t ω` holds almost surely, then `P {ω | x ≤ X t ω} = 1`. -/
theorem IsAntlionRandomWalk.prob_le_walk_eq_one_of_ae (h : IsAntlionRandomWalk P X ξ α p)
    {t : ℕ} {x : ℝ} (hae : ∀ᵐ ω ∂P, x ≤ X t ω) :
    P {ω | x ≤ X t ω} = 1 := by
  have hprob : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact prob_eq_one_of_ae_nullMeasurable
    ((h.aemeasurable_walk t).nullMeasurable measurableSet_Ici) hae

end API

end AntlionWalk

/-! ### 3. Canonical Infinite Product Realization and Non-Vacuity -/

section Canonical

/-- Canonical infinite product probability measure on `ℕ → ℝ` with i.i.d. `Ber(-1, 1, p)`
coordinates. -/
noncomputable def arwSeqMeasure (p : unitInterval) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ ↦ Ber((-1 : ℝ), 1, p)

/-- Definitional unfolding of `ProbabilityTheory.arwSeqMeasure`. -/
theorem arwSeqMeasure_def (p : unitInterval) :
    arwSeqMeasure p = Measure.infinitePi fun _ ↦ Ber((-1 : ℝ), 1, p) :=
  rfl

/-- `ProbabilityTheory.arwSeqMeasure p` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureArwSeqMeasure (p : unitInterval) :
    IsProbabilityMeasure (arwSeqMeasure p) := by
  rw [arwSeqMeasure_def]
  infer_instance

/-- Pushing forward `ProbabilityTheory.arwSeqMeasure p` along the `s`-th coordinate yields
`Ber(-1, 1, p)`. -/
theorem arwSeqMeasure_map_eval (p : unitInterval) (s : ℕ) :
    (arwSeqMeasure p).map (fun ω ↦ ω s) = Ber((-1 : ℝ), 1, p) := by
  rw [arwSeqMeasure_def, Measure.infinitePi_map_eval]

/-- Canonical step increment `canonArwStep s ω = ω s` on the sequence space `ℕ → ℝ`. -/
def canonArwStep (s : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω s

/-- Function-level definitional unfolding of `ProbabilityTheory.canonArwStep`. -/
theorem canonArwStep_def : canonArwStep = fun (s : ℕ) (ω : ℕ → ℝ) ↦ ω s :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.canonArwStep`. -/
@[simp, grind =]
theorem canonArwStep_apply (s : ℕ) (ω : ℕ → ℝ) : canonArwStep s ω = ω s :=
  rfl

/-- Canonical Antlion Random Walk process on `ℕ → ℝ` with memory parameter `α`. -/
noncomputable def canonArwWalk (α : ℝ) (t : ℕ) (ω : ℕ → ℝ) : ℝ :=
  arwPathSum α t ω

/-- Definitional unfolding of `ProbabilityTheory.canonArwWalk`. -/
theorem canonArwWalk_def (α : ℝ) (t : ℕ) (ω : ℕ → ℝ) :
    canonArwWalk α t ω = arwPathSum α t ω :=
  rfl

/-- At time `t = 0`, `ProbabilityTheory.canonArwWalk` vanishes identically. -/
@[simp, grind =]
theorem canonArwWalk_zero (α : ℝ) (ω : ℕ → ℝ) : canonArwWalk α 0 ω = 0 :=
  arwPathSum_zero α ω

/-- Recurrence relation for `ProbabilityTheory.canonArwWalk`. -/
@[simp, grind =]
theorem canonArwWalk_succ (α : ℝ) (t : ℕ) (ω : ℕ → ℝ) :
    canonArwWalk α (t + 1) ω = α * canonArwWalk α t ω + canonArwStep (t + 1) ω :=
  arwPathSum_succ α t ω

/-- The canonical coordinate process `(canonArwWalk α, canonArwStep)` on `(ℕ → ℝ, arwSeqMeasure p)`
is an Antlion Random Walk for every `α : ℝ` and `p : unitInterval`. -/
theorem isAntlionRandomWalk_canonArwWalk (α : ℝ) (p : unitInterval) :
    IsAntlionRandomWalk (arwSeqMeasure p) (canonArwWalk α) canonArwStep α p where
  indep_steps := by
    have hind : iIndepFun (fun (s : ℕ) (ω : ℕ → ℝ) ↦ ω s) (arwSeqMeasure p) := by
      rw [arwSeqMeasure_def]
      exact iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
    simpa [canonArwStep_def] using hind.precomp PNat.coe_injective
  hasLaw_step s := by
    rw [arwSeqMeasure_def, canonArwStep_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((-1 : ℝ), 1, p)) (s : ℕ)).hasLaw
  x_zero := canonArwWalk_zero α
  step_recurrence := canonArwWalk_succ α

/-- Joint non-vacuity witness: for every `α : ℝ` and `p : unitInterval`, there exists a probability
space carrying an Antlion Random Walk with parameters `α` and `p`. -/
theorem exists_antlionRandomWalk (α : ℝ) (p : unitInterval) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X ξ : ℕ → Ω → ℝ),
      IsAntlionRandomWalk P X ξ α p :=
  ⟨ℕ → ℝ, inferInstance, arwSeqMeasure p, canonArwWalk α, canonArwStep,
    isAntlionRandomWalk_canonArwWalk α p⟩

/-- Negative non-tautology witness: for every `α : ℝ` and `p : unitInterval`, a constant-zero
process on a Dirac space does not satisfy `ProbabilityTheory.IsAntlionRandomWalk`. -/
theorem exists_not_isAntlionRandomWalk (α : ℝ) (p : unitInterval) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X ξ : ℕ → Ω → ℝ),
      ¬ IsAntlionRandomWalk P X ξ α p := by
  refine ⟨Unit, inferInstance, Measure.dirac (), fun _ _ ↦ 0, fun _ _ ↦ 0, fun h ↦ ?_⟩
  have hlaw := (h.hasLaw_step 1).measure_eq (measurableSet_singleton (0 : ℝ))
  have hdirac : (Measure.dirac () : Measure Unit) {ω | (0 : ℝ) = 0} = 1 := by simp
  have h01 : (1 : ℝ≥0∞) = 0 := by
    rw [← hdirac]
    exact hlaw.trans (by simp)
  exact one_ne_zero h01

end Canonical

/-! ### 4. Reachability, Upper Bounds, and Lower Bounds -/

section Reachability

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Reachability of a real position `x` by a stochastic process `(X_t)`: for every `ε > 0`, there
is a strictly positive time `t > 0` at which `P {|X t ω - x| < ε} > 0`. -/
def IsArwReachable (P : Measure Ω) (X : ℕ → Ω → ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, ∃ t : ℕ, 0 < t ∧ 0 < P {ω | |X t ω - x| < ε}

/-- Definitional characterization of `ProbabilityTheory.IsArwReachable`. -/
@[simp, grind =]
theorem isArwReachable_iff {P : Measure Ω} {X : ℕ → Ω → ℝ} {x : ℝ} :
    IsArwReachable P X x ↔ ∀ ε > 0, ∃ t : ℕ, 0 < t ∧ 0 < P {ω | |X t ω - x| < ε} :=
  Iff.rfl

/-- Upper bound `sup X_t = x` in the Antlion Random Walk sense: `P {X t ≤ x} = 1` for every
`t : ℕ`, and `x` is reachable. -/
def IsArwUpperBound (P : Measure Ω) (X : ℕ → Ω → ℝ) (x : ℝ) : Prop :=
  (∀ t : ℕ, P {ω | X t ω ≤ x} = 1) ∧ IsArwReachable P X x

/-- Definitional characterization of `ProbabilityTheory.IsArwUpperBound`. -/
@[simp, grind =]
theorem isArwUpperBound_iff {P : Measure Ω} {X : ℕ → Ω → ℝ} {x : ℝ} :
    IsArwUpperBound P X x ↔ (∀ t : ℕ, P {ω | X t ω ≤ x} = 1) ∧ IsArwReachable P X x :=
  Iff.rfl

/-- Lower bound `inf X_t = x` in the Antlion Random Walk sense: `P {x ≤ X t} = 1` for every
`t : ℕ`, and `x` is reachable. -/
def IsArwLowerBound (P : Measure Ω) (X : ℕ → Ω → ℝ) (x : ℝ) : Prop :=
  (∀ t : ℕ, P {ω | x ≤ X t ω} = 1) ∧ IsArwReachable P X x

/-- Definitional characterization of `ProbabilityTheory.IsArwLowerBound`. -/
@[simp, grind =]
theorem isArwLowerBound_iff {P : Measure Ω} {X : ℕ → Ω → ℝ} {x : ℝ} :
    IsArwLowerBound P X x ↔ (∀ t : ℕ, P {ω | x ≤ X t ω} = 1) ∧ IsArwReachable P X x :=
  Iff.rfl

end Reachability

/-! ### 5. Positive-Side Residence Time and Standardization -/

section ResidenceAndStandardized

/-- Positive-side residence time `T_+(t) = |{s ∈ {1, ..., t} | 0 ≤ X_s}|`. -/
noncomputable def arwPosResidenceTime {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℕ :=
  ((Finset.Icc 1 t).filter fun s ↦ 0 ≤ X s ω).card

/-- Definitional unfolding of `ProbabilityTheory.arwPosResidenceTime`. -/
theorem arwPosResidenceTime_def {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    arwPosResidenceTime X t ω = ((Finset.Icc 1 t).filter fun s ↦ 0 ≤ X s ω).card :=
  rfl

/-- At time `t = 0`, the positive-side residence time vanishes. -/
@[simp, grind =]
theorem arwPosResidenceTime_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    arwPosResidenceTime X 0 ω = 0 := by
  simp [arwPosResidenceTime_def]

/-- Recurrence for `ProbabilityTheory.arwPosResidenceTime` at step `t + 1`. -/
@[simp, grind =]
theorem arwPosResidenceTime_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    arwPosResidenceTime X (t + 1) ω =
      arwPosResidenceTime X t ω + if 0 ≤ X (t + 1) ω then 1 else 0 := by
  rw [arwPosResidenceTime_def, arwPosResidenceTime_def]
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext s
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]

/-- Indicator-sum representation of `ProbabilityTheory.arwPosResidenceTime`. -/
theorem arwPosResidenceTime_eq_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    arwPosResidenceTime X t ω = ∑ s ∈ Finset.Icc 1 t, if 0 ≤ X s ω then 1 else 0 := by
  rw [arwPosResidenceTime_def, Finset.card_filter]

/-- The positive-side residence time up to step `t` is bounded above by `t`. -/
theorem arwPosResidenceTime_le {Ω : Type*} (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    arwPosResidenceTime X t ω ≤ t := by
  rw [arwPosResidenceTime_def]
  calc
    ((Finset.Icc 1 t).filter fun s ↦ 0 ≤ X s ω).card ≤ (Finset.Icc 1 t).card :=
      Finset.card_filter_le _ _
    _ = t := by simp

/-- Congruence of `ProbabilityTheory.arwPosResidenceTime` with any equivalent predicate on
`Finset.Icc 1 t`. -/
theorem arwPosResidenceTime_congr {Ω : Type*} (X : ℕ → Ω → ℝ) {t : ℕ} {ω : Ω}
    {Q : ℕ → Prop} [DecidablePred Q]
    (hQ : ∀ s ∈ Finset.Icc 1 t, 0 ≤ X s ω ↔ Q s) :
    arwPosResidenceTime X t ω = ((Finset.Icc 1 t).filter Q).card := by
  rw [arwPosResidenceTime_def]
  congr 1
  exact Finset.filter_congr hQ

/-- Measurability of `ProbabilityTheory.arwPosResidenceTime X t` from almost-everywhere
measurability of `X s` for `s ∈ Finset.Icc 1 t`. -/
theorem aemeasurable_arwPosResidenceTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {t : ℕ} (hX : ∀ s ∈ Finset.Icc 1 t, AEMeasurable (X s) P) :
    AEMeasurable (arwPosResidenceTime X t) P := by
  have heq : arwPosResidenceTime X t = fun ω ↦ ∑ s ∈ Finset.Icc 1 t, if 0 ≤ X s ω then 1 else 0 :=
    funext (arwPosResidenceTime_eq_sum X t)
  rw [heq]
  refine Finset.aemeasurable_fun_sum (Finset.Icc 1 t) fun s hs ↦ ?_
  have hmeas : Measurable (fun x : ℝ ↦ if 0 ≤ x then (1 : ℕ) else 0) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  exact hmeas.comp_aemeasurable (hX s hs)

/-- Almost-everywhere measurability of the positive-side residence time of an Antlion Random
Walk. -/
theorem IsAntlionRandomWalk.aemeasurable_arwPosResidenceTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (t : ℕ) :
    AEMeasurable (arwPosResidenceTime X t) P :=
  ProbabilityTheory.aemeasurable_arwPosResidenceTime fun s _ ↦ h.aemeasurable_walk s

/-- Standardized Antlion Random Walk variable
`A_t^(α) = √((1 - α ^ 2) / (1 - α ^ (2 * t))) * X_t`. -/
noncomputable def arwStandardized {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  √((1 - α ^ 2) / (1 - α ^ (2 * t))) * X t ω

/-- Function-level definitional unfolding of `ProbabilityTheory.arwStandardized`. -/
theorem arwStandardized_def {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) :
    arwStandardized X α t = fun ω ↦ √((1 - α ^ 2) / (1 - α ^ (2 * t))) * X t ω :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.arwStandardized`. -/
theorem arwStandardized_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (t : ℕ) (ω : Ω) :
    arwStandardized X α t ω = √((1 - α ^ 2) / (1 - α ^ (2 * t))) * X t ω :=
  rfl

/-- At time `t = 0`, `ProbabilityTheory.arwStandardized` vanishes under Lean's division-by-zero
convention. -/
@[simp]
theorem arwStandardized_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (α : ℝ) (ω : Ω) :
    arwStandardized X α 0 ω = 0 := by
  simp [arwStandardized_apply]

/-- Almost-everywhere measurability of `ProbabilityTheory.arwStandardized X α t` from that of
`X t`. -/
theorem aemeasurable_arwStandardized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {t : ℕ} (hX : AEMeasurable (X t) P) (α : ℝ) :
    AEMeasurable (arwStandardized X α t) P := by
  rw [arwStandardized_def]
  exact hX.const_mul _

/-- Almost sure time-dependent envelope bound for the standardized Antlion Random Walk when
`0 ≤ α < 1`. -/
theorem IsAntlionRandomWalk.ae_abs_arwStandardized_le_time {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (t : ℕ) :
    ∀ᵐ ω ∂P, |arwStandardized X α t ω| ≤
      √((1 - α ^ 2) / (1 - α ^ (2 * t))) * ((1 - α ^ t) / (1 - α)) := by
  filter_upwards [h.ae_abs_walk_le hα₀ hα₁ t] with ω hω
  rw [arwStandardized_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _)

/-- Almost sure uniform bound `|arwStandardized X α t ω| ≤ √((1 + α) / (1 - α))` for `0 ≤ α < 1`
and all `t : ℕ`. -/
theorem IsAntlionRandomWalk.ae_abs_arwStandardized_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (t : ℕ) :
    ∀ᵐ ω ∂P, |arwStandardized X α t ω| ≤ √((1 + α) / (1 - α)) := by
  filter_upwards [h.ae_abs_arwStandardized_le_time hα₀ hα₁ t] with ω hω
  refine hω.trans ?_
  cases t with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, sub_self, div_zero, Real.sqrt_zero, zero_mul]
    exact Real.sqrt_nonneg _
  | succ n =>
    set m := n + 1
    have hpow_nonneg : 0 ≤ α ^ m := pow_nonneg hα₀ m
    have hpow_lt : α ^ m < 1 := pow_lt_one₀ hα₀ hα₁ (Nat.succ_ne_zero n)
    have h1a : 0 < 1 - α := sub_pos.mpr hα₁
    have h1am : 0 < 1 - α ^ m := sub_pos.mpr hpow_lt
    have h1pam : 0 < 1 + α ^ m := by linarith
    have hsq_factor : 1 - α ^ (2 * m) = (1 - α ^ m) * (1 + α ^ m) := by
      rw [two_mul, pow_add]; ring
    have h1a2m : 0 < 1 - α ^ (2 * m) := by
      rw [hsq_factor]
      exact mul_pos h1am h1pam
    have hnonneg_coeff : 0 ≤ (1 - α ^ 2) / (1 - α ^ (2 * m)) := by
      refine div_nonneg ?_ h1a2m.le
      nlinarith
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hnonneg_coeff]
    have hid : ((1 - α ^ 2) / (1 - α ^ (2 * m))) * ((1 - α ^ m) / (1 - α)) ^ 2 =
        ((1 + α) / (1 - α)) * ((1 - α ^ m) / (1 + α ^ m)) := by
      rw [hsq_factor]
      have h1a_ne : 1 - α ≠ 0 := h1a.ne'
      have h1am_ne : 1 - α ^ m ≠ 0 := h1am.ne'
      have h1pam_ne : 1 + α ^ m ≠ 0 := h1pam.ne'
      field_simp
      ring
    rw [hid]
    have hfrac_le : (1 - α ^ m) / (1 + α ^ m) ≤ 1 :=
      (div_le_one h1pam).mpr (by linarith)
    have hquot_nonneg : 0 ≤ (1 + α) / (1 - α) := div_nonneg (by linarith) h1a.le
    calc
      ((1 + α) / (1 - α)) * ((1 - α ^ m) / (1 + α ^ m))
          ≤ ((1 + α) / (1 - α)) * 1 := mul_le_mul_of_nonneg_left hfrac_le hquot_nonneg
      _ = (1 + α) / (1 - α) := mul_one _

/-- For `0 ≤ α < 1`, the standardized Antlion Random Walk assigns probability `0` to the event
`arwStandardized X α t ω < -√((1 + α) / (1 - α))`. -/
theorem IsAntlionRandomWalk.prob_arwStandardized_lt_neg_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X ξ : ℕ → Ω → ℝ} {α : ℝ} {p : unitInterval}
    (h : IsAntlionRandomWalk P X ξ α p) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (t : ℕ) :
    P {ω | arwStandardized X α t ω < -√((1 + α) / (1 - α))} = 0 := by
  have hae : ∀ᵐ ω ∂P, ¬ (arwStandardized X α t ω < -√((1 + α) / (1 - α))) := by
    filter_upwards [h.ae_abs_arwStandardized_le hα₀ hα₁ t] with ω hω hlt
    have hneg : -√((1 + α) / (1 - α)) ≤ arwStandardized X α t ω := (abs_le.mp hω).1
    linarith
  exact (ae_iff.mp hae : _) |> fun h0 ↦ by simpa only [not_not] using h0

end ResidenceAndStandardized

/-! ### 6. Cramér–von Mises Distances -/

section CvmDistance

/-- Cramér–von Mises distance `∫ u, (cdf μ u - cdf ν u) ^ 2` between two real measures. -/
noncomputable def measureCvmDist (μ ν : Measure ℝ) : ℝ :=
  ∫ u : ℝ, (cdf μ u - cdf ν u) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.measureCvmDist`. -/
theorem measureCvmDist_def (μ ν : Measure ℝ) :
    measureCvmDist μ ν = ∫ u : ℝ, (cdf μ u - cdf ν u) ^ 2 :=
  rfl

/-- The Cramér–von Mises distance is nonnegative. -/
theorem measureCvmDist_nonneg (μ ν : Measure ℝ) : 0 ≤ measureCvmDist μ ν := by
  rw [measureCvmDist_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Symmetry of the Cramér–von Mises distance. -/
theorem measureCvmDist_symm (μ ν : Measure ℝ) :
    measureCvmDist μ ν = measureCvmDist ν μ := by
  rw [measureCvmDist_def, measureCvmDist_def]
  congr 1
  ext u
  ring

/-- The Cramér–von Mises distance from a measure to itself is zero. -/
@[simp]
theorem measureCvmDist_self (μ : Measure ℝ) : measureCvmDist μ μ = 0 := by
  simp [measureCvmDist_def]

/-- Riemann-sum approximation `d(μ, ν; m₁, m₂, n)` to the Cramér–von Mises distance on `[m₁, m₂]`
with `n` grid points. -/
noncomputable def approxCvmDist (μ ν : Measure ℝ) (m₁ m₂ : ℝ) (n : ℕ) : ℝ :=
  ((m₂ - m₁) / n) *
    ∑ k ∈ Finset.Icc 1 n,
      (cdf μ (m₁ + (m₂ - m₁) / n * k) - cdf ν (m₁ + (m₂ - m₁) / n * k)) ^ 2

/-- Definitional unfolding of `ProbabilityTheory.approxCvmDist`. -/
theorem approxCvmDist_def (μ ν : Measure ℝ) (m₁ m₂ : ℝ) (n : ℕ) :
    approxCvmDist μ ν m₁ m₂ n =
      ((m₂ - m₁) / n) *
        ∑ k ∈ Finset.Icc 1 n,
          (cdf μ (m₁ + (m₂ - m₁) / n * k) - cdf ν (m₁ + (m₂ - m₁) / n * k)) ^ 2 :=
  rfl

/-- For `m₁ ≤ m₂`, the Riemann-sum Cramér–von Mises approximation is nonnegative. -/
theorem approxCvmDist_nonneg {μ ν : Measure ℝ} {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) (n : ℕ) :
    0 ≤ approxCvmDist μ ν m₁ m₂ n := by
  rw [approxCvmDist_def]
  refine mul_nonneg (div_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg n)) ?_
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Symmetry of the discrete Cramér–von Mises approximation. -/
theorem approxCvmDist_symm (μ ν : Measure ℝ) (m₁ m₂ : ℝ) (n : ℕ) :
    approxCvmDist μ ν m₁ m₂ n = approxCvmDist ν μ m₁ m₂ n := by
  rw [approxCvmDist_def, approxCvmDist_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- The discrete Cramér–von Mises approximation between a measure and itself is zero. -/
@[simp]
theorem approxCvmDist_self (μ : Measure ℝ) (m₁ m₂ : ℝ) (n : ℕ) :
    approxCvmDist μ μ m₁ m₂ n = 0 := by
  simp [approxCvmDist_def]

/-- Asymptotic numerical Cramér–von Mises distance to the standard normal distribution `N(0, 1)`
on `[-3, 3]` with `600` grid steps of width `1 / 100`. -/
noncomputable def asympCvmDist (μ : Measure ℝ) : ℝ :=
  approxCvmDist μ (gaussianReal 0 1) (-3) 3 600

/-- Definitional unfolding of `ProbabilityTheory.asympCvmDist`. -/
theorem asympCvmDist_def (μ : Measure ℝ) :
    asympCvmDist μ = approxCvmDist μ (gaussianReal 0 1) (-3) 3 600 :=
  rfl

/-- Explicit `1 / 100`-step sum formula for `ProbabilityTheory.asympCvmDist`. -/
theorem asympCvmDist_eq_sum (μ : Measure ℝ) :
    asympCvmDist μ =
      (1 / 100 : ℝ) *
        ∑ k ∈ Finset.Icc (1 : ℕ) 600,
          (cdf μ (-3 + (k : ℝ) / 100) - cdf (gaussianReal 0 1) (-3 + (k : ℝ) / 100)) ^ 2 := by
  rw [asympCvmDist_def, approxCvmDist_def]
  have hstep : (3 - (-3 : ℝ)) / (600 : ℕ) = 1 / 100 := by norm_num
  rw [hstep]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (-3 : ℝ) + 1 / 100 * (k : ℝ) = -3 + (k : ℝ) / 100 := by ring
  rw [hk]

/-- The asymptotic numerical Cramér–von Mises distance to `N(0, 1)` is nonnegative. -/
theorem asympCvmDist_nonneg (μ : Measure ℝ) : 0 ≤ asympCvmDist μ := by
  rw [asympCvmDist_def]
  exact approxCvmDist_nonneg (by norm_num) 600

end CvmDistance

end ProbabilityTheory

end Papers.arxiv_2503_12775
