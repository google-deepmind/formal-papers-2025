module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Travis E. Gibson, Sawal Acharya, "Regret
   Analysis: a control perspective", arXiv:2501.04572 (v3), https://arxiv.org/abs/2501.04572v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Online Regret, Gradient Descent, and Adaptive Control

Foundational definitions, structural unfolding lemmas, and Hilbert-space / matrix-quadratic
properties for Gibson and Acharya (`arXiv:2501.04572v3`), formalized under standard Lean axioms:

1. **Online regret and optimal static comparators**: `regretAgainst`, `regret`, and
   `IsOptimalComparator` over discrete horizons $t \in \{1, \dots, T\}$, horizon-splitting
   identities on `Finset.Icc 1 T`, zero-horizon vanishing, equality of `regret` and `regretAgainst`
   at an optimal comparator, and existence of optimal comparators on compact sets and closed
   bounded subsets of $\mathbb{R}^n$ under convex losses.
2. **Gradient descent update laws and trajectories**: unconstrained gradient descent (`gdStep`,
   `IsGdTraj`), projected gradient descent onto $\Theta$ via `Optimization.metricProj`
   (`projGdStep`, `IsProjGdTraj`), and leaky-integrator / $\sigma$-modification gradient descent
   (`sigmaModGain`, `leakyGdStep`, `IsLeakyGdTraj`), including trajectory feasibility on closed
   convex sets.
3. **Online linear regression, quadratic loss, and normalized learning rate**: linear and disturbed
   regression outputs (`linearModelOutput`, `disturbedLinearModelOutput`), half-squared error loss
   (`sqHalfLoss`), feature-normalized adaptive step size (`adaptiveLearningRate`), step-size
   bounds, global convexity, and exact Hilbert-space Fréchet derivative and gradient of
   `sqHalfLoss`.
4. **Online adaptive control LQR dynamics and stage cost**: discrete-time disturbed linear state
   transition (`lqrLinearStep`) and quadratic stage cost (`lqrStageCost`) on `EuclideanSpace`,
   non-negativity under positive semidefinite weights, and connection to `Matrix.lqrFiniteCost`.

## Main declarations

- `Papers.arxiv_2501_04572.finset_Icc_one_succ`,
  `Papers.arxiv_2501_04572.sum_Icc_one_succ`,
  `Papers.arxiv_2501_04572.regretAgainst`,
  `Papers.arxiv_2501_04572.regretAgainst_def`,
  `Papers.arxiv_2501_04572.regret`,
  `Papers.arxiv_2501_04572.regret_def`,
  `Papers.arxiv_2501_04572.IsOptimalComparator`,
  `Papers.arxiv_2501_04572.isOptimalComparator_def`,
  `Papers.arxiv_2501_04572.isOptimalComparator_iff`,
  `Papers.arxiv_2501_04572.regretAgainst_zero`,
  `Papers.arxiv_2501_04572.regret_zero`,
  `Papers.arxiv_2501_04572.regretAgainst_succ`,
  `Papers.arxiv_2501_04572.regret_eq_regretAgainst_of_isOptimalComparator`,
  `Papers.arxiv_2501_04572.exists_isOptimalComparator_of_isCompact`,
  `Papers.arxiv_2501_04572.exists_isOptimalComparator_of_convexOn`.
- `Papers.arxiv_2501_04572.sigmaModGain`,
  `Papers.arxiv_2501_04572.sigmaModGain_def`,
  `Papers.arxiv_2501_04572.sigmaModGain_of_mem`,
  `Papers.arxiv_2501_04572.sigmaModGain_of_notMem`,
  `Papers.arxiv_2501_04572.sigmaModGain_nonneg`,
  `Papers.arxiv_2501_04572.gdStep`,
  `Papers.arxiv_2501_04572.gdStep_def`,
  `Papers.arxiv_2501_04572.IsGdTraj`,
  `Papers.arxiv_2501_04572.isGdTraj_def`,
  `Papers.arxiv_2501_04572.isGdTraj_iff`,
  `Papers.arxiv_2501_04572.projGdStep`,
  `Papers.arxiv_2501_04572.projGdStep_def`,
  `Papers.arxiv_2501_04572.projGdStep_mem`,
  `Papers.arxiv_2501_04572.IsProjGdTraj`,
  `Papers.arxiv_2501_04572.isProjGdTraj_def`,
  `Papers.arxiv_2501_04572.isProjGdTraj_iff`,
  `Papers.arxiv_2501_04572.IsProjGdTraj.mem_of_one_le`,
  `Papers.arxiv_2501_04572.leakyGdStep`,
  `Papers.arxiv_2501_04572.leakyGdStep_def`,
  `Papers.arxiv_2501_04572.IsLeakyGdTraj`,
  `Papers.arxiv_2501_04572.isLeakyGdTraj_def`,
  `Papers.arxiv_2501_04572.isLeakyGdTraj_iff`.
- `Papers.arxiv_2501_04572.linearModelOutput`,
  `Papers.arxiv_2501_04572.linearModelOutput_def`,
  `Papers.arxiv_2501_04572.linearModelOutput_eq_dotProduct`,
  `Papers.arxiv_2501_04572.disturbedLinearModelOutput`,
  `Papers.arxiv_2501_04572.disturbedLinearModelOutput_def`,
  `Papers.arxiv_2501_04572.sqHalfLoss`,
  `Papers.arxiv_2501_04572.sqHalfLoss_def`,
  `Papers.arxiv_2501_04572.adaptiveLearningRate`,
  `Papers.arxiv_2501_04572.adaptiveLearningRate_def`,
  `Papers.arxiv_2501_04572.adaptiveLearningRate_pos`,
  `Papers.arxiv_2501_04572.adaptiveLearningRate_nonneg`,
  `Papers.arxiv_2501_04572.adaptiveLearningRate_le_div_m`,
  `Papers.arxiv_2501_04572.hasGradientAt_sqHalfLoss`,
  `Papers.arxiv_2501_04572.gradient_sqHalfLoss`,
  `Papers.arxiv_2501_04572.differentiableAt_sqHalfLoss`,
  `Papers.arxiv_2501_04572.convexOn_sqHalfLoss`.
- `Papers.arxiv_2501_04572.lqrLinearStep`,
  `Papers.arxiv_2501_04572.lqrLinearStep_def`,
  `Papers.arxiv_2501_04572.lqrStageCost`,
  `Papers.arxiv_2501_04572.lqrStageCost_def`,
  `Papers.arxiv_2501_04572.lqrStageCost_nonneg`,
  `Papers.arxiv_2501_04572.lqrFiniteCost_eq_sum_lqrStageCost`.

## Source correspondence

- Section 1, Definition 1, Equation (1) (`main.tex`, lines 118–123):
  `regretAgainst`, `regret`, `IsOptimalComparator`, `finset_Icc_one_succ`, `sum_Icc_one_succ`,
  `regretAgainst_zero`, `regret_zero`, `regretAgainst_succ`,
  `regret_eq_regretAgainst_of_isOptimalComparator`, `exists_isOptimalComparator_of_isCompact`,
  `exists_isOptimalComparator_of_convexOn`.
- Section 1, Equations (2)–(4) (lines 130–134) and
  Section 3, Equation (11) (lines 288–290):
  `gdStep`, `IsGdTraj`, `projGdStep`, `IsProjGdTraj`, `projGdStep_mem`,
  `IsProjGdTraj.mem_of_one_le`, `sigmaModGain`, `sigmaModGain_of_mem`,
  `sigmaModGain_of_notMem`, `sigmaModGain_nonneg`, `leakyGdStep`, `IsLeakyGdTraj`.
- Section 3, Equations (5)–(7) and (10) (lines 230–237, 284–286):
  `linearModelOutput`, `linearModelOutput_eq_dotProduct`, `disturbedLinearModelOutput`,
  `sqHalfLoss`, `adaptiveLearningRate`, `adaptiveLearningRate_pos`,
  `adaptiveLearningRate_nonneg`, `adaptiveLearningRate_le_div_m`, `hasGradientAt_sqHalfLoss`,
  `gradient_sqHalfLoss`, `differentiableAt_sqHalfLoss`, `convexOn_sqHalfLoss`.
- Section 4 (lines 314–321):
  `lqrLinearStep`, `lqrStageCost`, `lqrStageCost_nonneg`, `lqrFiniteCost_eq_sum_lqrStageCost`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2501_04572

/-! ### Online regret and optimal static comparators -/

section OnlineRegret

/-- Splitting the discrete horizon `Finset.Icc 1 (T + 1)` into `T + 1` and `Finset.Icc 1 T`. -/
theorem finset_Icc_one_succ (T : ℕ) :
    Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
  ext t
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

/-- Splitting a finite sum over `Finset.Icc 1 (T + 1)` at the final time step `T + 1`. -/
@[simp]
theorem sum_Icc_one_succ (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 (T + 1), f t = (∑ t ∈ Finset.Icc 1 T, f t) + f (T + 1) := by
  have hnot : T + 1 ∉ Finset.Icc 1 T := by simp
  rw [finset_Icc_one_succ, Finset.sum_insert hnot, add_comm]

/-- Cumulative regret of a parameter sequence `θhat` against a fixed comparator `θbar` over
discrete times `t ∈ {1, …, T}`. -/
noncomputable def regretAgainst {E : Type*} (ℓ : ℕ → E → ℝ) (θhat : ℕ → E) (θbar : E)
    (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, ℓ t (θhat t) - ∑ t ∈ Finset.Icc 1 T, ℓ t θbar

/-- Definitional unfolding of `regretAgainst`. -/
theorem regretAgainst_def {E : Type*} (ℓ : ℕ → E → ℝ) (θhat : ℕ → E) (θbar : E) (T : ℕ) :
    regretAgainst ℓ θhat θbar T =
      ∑ t ∈ Finset.Icc 1 T, ℓ t (θhat t) - ∑ t ∈ Finset.Icc 1 T, ℓ t θbar := by rfl

/-- Online regret of `θhat` over discrete times `t ∈ {1, …, T}` relative to the best fixed
comparator in `Θ`. -/
noncomputable def regret {E : Type*} (ℓ : ℕ → E → ℝ) (Θ : Set E) (θhat : ℕ → E) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, ℓ t (θhat t) - sInf ((fun θ ↦ ∑ t ∈ Finset.Icc 1 T, ℓ t θ) '' Θ)

/-- Definitional unfolding of `regret`. -/
theorem regret_def {E : Type*} (ℓ : ℕ → E → ℝ) (Θ : Set E) (θhat : ℕ → E) (T : ℕ) :
    regret ℓ Θ θhat T =
      ∑ t ∈ Finset.Icc 1 T, ℓ t (θhat t) - sInf ((fun θ ↦ ∑ t ∈ Finset.Icc 1 T, ℓ t θ) '' Θ) := by
  rfl

/-- Predicate stating that `θbar` belongs to `Θ` and minimizes the cumulative loss
`θ ↦ ∑ t ∈ Finset.Icc 1 T, ℓ t θ` over `Θ`. -/
def IsOptimalComparator {E : Type*} (ℓ : ℕ → E → ℝ) (Θ : Set E) (T : ℕ) (θbar : E) : Prop :=
  θbar ∈ Θ ∧ IsMinOn (fun θ ↦ ∑ t ∈ Finset.Icc 1 T, ℓ t θ) Θ θbar

/-- Definitional unfolding of `IsOptimalComparator`. -/
theorem isOptimalComparator_def {E : Type*} (ℓ : ℕ → E → ℝ) (Θ : Set E) (T : ℕ) (θbar : E) :
    IsOptimalComparator ℓ Θ T θbar =
      (θbar ∈ Θ ∧ IsMinOn (fun θ ↦ ∑ t ∈ Finset.Icc 1 T, ℓ t θ) Θ θbar) := by rfl

/-- Characterization of `IsOptimalComparator`. -/
@[simp, grind =]
theorem isOptimalComparator_iff {E : Type*} {ℓ : ℕ → E → ℝ} {Θ : Set E} {T : ℕ} {θbar : E} :
    IsOptimalComparator ℓ Θ T θbar ↔
      θbar ∈ Θ ∧ IsMinOn (fun θ ↦ ∑ t ∈ Finset.Icc 1 T, ℓ t θ) Θ θbar := by rfl

/-- At horizon `T = 0`, `regretAgainst` vanishes. -/
@[simp]
theorem regretAgainst_zero {E : Type*} (ℓ : ℕ → E → ℝ) (θhat : ℕ → E) (θbar : E) :
    regretAgainst ℓ θhat θbar 0 = 0 := by
  simp [regretAgainst_def]

/-- At horizon `T = 0`, `regret` vanishes for every comparator set `Θ`. -/
@[simp]
theorem regret_zero {E : Type*} (ℓ : ℕ → E → ℝ) (Θ : Set E) (θhat : ℕ → E) :
    regret ℓ Θ θhat 0 = 0 := by
  rw [regret_def]
  simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, zero_sub, neg_eq_zero]
  by_cases hΘ : Θ.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hΘ
    have himg : ((fun _ : E ↦ (0 : ℝ)) '' Θ) = {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
    rw [himg, csInf_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hΘ, Set.image_empty, Real.sInf_empty]

/-- One-step horizon extension for `regretAgainst`. -/
theorem regretAgainst_succ {E : Type*} (ℓ : ℕ → E → ℝ) (θhat : ℕ → E) (θbar : E) (T : ℕ) :
    regretAgainst ℓ θhat θbar (T + 1) =
      regretAgainst ℓ θhat θbar T + (ℓ (T + 1) (θhat (T + 1)) - ℓ (T + 1) θbar) := by
  simp only [regretAgainst_def, sum_Icc_one_succ]
  ring

/-- When `θbar` is an optimal comparator on `Θ` over `{1, …, T}`, `regret` equals
`regretAgainst` with comparator `θbar`. -/
theorem regret_eq_regretAgainst_of_isOptimalComparator {E : Type*} {ℓ : ℕ → E → ℝ}
    {Θ : Set E} {T : ℕ} {θbar : E} (h : IsOptimalComparator ℓ Θ T θbar) (θhat : ℕ → E) :
    regret ℓ Θ θhat T = regretAgainst ℓ θhat θbar T := by
  rw [regret_def, regretAgainst_def]
  congr 1
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨∑ t ∈ Finset.Icc 1 T, ℓ t θbar, by
      rintro _ ⟨θ, hθ, rfl⟩
      exact h.2 hθ⟩ ⟨θbar, h.1, rfl⟩
  · refine le_csInf ⟨∑ t ∈ Finset.Icc 1 T, ℓ t θbar, ⟨θbar, h.1, rfl⟩⟩ ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact h.2 hθ

/-- Existence of an optimal comparator on any nonempty compact set `Θ` when each stage loss
`ℓ t` (`1 ≤ t ≤ T`) is continuous on `Θ`. -/
theorem exists_isOptimalComparator_of_isCompact {E : Type*} [TopologicalSpace E]
    {ℓ : ℕ → E → ℝ} {Θ : Set E} {T : ℕ} (hne : Θ.Nonempty) (hcomp : IsCompact Θ)
    (hcont : ∀ t ∈ Finset.Icc 1 T, ContinuousOn (ℓ t) Θ) :
    ∃ θbar, IsOptimalComparator ℓ Θ T θbar := by
  have hsum : ContinuousOn (fun θ ↦ ∑ t ∈ Finset.Icc 1 T, ℓ t θ) Θ := by
    have hgen : ∀ s : Finset ℕ, (∀ t ∈ s, ContinuousOn (ℓ t) Θ) →
        ContinuousOn (fun θ ↦ ∑ t ∈ s, ℓ t θ) Θ := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simpa using continuousOn_const
      | @insert a s ha ih =>
        intro hs
        have h1 : ContinuousOn (ℓ a) Θ := hs a (Finset.mem_insert_self a s)
        have h2 : ContinuousOn (fun θ ↦ ∑ t ∈ s, ℓ t θ) Θ :=
          ih fun t ht ↦ hs t (Finset.mem_insert_of_mem ht)
        simpa only [Finset.sum_insert ha, Pi.add_def] using h1.add h2
    exact hgen (Finset.Icc 1 T) hcont
  obtain ⟨θbar, hθbar, hmin⟩ := hcomp.exists_isMinOn hne hsum
  exact ⟨θbar, hθbar, hmin⟩

/-- Existence of an optimal comparator on any nonempty closed bounded subset `Θ` of
`EuclideanSpace ℝ (Fin n)` when each stage loss `ℓ t` (`1 ≤ t ≤ T`) is convex on `Set.univ`. -/
theorem exists_isOptimalComparator_of_convexOn {n : ℕ} {ℓ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {T : ℕ} (hne : Θ.Nonempty) (hclosed : IsClosed Θ)
    (hbounded : Bornology.IsBounded Θ)
    (hconv : ∀ t ∈ Finset.Icc 1 T, ConvexOn ℝ Set.univ (ℓ t)) :
    ∃ θbar, IsOptimalComparator ℓ Θ T θbar :=
  exists_isOptimalComparator_of_isCompact hne
    (Metric.isCompact_of_isClosed_isBounded hclosed hbounded)
    fun t ht ↦ (hconv t ht).locallyLipschitz.continuous.continuousOn

end OnlineRegret

/-! ### Gradient descent update laws and trajectories -/

section SigmaModification

/-- Switching gain for the $\sigma$-modification (leaky integrator) update rule: `0` when `θ ∈ Θ`
and `σ` otherwise. -/
noncomputable def sigmaModGain {E : Type*} (Θ : Set E) (σ : ℝ) (θ : E) : ℝ :=
  @ite ℝ (θ ∈ Θ) (Classical.propDecidable _) 0 σ

/-- Definitional unfolding of `sigmaModGain`. -/
theorem sigmaModGain_def {E : Type*} (Θ : Set E) (σ : ℝ) (θ : E) :
    sigmaModGain Θ σ θ = @ite ℝ (θ ∈ Θ) (Classical.propDecidable _) 0 σ := by rfl

/-- Inside `Θ`, `sigmaModGain Θ σ θ` vanishes. -/
@[simp, grind =]
theorem sigmaModGain_of_mem {E : Type*} {Θ : Set E} (σ : ℝ) {θ : E} (hθ : θ ∈ Θ) :
    sigmaModGain Θ σ θ = 0 := by
  rw [sigmaModGain_def]
  exact ite_eq_left hθ

/-- Outside `Θ`, `sigmaModGain Θ σ θ` equals `σ`. -/
@[simp, grind =]
theorem sigmaModGain_of_notMem {E : Type*} {Θ : Set E} (σ : ℝ) {θ : E} (hθ : θ ∉ Θ) :
    sigmaModGain Θ σ θ = σ := by
  rw [sigmaModGain_def]
  exact ite_eq_right hθ

/-- Non-negativity of `sigmaModGain Θ σ θ` whenever `0 ≤ σ`. -/
@[simp]
theorem sigmaModGain_nonneg {E : Type*} (Θ : Set E) {σ : ℝ} (hσ : 0 ≤ σ) (θ : E) :
    0 ≤ sigmaModGain Θ σ θ := by
  by_cases hθ : θ ∈ Θ <;> simp [hθ, hσ]

end SigmaModification

section GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Single unconstrained gradient descent update `θ - η • gradient ℓ θ`. -/
noncomputable def gdStep (ℓ : E → ℝ) (η : ℝ) (θ : E) : E :=
  θ - η • gradient ℓ θ

/-- Definitional unfolding of `gdStep`. -/
theorem gdStep_def (ℓ : E → ℝ) (η : ℝ) (θ : E) :
    gdStep ℓ η θ = θ - η • gradient ℓ θ := by rfl

/-- Predicate stating that `θhat` follows unconstrained gradient descent updates for `t ≥ 1`. -/
def IsGdTraj (ℓ : ℕ → E → ℝ) (η : ℕ → ℝ) (θhat : ℕ → E) : Prop :=
  ∀ t : ℕ, 1 ≤ t → θhat (t + 1) = gdStep (ℓ t) (η t) (θhat t)

/-- Definitional unfolding of `IsGdTraj`. -/
theorem isGdTraj_def (ℓ : ℕ → E → ℝ) (η : ℕ → ℝ) (θhat : ℕ → E) :
    IsGdTraj ℓ η θhat = (∀ t : ℕ, 1 ≤ t → θhat (t + 1) = gdStep (ℓ t) (η t) (θhat t)) := by rfl

/-- Characterization of `IsGdTraj`. -/
@[simp, grind =]
theorem isGdTraj_iff {ℓ : ℕ → E → ℝ} {η : ℕ → ℝ} {θhat : ℕ → E} :
    IsGdTraj ℓ η θhat ↔ ∀ t : ℕ, 1 ≤ t → θhat (t + 1) = gdStep (ℓ t) (η t) (θhat t) := by rfl

/-- Single projected gradient descent update `Optimization.metricProj Θ (θ - η • gradient ℓ θ)`. -/
noncomputable def projGdStep (Θ : Set E) (ℓ : E → ℝ) (η : ℝ) (θ : E) : E :=
  Optimization.metricProj Θ (θ - η • gradient ℓ θ)

/-- Definitional unfolding of `projGdStep`. -/
theorem projGdStep_def (Θ : Set E) (ℓ : E → ℝ) (η : ℝ) (θ : E) :
    projGdStep Θ ℓ η θ = Optimization.metricProj Θ (θ - η • gradient ℓ θ) := by rfl

/-- Every projected gradient descent step lands inside `Θ` when `Θ` is nonempty, closed, and
convex. -/
theorem projGdStep_mem {Θ : Set E} (hne : Θ.Nonempty) (hclosed : IsClosed Θ)
    (hconv : Convex ℝ Θ) (ℓ : E → ℝ) (η : ℝ) (θ : E) :
    projGdStep Θ ℓ η θ ∈ Θ := by
  exact Optimization.metricProj_mem hne hclosed hconv (θ - η • gradient ℓ θ)

/-- Predicate stating that `θhat` follows projected gradient descent updates onto `Θ` for
`t ≥ 1`. -/
def IsProjGdTraj (Θ : Set E) (ℓ : ℕ → E → ℝ) (η : ℕ → ℝ) (θhat : ℕ → E) : Prop :=
  ∀ t : ℕ, 1 ≤ t → θhat (t + 1) = projGdStep Θ (ℓ t) (η t) (θhat t)

/-- Definitional unfolding of `IsProjGdTraj`. -/
theorem isProjGdTraj_def (Θ : Set E) (ℓ : ℕ → E → ℝ) (η : ℕ → ℝ) (θhat : ℕ → E) :
    IsProjGdTraj Θ ℓ η θhat =
      (∀ t : ℕ, 1 ≤ t → θhat (t + 1) = projGdStep Θ (ℓ t) (η t) (θhat t)) := by rfl

/-- Characterization of `IsProjGdTraj`. -/
@[simp, grind =]
theorem isProjGdTraj_iff {Θ : Set E} {ℓ : ℕ → E → ℝ} {η : ℕ → ℝ} {θhat : ℕ → E} :
    IsProjGdTraj Θ ℓ η θhat ↔
      ∀ t : ℕ, 1 ≤ t → θhat (t + 1) = projGdStep Θ (ℓ t) (η t) (θhat t) := by rfl

/-- Invariance of a closed convex constraint set `Θ` along any projected gradient descent
trajectory initialized in `Θ` at `t = 1`. -/
theorem IsProjGdTraj.mem_of_one_le {Θ : Set E} {ℓ : ℕ → E → ℝ} {η : ℕ → ℝ} {θhat : ℕ → E}
    (htraj : IsProjGdTraj Θ ℓ η θhat) (hclosed : IsClosed Θ) (hconv : Convex ℝ Θ)
    (h1 : θhat 1 ∈ Θ) : ∀ t : ℕ, 1 ≤ t → θhat t ∈ Θ := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h1
  | succ k hk ih =>
    rw [htraj k hk]
    exact projGdStep_mem ⟨θhat 1, h1⟩ hclosed hconv (ℓ k) (η k) (θhat k)

/-- Single leaky-integrator gradient descent update `θ - η • gradient ℓ θ - σt • θ`. -/
noncomputable def leakyGdStep (ℓ : E → ℝ) (η σt : ℝ) (θ : E) : E :=
  θ - η • gradient ℓ θ - σt • θ

/-- Definitional unfolding of `leakyGdStep`. -/
theorem leakyGdStep_def (ℓ : E → ℝ) (η σt : ℝ) (θ : E) :
    leakyGdStep ℓ η σt θ = θ - η • gradient ℓ θ - σt • θ := by rfl

/-- Predicate stating that `θhat` follows leaky-integrator gradient descent with switching gain
`sigmaModGain Θ σ (θhat t)` for `t ≥ 1`. -/
def IsLeakyGdTraj (Θ : Set E) (ℓ : ℕ → E → ℝ) (η : ℕ → ℝ) (σ : ℝ) (θhat : ℕ → E) : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    θhat (t + 1) = leakyGdStep (ℓ t) (η t) (sigmaModGain Θ σ (θhat t)) (θhat t)

/-- Definitional unfolding of `IsLeakyGdTraj`. -/
theorem isLeakyGdTraj_def (Θ : Set E) (ℓ : ℕ → E → ℝ) (η : ℕ → ℝ) (σ : ℝ) (θhat : ℕ → E) :
    IsLeakyGdTraj Θ ℓ η σ θhat =
      (∀ t : ℕ, 1 ≤ t →
        θhat (t + 1) = leakyGdStep (ℓ t) (η t) (sigmaModGain Θ σ (θhat t)) (θhat t)) := by rfl

/-- Characterization of `IsLeakyGdTraj`. -/
@[simp, grind =]
theorem isLeakyGdTraj_iff {Θ : Set E} {ℓ : ℕ → E → ℝ} {η : ℕ → ℝ} {σ : ℝ} {θhat : ℕ → E} :
    IsLeakyGdTraj Θ ℓ η σ θhat ↔
      ∀ t : ℕ, 1 ≤ t →
        θhat (t + 1) = leakyGdStep (ℓ t) (η t) (sigmaModGain Θ σ (θhat t)) (θhat t) := by rfl

end GradientDescent

/-! ### Online linear regression, quadratic loss, and normalized learning rate -/

section OnlineRegression

/-- Linear regression model output `⟪θ, x⟫_ℝ` for parameter `θ` and regressor `x`. -/
noncomputable def linearModelOutput {n : ℕ} (θ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪θ, x⟫_ℝ

/-- Definitional unfolding of `linearModelOutput`. -/
theorem linearModelOutput_def {n : ℕ} (θ x : EuclideanSpace ℝ (Fin n)) :
    linearModelOutput θ x = ⟪θ, x⟫_ℝ := by rfl

/-- Identification of `linearModelOutput θ x` with the coordinate dot product `θ.ofLp ⬝ᵥ x.ofLp`. -/
theorem linearModelOutput_eq_dotProduct {n : ℕ} (θ x : EuclideanSpace ℝ (Fin n)) :
    linearModelOutput θ x = dotProduct θ.ofLp x.ofLp := by
  rw [linearModelOutput_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Disturbed linear regression output `⟪θ, x⟫_ℝ + d`. -/
noncomputable def disturbedLinearModelOutput {n : ℕ} (θ x : EuclideanSpace ℝ (Fin n)) (d : ℝ) :
    ℝ :=
  ⟪θ, x⟫_ℝ + d

/-- Definitional unfolding of `disturbedLinearModelOutput`. -/
theorem disturbedLinearModelOutput_def {n : ℕ} (θ x : EuclideanSpace ℝ (Fin n)) (d : ℝ) :
    disturbedLinearModelOutput θ x d = ⟪θ, x⟫_ℝ + d := by rfl

/-- Half-squared prediction loss `(1 / 2) * (⟪θ, x⟫_ℝ - y) ^ 2` for linear regression. -/
noncomputable def sqHalfLoss {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (⟪θ, x⟫_ℝ - y) ^ 2

/-- Definitional unfolding of `sqHalfLoss`. -/
theorem sqHalfLoss_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    sqHalfLoss x y θ = (1 / 2 : ℝ) * (⟪θ, x⟫_ℝ - y) ^ 2 := by rfl

/-- Feature-normalized adaptive learning rate `α / (m + ⟪x, x⟫_ℝ)`. -/
noncomputable def adaptiveLearningRate {n : ℕ} (α m : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  α / (m + ⟪x, x⟫_ℝ)

/-- Definitional unfolding of `adaptiveLearningRate`. -/
theorem adaptiveLearningRate_def {n : ℕ} (α m : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    adaptiveLearningRate α m x = α / (m + ⟪x, x⟫_ℝ) := by rfl

/-- Strict positivity of `adaptiveLearningRate α m x` when `0 < α` and `0 < m`. -/
theorem adaptiveLearningRate_pos {n : ℕ} {α m : ℝ} (hα : 0 < α) (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < adaptiveLearningRate α m x := by
  exact div_pos hα (add_pos_of_pos_of_nonneg hm real_inner_self_nonneg)

/-- Non-negativity of `adaptiveLearningRate α m x` when `0 ≤ α` and `0 < m`. -/
theorem adaptiveLearningRate_nonneg {n : ℕ} {α m : ℝ} (hα : 0 ≤ α) (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ adaptiveLearningRate α m x := by
  exact div_nonneg hα (add_pos_of_pos_of_nonneg hm real_inner_self_nonneg).le

/-- Upper bound `adaptiveLearningRate α m x ≤ α / m` when `0 ≤ α` and `0 < m`. -/
theorem adaptiveLearningRate_le_div_m {n : ℕ} {α m : ℝ} (hα : 0 ≤ α) (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin n)) :
    adaptiveLearningRate α m x ≤ α / m := by
  exact div_le_div_of_nonneg_left hα hm (le_add_of_nonneg_right real_inner_self_nonneg)

/-- Exact Hilbert-space gradient of `sqHalfLoss x y` at `θ`: `(⟪θ, x⟫_ℝ - y) • x`. -/
theorem hasGradientAt_sqHalfLoss {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (sqHalfLoss x y) ((⟪θ, x⟫_ℝ - y) • x) θ := by
  have hfun : sqHalfLoss x y = fun w ↦ (1 / 2 : ℝ) * (innerSL ℝ x w - y) ^ 2 := by
    ext w
    simp [sqHalfLoss_def, real_inner_comm]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hf := ((((innerSL ℝ x).hasFDerivAt (x := θ)).sub_const y).pow 2).const_mul (1 / 2 : ℝ)
  convert hf using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_smul_left, real_inner_comm x θ]
  ring

/-- Closed-form gradient evaluation `gradient (sqHalfLoss x y) θ = (⟪θ, x⟫_ℝ - y) • x`. -/
@[simp]
theorem gradient_sqHalfLoss {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    gradient (sqHalfLoss x y) θ = (⟪θ, x⟫_ℝ - y) • x :=
  (hasGradientAt_sqHalfLoss x y θ).gradient

/-- Differentiability of `sqHalfLoss x y` at every parameter `θ`. -/
@[simp]
theorem differentiableAt_sqHalfLoss {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (sqHalfLoss x y) θ :=
  (hasGradientAt_sqHalfLoss x y θ).differentiableAt

/-- Global convexity of the quadratic regression loss `sqHalfLoss x y` on `Set.univ`. -/
theorem convexOn_sqHalfLoss {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    ConvexOn ℝ Set.univ (sqHalfLoss x y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [sqHalfLoss_def, inner_add_left, real_inner_smul_left, smul_eq_mul]
  have hlin : a * ⟪θ₁, x⟫_ℝ + b * ⟪θ₂, x⟫_ℝ - y =
      a * (⟪θ₁, x⟫_ℝ - y) + b * (⟪θ₂, x⟫_ℝ - y) := by
    calc a * ⟪θ₁, x⟫_ℝ + b * ⟪θ₂, x⟫_ℝ - y
      _ = a * ⟪θ₁, x⟫_ℝ + b * ⟪θ₂, x⟫_ℝ - (a + b) * y := by rw [hab, one_mul]
      _ = a * (⟪θ₁, x⟫_ℝ - y) + b * (⟪θ₂, x⟫_ℝ - y) := by ring
  rw [hlin]
  have hsq : 0 ≤ a * b * ((⟪θ₁, x⟫_ℝ - y) - (⟪θ₂, x⟫_ℝ - y)) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid : a * ((1 / 2 : ℝ) * (⟪θ₁, x⟫_ℝ - y) ^ 2) + b * ((1 / 2 : ℝ) * (⟪θ₂, x⟫_ℝ - y) ^ 2) -
      (1 / 2 : ℝ) * (a * (⟪θ₁, x⟫_ℝ - y) + b * (⟪θ₂, x⟫_ℝ - y)) ^ 2 =
      (1 / 2 : ℝ) * (a * b * ((⟪θ₁, x⟫_ℝ - y) - (⟪θ₂, x⟫_ℝ - y)) ^ 2 +
        (1 - (a + b)) * (a * (⟪θ₁, x⟫_ℝ - y) ^ 2 + b * (⟪θ₂, x⟫_ℝ - y) ^ 2)) := by ring
  exact sub_nonneg.mp (by rw [hid, hab, sub_self, zero_mul, add_zero]; linarith)

end OnlineRegression

/-! ### Online adaptive control LQR dynamics and quadratic cost -/

section OnlineAdaptiveControl

/-- Discrete-time disturbed linear state transition `x_{t+1} = A x_t + B u_t + w_t` on
`EuclideanSpace`. -/
noncomputable def lqrLinearStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp + w.ofLp)

/-- Definitional unfolding of `lqrLinearStep`. -/
theorem lqrLinearStep_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) :
    lqrLinearStep A B x u w = WithLp.toLp 2 (A *ᵥ x.ofLp + B *ᵥ u.ofLp + w.ofLp) := by rfl

/-- Quadratic LQR stage cost `xᵀ Q x + uᵀ R u` on `EuclideanSpace`. -/
noncomputable def lqrStageCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    ℝ :=
  dotProduct x.ofLp (Q *ᵥ x.ofLp) + dotProduct u.ofLp (R *ᵥ u.ofLp)

/-- Definitional unfolding of `lqrStageCost`. -/
theorem lqrStageCost_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    lqrStageCost Q R x u =
      dotProduct x.ofLp (Q *ᵥ x.ofLp) + dotProduct u.ofLp (R *ᵥ u.ofLp) := by rfl

/-- Non-negativity of `lqrStageCost Q R x u` under positive semidefinite weights `Q` and `R`. -/
theorem lqrStageCost_nonneg {n m : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ lqrStageCost Q R x u := by
  rw [lqrStageCost_def]
  exact add_nonneg
    (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x.ofLp)
    (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u.ofLp)

/-- Identification of the stage sum in `Matrix.lqrFiniteCost` with `lqrStageCost`. -/
theorem lqrFiniteCost_eq_sum_lqrStageCost {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Pf : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    Matrix.lqrFiniteCost A B Q R Pf N x₀ u =
      (∑ k ∈ Finset.range N,
        lqrStageCost Q R (WithLp.toLp 2 (Matrix.controlTrajectory A B x₀ u k))
          (WithLp.toLp 2 (u k))) +
      dotProduct (Matrix.controlTrajectory A B x₀ u N)
        (Pf *ᵥ Matrix.controlTrajectory A B x₀ u N) := by rfl

end OnlineAdaptiveControl

end Papers.arxiv_2501_04572
