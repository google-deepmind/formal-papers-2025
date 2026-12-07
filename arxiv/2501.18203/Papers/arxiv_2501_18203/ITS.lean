module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yajing Chen, Yanrong Li, Xiao-Lin Wang,
   Zhi-Sheng Ye, "Joint Bundle Design and Pricing for Extended Warranty Providers Servicing
   Multi-Tier Products", arXiv:2501.18203v2, https://arxiv.org/abs/2501.18203v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.BigM.Sos1McCormick
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Convex.PerspectiveCut.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2501_18203.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative Two-Stage (ITS) Algorithm, Subproblem MISOCPs, and Benchmarks

Formalizes Section 4.2, Appendix A, and Appendix B of Chen, Li, Wang, and Ye (`arXiv:2501.18203v2`):

- **Step 1 & Step 2 subproblems**: `IsStep1Optimal` (EW design), `IsStep2Optimal` (EW pricing),
  finiteness of feasible sets (`finite_designFeasible`, `finite_pricingFeasible`,
  `finite_range_jdpewObj_feasible`), and existence (`exists_isStep1Optimal`,
  `exists_isStep2Optimal`).
- **ITS / BCD Algorithm 1**: `IsITSTrajectory`, `itsIterate` with stay-put tie-breaking, monotone
  ascent, finite-step stabilization and convergence (Proposition 3), iterate stabilization within
  objective-image cardinality (`itsIterate_stabilizes_within_card`), and block optimality within
  iteration (Proposition 4).
- **Appendix A subproblem MISOCPs**: rotated SOC equivalence, Step 1 (`JDPEW'`), Step 2
  (`JDPEW''`), and exact equivalence theorems under `HasValidDomain` + `∀ j, 0 ≤ RHat M j` and
  (with tight cone equality `t_j * w_j = 1`) under `HasTightConicDomain`.
- **Appendix B benchmarks**: `BM-1`–`BM-3` models and profit domination relative to `JDPEW`.
- **Non-vacuity witness**: instantiates `itsIterate` and `BM-1`–`BM-3` on `sampleParams`.

## Source correspondence

Corresponds to `IISE-Trans.tex` (`arXiv:2501.18203v2`): Section 4.2
(`IISE-Trans.tex:481–555`), Appendix A (`IISE-Trans.tex:967–1080`), and Appendix B
(`IISE-Trans.tex:1086–1196`).
-/

public section

namespace Papers.arxiv_2501_18203

open Optimization PaperLib.Optimization

section StepSubproblems

/-- Optimality of `(X, y)` for the Step 1 (EW Design) subproblem at fixed prices `P`. -/
def IsStep1Optimal {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P : 𝒩 → ℳ → ℝ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) : Prop :=
  IsDesignFeasible M X y ∧
  ∀ X' y', IsDesignFeasible M X' y' → jdpewObj M X' y' P ≤ jdpewObj M X y P

/-- Definitional unfolding of `IsStep1Optimal`. -/
lemma isStep1Optimal_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P : 𝒩 → ℳ → ℝ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) :
    IsStep1Optimal M P X y = (IsDesignFeasible M X y ∧
      ∀ X' y', IsDesignFeasible M X' y' → jdpewObj M X' y' P ≤ jdpewObj M X y P) := by rfl

/-- Equivalence characterization of `IsStep1Optimal`. -/
@[simp]
lemma isStep1Optimal_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {P : 𝒩 → ℳ → ℝ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} :
    IsStep1Optimal M P X y ↔ IsDesignFeasible M X y ∧
      ∀ X' y', IsDesignFeasible M X' y' → jdpewObj M X' y' P ≤ jdpewObj M X y P := Iff.rfl

/-- Optimality of `(Z, P)` for the Step 2 (EW Pricing) subproblem at fixed design `(X, y)`. -/
def IsStep2Optimal {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ)
    (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) : Prop :=
  IsPricingFeasible M Z P ∧
  ∀ Z' P', IsPricingFeasible M Z' P' → jdpewObj M X y P' ≤ jdpewObj M X y P

/-- Definitional unfolding of `IsStep2Optimal`. -/
lemma isStep2Optimal_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ)
    (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) :
    IsStep2Optimal M X y Z P = (IsPricingFeasible M Z P ∧
      ∀ Z' P', IsPricingFeasible M Z' P' → jdpewObj M X y P' ≤ jdpewObj M X y P) := by rfl

/-- Equivalence characterization of `IsStep2Optimal`. -/
@[simp]
lemma isStep2Optimal_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ}
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    IsStep2Optimal M X y Z P ↔ IsPricingFeasible M Z P ∧
      ∀ Z' P', IsPricingFeasible M Z' P' → jdpewObj M X y P' ≤ jdpewObj M X y P := Iff.rfl

private def boolToReal (b : Bool) : ℝ := if b then 1 else 0

private def designOfBool {𝒩 ℳ : Type*}
    (p : (𝒩 → ℳ → Bool) × (𝒩 → Bool)) : (𝒩 → ℳ → ℝ) × (𝒩 → ℝ) :=
  (fun i j ↦ boolToReal (p.1 i j), fun i ↦ boolToReal (p.2 i))

private def pricingOfBool {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (bZ : 𝒩 → ℒ → Bool) : (𝒩 → ℒ → ℝ) × (𝒩 → ℳ → ℝ) :=
  let Z : 𝒩 → ℒ → ℝ := fun i h ↦ boolToReal (bZ i h)
  (Z, bundlePrice M Z)

private lemma mem_range_designOfBool_of_feasible {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ}
    (hD : IsDesignFeasible M X y) :
    (X, y) ∈ Set.range (designOfBool (𝒩 := 𝒩) (ℳ := ℳ)) := by
  classical
  rw [isDesignFeasible_iff] at hD
  refine ⟨(fun i j ↦ decide (X i j = 1), fun i ↦ decide (y i = 1)), ?_⟩
  ext i j
  · rcases (isBinary_iff _).mp (hD.2.2.2 i j) with h0 | h1
    · simp [designOfBool, boolToReal, h0]
    · simp [designOfBool, boolToReal, h1]
  · rcases (isBinary_iff _).mp (hD.2.2.1 i) with h0 | h1
    · simp [designOfBool, boolToReal, h0]
    · simp [designOfBool, boolToReal, h1]

private lemma mem_range_pricingOfBool_of_feasible {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hP : IsPricingFeasible M Z P) :
    (Z, P) ∈ Set.range (pricingOfBool M) := by
  classical
  rw [isPricingFeasible_iff] at hP
  refine ⟨fun i h ↦ decide (Z i h = 1), ?_⟩
  have hZeq : (fun i h ↦ boolToReal (decide (Z i h = 1))) = Z := by
    funext i h
    rcases (isBinary_iff _).mp (((isSos1_iff _).mp (hP.1 i)).1 h) with h0 | h1
    · simp [boolToReal, h0]
    · simp [boolToReal, h1]
  refine Prod.ext hZeq ?_
  funext i j
  dsimp only [pricingOfBool]
  rw [hZeq, hP.2.2.1 i j]

/-- The design feasible set of `JDPEW` is finite. -/
theorem finite_designFeasible {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Finite ℳ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) :
    ({p : (𝒩 → ℳ → ℝ) × (𝒩 → ℝ) | IsDesignFeasible M p.1 p.2}).Finite :=
  (Set.finite_range (designOfBool (𝒩 := 𝒩) (ℳ := ℳ))).subset fun _ hp ↦
    mem_range_designOfBool_of_feasible (M := M) hp

/-- The pricing feasible set of `JDPEW` is finite. -/
theorem finite_pricingFeasible {𝒩 ℳ 𝒲 ℒ : Type*} [Finite 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) :
    ({q : (𝒩 → ℒ → ℝ) × (𝒩 → ℳ → ℝ) | IsPricingFeasible M q.1 q.2}).Finite :=
  (Set.finite_range (pricingOfBool M)).subset fun _ hq ↦
    mem_range_pricingOfBool_of_feasible hq

/-- The image of `jdpewObj` over all feasible solutions `(X, y, Z, P)` is a finite set of reals. -/
theorem finite_range_jdpewObj_feasible {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) :
    ({v : ℝ | ∃ X y Z P, IsJDPEWFeasible M X y Z P ∧ v = jdpewObj M X y P}).Finite := by
  let f : ((𝒩 → ℳ → Bool) × (𝒩 → Bool)) × (𝒩 → ℒ → Bool) → ℝ := fun q ↦
    jdpewObj M (designOfBool q.1).1 (designOfBool q.1).2 (pricingOfBool M q.2).2
  refine (Set.finite_range f).subset ?_
  rintro v ⟨X, y, Z, P, hfeas, rfl⟩
  rw [isJDPEWFeasible_iff] at hfeas
  obtain ⟨bD, hbD⟩ := mem_range_designOfBool_of_feasible hfeas.1
  obtain ⟨bP, hbP⟩ := mem_range_pricingOfBool_of_feasible hfeas.2
  refine ⟨(bD, bP), ?_⟩
  dsimp only [f]
  rw [hbD, hbP]

/-- Whenever the design feasible set is nonempty, Step 1 admits an optimal solution. -/
theorem exists_isStep1Optimal {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P : 𝒩 → ℳ → ℝ)
    (hne : ∃ X₀ y₀, IsDesignFeasible M X₀ y₀) : ∃ X y, IsStep1Optimal M P X y := by
  classical
  have hfin := finite_designFeasible M
  obtain ⟨X₀, y₀, h₀⟩ := hne
  obtain ⟨⟨X, y⟩, hmem, hmax⟩ := Finset.exists_max_image hfin.toFinset
    (fun p ↦ jdpewObj M p.1 p.2 P) ⟨(X₀, y₀), hfin.mem_toFinset.mpr h₀⟩
  exact ⟨X, y, hfin.mem_toFinset.mp hmem,
    fun X' y' h' ↦ hmax (X', y') (hfin.mem_toFinset.mpr h')⟩

/-- Whenever the pricing feasible set is nonempty, Step 2 admits an optimal solution. -/
theorem exists_isStep2Optimal {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ)
    (hne : ∃ Z₀ P₀, IsPricingFeasible M Z₀ P₀) : ∃ Z P, IsStep2Optimal M X y Z P := by
  classical
  have hfin := finite_pricingFeasible M
  obtain ⟨Z₀, P₀, h₀⟩ := hne
  obtain ⟨⟨Z, P⟩, hmem, hmax⟩ := Finset.exists_max_image hfin.toFinset
    (fun q ↦ jdpewObj M X y q.2) ⟨(Z₀, P₀), hfin.mem_toFinset.mpr h₀⟩
  exact ⟨Z, P, hfin.mem_toFinset.mp hmem,
    fun Z' P' h' ↦ hmax (Z', P') (hfin.mem_toFinset.mpr h')⟩

end StepSubproblems

section ITSAlgorithm

/-- Predicate characterizing an ITS / BCD trajectory (Algorithm 1): feasible initialization followed
by alternating exact solves of Step 1 and Step 2. -/
def IsITSTrajectory {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : ℕ → 𝒩 → ℳ → ℝ) (y : ℕ → 𝒩 → ℝ)
    (Z : ℕ → 𝒩 → ℒ → ℝ) (P : ℕ → 𝒩 → ℳ → ℝ) : Prop :=
  IsJDPEWFeasible M (X 0) (y 0) (Z 0) (P 0) ∧
  ∀ α : ℕ, IsStep1Optimal M (P α) (X (α + 1)) (y (α + 1)) ∧
    IsStep2Optimal M (X (α + 1)) (y (α + 1)) (Z (α + 1)) (P (α + 1))

/-- Definitional unfolding of `IsITSTrajectory`. -/
lemma isITSTrajectory_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : ℕ → 𝒩 → ℳ → ℝ) (y : ℕ → 𝒩 → ℝ)
    (Z : ℕ → 𝒩 → ℒ → ℝ) (P : ℕ → 𝒩 → ℳ → ℝ) :
    IsITSTrajectory M X y Z P = (IsJDPEWFeasible M (X 0) (y 0) (Z 0) (P 0) ∧
      ∀ α : ℕ, IsStep1Optimal M (P α) (X (α + 1)) (y (α + 1)) ∧
        IsStep2Optimal M (X (α + 1)) (y (α + 1)) (Z (α + 1)) (P (α + 1))) := by rfl

/-- Equivalence characterization of `IsITSTrajectory`. -/
@[simp]
lemma isITSTrajectory_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : ℕ → 𝒩 → ℳ → ℝ} {y : ℕ → 𝒩 → ℝ}
    {Z : ℕ → 𝒩 → ℒ → ℝ} {P : ℕ → 𝒩 → ℳ → ℝ} :
    IsITSTrajectory M X y Z P ↔ IsJDPEWFeasible M (X 0) (y 0) (Z 0) (P 0) ∧
      ∀ α : ℕ, IsStep1Optimal M (P α) (X (α + 1)) (y (α + 1)) ∧
        IsStep2Optimal M (X (α + 1)) (y (α + 1)) (Z (α + 1)) (P (α + 1)) := Iff.rfl

/-- Every iterate of an ITS trajectory is jointly feasible for `JDPEW`. -/
theorem IsITSTrajectory.feasible {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : ℕ → 𝒩 → ℳ → ℝ} {y : ℕ → 𝒩 → ℝ}
    {Z : ℕ → 𝒩 → ℒ → ℝ} {P : ℕ → 𝒩 → ℳ → ℝ}
    (htraj : IsITSTrajectory M X y Z P) (α : ℕ) :
    IsJDPEWFeasible M (X α) (y α) (Z α) (P α) := by
  cases α with
  | zero => exact htraj.1
  | succ k => rw [isJDPEWFeasible_iff]; exact ⟨(htraj.2 k).1.1, (htraj.2 k).2.1⟩

/-- Both half-steps of an ITS iteration monotonically improve the `JDPEW` objective. -/
theorem IsITSTrajectory.step_ascent {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : ℕ → 𝒩 → ℳ → ℝ} {y : ℕ → 𝒩 → ℝ}
    {Z : ℕ → 𝒩 → ℒ → ℝ} {P : ℕ → 𝒩 → ℳ → ℝ}
    (htraj : IsITSTrajectory M X y Z P) (α : ℕ) :
    jdpewObj M (X α) (y α) (P α) ≤ jdpewObj M (X (α + 1)) (y (α + 1)) (P α) ∧
      jdpewObj M (X (α + 1)) (y (α + 1)) (P α) ≤
        jdpewObj M (X (α + 1)) (y (α + 1)) (P (α + 1)) := by
  have hfeas := isJDPEWFeasible_iff.mp (htraj.feasible α)
  exact ⟨(htraj.2 α).1.2 (X α) (y α) hfeas.1, (htraj.2 α).2.2 (Z α) (P α) hfeas.2⟩

/-- The objective sequence generated by any ITS trajectory is monotone nondecreasing. -/
theorem IsITSTrajectory.monotone_obj {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : ℕ → 𝒩 → ℳ → ℝ} {y : ℕ → 𝒩 → ℝ}
    {Z : ℕ → 𝒩 → ℒ → ℝ} {P : ℕ → 𝒩 → ℳ → ℝ}
    (htraj : IsITSTrajectory M X y Z P) :
    Monotone (fun α ↦ jdpewObj M (X α) (y α) (P α)) :=
  monotone_nat_of_le_succ fun α ↦ (htraj.step_ascent α).1.trans (htraj.step_ascent α).2

/-- Proposition 3 (Stability, finite-step stabilization): the objective sequence of any ITS
trajectory becomes constant after finitely many iterations. -/
theorem prop3_its_objective_eventually_const {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : ℕ → 𝒩 → ℳ → ℝ} {y : ℕ → 𝒩 → ℝ}
    {Z : ℕ → 𝒩 → ℒ → ℝ} {P : ℕ → 𝒩 → ℳ → ℝ} (htraj : IsITSTrajectory M X y Z P) :
    ∃ N : ℕ, ∃ v : ℝ, ∀ α ≥ N, jdpewObj M (X α) (y α) (P α) = v := by
  classical
  let f : ℕ → ℝ := fun α ↦ jdpewObj M (X α) (y α) (P α)
  have hfinRange : (Set.range f).Finite :=
    (finite_range_jdpewObj_feasible M).subset fun v hv ↦ by
      rcases hv with ⟨α, rfl⟩
      exact ⟨X α, y α, Z α, P α, htraj.feasible α, rfl⟩
  have hne : hfinRange.toFinset.Nonempty := ⟨f 0, hfinRange.mem_toFinset.mpr ⟨0, rfl⟩⟩
  let v := hfinRange.toFinset.max' hne
  obtain ⟨N, hN⟩ := hfinRange.mem_toFinset.mp (Finset.max'_mem _ hne)
  refine ⟨N, v, fun α hα ↦ le_antisymm
    (Finset.le_max' hfinRange.toFinset (f α) (hfinRange.mem_toFinset.mpr ⟨α, rfl⟩)) ?_⟩
  change f N = v at hN
  rw [← hN]
  exact htraj.monotone_obj hα

/-- Proposition 3 (Stability, convergence): the objective sequence generated by Algorithm 1
converges to a constant value. -/
theorem prop3_its_objective_tendsto {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : ℕ → 𝒩 → ℳ → ℝ} {y : ℕ → 𝒩 → ℝ}
    {Z : ℕ → 𝒩 → ℒ → ℝ} {P : ℕ → 𝒩 → ℳ → ℝ} (htraj : IsITSTrajectory M X y Z P) :
    ∃ v : ℝ, Filter.Tendsto (fun α ↦ jdpewObj M (X α) (y α) (P α)) Filter.atTop (nhds v) := by
  obtain ⟨N, v, hv⟩ := prop3_its_objective_eventually_const htraj
  exact ⟨v, tendsto_atTop_of_eventually_const (i₀ := N) fun α hα ↦ hv α hα⟩

/-- Proposition 4, Part (a): at every iteration `α ≥ 1`, `(Z α, P α)` is Step-2 optimal for
`(X α, y α)` over all pricing-feasible solutions. -/
theorem prop4_part_a {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : ℕ → 𝒩 → ℳ → ℝ} {y : ℕ → 𝒩 → ℝ}
    {Z : ℕ → 𝒩 → ℒ → ℝ} {P : ℕ → 𝒩 → ℳ → ℝ}
    (htraj : IsITSTrajectory M X y Z P) {α : ℕ} (hα : 1 ≤ α) :
    IsStep2Optimal M (X α) (y α) (Z α) (P α) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hα)
  exact (htraj.2 k).2

/-- Proposition 4, Part (b): at any iteration `α` where the objective value has stabilized,
`(X α, y α)` is Step-1 optimal for `P α` over all design-feasible solutions. -/
theorem prop4_part_b_of_obj_eq {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : ℕ → 𝒩 → ℳ → ℝ} {y : ℕ → 𝒩 → ℝ}
    {Z : ℕ → 𝒩 → ℒ → ℝ} {P : ℕ → 𝒩 → ℳ → ℝ} (htraj : IsITSTrajectory M X y Z P) {α : ℕ}
    (hstab : jdpewObj M (X (α + 1)) (y (α + 1)) (P (α + 1)) = jdpewObj M (X α) (y α) (P α)) :
    IsStep1Optimal M (P α) (X α) (y α) := by
  refine ⟨(isJDPEWFeasible_iff.mp (htraj.feasible α)).1, fun X' y' hD' ↦ ?_⟩
  calc jdpewObj M X' y' (P α)
      ≤ jdpewObj M (X (α + 1)) (y (α + 1)) (P α) := (htraj.2 α).1.2 X' y' hD'
    _ ≤ jdpewObj M (X (α + 1)) (y (α + 1)) (P (α + 1)) := (htraj.step_ascent α).2
    _ = jdpewObj M (X α) (y α) (P α) := hstab

/-- Proposition 4 (Optimality within iteration): after finitely many iterations `N`, every
subsequent iterate is simultaneously Step-2 optimal (a) and Step-1 optimal (b). -/
theorem prop4_its_block_optimality {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : ℕ → 𝒩 → ℳ → ℝ} {y : ℕ → 𝒩 → ℝ}
    {Z : ℕ → 𝒩 → ℒ → ℝ} {P : ℕ → 𝒩 → ℳ → ℝ} (htraj : IsITSTrajectory M X y Z P) :
    ∃ N : ℕ, ∀ α ≥ N,
      (∀ Z' P', IsPricingFeasible M Z' P' →
        jdpewObj M (X α) (y α) P' ≤ jdpewObj M (X α) (y α) (P α)) ∧
      (∀ X' y', IsDesignFeasible M X' y' →
        jdpewObj M X' y' (P α) ≤ jdpewObj M (X α) (y α) (P α)) := by
  obtain ⟨N₀, v, hv⟩ := prop3_its_objective_eventually_const htraj
  refine ⟨max N₀ 1, fun α hα ↦ ?_⟩
  have hN : N₀ ≤ α := le_trans (le_max_left N₀ 1) hα
  have hstab : jdpewObj M (X (α + 1)) (y (α + 1)) (P (α + 1)) = jdpewObj M (X α) (y α) (P α) := by
    rw [hv (α + 1) (Nat.le_succ_of_le hN), hv α hN]
  exact ⟨(prop4_part_a htraj (le_trans (le_max_right N₀ 1) hα)).2,
    (prop4_part_b_of_obj_eq htraj hstab).2⟩

/-- Decision-variable state `(X, y, Z, P)` of Algorithm 1 (ITS). -/
@[ext]
structure ITSState (𝒩 ℳ ℒ : Type*) where
  /-- Bundle recommendation matrix `X`. -/
  X : 𝒩 → ℳ → ℝ
  /-- Contract advertising vector `y`. -/
  y : 𝒩 → ℝ
  /-- Discount-ladder selection matrix `Z`. -/
  Z : 𝒩 → ℒ → ℝ
  /-- Bundle price matrix `P`. -/
  P : 𝒩 → ℳ → ℝ

private noncomputable def step1Update {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P : 𝒩 → ℳ → ℝ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) : (𝒩 → ℳ → ℝ) × (𝒩 → ℝ) := by
  classical
  exact if IsStep1Optimal M P X y then (X, y)
    else if h : ∃ X' y', IsStep1Optimal M P X' y' then (h.choose, h.choose_spec.choose)
    else (X, y)

private noncomputable def step2Update {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ)
    (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) : (𝒩 → ℒ → ℝ) × (𝒩 → ℳ → ℝ) := by
  classical
  exact if IsStep2Optimal M X y Z P then (Z, P)
    else if h : ∃ Z' P', IsStep2Optimal M X y Z' P' then (h.choose, h.choose_spec.choose)
    else (Z, P)

private lemma step1Update_isStep1Optimal {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P : 𝒩 → ℳ → ℝ) {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ}
    (hD : IsDesignFeasible M X y) :
    IsStep1Optimal M P (step1Update M P X y).1 (step1Update M P X y).2 := by
  classical
  dsimp only [step1Update]
  split_ifs with h1 h2
  · exact h1
  · exact h2.choose_spec.choose_spec
  · exact absurd (exists_isStep1Optimal M P ⟨X, y, hD⟩) h2

private lemma step2Update_isStep2Optimal {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ)
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} (hP : IsPricingFeasible M Z P) :
    IsStep2Optimal M X y (step2Update M X y Z P).1 (step2Update M X y Z P).2 := by
  classical
  dsimp only [step2Update]
  split_ifs with h1 h2
  · exact h1
  · exact h2.choose_spec.choose_spec
  · exact absurd (exists_isStep2Optimal M X y ⟨Z, P, hP⟩) h2

/-- Single iteration of Algorithm 1 with stay-put tie-breaking. -/
noncomputable def itsStep {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (s : ITSState 𝒩 ℳ ℒ) : ITSState 𝒩 ℳ ℒ :=
  let d := step1Update M s.P s.X s.y
  let p := step2Update M d.1 d.2 s.Z s.P
  ⟨d.1, d.2, p.1, p.2⟩

private lemma itsStep_eq {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (s : ITSState 𝒩 ℳ ℒ) :
    itsStep M s =
      ⟨(step1Update M s.P s.X s.y).1, (step1Update M s.P s.X s.y).2,
        (step2Update M (step1Update M s.P s.X s.y).1 (step1Update M s.P s.X s.y).2
          s.Z s.P).1,
        (step2Update M (step1Update M s.P s.X s.y).1 (step1Update M s.P s.X s.y).2
          s.Z s.P).2⟩ := by rfl

/-- Canonical `α`-th iterate of Algorithm 1 starting from `s₀`. -/
noncomputable def itsIterate {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (s₀ : ITSState 𝒩 ℳ ℒ) (α : ℕ) : ITSState 𝒩 ℳ ℒ :=
  (itsStep M)^[α] s₀

/-- Definitional unfolding of `itsIterate`. -/
lemma itsIterate_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (s₀ : ITSState 𝒩 ℳ ℒ) (α : ℕ) :
    itsIterate M s₀ α = (itsStep M)^[α] s₀ := by rfl

private lemma itsIterate_feasible {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {s₀ : ITSState 𝒩 ℳ ℒ}
    (h₀ : IsJDPEWFeasible M s₀.X s₀.y s₀.Z s₀.P) (α : ℕ) :
    IsJDPEWFeasible M (itsIterate M s₀ α).X (itsIterate M s₀ α).y
      (itsIterate M s₀ α).Z (itsIterate M s₀ α).P := by
  induction α with
  | zero => exact h₀
  | succ k ih =>
    rw [isJDPEWFeasible_iff] at ih ⊢
    simp only [itsIterate_def, Function.iterate_succ_apply']
    rw [← itsIterate_def, itsStep_eq]
    exact ⟨(step1Update_isStep1Optimal M (itsIterate M s₀ k).P ih.1).1,
      (step2Update_isStep2Optimal M _ _ ih.2).1⟩

/-- Starting from any feasible `s₀`, `itsIterate` generates a valid ITS trajectory. -/
theorem itsIterate_isITSTrajectory {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {s₀ : ITSState 𝒩 ℳ ℒ}
    (h₀ : IsJDPEWFeasible M s₀.X s₀.y s₀.Z s₀.P) :
    IsITSTrajectory M (fun α ↦ (itsIterate M s₀ α).X) (fun α ↦ (itsIterate M s₀ α).y)
      (fun α ↦ (itsIterate M s₀ α).Z) (fun α ↦ (itsIterate M s₀ α).P) := by
  refine ⟨h₀, fun α ↦ ?_⟩
  have hfeas := isJDPEWFeasible_iff.mp (itsIterate_feasible h₀ α)
  dsimp only
  simp only [itsIterate_def, Function.iterate_succ_apply']
  rw [← itsIterate_def, itsStep_eq]
  exact ⟨step1Update_isStep1Optimal M _ hfeas.1, step2Update_isStep2Optimal M _ _ hfeas.2⟩

private lemma itsStep_fixed_or_strict_ascent {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {s : ITSState 𝒩 ℳ ℒ}
    (hs : IsJDPEWFeasible M s.X s.y s.Z s.P) :
    (itsStep M s = s ∧ IsStep1Optimal M s.P s.X s.y ∧ IsStep2Optimal M s.X s.y s.Z s.P) ∨
      jdpewObj M s.X s.y s.P < jdpewObj M (itsStep M s).X (itsStep M s).y (itsStep M s).P := by
  classical
  rw [isJDPEWFeasible_iff] at hs
  have hd := step1Update_isStep1Optimal M s.P hs.1
  have hp := step2Update_isStep2Optimal M (step1Update M s.P s.X s.y).1
    (step1Update M s.P s.X s.y).2 hs.2
  have h1 : jdpewObj M s.X s.y s.P ≤
      jdpewObj M (step1Update M s.P s.X s.y).1 (step1Update M s.P s.X s.y).2 s.P :=
    hd.2 s.X s.y hs.1
  have h2 : jdpewObj M (step1Update M s.P s.X s.y).1 (step1Update M s.P s.X s.y).2 s.P ≤
      jdpewObj M (itsStep M s).X (itsStep M s).y (itsStep M s).P :=
    hp.2 s.Z s.P hs.2
  by_cases hlt :
      jdpewObj M s.X s.y s.P < jdpewObj M (itsStep M s).X (itsStep M s).y (itsStep M s).P
  · exact Or.inr hlt
  · left
    have heq1 : jdpewObj M (step1Update M s.P s.X s.y).1 (step1Update M s.P s.X s.y).2 s.P =
        jdpewObj M s.X s.y s.P := by linarith
    have heq2 : jdpewObj M (itsStep M s).X (itsStep M s).y (itsStep M s).P =
        jdpewObj M (step1Update M s.P s.X s.y).1 (step1Update M s.P s.X s.y).2 s.P := by linarith
    have hs1 : IsStep1Optimal M s.P s.X s.y :=
      ⟨hs.1, fun X' y' hD' ↦ (hd.2 X' y' hD').trans heq1.le⟩
    have hd_eq : step1Update M s.P s.X s.y = (s.X, s.y) := by
      dsimp only [step1Update]; split_ifs; rfl
    have hs2 : IsStep2Optimal M s.X s.y s.Z s.P := by
      refine ⟨hs.2, fun Z' P' hP' ↦ ?_⟩
      have hle := hp.2 Z' P' hP'
      rw [itsStep_eq, hd_eq] at heq2
      rw [hd_eq] at hle
      exact hle.trans_eq (by dsimp only at heq2; exact heq2)
    have hp_eq : step2Update M s.X s.y s.Z s.P = (s.Z, s.P) := by
      dsimp only [step2Update]; split_ifs; rfl
    refine ⟨?_, hs1, hs2⟩
    rw [itsStep_eq, hd_eq, hp_eq]

/-- With stay-put tie-breaking, `itsIterate` stabilizes in strictly fewer steps than the
cardinality of the finite feasible objective set, reaching a fixed point that is simultaneously
Step-1 and Step-2 optimal. -/
theorem itsIterate_stabilizes_within_card {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {s₀ : ITSState 𝒩 ℳ ℒ}
    (h₀ : IsJDPEWFeasible M s₀.X s₀.y s₀.Z s₀.P) :
    ∃ N < (finite_range_jdpewObj_feasible M).toFinset.card,
      (∀ α ≥ N, itsIterate M s₀ α = itsIterate M s₀ N) ∧
      IsStep1Optimal M (itsIterate M s₀ N).P (itsIterate M s₀ N).X (itsIterate M s₀ N).y ∧
      IsStep2Optimal M (itsIterate M s₀ N).X (itsIterate M s₀ N).y
        (itsIterate M s₀ N).Z (itsIterate M s₀ N).P := by
  classical
  let S := (finite_range_jdpewObj_feasible M).toFinset
  let f : ℕ → ℝ := fun α ↦
    jdpewObj M (itsIterate M s₀ α).X (itsIterate M s₀ α).y (itsIterate M s₀ α).P
  have hmemS : ∀ α, f α ∈ S := fun α ↦
    (finite_range_jdpewObj_feasible M).mem_toFinset.mpr
      ⟨_, _, _, _, itsIterate_feasible h₀ α, rfl⟩
  by_contra hno
  push Not at hno
  have hstrict : ∀ α < S.card, f α < f (α + 1) := by
    intro α hα
    rcases itsStep_fixed_or_strict_ascent (itsIterate_feasible h₀ α) with ⟨hfix, hs1, hs2⟩ | hlt
    · exfalso
      have hconst : ∀ β ≥ α, itsIterate M s₀ β = itsIterate M s₀ α := by
        intro β hβ
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hβ
        induction k with
        | zero => simp
        | succ m ihm =>
          rw [← Nat.add_assoc, itsIterate_def, Function.iterate_succ_apply',
            ← itsIterate_def, ihm (by omega), hfix]
      exact hno α hα hconst hs1 hs2
    · simpa only [f, itsIterate_def, Function.iterate_succ_apply'] using hlt
  have hmono : StrictMono (fun i : Fin (S.card + 1) ↦ f i.1) := by
    intro a b hab
    have hstep : ∀ k, a.1 + k + 1 ≤ b.1 → f (a.1 + k) < f (a.1 + k + 1) := fun k hk ↦
      hstrict (a.1 + k) (lt_of_lt_of_le (Nat.lt_of_succ_le hk) (Nat.le_of_lt_succ b.2))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show a.1 < b.1 from hab)
    have hchain : ∀ m, a.1 + m ≤ b.1 → f a.1 ≤ f (a.1 + m) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m' ih => exact (ih (Nat.le_of_succ_le hm)).trans (hstep m' hm).le
    have hb : b.1 = a.1 + d + 1 := hd
    dsimp only
    rw [hb]
    exact lt_of_le_of_lt (hchain d (by omega)) (hstep d (by omega))
  let g : Fin (S.card + 1) → S := fun i ↦ ⟨f i.1, hmemS i.1⟩
  have hle := Fintype.card_le_of_injective g fun a b hab ↦
    hmono.injective (congrArg Subtype.val hab)
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

end ITSAlgorithm

section AppendixAMISOCP

/-- Lower bound `t_j^L = 1 / (u_{0j} + ∑_{i ∈ 𝒩} V̂_{ij})` on `t_j` in Appendix A. -/
noncomputable def stepTLower {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (j : ℳ) : ℝ :=
  1 / (M.u0 j + ∑ i : 𝒩, VHat M i j)

/-- Definitional unfolding of `stepTLower`. -/
lemma stepTLower_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (j : ℳ) :
    stepTLower M j = 1 / (M.u0 j + ∑ i : 𝒩, VHat M i j) := by rfl

/-- Upper bound `t_j^U = 1 / u_{0j}` on `t_j` in Appendix A. -/
noncomputable def stepTUpper {𝒩 ℳ 𝒲 ℒ : Type*}
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (j : ℳ) : ℝ := 1 / M.u0 j

/-- Definitional unfolding of `stepTUpper`. -/
lemma stepTUpper_def {𝒩 ℳ 𝒲 ℒ : Type*} (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (j : ℳ) :
    stepTUpper M j = 1 / M.u0 j := by rfl

/-- The hyperbolic constraint `t ≥ 0, w ≥ 0, t * w ≥ 1` is equivalent to membership in the
canonical rotated second-order cone `ProperCone.rotatedSecondOrderCone ℝ`. -/
theorem itsHyperbolic_iff_mem_rotatedSecondOrderCone (t w : ℝ) :
    (0 ≤ t ∧ 0 ≤ w ∧ 1 ≤ t * w) ↔
      WithLp.toLp 2 (WithLp.toLp 2 (t, w), Real.sqrt 2) ∈
        ProperCone.rotatedSecondOrderCone ℝ := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  have hnorm : ‖Real.sqrt 2‖ ^ 2 = (2 : ℝ) := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  change (0 ≤ t ∧ 0 ≤ w ∧ 1 ≤ t * w) ↔ 0 ≤ t ∧ 0 ≤ w ∧ ‖Real.sqrt 2‖ ^ 2 ≤ 2 * t * w
  rw [hnorm]; constructor <;> rintro ⟨ht, hw, h⟩ <;> exact ⟨ht, hw, by linarith⟩

/-- Equivalently, `t ≥ 0, w ≥ 0, t * w ≥ 1` corresponds via `ProperCone.rotatedSecondOrderEquiv`
to membership in the standard second-order cone. -/
theorem itsHyperbolic_iff_mem_secondOrderCone (t w : ℝ) :
    (0 ≤ t ∧ 0 ≤ w ∧ 1 ≤ t * w) ↔
      ProperCone.rotatedSecondOrderEquiv ℝ
          (WithLp.toLp 2 (WithLp.toLp 2 (t, w), Real.sqrt 2)) ∈
        ProperCone.secondOrderCone (WithLp 2 (ℝ × ℝ)) := by
  rw [ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff,
    itsHyperbolic_iff_mem_rotatedSecondOrderCone]

private lemma bilinearMcCormick_eq_mul_of_isBinary {z u w uLo uHi : ℝ}
    (hz : IsBinary z) (h : IsBilinearMcCormick z u w uLo uHi) : w = z * u := by
  rw [isBilinearMcCormick_iff] at h
  rcases (isBinary_iff z).mp hz with rfl | rfl <;> linarith

private lemma choiceDenom_inv_mem_stepBounds {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    {X : 𝒩 → ℳ → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hX : ∀ i j, IsBinary (X i j)) (hZ : ∀ i, IsSos1 (Z i))
    (hP : ∀ i j, P i j = bundlePrice M Z i j) (j : ℳ) :
    stepTLower M j ≤ 1 / choiceDenom M P X j ∧ 1 / choiceDenom M P X j ≤ stepTUpper M j := by
  have hb := choiceDenom_bounds hM hX hZ hP j
  have hpos := choiceDenom_pos hM hX hZ hP j
  rw [stepTLower_def, stepTUpper_def]
  exact ⟨one_div_le_one_div_of_le hpos hb.2, one_div_le_one_div_of_le (hM.u0_pos j) hb.1⟩

private lemma choiceDenom_eq_expanded {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) {X : 𝒩 → ℳ → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (hP : ∀ i j, P i j = bundlePrice M Z i j) (j : ℳ) :
    choiceDenom M P X j = M.u0 j + ∑ i : 𝒩, (VHat M i j * X i j -
      M.beta j * PHat M i j * (∑ h : ℒ, Z i h * X i j * M.disc h)) := by
  rw [choiceDenom_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hP i j, prefWeight_def, bundlePrice_def, discountFactor_def]
  have hsum : ∑ h : ℒ, Z i h * X i j * M.disc h = (∑ h : ℒ, Z i h * M.disc h) * X i j := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun h _ ↦ by ring
  rw [hsum]; ring

private noncomputable def lossGroupCoeff {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (Z : 𝒩 → ℒ → ℝ) (j : ℳ) : ℝ :=
  M.lam j * (M.u0 j * RHat M j + ∑ i : 𝒩,
    (VHat M i j - M.beta j * PHat M i j * discountFactor M Z i) *
      (RHat M j - PHat M i j * discountFactor M Z i + CHat M i j) * X i j)

private lemma lossGroupCoeff_pos {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain)
    {X : 𝒩 → ℳ → ℝ} {Z : 𝒩 → ℒ → ℝ}
    (hX : ∀ i j, IsBinary (X i j)) (hZ : ∀ i, IsSos1 (Z i)) (j : ℳ) :
    0 < lossGroupCoeff M X Z j := by
  refine mul_pos (hM.lam_pos j) (add_pos_of_pos_of_nonneg (mul_pos (hM.u0_pos j) (hM.RHat_pos j))
    (Finset.sum_nonneg fun i _ ↦ ?_))
  have hpw := (prefWeight_bundlePrice_bounds hM.toHasValidDomain (hZ i) j).1
  rw [prefWeight_def, bundlePrice_def] at hpw
  have hPmul : PHat M i j * discountFactor M Z i ≤ PHat M i j := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (discountFactor_mem_Icc hM.toHasValidDomain (hZ i)).2 (PHat_nonneg hM.toHasValidDomain i j)
  have hR := sub_le_RHat M i j
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hX i j).nonneg

private noncomputable def misocpWeightedT {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ)
    (Z : 𝒩 → ℒ → ℝ) (t : ℳ → ℝ) : ℝ :=
  ∑ j : ℳ, lossGroupCoeff M X Z j * t j + ∑ i : 𝒩, M.theta * y i

private lemma lossObj_eq_sum_inv {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ}
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} (hP : ∀ i j, P i j = bundlePrice M Z i j) :
    jdpewLossObj M X y Z = misocpWeightedT M X y Z (fun j ↦ 1 / choiceDenom M P X j) := by
  rw [jdpewLossObj_def, misocpWeightedT]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hden : M.u0 j + ∑ i' : 𝒩,
      (VHat M i' j - M.beta j * PHat M i' j * discountFactor M Z i') * X i' j =
      choiceDenom M P X j := by
    rw [choiceDenom_def]; congr 1
    exact Finset.sum_congr rfl fun i' _ ↦ by rw [hP i' j, prefWeight_def, bundlePrice_def]; ring
  rw [hden, lossGroupCoeff]; ring

private lemma lossGroupCoeff_nonneg {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (hR : ∀ j, 0 ≤ RHat M j)
    {X : 𝒩 → ℳ → ℝ} {Z : 𝒩 → ℒ → ℝ}
    (hX : ∀ i j, IsBinary (X i j)) (hZ : ∀ i, IsSos1 (Z i)) (j : ℳ) :
    0 ≤ lossGroupCoeff M X Z j := by
  refine mul_nonneg (hM.lam_nonneg j) (add_nonneg (mul_nonneg (hM.u0_pos j).le (hR j))
    (Finset.sum_nonneg fun i _ ↦ ?_))
  have hpw := (prefWeight_bundlePrice_bounds hM (hZ i) j).1
  rw [prefWeight_def, bundlePrice_def] at hpw
  have hPmul : PHat M i j * discountFactor M Z i ≤ PHat M i j := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (discountFactor_mem_Icc hM (hZ i)).2 (PHat_nonneg hM i j)
  have hRm := sub_le_RHat M i j
  exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hX i j).nonneg

private lemma lossObj_le_weighted_t {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t : ℳ → ℝ}
    (hX : ∀ i j, IsBinary (X i j)) (hZ : ∀ i, IsSos1 (Z i))
    (hP : ∀ i j, P i j = bundlePrice M Z i j) (hhyp : ∀ j, 1 ≤ t j * choiceDenom M P X j) :
    jdpewLossObj M X y Z ≤ misocpWeightedT M X y Z t := by
  rw [lossObj_eq_sum_inv M hP, misocpWeightedT, misocpWeightedT]
  gcongr with j _
  · exact (lossGroupCoeff_pos hM hX hZ j).le
  · exact (div_le_iff₀ (choiceDenom_pos hM.toHasValidDomain hX hZ hP j)).mpr (hhyp j)

private lemma lossObj_le_weighted_t_of_RHat_nonneg {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (hR : ∀ j, 0 ≤ RHat M j)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t : ℳ → ℝ}
    (hX : ∀ i j, IsBinary (X i j)) (hZ : ∀ i, IsSos1 (Z i))
    (hP : ∀ i j, P i j = bundlePrice M Z i j) (hhyp : ∀ j, 1 ≤ t j * choiceDenom M P X j) :
    jdpewLossObj M X y Z ≤ misocpWeightedT M X y Z t := by
  rw [lossObj_eq_sum_inv M hP, misocpWeightedT, misocpWeightedT]
  gcongr with j _
  · exact lossGroupCoeff_nonneg hM hR hX hZ j
  · exact (div_le_iff₀ (choiceDenom_pos hM hX hZ hP j)).mpr (hhyp j)

private lemma tight_of_weighted_t_eq_lossObj {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t : ℳ → ℝ}
    (hX : ∀ i j, IsBinary (X i j)) (hZ : ∀ i, IsSos1 (Z i))
    (hP : ∀ i j, P i j = bundlePrice M Z i j) (hhyp : ∀ j, 1 ≤ t j * choiceDenom M P X j)
    (heq : misocpWeightedT M X y Z t = jdpewLossObj M X y Z) :
    ∀ j : ℳ, t j * choiceDenom M P X j = 1 := by
  rw [lossObj_eq_sum_inv M hP, misocpWeightedT, misocpWeightedT] at heq
  have hdiff : ∑ j : ℳ, lossGroupCoeff M X Z j * (t j - 1 / choiceDenom M P X j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]; linarith
  have hnn : ∀ j ∈ (Finset.univ : Finset ℳ),
      0 ≤ lossGroupCoeff M X Z j * (t j - 1 / choiceDenom M P X j) := fun j _ ↦
    mul_nonneg (lossGroupCoeff_pos hM hX hZ j).le
      (sub_nonneg.mpr ((div_le_iff₀ (choiceDenom_pos hM.toHasValidDomain hX hZ hP j)).mpr (hhyp j)))
  intro j
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff j (Finset.mem_univ j)
  have ht : t j = 1 / choiceDenom M P X j :=
    sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (lossGroupCoeff_pos hM hX hZ j).ne')
  rw [ht, one_div_mul_cancel (choiceDenom_pos hM.toHasValidDomain hX hZ hP j).ne']

private lemma expanded_misocp_sum_eq_weighted_t {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (t : ℳ → ℝ) :
    ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j + ∑ i : 𝒩, M.theta * y i +
      ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * (X i j * t j) -
        PHat M i j * (discountFactor M Z i * (X i j * t j)) + CHat M i j * (X i j * t j)) +
      ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
        (-RHat M j * (discountFactor M Z i * (X i j * t j)) +
          PHat M i j * ((discountFactor M Z i) ^ 2 * (X i j * t j)) -
          discountFactor M Z i * (X i j * t j) * CHat M i j) =
    misocpWeightedT M X y Z t := by
  rw [misocpWeightedT]
  suffices hsum :
      ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j +
        ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * (X i j * t j) -
          PHat M i j * (discountFactor M Z i * (X i j * t j)) + CHat M i j * (X i j * t j)) +
        ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
          (-RHat M j * (discountFactor M Z i * (X i j * t j)) +
            PHat M i j * ((discountFactor M Z i) ^ 2 * (X i j * t j)) -
            discountFactor M Z i * (X i j * t j) * CHat M i j) =
      ∑ j : ℳ, lossGroupCoeff M X Z j * t j by linarith
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lossGroupCoeff, mul_add, add_mul, add_assoc]
  congr 1; · ring
  rw [← mul_add, ← Finset.sum_add_distrib, mul_assoc, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Objective of the Step 1 MISOCP reformulation (`JDPEW'`) in Appendix A.1. -/
noncomputable def step1MISOCPObj {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Zstar : 𝒩 → ℒ → ℝ)
    (y : 𝒩 → ℝ) (t : ℳ → ℝ) (g : 𝒩 → ℳ → ℝ) : ℝ :=
  ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j + ∑ i : 𝒩, M.theta * y i +
    ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * g i j -
      PHat M i j * (∑ h : ℒ, Zstar i h * g i j * M.disc h) + CHat M i j * g i j) +
    ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
      (-RHat M j * (∑ h : ℒ, Zstar i h * g i j * M.disc h) +
        PHat M i j * (∑ h : ℒ, Zstar i h * g i j * (M.disc h) ^ 2) -
        (∑ h : ℒ, Zstar i h * g i j * M.disc h) * CHat M i j)

/-- Definitional unfolding of `step1MISOCPObj`. -/
lemma step1MISOCPObj_def {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Zstar : 𝒩 → ℒ → ℝ)
    (y : 𝒩 → ℝ) (t : ℳ → ℝ) (g : 𝒩 → ℳ → ℝ) :
    step1MISOCPObj M Zstar y t g =
      ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j + ∑ i : 𝒩, M.theta * y i +
        ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * g i j -
          PHat M i j * (∑ h : ℒ, Zstar i h * g i j * M.disc h) + CHat M i j * g i j) +
        ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
          (-RHat M j * (∑ h : ℒ, Zstar i h * g i j * M.disc h) +
            PHat M i j * (∑ h : ℒ, Zstar i h * g i j * (M.disc h) ^ 2) -
            (∑ h : ℒ, Zstar i h * g i j * M.disc h) * CHat M i j) := by rfl

/-- Feasibility for the Step 1 MISOCP reformulation (`JDPEW'`) in Appendix A.1. -/
def IsStep1MISOCPFeasible {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Zstar : 𝒩 → ℒ → ℝ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (t w : ℳ → ℝ) (g : 𝒩 → ℳ → ℝ) : Prop :=
  IsDesignFeasible M X y ∧ (∀ j, 1 ≤ t j * w j) ∧
  (∀ j, w j = M.u0 j + ∑ i : 𝒩, (VHat M i j * X i j -
    M.beta j * PHat M i j * (∑ h : ℒ, Zstar i h * X i j * M.disc h))) ∧
  (∀ i j, IsBilinearMcCormick (X i j) (t j) (g i j) (stepTLower M j) (stepTUpper M j)) ∧
  (∀ j, 0 ≤ t j) ∧ (∀ j, 0 ≤ w j)

/-- Definitional unfolding of `IsStep1MISOCPFeasible`. -/
lemma isStep1MISOCPFeasible_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Zstar : 𝒩 → ℒ → ℝ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (t w : ℳ → ℝ) (g : 𝒩 → ℳ → ℝ) :
    IsStep1MISOCPFeasible M Zstar X y t w g = (IsDesignFeasible M X y ∧ (∀ j, 1 ≤ t j * w j) ∧
      (∀ j, w j = M.u0 j + ∑ i : 𝒩, (VHat M i j * X i j -
        M.beta j * PHat M i j * (∑ h : ℒ, Zstar i h * X i j * M.disc h))) ∧
      (∀ i j, IsBilinearMcCormick (X i j) (t j) (g i j) (stepTLower M j) (stepTUpper M j)) ∧
      (∀ j, 0 ≤ t j) ∧ (∀ j, 0 ≤ w j)) := by rfl

/-- Equivalence characterization of `IsStep1MISOCPFeasible`. -/
@[simp]
lemma isStep1MISOCPFeasible_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {Zstar : 𝒩 → ℒ → ℝ}
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {t w : ℳ → ℝ} {g : 𝒩 → ℳ → ℝ} :
    IsStep1MISOCPFeasible M Zstar X y t w g ↔ IsDesignFeasible M X y ∧ (∀ j, 1 ≤ t j * w j) ∧
      (∀ j, w j = M.u0 j + ∑ i : 𝒩, (VHat M i j * X i j -
        M.beta j * PHat M i j * (∑ h : ℒ, Zstar i h * X i j * M.disc h))) ∧
      (∀ i j, IsBilinearMcCormick (X i j) (t j) (g i j) (stepTLower M j) (stepTUpper M j)) ∧
      (∀ j, 0 ≤ t j) ∧ (∀ j, 0 ≤ w j) := Iff.rfl

/-- Optimality for the Step 1 MISOCP minimization problem (`JDPEW'`). -/
def IsStep1MISOCPOptimal {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Zstar : 𝒩 → ℒ → ℝ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (t w : ℳ → ℝ) (g : 𝒩 → ℳ → ℝ) : Prop :=
  IsStep1MISOCPFeasible M Zstar X y t w g ∧
  ∀ X' y' t' w' g', IsStep1MISOCPFeasible M Zstar X' y' t' w' g' →
    step1MISOCPObj M Zstar y t g ≤ step1MISOCPObj M Zstar y' t' g'

/-- Definitional unfolding of `IsStep1MISOCPOptimal`. -/
lemma isStep1MISOCPOptimal_def {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Zstar : 𝒩 → ℒ → ℝ)
    (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) (t w : ℳ → ℝ) (g : 𝒩 → ℳ → ℝ) :
    IsStep1MISOCPOptimal M Zstar X y t w g = (IsStep1MISOCPFeasible M Zstar X y t w g ∧
      ∀ X' y' t' w' g', IsStep1MISOCPFeasible M Zstar X' y' t' w' g' →
        step1MISOCPObj M Zstar y t g ≤ step1MISOCPObj M Zstar y' t' g') := by rfl

/-- Equivalence characterization of `IsStep1MISOCPOptimal`. -/
@[simp]
lemma isStep1MISOCPOptimal_iff {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {Zstar : 𝒩 → ℒ → ℝ}
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {t w : ℳ → ℝ} {g : 𝒩 → ℳ → ℝ} :
    IsStep1MISOCPOptimal M Zstar X y t w g ↔ IsStep1MISOCPFeasible M Zstar X y t w g ∧
      ∀ X' y' t' w' g', IsStep1MISOCPFeasible M Zstar X' y' t' w' g' →
        step1MISOCPObj M Zstar y t g ≤ step1MISOCPObj M Zstar y' t' g' := Iff.rfl

private lemma step1MISOCPObj_eq_weighted_t {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) {Zstar : 𝒩 → ℒ → ℝ}
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {t : ℳ → ℝ} {g : 𝒩 → ℳ → ℝ}
    (hZ : ∀ i, IsSos1 (Zstar i)) (hg : ∀ i j, g i j = X i j * t j) :
    step1MISOCPObj M Zstar y t g = misocpWeightedT M X y Zstar t := by
  have hd1 : ∀ i j, ∑ h : ℒ, Zstar i h * g i j * M.disc h =
      discountFactor M Zstar i * g i j := fun i j ↦ by
    rw [discountFactor_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun h _ ↦ by ring
  have hd2 : ∀ i j, ∑ h : ℒ, Zstar i h * g i j * (M.disc h) ^ 2 =
      (discountFactor M Zstar i) ^ 2 * g i j := fun i j ↦ by
    rw [discountFactor_sq_eq_discountSqSum (hZ i), discountSqSum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ ↦ by ring
  rw [step1MISOCPObj_def]; simp_rw [hd1, hd2, hg]
  exact expanded_misocp_sum_eq_weighted_t M X y Zstar t

private lemma step1MISOCP_feasible_ge_loss {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain)
    {Zstar : 𝒩 → ℒ → ℝ} {Pstar : 𝒩 → ℳ → ℝ} (hP : IsPricingFeasible M Zstar Pstar)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {t w : ℳ → ℝ} {g : 𝒩 → ℳ → ℝ}
    (hf : IsStep1MISOCPFeasible M Zstar X y t w g) :
    jdpewLossObj M X y Zstar ≤ step1MISOCPObj M Zstar y t g := by
  have hf' := isStep1MISOCPFeasible_iff.mp hf
  have hD := isDesignFeasible_iff.mp hf'.1
  have hP' := isPricingFeasible_iff.mp hP
  have hg : ∀ i j, g i j = X i j * t j := fun i j ↦
    bilinearMcCormick_eq_mul_of_isBinary (hD.2.2.2 i j) (hf'.2.2.2.1 i j)
  have hhyp : ∀ j, 1 ≤ t j * choiceDenom M Pstar X j := fun j ↦ by
    rw [choiceDenom_eq_expanded M hP'.2.2.1 j, ← hf'.2.2.1 j]; exact hf'.2.1 j
  rw [step1MISOCPObj_eq_weighted_t M (X := X) (y := y) hP'.1 hg]
  exact lossObj_le_weighted_t hM hD.2.2.2 hP'.1 hP'.2.2.1 hhyp

/-- Any design-feasible `(X, y)` lifts to a Step 1 MISOCP feasible tuple attaining
`jdpewLossObj M X y Zstar`. -/
theorem step1MISOCP_lift_feasible {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    {Zstar : 𝒩 → ℒ → ℝ} {Pstar : 𝒩 → ℳ → ℝ} (hP : IsPricingFeasible M Zstar Pstar)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} (hD : IsDesignFeasible M X y) :
    ∃ t w g, IsStep1MISOCPFeasible M Zstar X y t w g ∧
      step1MISOCPObj M Zstar y t g = jdpewLossObj M X y Zstar := by
  have hD' := isDesignFeasible_iff.mp hD
  have hP' := isPricingFeasible_iff.mp hP
  let w : ℳ → ℝ := fun j ↦ choiceDenom M Pstar X j
  let t : ℳ → ℝ := fun j ↦ 1 / w j
  let g : 𝒩 → ℳ → ℝ := fun i j ↦ X i j * t j
  have hpos : ∀ j, 0 < w j := fun j ↦ choiceDenom_pos hM hD'.2.2.2 hP'.1 hP'.2.2.1 j
  refine ⟨t, w, g, isStep1MISOCPFeasible_iff.mpr ⟨hD, fun j ↦ by
    dsimp only [t, w]; rw [one_div_mul_cancel (hpos j).ne'],
    fun j ↦ choiceDenom_eq_expanded M hP'.2.2.1 j, fun i j ↦ ?_,
    fun j ↦ div_nonneg zero_le_one (hpos j).le, fun j ↦ (hpos j).le⟩, ?_⟩
  · have hb := choiceDenom_inv_mem_stepBounds hM hD'.2.2.2 hP'.1 hP'.2.2.1 j
    exact isBilinearMcCormick_mul_of_unit_box
      (hD'.2.2.2 i j).nonneg (hD'.2.2.2 i j).le_one hb.1 hb.2
  · rw [step1MISOCPObj_eq_weighted_t M (X := X) (y := y) hP'.1 (fun _ _ ↦ rfl),
      lossObj_eq_sum_inv M hP'.2.2.1]

/-- Exact equivalence for Step 1 MISOCP (Appendix A.1): under `HasTightConicDomain`, every optimal
solution of `JDPEW'` is Step-1 optimal for `(Z*, P*)` with tight hyperbolic constraints. -/
theorem step1MISOCP_optimal_implies_step1_optimal {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain)
    {Zstar : 𝒩 → ℒ → ℝ} {Pstar : 𝒩 → ℳ → ℝ} (hP : IsPricingFeasible M Zstar Pstar)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {t w : ℳ → ℝ} {g : 𝒩 → ℳ → ℝ}
    (hopt : IsStep1MISOCPOptimal M Zstar X y t w g) :
    IsStep1Optimal M Pstar X y ∧ ∀ j : ℳ, t j * w j = 1 := by
  have hfeas := isStep1MISOCPFeasible_iff.mp hopt.1
  have hD := hfeas.1; have hD' := isDesignFeasible_iff.mp hD
  have hP' := isPricingFeasible_iff.mp hP
  have hg : ∀ i j, g i j = X i j * t j := fun i j ↦
    bilinearMcCormick_eq_mul_of_isBinary (hD'.2.2.2 i j) (hfeas.2.2.2.1 i j)
  have hw : ∀ j, w j = choiceDenom M Pstar X j := fun j ↦ by
    rw [hfeas.2.2.1 j, choiceDenom_eq_expanded M hP'.2.2.1 j]
  obtain ⟨t₀, w₀, g₀, hf₀, heq₀⟩ := step1MISOCP_lift_feasible hM.toHasValidDomain hP hD
  have hval_eq : step1MISOCPObj M Zstar y t g = jdpewLossObj M X y Zstar :=
    le_antisymm (heq₀ ▸ hopt.2 X y t₀ w₀ g₀ hf₀) (step1MISOCP_feasible_ge_loss hM hP hopt.1)
  refine ⟨isStep1Optimal_iff.mpr ⟨hD, fun X' y' hD' ↦ ?_⟩, fun j ↦ ?_⟩
  · obtain ⟨t', w', g', hf', heq'⟩ := step1MISOCP_lift_feasible hM.toHasValidDomain hP hD'
    have hloss : jdpewLossObj M X y Zstar ≤ jdpewLossObj M X' y' Zstar := by
      rw [← hval_eq, ← heq']; exact hopt.2 X' y' t' w' g' hf'
    rw [jdpewObj_eq_const_sub_loss hM.toHasValidDomain (isJDPEWFeasible_iff.mpr ⟨hD', hP⟩),
      jdpewObj_eq_const_sub_loss hM.toHasValidDomain (isJDPEWFeasible_iff.mpr ⟨hD, hP⟩)]
    linarith
  · rw [hw j]
    exact tight_of_weighted_t_eq_lossObj hM hD'.2.2.2 hP'.1 hP'.2.2.1
      (fun k ↦ by rw [← hw k]; exact hfeas.2.1 k)
      ((step1MISOCPObj_eq_weighted_t M (X := X) (y := y) hP'.1 hg).symm.trans hval_eq) j

/-- Exact iff characterization of Step 1 optimality via the Step 1 MISOCP (`JDPEW'`). -/
theorem step1_optimal_iff_exists_step1MISOCP_optimal {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain)
    {Zstar : 𝒩 → ℒ → ℝ} {Pstar : 𝒩 → ℳ → ℝ} (hP : IsPricingFeasible M Zstar Pstar)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} :
    IsStep1Optimal M Pstar X y ↔ ∃ t w g, IsStep1MISOCPOptimal M Zstar X y t w g := by
  refine ⟨fun hopt ↦ ?_, fun ⟨_, _, _, hopt⟩ ↦
    (step1MISOCP_optimal_implies_step1_optimal hM hP hopt).1⟩
  obtain ⟨t, w, g, hf, heq⟩ := step1MISOCP_lift_feasible hM.toHasValidDomain hP hopt.1
  refine ⟨t, w, g, isStep1MISOCPOptimal_iff.mpr ⟨hf, fun X' y' t' w' g' hf' ↦ ?_⟩⟩
  have hle' := step1MISOCP_feasible_ge_loss hM hP hf'
  have hobj := hopt.2 X' y' (isStep1MISOCPFeasible_iff.mp hf').1
  rw [jdpewObj_eq_const_sub_loss hM.toHasValidDomain
      (isJDPEWFeasible_iff.mpr ⟨(isStep1MISOCPFeasible_iff.mp hf').1, hP⟩),
    jdpewObj_eq_const_sub_loss hM.toHasValidDomain (isJDPEWFeasible_iff.mpr ⟨hopt.1, hP⟩)] at hobj
  linarith

private lemma step1MISOCP_feasible_ge_loss_of_RHat_nonneg {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (hR : ∀ j, 0 ≤ RHat M j)
    {Zstar : 𝒩 → ℒ → ℝ} {Pstar : 𝒩 → ℳ → ℝ} (hP : IsPricingFeasible M Zstar Pstar)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {t w : ℳ → ℝ} {g : 𝒩 → ℳ → ℝ}
    (hf : IsStep1MISOCPFeasible M Zstar X y t w g) :
    jdpewLossObj M X y Zstar ≤ step1MISOCPObj M Zstar y t g := by
  have hf' := isStep1MISOCPFeasible_iff.mp hf
  have hD := isDesignFeasible_iff.mp hf'.1
  have hP' := isPricingFeasible_iff.mp hP
  have hg : ∀ i j, g i j = X i j * t j := fun i j ↦
    bilinearMcCormick_eq_mul_of_isBinary (hD.2.2.2 i j) (hf'.2.2.2.1 i j)
  have hhyp : ∀ j, 1 ≤ t j * choiceDenom M Pstar X j := fun j ↦ by
    rw [choiceDenom_eq_expanded M hP'.2.2.1 j, ← hf'.2.2.1 j]; exact hf'.2.1 j
  rw [step1MISOCPObj_eq_weighted_t M (X := X) (y := y) hP'.1 hg]
  exact lossObj_le_weighted_t_of_RHat_nonneg hM hR hD.2.2.2 hP'.1 hP'.2.2.1 hhyp

/-- Sharp Step 1 MISOCP optimality implication under `HasValidDomain` and `∀ j, 0 ≤ RHat M j`. -/
theorem step1MISOCP_optimal_implies_step1_optimal_of_RHat_nonneg {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (hR : ∀ j, 0 ≤ RHat M j)
    {Zstar : 𝒩 → ℒ → ℝ} {Pstar : 𝒩 → ℳ → ℝ} (hP : IsPricingFeasible M Zstar Pstar)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} {t w : ℳ → ℝ} {g : 𝒩 → ℳ → ℝ}
    (hopt : IsStep1MISOCPOptimal M Zstar X y t w g) :
    IsStep1Optimal M Pstar X y := by
  have hD := (isStep1MISOCPFeasible_iff.mp hopt.1).1
  obtain ⟨t₀, w₀, g₀, hf₀, heq₀⟩ := step1MISOCP_lift_feasible hM hP hD
  have hval_eq : step1MISOCPObj M Zstar y t g = jdpewLossObj M X y Zstar :=
    le_antisymm (heq₀ ▸ hopt.2 X y t₀ w₀ g₀ hf₀)
      (step1MISOCP_feasible_ge_loss_of_RHat_nonneg hM hR hP hopt.1)
  refine isStep1Optimal_iff.mpr ⟨hD, fun X' y' hD' ↦ ?_⟩
  obtain ⟨t', w', g', hf', heq'⟩ := step1MISOCP_lift_feasible hM hP hD'
  have hloss : jdpewLossObj M X y Zstar ≤ jdpewLossObj M X' y' Zstar := by
    rw [← hval_eq, ← heq']; exact hopt.2 X' y' t' w' g' hf'
  rw [jdpewObj_eq_const_sub_loss hM (isJDPEWFeasible_iff.mpr ⟨hD', hP⟩),
    jdpewObj_eq_const_sub_loss hM (isJDPEWFeasible_iff.mpr ⟨hD, hP⟩)]
  linarith

/-- Sharp iff characterization of Step 1 optimality via the Step 1 MISOCP (`JDPEW'`) under
`HasValidDomain` and `∀ j, 0 ≤ RHat M j`. -/
theorem step1_optimal_iff_exists_step1MISOCP_optimal_of_RHat_nonneg {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (hR : ∀ j, 0 ≤ RHat M j)
    {Zstar : 𝒩 → ℒ → ℝ} {Pstar : 𝒩 → ℳ → ℝ} (hP : IsPricingFeasible M Zstar Pstar)
    {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} :
    IsStep1Optimal M Pstar X y ↔ ∃ t w g, IsStep1MISOCPOptimal M Zstar X y t w g := by
  refine ⟨fun hopt ↦ ?_, fun ⟨_, _, _, hopt⟩ ↦
    step1MISOCP_optimal_implies_step1_optimal_of_RHat_nonneg hM hR hP hopt⟩
  obtain ⟨t, w, g, hf, heq⟩ := step1MISOCP_lift_feasible hM hP hopt.1
  refine ⟨t, w, g, isStep1MISOCPOptimal_iff.mpr ⟨hf, fun X' y' t' w' g' hf' ↦ ?_⟩⟩
  have hle' := step1MISOCP_feasible_ge_loss_of_RHat_nonneg hM hR hP hf'
  have hobj := hopt.2 X' y' (isStep1MISOCPFeasible_iff.mp hf').1
  rw [jdpewObj_eq_const_sub_loss hM
      (isJDPEWFeasible_iff.mpr ⟨(isStep1MISOCPFeasible_iff.mp hf').1, hP⟩),
    jdpewObj_eq_const_sub_loss hM (isJDPEWFeasible_iff.mpr ⟨hopt.1, hP⟩)] at hobj
  linarith

/-- Objective of the Step 2 MISOCP reformulation (`JDPEW''`) in Appendix A.2. -/
noncomputable def step2MISOCPObj {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Xstar : 𝒩 → ℳ → ℝ) (ystar : 𝒩 → ℝ)
    (t : ℳ → ℝ) (g : 𝒩 → ℳ → ℒ → ℝ) : ℝ :=
  ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j + ∑ i : 𝒩, M.theta * ystar i +
    ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * Xstar i j * t j -
      PHat M i j * (∑ h : ℒ, g i j h * Xstar i j * M.disc h) + CHat M i j * Xstar i j * t j) +
    ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
      (-RHat M j * (∑ h : ℒ, g i j h * Xstar i j * M.disc h) +
        PHat M i j * (∑ h : ℒ, g i j h * Xstar i j * (M.disc h) ^ 2) -
        (∑ h : ℒ, g i j h * Xstar i j * M.disc h) * CHat M i j)

/-- Definitional unfolding of `step2MISOCPObj`. -/
lemma step2MISOCPObj_def {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Xstar : 𝒩 → ℳ → ℝ) (ystar : 𝒩 → ℝ)
    (t : ℳ → ℝ) (g : 𝒩 → ℳ → ℒ → ℝ) :
    step2MISOCPObj M Xstar ystar t g =
      ∑ j : ℳ, M.lam j * M.u0 j * RHat M j * t j + ∑ i : 𝒩, M.theta * ystar i +
        ∑ j : ℳ, M.lam j * ∑ i : 𝒩, VHat M i j * (RHat M j * Xstar i j * t j -
          PHat M i j * (∑ h : ℒ, g i j h * Xstar i j * M.disc h) + CHat M i j * Xstar i j * t j) +
        ∑ j : ℳ, M.lam j * ∑ i : 𝒩, M.beta j * PHat M i j *
          (-RHat M j * (∑ h : ℒ, g i j h * Xstar i j * M.disc h) +
            PHat M i j * (∑ h : ℒ, g i j h * Xstar i j * (M.disc h) ^ 2) -
            (∑ h : ℒ, g i j h * Xstar i j * M.disc h) * CHat M i j) := by rfl

/-- Feasibility for the Step 2 MISOCP reformulation (`JDPEW''`) in Appendix A.2. -/
def IsStep2MISOCPFeasible {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Xstar : 𝒩 → ℳ → ℝ)
    (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ) (g : 𝒩 → ℳ → ℒ → ℝ) : Prop :=
  IsPricingFeasible M Z P ∧ (∀ j, 1 ≤ t j * w j) ∧
  (∀ j, w j = M.u0 j + ∑ i : 𝒩, (VHat M i j * Xstar i j -
    M.beta j * PHat M i j * (∑ h : ℒ, Z i h * Xstar i j * M.disc h))) ∧
  (∀ i j h, IsBilinearMcCormick (Z i h) (t j) (g i j h) (stepTLower M j) (stepTUpper M j)) ∧
  (∀ j, 0 ≤ t j) ∧ (∀ j, 0 ≤ w j)

/-- Definitional unfolding of `IsStep2MISOCPFeasible`. -/
lemma isStep2MISOCPFeasible_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Xstar : 𝒩 → ℳ → ℝ)
    (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ) (g : 𝒩 → ℳ → ℒ → ℝ) :
    IsStep2MISOCPFeasible M Xstar Z P t w g = (IsPricingFeasible M Z P ∧ (∀ j, 1 ≤ t j * w j) ∧
      (∀ j, w j = M.u0 j + ∑ i : 𝒩, (VHat M i j * Xstar i j -
        M.beta j * PHat M i j * (∑ h : ℒ, Z i h * Xstar i j * M.disc h))) ∧
      (∀ i j h, IsBilinearMcCormick (Z i h) (t j) (g i j h) (stepTLower M j) (stepTUpper M j)) ∧
      (∀ j, 0 ≤ t j) ∧ (∀ j, 0 ≤ w j)) := by rfl

/-- Equivalence characterization of `IsStep2MISOCPFeasible`. -/
@[simp]
lemma isStep2MISOCPFeasible_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {Xstar : 𝒩 → ℳ → ℝ}
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {g : 𝒩 → ℳ → ℒ → ℝ} :
    IsStep2MISOCPFeasible M Xstar Z P t w g ↔ IsPricingFeasible M Z P ∧ (∀ j, 1 ≤ t j * w j) ∧
      (∀ j, w j = M.u0 j + ∑ i : 𝒩, (VHat M i j * Xstar i j -
        M.beta j * PHat M i j * (∑ h : ℒ, Z i h * Xstar i j * M.disc h))) ∧
      (∀ i j h, IsBilinearMcCormick (Z i h) (t j) (g i j h) (stepTLower M j) (stepTUpper M j)) ∧
      (∀ j, 0 ≤ t j) ∧ (∀ j, 0 ≤ w j) := Iff.rfl

/-- Optimality for the Step 2 MISOCP minimization problem (`JDPEW''`). -/
def IsStep2MISOCPOptimal {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Xstar : 𝒩 → ℳ → ℝ) (ystar : 𝒩 → ℝ)
    (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ) (g : 𝒩 → ℳ → ℒ → ℝ) : Prop :=
  IsStep2MISOCPFeasible M Xstar Z P t w g ∧
  ∀ Z' P' t' w' g', IsStep2MISOCPFeasible M Xstar Z' P' t' w' g' →
    step2MISOCPObj M Xstar ystar t g ≤ step2MISOCPObj M Xstar ystar t' g'

/-- Definitional unfolding of `IsStep2MISOCPOptimal`. -/
lemma isStep2MISOCPOptimal_def {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (Xstar : 𝒩 → ℳ → ℝ) (ystar : 𝒩 → ℝ)
    (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) (t w : ℳ → ℝ) (g : 𝒩 → ℳ → ℒ → ℝ) :
    IsStep2MISOCPOptimal M Xstar ystar Z P t w g = (IsStep2MISOCPFeasible M Xstar Z P t w g ∧
      ∀ Z' P' t' w' g', IsStep2MISOCPFeasible M Xstar Z' P' t' w' g' →
        step2MISOCPObj M Xstar ystar t g ≤ step2MISOCPObj M Xstar ystar t' g') := by rfl

/-- Equivalence characterization of `IsStep2MISOCPOptimal`. -/
@[simp]
lemma isStep2MISOCPOptimal_iff {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {Xstar : 𝒩 → ℳ → ℝ} {ystar : 𝒩 → ℝ}
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {g : 𝒩 → ℳ → ℒ → ℝ} :
    IsStep2MISOCPOptimal M Xstar ystar Z P t w g ↔ IsStep2MISOCPFeasible M Xstar Z P t w g ∧
      ∀ Z' P' t' w' g', IsStep2MISOCPFeasible M Xstar Z' P' t' w' g' →
        step2MISOCPObj M Xstar ystar t g ≤ step2MISOCPObj M Xstar ystar t' g' := Iff.rfl

private lemma step2MISOCPObj_eq_weighted_t {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) {Xstar : 𝒩 → ℳ → ℝ} {ystar : 𝒩 → ℝ}
    {Z : 𝒩 → ℒ → ℝ} {t : ℳ → ℝ} {g : 𝒩 → ℳ → ℒ → ℝ}
    (hZ : ∀ i, IsSos1 (Z i)) (hg : ∀ i j h, g i j h = Z i h * t j) :
    step2MISOCPObj M Xstar ystar t g = misocpWeightedT M Xstar ystar Z t := by
  have hd1 : ∀ i j, ∑ h : ℒ, g i j h * Xstar i j * M.disc h =
      discountFactor M Z i * (Xstar i j * t j) := fun i j ↦ by
    rw [discountFactor_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [hg i j h]; ring
  have hd2 : ∀ i j, ∑ h : ℒ, g i j h * Xstar i j * (M.disc h) ^ 2 =
      (discountFactor M Z i) ^ 2 * (Xstar i j * t j) := fun i j ↦ by
    rw [discountFactor_sq_eq_discountSqSum (hZ i), discountSqSum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [hg i j h]; ring
  rw [step2MISOCPObj_def]; simp_rw [hd1, hd2, mul_assoc]
  simpa only [mul_assoc] using expanded_misocp_sum_eq_weighted_t M Xstar ystar Z t

private lemma step2MISOCP_feasible_ge_loss {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain)
    {Xstar : 𝒩 → ℳ → ℝ} {ystar : 𝒩 → ℝ} (hD : IsDesignFeasible M Xstar ystar)
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {g : 𝒩 → ℳ → ℒ → ℝ}
    (hf : IsStep2MISOCPFeasible M Xstar Z P t w g) :
    jdpewLossObj M Xstar ystar Z ≤ step2MISOCPObj M Xstar ystar t g := by
  have hf' := isStep2MISOCPFeasible_iff.mp hf
  have hD' := isDesignFeasible_iff.mp hD
  have hP := isPricingFeasible_iff.mp hf'.1
  have hg : ∀ i j h, g i j h = Z i h * t j := fun i j h ↦
    bilinearMcCormick_eq_mul_of_isBinary (((isSos1_iff _).mp (hP.1 i)).1 h) (hf'.2.2.2.1 i j h)
  have hhyp : ∀ j, 1 ≤ t j * choiceDenom M P Xstar j := fun j ↦ by
    rw [choiceDenom_eq_expanded M hP.2.2.1 j, ← hf'.2.2.1 j]; exact hf'.2.1 j
  rw [step2MISOCPObj_eq_weighted_t M (Xstar := Xstar) (ystar := ystar) hP.1 hg]
  exact lossObj_le_weighted_t hM hD'.2.2.2 hP.1 hP.2.2.1 hhyp

/-- Any pricing-feasible `(Z, P)` lifts to a Step 2 MISOCP feasible tuple attaining
`jdpewLossObj M Xstar ystar Z`. -/
theorem step2MISOCP_lift_feasible {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain)
    {Xstar : 𝒩 → ℳ → ℝ} {ystar : 𝒩 → ℝ} (hD : IsDesignFeasible M Xstar ystar)
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} (hP : IsPricingFeasible M Z P) :
    ∃ t w g, IsStep2MISOCPFeasible M Xstar Z P t w g ∧
      step2MISOCPObj M Xstar ystar t g = jdpewLossObj M Xstar ystar Z := by
  have hD' := isDesignFeasible_iff.mp hD; have hP' := isPricingFeasible_iff.mp hP
  let w : ℳ → ℝ := fun j ↦ choiceDenom M P Xstar j
  let t : ℳ → ℝ := fun j ↦ 1 / w j
  let g : 𝒩 → ℳ → ℒ → ℝ := fun i j h ↦ Z i h * t j
  have hpos : ∀ j, 0 < w j := fun j ↦ choiceDenom_pos hM hD'.2.2.2 hP'.1 hP'.2.2.1 j
  refine ⟨t, w, g, isStep2MISOCPFeasible_iff.mpr ⟨hP, fun j ↦ by
    dsimp only [t, w]; rw [one_div_mul_cancel (hpos j).ne'],
    fun j ↦ choiceDenom_eq_expanded M hP'.2.2.1 j, fun i j h ↦ ?_,
    fun j ↦ div_nonneg zero_le_one (hpos j).le, fun j ↦ (hpos j).le⟩, ?_⟩
  · have hb := choiceDenom_inv_mem_stepBounds hM hD'.2.2.2 hP'.1 hP'.2.2.1 j
    exact isBilinearMcCormick_mul_of_unit_box ((hP'.1 i).nonneg h) ((hP'.1 i).le_one h) hb.1 hb.2
  · rw [step2MISOCPObj_eq_weighted_t M (Xstar := Xstar) (ystar := ystar) hP'.1 (fun _ _ _ ↦ rfl),
      lossObj_eq_sum_inv M hP'.2.2.1]

/-- Exact equivalence for Step 2 MISOCP (Appendix A.2): under `HasTightConicDomain`, every optimal
solution of `JDPEW''` is Step-2 optimal for `(X*, y*)` with tight hyperbolic constraints. -/
theorem step2MISOCP_optimal_implies_step2_optimal {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain)
    {Xstar : 𝒩 → ℳ → ℝ} {ystar : 𝒩 → ℝ} (hD : IsDesignFeasible M Xstar ystar)
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {g : 𝒩 → ℳ → ℒ → ℝ}
    (hopt : IsStep2MISOCPOptimal M Xstar ystar Z P t w g) :
    IsStep2Optimal M Xstar ystar Z P ∧ ∀ j : ℳ, t j * w j = 1 := by
  have hfeas := isStep2MISOCPFeasible_iff.mp hopt.1
  have hP := hfeas.1; have hD' := isDesignFeasible_iff.mp hD
  have hP' := isPricingFeasible_iff.mp hP
  have hg : ∀ i j h, g i j h = Z i h * t j := fun i j h ↦
    bilinearMcCormick_eq_mul_of_isBinary (((isSos1_iff _).mp (hP'.1 i)).1 h) (hfeas.2.2.2.1 i j h)
  have hw : ∀ j, w j = choiceDenom M P Xstar j := fun j ↦ by
    rw [hfeas.2.2.1 j, choiceDenom_eq_expanded M hP'.2.2.1 j]
  obtain ⟨t₀, w₀, g₀, hf₀, heq₀⟩ := step2MISOCP_lift_feasible hM.toHasValidDomain hD hP
  have hval_eq : step2MISOCPObj M Xstar ystar t g = jdpewLossObj M Xstar ystar Z :=
    le_antisymm (heq₀ ▸ hopt.2 Z P t₀ w₀ g₀ hf₀) (step2MISOCP_feasible_ge_loss hM hD hopt.1)
  refine ⟨isStep2Optimal_iff.mpr ⟨hP, fun Z' P' hP' ↦ ?_⟩, fun j ↦ ?_⟩
  · obtain ⟨t', w', g', hf', heq'⟩ := step2MISOCP_lift_feasible hM.toHasValidDomain hD hP'
    have hloss : jdpewLossObj M Xstar ystar Z ≤ jdpewLossObj M Xstar ystar Z' := by
      rw [← hval_eq, ← heq']; exact hopt.2 Z' P' t' w' g' hf'
    rw [jdpewObj_eq_const_sub_loss hM.toHasValidDomain (isJDPEWFeasible_iff.mpr ⟨hD, hP'⟩),
      jdpewObj_eq_const_sub_loss hM.toHasValidDomain (isJDPEWFeasible_iff.mpr ⟨hD, hP⟩)]
    linarith
  · rw [hw j]
    exact tight_of_weighted_t_eq_lossObj hM hD'.2.2.2 hP'.1 hP'.2.2.1
      (fun k ↦ by rw [← hw k]; exact hfeas.2.1 k)
      ((step2MISOCPObj_eq_weighted_t M (Xstar := Xstar) (ystar := ystar) hP'.1 hg).symm.trans
        hval_eq) j

/-- Exact iff characterization of Step 2 optimality via the Step 2 MISOCP (`JDPEW''`). -/
theorem step2_optimal_iff_exists_step2MISOCP_optimal {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasTightConicDomain)
    {Xstar : 𝒩 → ℳ → ℝ} {ystar : 𝒩 → ℝ} (hD : IsDesignFeasible M Xstar ystar)
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    IsStep2Optimal M Xstar ystar Z P ↔ ∃ t w g, IsStep2MISOCPOptimal M Xstar ystar Z P t w g := by
  refine ⟨fun hopt ↦ ?_, fun ⟨_, _, _, hopt⟩ ↦
    (step2MISOCP_optimal_implies_step2_optimal hM hD hopt).1⟩
  obtain ⟨t, w, g, hf, heq⟩ := step2MISOCP_lift_feasible hM.toHasValidDomain hD hopt.1
  refine ⟨t, w, g, isStep2MISOCPOptimal_iff.mpr ⟨hf, fun Z' P' t' w' g' hf' ↦ ?_⟩⟩
  have hle' := step2MISOCP_feasible_ge_loss hM hD hf'
  have hobj := hopt.2 Z' P' (isStep2MISOCPFeasible_iff.mp hf').1
  rw [jdpewObj_eq_const_sub_loss hM.toHasValidDomain
      (isJDPEWFeasible_iff.mpr ⟨hD, (isStep2MISOCPFeasible_iff.mp hf').1⟩),
    jdpewObj_eq_const_sub_loss hM.toHasValidDomain (isJDPEWFeasible_iff.mpr ⟨hD, hopt.1⟩)] at hobj
  linarith

private lemma step2MISOCP_feasible_ge_loss_of_RHat_nonneg {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (hR : ∀ j, 0 ≤ RHat M j)
    {Xstar : 𝒩 → ℳ → ℝ} {ystar : 𝒩 → ℝ} (hD : IsDesignFeasible M Xstar ystar)
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {g : 𝒩 → ℳ → ℒ → ℝ}
    (hf : IsStep2MISOCPFeasible M Xstar Z P t w g) :
    jdpewLossObj M Xstar ystar Z ≤ step2MISOCPObj M Xstar ystar t g := by
  have hf' := isStep2MISOCPFeasible_iff.mp hf
  have hD' := isDesignFeasible_iff.mp hD
  have hP := isPricingFeasible_iff.mp hf'.1
  have hg : ∀ i j h, g i j h = Z i h * t j := fun i j h ↦
    bilinearMcCormick_eq_mul_of_isBinary (((isSos1_iff _).mp (hP.1 i)).1 h) (hf'.2.2.2.1 i j h)
  have hhyp : ∀ j, 1 ≤ t j * choiceDenom M P Xstar j := fun j ↦ by
    rw [choiceDenom_eq_expanded M hP.2.2.1 j, ← hf'.2.2.1 j]; exact hf'.2.1 j
  rw [step2MISOCPObj_eq_weighted_t M (Xstar := Xstar) (ystar := ystar) hP.1 hg]
  exact lossObj_le_weighted_t_of_RHat_nonneg hM hR hD'.2.2.2 hP.1 hP.2.2.1 hhyp

/-- Sharp Step 2 MISOCP optimality implication under `HasValidDomain` and `∀ j, 0 ≤ RHat M j`. -/
theorem step2MISOCP_optimal_implies_step2_optimal_of_RHat_nonneg {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (hR : ∀ j, 0 ≤ RHat M j)
    {Xstar : 𝒩 → ℳ → ℝ} {ystar : 𝒩 → ℝ} (hD : IsDesignFeasible M Xstar ystar)
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} {t w : ℳ → ℝ} {g : 𝒩 → ℳ → ℒ → ℝ}
    (hopt : IsStep2MISOCPOptimal M Xstar ystar Z P t w g) :
    IsStep2Optimal M Xstar ystar Z P := by
  have hP := (isStep2MISOCPFeasible_iff.mp hopt.1).1
  obtain ⟨t₀, w₀, g₀, hf₀, heq₀⟩ := step2MISOCP_lift_feasible hM hD hP
  have hval_eq : step2MISOCPObj M Xstar ystar t g = jdpewLossObj M Xstar ystar Z :=
    le_antisymm (heq₀ ▸ hopt.2 Z P t₀ w₀ g₀ hf₀)
      (step2MISOCP_feasible_ge_loss_of_RHat_nonneg hM hR hD hopt.1)
  refine isStep2Optimal_iff.mpr ⟨hP, fun Z' P' hP' ↦ ?_⟩
  obtain ⟨t', w', g', hf', heq'⟩ := step2MISOCP_lift_feasible hM hD hP'
  have hloss : jdpewLossObj M Xstar ystar Z ≤ jdpewLossObj M Xstar ystar Z' := by
    rw [← hval_eq, ← heq']; exact hopt.2 Z' P' t' w' g' hf'
  rw [jdpewObj_eq_const_sub_loss hM (isJDPEWFeasible_iff.mpr ⟨hD, hP'⟩),
    jdpewObj_eq_const_sub_loss hM (isJDPEWFeasible_iff.mpr ⟨hD, hP⟩)]
  linarith

/-- Sharp iff characterization of Step 2 optimality via the Step 2 MISOCP (`JDPEW''`) under
`HasValidDomain` and `∀ j, 0 ≤ RHat M j`. -/
theorem step2_optimal_iff_exists_step2MISOCP_optimal_of_RHat_nonneg {𝒩 ℳ 𝒲 ℒ : Type*}
    [Fintype 𝒩] [Nonempty 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} (hM : M.HasValidDomain) (hR : ∀ j, 0 ≤ RHat M j)
    {Xstar : 𝒩 → ℳ → ℝ} {ystar : 𝒩 → ℝ} (hD : IsDesignFeasible M Xstar ystar)
    {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    IsStep2Optimal M Xstar ystar Z P ↔ ∃ t w g, IsStep2MISOCPOptimal M Xstar ystar Z P t w g := by
  refine ⟨fun hopt ↦ ?_, fun ⟨_, _, _, hopt⟩ ↦
    step2MISOCP_optimal_implies_step2_optimal_of_RHat_nonneg hM hR hD hopt⟩
  obtain ⟨t, w, g, hf, heq⟩ := step2MISOCP_lift_feasible hM hD hopt.1
  refine ⟨t, w, g, isStep2MISOCPOptimal_iff.mpr ⟨hf, fun Z' P' t' w' g' hf' ↦ ?_⟩⟩
  have hle' := step2MISOCP_feasible_ge_loss_of_RHat_nonneg hM hR hD hf'
  have hobj := hopt.2 Z' P' (isStep2MISOCPFeasible_iff.mp hf').1
  rw [jdpewObj_eq_const_sub_loss hM
      (isJDPEWFeasible_iff.mpr ⟨hD, (isStep2MISOCPFeasible_iff.mp hf').1⟩),
    jdpewObj_eq_const_sub_loss hM (isJDPEWFeasible_iff.mpr ⟨hD, hopt.1⟩)] at hobj
  linarith

end AppendixAMISOCP

section AppendixBBenchmarks

/-- Feasibility for Benchmark 1 (`BM-1`: consistent EW design `x` across all product groups). -/
def IsBM1Feasible {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (x : 𝒩 → ℝ) : Prop :=
  (∀ k : 𝒲, 1 ≤ ∑ i : 𝒩, M.incl i k * x i) ∧ (∀ i : 𝒩, IsBinary (x i))

/-- Definitional unfolding of `IsBM1Feasible`. -/
lemma isBM1Feasible_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (x : 𝒩 → ℝ) :
    IsBM1Feasible M x =
      ((∀ k : 𝒲, 1 ≤ ∑ i : 𝒩, M.incl i k * x i) ∧ (∀ i : 𝒩, IsBinary (x i))) := by rfl

/-- Equivalence characterization of `IsBM1Feasible`. -/
@[simp]
lemma isBM1Feasible_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {x : 𝒩 → ℝ} :
    IsBM1Feasible M x ↔
      (∀ k : 𝒲, 1 ≤ ∑ i : 𝒩, M.incl i k * x i) ∧ (∀ i : 𝒩, IsBinary (x i)) := Iff.rfl

/-- Optimality for Benchmark 1 (`BM-1`) at fixed prices `P0`. -/
def IsBM1Optimal {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P0 : 𝒩 → ℳ → ℝ) (x : 𝒩 → ℝ) : Prop :=
  IsBM1Feasible M x ∧
  ∀ x', IsBM1Feasible M x' → jdpewObj M (fun i _ ↦ x' i) x' P0 ≤ jdpewObj M (fun i _ ↦ x i) x P0

/-- Definitional unfolding of `IsBM1Optimal`. -/
lemma isBM1Optimal_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P0 : 𝒩 → ℳ → ℝ) (x : 𝒩 → ℝ) :
    IsBM1Optimal M P0 x = (IsBM1Feasible M x ∧ ∀ x', IsBM1Feasible M x' →
      jdpewObj M (fun i _ ↦ x' i) x' P0 ≤ jdpewObj M (fun i _ ↦ x i) x P0) := by rfl

/-- Equivalence characterization of `IsBM1Optimal`. -/
@[simp]
lemma isBM1Optimal_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {P0 : 𝒩 → ℳ → ℝ} {x : 𝒩 → ℝ} :
    IsBM1Optimal M P0 x ↔ IsBM1Feasible M x ∧ ∀ x', IsBM1Feasible M x' →
      jdpewObj M (fun i _ ↦ x' i) x' P0 ≤ jdpewObj M (fun i _ ↦ x i) x P0 := Iff.rfl

/-- Feasibility for Benchmark 2 (`BM-2`: personalized EW design `(X, y)` at fixed prices). -/
def IsBM2Feasible {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) : Prop :=
  IsDesignFeasible M X y

/-- Definitional unfolding of `IsBM2Feasible`. -/
lemma isBM2Feasible_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) :
    IsBM2Feasible M X y = IsDesignFeasible M X y := by rfl

/-- Equivalence characterization of `IsBM2Feasible`. -/
@[simp]
lemma isBM2Feasible_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} :
    IsBM2Feasible M X y ↔ IsDesignFeasible M X y := Iff.rfl

/-- Optimality for Benchmark 2 (`BM-2`) at fixed prices `P0`. -/
def IsBM2Optimal {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P0 : 𝒩 → ℳ → ℝ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) : Prop :=
  IsStep1Optimal M P0 X y

/-- Definitional unfolding of `IsBM2Optimal`. -/
lemma isBM2Optimal_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (P0 : 𝒩 → ℳ → ℝ) (X : 𝒩 → ℳ → ℝ) (y : 𝒩 → ℝ) :
    IsBM2Optimal M P0 X y = IsStep1Optimal M P0 X y := by rfl

/-- Equivalence characterization of `IsBM2Optimal`. -/
@[simp]
lemma isBM2Optimal_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {P0 : 𝒩 → ℳ → ℝ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ} :
    IsBM2Optimal M P0 X y ↔ IsStep1Optimal M P0 X y := Iff.rfl

/-- Feasibility for Benchmark 3 (`BM-3`: consistent EW design `x` with optimized pricing). -/
def IsBM3Feasible {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (x : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) : Prop :=
  IsBM1Feasible M x ∧ IsPricingFeasible M Z P

/-- Definitional unfolding of `IsBM3Feasible`. -/
lemma isBM3Feasible_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (x : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) :
    IsBM3Feasible M x Z P = (IsBM1Feasible M x ∧ IsPricingFeasible M Z P) := by rfl

/-- Equivalence characterization of `IsBM3Feasible`. -/
@[simp]
lemma isBM3Feasible_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {x : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    IsBM3Feasible M x Z P ↔ IsBM1Feasible M x ∧ IsPricingFeasible M Z P := Iff.rfl

/-- Optimality for Benchmark 3 (`BM-3`). -/
def IsBM3Optimal {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (x : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) : Prop :=
  IsBM3Feasible M x Z P ∧ ∀ x' Z' P', IsBM3Feasible M x' Z' P' →
    jdpewObj M (fun i _ ↦ x' i) x' P' ≤ jdpewObj M (fun i _ ↦ x i) x P

/-- Definitional unfolding of `IsBM3Optimal`. -/
lemma isBM3Optimal_def {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    (M : JDPEWParams 𝒩 ℳ 𝒲 ℒ) (x : 𝒩 → ℝ) (Z : 𝒩 → ℒ → ℝ) (P : 𝒩 → ℳ → ℝ) :
    IsBM3Optimal M x Z P = (IsBM3Feasible M x Z P ∧ ∀ x' Z' P', IsBM3Feasible M x' Z' P' →
      jdpewObj M (fun i _ ↦ x' i) x' P' ≤ jdpewObj M (fun i _ ↦ x i) x P) := by rfl

/-- Equivalence characterization of `IsBM3Optimal`. -/
@[simp]
lemma isBM3Optimal_iff {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {x : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ} :
    IsBM3Optimal M x Z P ↔ IsBM3Feasible M x Z P ∧ ∀ x' Z' P', IsBM3Feasible M x' Z' P' →
      jdpewObj M (fun i _ ↦ x' i) x' P' ≤ jdpewObj M (fun i _ ↦ x i) x P := Iff.rfl

/-- Every `BM-1`-feasible consistent design embeds into `BM-2` via `X i j := x i`, `y i := x i`. -/
theorem bm1_embed_bm2 {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {x : 𝒩 → ℝ} (hx : IsBM1Feasible M x) :
    IsBM2Feasible M (fun i _ ↦ x i) x := by
  rw [isBM1Feasible_iff] at hx
  rw [isBM2Feasible_iff, isDesignFeasible_iff]
  exact ⟨fun _ _ ↦ le_rfl, fun k _ ↦ hx.1 k, hx.2, fun i _ ↦ hx.2 i⟩

/-- Profit domination `opt(BM-1) ≤ opt(BM-2)` for any fixed price matrix `P0`. -/
theorem bm1_opt_le_bm2_opt {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {P0 : 𝒩 → ℳ → ℝ}
    {x₁ : 𝒩 → ℝ} {X₂ : 𝒩 → ℳ → ℝ} {y₂ : 𝒩 → ℝ}
    (h₁ : IsBM1Optimal M P0 x₁) (h₂ : IsBM2Optimal M P0 X₂ y₂) :
    jdpewObj M (fun i _ ↦ x₁ i) x₁ P0 ≤ jdpewObj M X₂ y₂ P0 :=
  h₂.2 (fun i _ ↦ x₁ i) x₁ (isBM2Feasible_iff.mp (bm1_embed_bm2 h₁.1))

/-- Every `BM-1`-feasible design together with pricing-feasible `(Z0, P0)` embeds into `BM-3`. -/
theorem bm1_embed_bm3 {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {x : 𝒩 → ℝ} {Z0 : 𝒩 → ℒ → ℝ} {P0 : 𝒩 → ℳ → ℝ}
    (hx : IsBM1Feasible M x) (hP0 : IsPricingFeasible M Z0 P0) : IsBM3Feasible M x Z0 P0 :=
  isBM3Feasible_iff.mpr ⟨hx, hP0⟩

/-- Profit domination `opt(BM-1) ≤ opt(BM-3)` when the baseline pricing `(Z0, P0)` is feasible. -/
theorem bm1_opt_le_bm3_opt {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {Z0 : 𝒩 → ℒ → ℝ} {P0 : 𝒩 → ℳ → ℝ}
    {x₁ x₃ : 𝒩 → ℝ} {Z₃ : 𝒩 → ℒ → ℝ} {P₃ : 𝒩 → ℳ → ℝ}
    (hP0 : IsPricingFeasible M Z0 P0)
    (h₁ : IsBM1Optimal M P0 x₁) (h₃ : IsBM3Optimal M x₃ Z₃ P₃) :
    jdpewObj M (fun i _ ↦ x₁ i) x₁ P0 ≤ jdpewObj M (fun i _ ↦ x₃ i) x₃ P₃ :=
  h₃.2 x₁ Z0 P0 (bm1_embed_bm3 h₁.1 hP0)

/-- Every `BM-2`-feasible design together with pricing-feasible `(Z0, P0)` embeds into `JDPEW`. -/
theorem bm2_embed_jdpew {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {X : 𝒩 → ℳ → ℝ} {y : 𝒩 → ℝ}
    {Z0 : 𝒩 → ℒ → ℝ} {P0 : 𝒩 → ℳ → ℝ}
    (hD : IsBM2Feasible M X y) (hP0 : IsPricingFeasible M Z0 P0) :
    IsJDPEWFeasible M X y Z0 P0 := isJDPEWFeasible_iff.mpr ⟨hD, hP0⟩

/-- Profit domination `opt(BM-2) ≤ opt(JDPEW)` when the baseline pricing `(Z0, P0)` is feasible. -/
theorem bm2_opt_le_jdpew_opt {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {Z0 : 𝒩 → ℒ → ℝ} {P0 : 𝒩 → ℳ → ℝ}
    {X₂ Xstar : 𝒩 → ℳ → ℝ} {y₂ ystar : 𝒩 → ℝ} {Zstar : 𝒩 → ℒ → ℝ} {Pstar : 𝒩 → ℳ → ℝ}
    (hP0 : IsPricingFeasible M Z0 P0)
    (h₂ : IsBM2Optimal M P0 X₂ y₂) (hJ : IsJDPEWOptimal M Xstar ystar Zstar Pstar) :
    jdpewObj M X₂ y₂ P0 ≤ jdpewObj M Xstar ystar Pstar :=
  (isJDPEWOptimal_iff.mp hJ).2 X₂ y₂ Z0 P0 (bm2_embed_jdpew h₂.1 hP0)

/-- Every `BM-3`-feasible solution embeds into `JDPEW` via `X i j := x i`, `y i := x i`. -/
theorem bm3_embed_jdpew {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {x : 𝒩 → ℝ} {Z : 𝒩 → ℒ → ℝ} {P : 𝒩 → ℳ → ℝ}
    (h₃ : IsBM3Feasible M x Z P) : IsJDPEWFeasible M (fun i _ ↦ x i) x Z P := by
  rw [isBM3Feasible_iff] at h₃
  exact isJDPEWFeasible_iff.mpr ⟨bm1_embed_bm2 h₃.1, h₃.2⟩

/-- Profit domination `opt(BM-3) ≤ opt(JDPEW)`. -/
theorem bm3_opt_le_jdpew_opt {𝒩 ℳ 𝒲 ℒ : Type*} [Fintype 𝒩] [Fintype ℳ] [Fintype 𝒲] [Fintype ℒ]
    {M : JDPEWParams 𝒩 ℳ 𝒲 ℒ} {x₃ : 𝒩 → ℝ} {Z₃ : 𝒩 → ℒ → ℝ} {P₃ : 𝒩 → ℳ → ℝ}
    {Xstar : 𝒩 → ℳ → ℝ} {ystar : 𝒩 → ℝ} {Zstar : 𝒩 → ℒ → ℝ} {Pstar : 𝒩 → ℳ → ℝ}
    (h₃ : IsBM3Optimal M x₃ Z₃ P₃) (hJ : IsJDPEWOptimal M Xstar ystar Zstar Pstar) :
    jdpewObj M (fun i _ ↦ x₃ i) x₃ P₃ ≤ jdpewObj M Xstar ystar Pstar :=
  (isJDPEWOptimal_iff.mp hJ).2 (fun i _ ↦ x₃ i) x₃ Z₃ P₃ (bm3_embed_jdpew h₃.1)

end AppendixBBenchmarks

section NonVacuityWitness

/-- Initial ITS state on the concrete multi-tier witness `sampleParams` from `Model.lean`. -/
noncomputable def sampleITSInit : ITSState (Fin 3) (Fin 2) (Fin 2) :=
  ⟨sampleX, sampleY, sampleZ, sampleP⟩

/-- Definitional unfolding of `sampleITSInit`. -/
lemma sampleITSInit_def : sampleITSInit = ⟨sampleX, sampleY, sampleZ, sampleP⟩ := by rfl

/-- Non-vacuity witness: `itsIterate` initialized at `sampleITSInit` on `sampleParams` generates
a valid ITS trajectory that stabilizes in finitely many steps to a block-optimal solution with
strictly positive expected profit, and the benchmark feasible sets `BM-1`–`BM-3` are nonempty. -/
theorem sampleParams_its_and_benchmarks_witness :
    IsITSTrajectory sampleParams
      (fun α ↦ (itsIterate sampleParams sampleITSInit α).X)
      (fun α ↦ (itsIterate sampleParams sampleITSInit α).y)
      (fun α ↦ (itsIterate sampleParams sampleITSInit α).Z)
      (fun α ↦ (itsIterate sampleParams sampleITSInit α).P) ∧
    (∃ N : ℕ, (∀ α ≥ N,
        itsIterate sampleParams sampleITSInit α = itsIterate sampleParams sampleITSInit N) ∧
      IsStep1Optimal sampleParams (itsIterate sampleParams sampleITSInit N).P
        (itsIterate sampleParams sampleITSInit N).X (itsIterate sampleParams sampleITSInit N).y ∧
      IsStep2Optimal sampleParams (itsIterate sampleParams sampleITSInit N).X
        (itsIterate sampleParams sampleITSInit N).y
        (itsIterate sampleParams sampleITSInit N).Z (itsIterate sampleParams sampleITSInit N).P ∧
      0 < jdpewObj sampleParams (itsIterate sampleParams sampleITSInit N).X
        (itsIterate sampleParams sampleITSInit N).y
        (itsIterate sampleParams sampleITSInit N).P) ∧
    IsBM1Feasible sampleParams (fun i ↦ sampleX i 0) ∧
    IsBM2Feasible sampleParams sampleX sampleY ∧
    IsBM3Feasible sampleParams (fun i ↦ sampleX i 0) sampleZ sampleP := by
  have h0 := sampleParams_feasible_and_pos_profit
  have hinit : IsJDPEWFeasible sampleParams
      sampleITSInit.X sampleITSInit.y sampleITSInit.Z sampleITSInit.P := h0.1
  have hfeas := isJDPEWFeasible_iff.mp h0.1
  have hD := isDesignFeasible_iff.mp hfeas.1
  have htraj := itsIterate_isITSTrajectory hinit
  obtain ⟨N, _, hconst, hs1, hs2⟩ := itsIterate_stabilizes_within_card hinit
  have hpos : 0 < jdpewObj sampleParams (itsIterate sampleParams sampleITSInit N).X
      (itsIterate sampleParams sampleITSInit N).y
      (itsIterate sampleParams sampleITSInit N).P :=
    lt_of_lt_of_le h0.2 (htraj.monotone_obj (Nat.zero_le N))
  have hbm1 : IsBM1Feasible sampleParams (fun i ↦ sampleX i 0) :=
    isBM1Feasible_iff.mpr ⟨fun k ↦ hD.2.1 k 0, fun i ↦ hD.2.2.2 i 0⟩
  exact ⟨htraj, ⟨N, hconst, hs1, hs2, hpos⟩, hbm1, hfeas.1,
    isBM3Feasible_iff.mpr ⟨hbm1, hfeas.2⟩⟩

end NonVacuityWitness

end Papers.arxiv_2501_18203
