module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.NonlinearIntegralEquations
public import Papers.arxiv_2503_07134.Partitions
public import Papers.arxiv_2503_07134.PiecewiseSpaces

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import TauCeti.Order.Interval.Finite
import Papers.arxiv_2503_07134.LinearHalfLineODE

/-!
# Optimal Multiprocesses: Problem Setup, Needle Surgery, and Adjoint Equation

This module formalizes the problem setup, Pontryagin functions, supremum Hamiltonian, `k`-fold
partition needle surgery, composite regularity lemmas, and existence/uniqueness of the adjoint
trajectory from Section 2 (`2-0-Multiprozesse.tex`, `2-2-PMP.tex`, `2-3-Beweis.tex`) of Nico
Tauchnitz's monograph *Optimal control problems with free right end point* (`arXiv:2503.07134v1`)
under standard Lean axioms.

## Main declarations

* `MultiprocessProblem`, `MultiprocessProblem.objective`, `MultiprocessProblem.IsAdmissible`,
  `MultiprocessProblem.IsStrongLocalMin`, `MultiprocessProblem.IsLipRegularWith`,
  `MultiprocessProblem.IsLipRegular`: problem carrier, composite integral objective, admissible
  switching processes, strong local minima, and spatial `C¹` regularity around a reference state
  trajectory.
* `multiprocessModePontryagin`, `multiprocessPontryagin`, `multiprocessHamiltonian`: mode-wise
  Pontryagin functions, partition-composed Pontryagin function, and supremum Hamiltonian over all
  modes and control sets.
* `PartitionK.needleSwitch`, `PartitionK.exists_finset_needleSwitch`: `k`-fold partition surgery
  switching active dynamics to a prescribed mode `s₀` on a needle subinterval `[c, d)` and finite
  endpoint avoidance on `[t₀, t₁]`.
* `isPiecewiseContinuousOn_prodMk`, `isPiecewiseContinuousOn_comp_tube`, `isPiecewiseC1On_inner`,
  `intervalIntegral_eq_sub_of_isPiecewiseC1On`, `isVolterraUniformC1On_partitionCompose`,
  `uniform_fderiv_scalar_partitionCompose`, `hasGradientAt_multiprocessPontryagin`: composite
  piecewise regularity, piecewise-`C¹` inner products, and spatial gradients.
* `existsUnique_multiprocess_adjoint`: existence and uniqueness of the piecewise-`C¹` adjoint
  trajectory.

## Source correspondence

* `2-0-Multiprozesse.tex` and `2-2-PMP.tex` (lines 1–39): `MultiprocessProblem`,
  `MultiprocessProblem.objective`, `MultiprocessProblem.IsAdmissible`,
  `MultiprocessProblem.IsStrongLocalMin`, `MultiprocessProblem.IsLipRegularWith`,
  `MultiprocessProblem.IsLipRegular`, `multiprocessModePontryagin`, `multiprocessPontryagin`,
  `multiprocessHamiltonian`.
* `2-2-PMP.tex` (`SatzPMPeinfachMP`, lines 40–65) and `2-3-Beweis.tex` (lines 1–16):
  `PartitionK.needleSwitch`, `PartitionK.exists_finset_needleSwitch`,
  `existsUnique_multiprocess_adjoint`.

## Formalization notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_07134

/-! ### Multiprocess Control Problem, Pontryagin Functions, and Hamiltonian -/

section ProblemSetup

/-- Data of a finite-horizon optimal multiprocess control problem with free right endpoint over a
state space `E`, `k` control regimes, and indexed control spaces `X : Fin k → Type*`. -/
structure MultiprocessProblem (E : Type*) (k : ℕ) (X : Fin k → Type*) where
  /-- Initial time `t₀`. -/
  t₀ : ℝ
  /-- Terminal time `t₁`. -/
  t₁ : ℝ
  /-- Prescribed initial state `x(t₀) = x₀`. -/
  x₀ : E
  /-- Mode-wise admissible control sets `U_s ⊆ X s`. -/
  U : ∀ s : Fin k, Set (X s)
  /-- Mode-wise running cost integrands `f_s(t, x, u_s)`. -/
  f : ∀ s : Fin k, ℝ → E → X s → ℝ
  /-- Mode-wise state velocity vector fields `φ_s(t, x, u_s)`. -/
  φ : ∀ s : Fin k, ℝ → E → X s → E

/-- Composite integral objective `J(x, u, 𝒜) = ∫_{t₀}^{t₁} (χ_𝒜(t) ∘ f(t, x(t), u(t))) dt` of a
multiprocess control problem. -/
@[expose]
noncomputable def MultiprocessProblem.objective {E : Type*} {k : ℕ} {X : Fin k → Type*}
    (P : MultiprocessProblem E k X) (x : ℝ → E) (u : ∀ s : Fin k, ℝ → X s)
    (A : PartitionK k (Icc P.t₀ P.t₁)) : ℝ :=
  ∫ t in P.t₀..P.t₁, partitionCompose A P.f t (x t) (fun s ↦ u s t)

/-- Unapplied definitional unfolding of `MultiprocessProblem.objective`. -/
lemma MultiprocessProblem.objective_def {E : Type*} {k : ℕ} {X : Fin k → Type*}
    (P : MultiprocessProblem E k X) :
    P.objective = fun x u A ↦ ∫ t in P.t₀..P.t₁, partitionCompose A P.f t (x t) (fun s ↦ u s t) :=
  by rfl

/-- Evaluation of `MultiprocessProblem.objective`. -/
@[simp, grind =]
lemma MultiprocessProblem.objective_apply {E : Type*} {k : ℕ} {X : Fin k → Type*}
    (P : MultiprocessProblem E k X) (x : ℝ → E) (u : ∀ s : Fin k, ℝ → X s)
    (A : PartitionK k (Icc P.t₀ P.t₁)) :
    P.objective x u A = ∫ t in P.t₀..P.t₁, partitionCompose A P.f t (x t) (fun s ↦ u s t) := rfl

/-- A triple `(x, u, A)` is an **admissible multiprocess** if `t₀ < t₁`, `x ∈ PC₁([t₀, t₁], E)`,
each mode control satisfies `u s ∈ PC([t₀, t₁], U s)`, `x(t₀) = x₀`, and the piecewise derivative
satisfies `pwDeriv x t₁ t = χ_A(t) ∘ φ(t, x(t), u(t))` on `[t₀, t₁]`. -/
@[expose]
def MultiprocessProblem.IsAdmissible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)] (P : MultiprocessProblem E k X)
    (x : ℝ → E) (u : ∀ s : Fin k, ℝ → X s) (A : PartitionK k (Icc P.t₀ P.t₁)) : Prop :=
  P.t₀ < P.t₁ ∧ TauCeti.IsPiecewiseC1On x P.t₀ P.t₁ ∧
  (∀ s : Fin k, IsPiecewiseContinuousOn (u s) P.t₀ P.t₁ ∧ MapsTo (u s) (Icc P.t₀ P.t₁) (P.U s)) ∧
  x P.t₀ = P.x₀ ∧
  ∀ t ∈ Icc P.t₀ P.t₁, pwDeriv x P.t₁ t = partitionCompose A P.φ t (x t) (fun s ↦ u s t)

/-- Definitional unfolding of `MultiprocessProblem.IsAdmissible`. -/
lemma MultiprocessProblem.isAdmissible_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)] (P : MultiprocessProblem E k X)
    (x : ℝ → E) (u : ∀ s : Fin k, ℝ → X s) (A : PartitionK k (Icc P.t₀ P.t₁)) :
    P.IsAdmissible x u A = (P.t₀ < P.t₁ ∧ TauCeti.IsPiecewiseC1On x P.t₀ P.t₁ ∧
      (∀ s : Fin k, IsPiecewiseContinuousOn (u s) P.t₀ P.t₁ ∧
        MapsTo (u s) (Icc P.t₀ P.t₁) (P.U s)) ∧ x P.t₀ = P.x₀ ∧
      ∀ t ∈ Icc P.t₀ P.t₁, pwDeriv x P.t₁ t = partitionCompose A P.φ t (x t) (fun s ↦ u s t)) := rfl

/-- Equivalence characterization of `MultiprocessProblem.IsAdmissible`. -/
@[simp, grind =]
lemma MultiprocessProblem.isAdmissible_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)] (P : MultiprocessProblem E k X)
    (x : ℝ → E) (u : ∀ s : Fin k, ℝ → X s) (A : PartitionK k (Icc P.t₀ P.t₁)) :
    P.IsAdmissible x u A ↔ P.t₀ < P.t₁ ∧ TauCeti.IsPiecewiseC1On x P.t₀ P.t₁ ∧
      (∀ s : Fin k, IsPiecewiseContinuousOn (u s) P.t₀ P.t₁ ∧
        MapsTo (u s) (Icc P.t₀ P.t₁) (P.U s)) ∧ x P.t₀ = P.x₀ ∧
      ∀ t ∈ Icc P.t₀ P.t₁,
        pwDeriv x P.t₁ t = partitionCompose A P.φ t (x t) (fun s ↦ u s t) :=
  by rfl

/-- Any admissible multiprocess witnesses that every mode control set `P.U s` is nonempty. -/
theorem MultiprocessProblem.IsAdmissible.controlSet_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)]
    {P : MultiprocessProblem E k X} {x : ℝ → E} {u : ∀ s : Fin k, ℝ → X s}
    {A : PartitionK k (Icc P.t₀ P.t₁)} (h : P.IsAdmissible x u A) (s : Fin k) :
    (P.U s).Nonempty := by
  rw [MultiprocessProblem.isAdmissible_iff] at h
  exact ⟨u s P.t₀, (h.2.2.1 s).2 (left_mem_Icc.mpr h.1.le)⟩

/-- An admissible multiprocess `(x_star, u_star, A_star)` is a **strong local minimum** if there
exists `ε > 0` such that `J(x_star, u_star, A_star) ≤ J(x, u, A)` for every admissible `(x, u, A)`
satisfying `‖x t - x_star t‖ < ε` on `[t₀, t₁]`. -/
@[expose]
def MultiprocessProblem.IsStrongLocalMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)] (P : MultiprocessProblem E k X)
    (x_star : ℝ → E) (u_star : ∀ s : Fin k, ℝ → X s)
    (A_star : PartitionK k (Icc P.t₀ P.t₁)) : Prop :=
  P.IsAdmissible x_star u_star A_star ∧
  ∃ ε > 0, ∀ (x : ℝ → E) (u : ∀ s : Fin k, ℝ → X s) (A : PartitionK k (Icc P.t₀ P.t₁)),
    P.IsAdmissible x u A → (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < ε) →
    P.objective x_star u_star A_star ≤ P.objective x u A

/-- Definitional unfolding of `MultiprocessProblem.IsStrongLocalMin`. -/
lemma MultiprocessProblem.isStrongLocalMin_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)]
    (P : MultiprocessProblem E k X) (x_star : ℝ → E) (u_star : ∀ s : Fin k, ℝ → X s)
    (A_star : PartitionK k (Icc P.t₀ P.t₁)) :
    P.IsStrongLocalMin x_star u_star A_star = (P.IsAdmissible x_star u_star A_star ∧
      ∃ ε > 0, ∀ (x : ℝ → E) (u : ∀ s : Fin k, ℝ → X s) (A : PartitionK k (Icc P.t₀ P.t₁)),
        P.IsAdmissible x u A → (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < ε) →
        P.objective x_star u_star A_star ≤ P.objective x u A) := rfl

/-- Equivalence characterization of `MultiprocessProblem.IsStrongLocalMin`. -/
@[simp, grind =]
lemma MultiprocessProblem.isStrongLocalMin_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)]
    (P : MultiprocessProblem E k X) (x_star : ℝ → E) (u_star : ∀ s : Fin k, ℝ → X s)
    (A_star : PartitionK k (Icc P.t₀ P.t₁)) :
    P.IsStrongLocalMin x_star u_star A_star ↔ P.IsAdmissible x_star u_star A_star ∧
      ∃ ε > 0, ∀ (x : ℝ → E) (u : ∀ s : Fin k, ℝ → X s) (A : PartitionK k (Icc P.t₀ P.t₁)),
        P.IsAdmissible x u A → (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < ε) →
        P.objective x_star u_star A_star ≤ P.objective x u A := by rfl

/-- Spatial `C¹` regularity of a multiprocess problem on the open tube of radius `γ > 0` around a
reference trajectory `x_star` over `[t₀, t₁]`. -/
def MultiprocessProblem.IsLipRegularWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)]
    (P : MultiprocessProblem E k X) (x_star : ℝ → E) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ s : Fin k,
    ContinuousOn (fun q : ℝ × E × X s ↦ P.f s q.1 q.2.1 q.2.2)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
    ContinuousOn (fun q : ℝ × E × X s ↦ P.φ s q.1 q.2.1 q.2.2)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
    (∀ t ∈ Icc P.t₀ P.t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ v : X s,
      DifferentiableAt ℝ (fun y ↦ P.f s t y v) x ∧ DifferentiableAt ℝ (fun y ↦ P.φ s t y v) x) ∧
    ContinuousOn (fun q : ℝ × E × X s ↦ fderiv ℝ (fun y ↦ P.f s q.1 y q.2.2) q.2.1)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
    ContinuousOn (fun q : ℝ × E × X s ↦ fderiv ℝ (fun y ↦ P.φ s q.1 y q.2.2) q.2.1)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ}

/-- Definitional unfolding of `MultiprocessProblem.IsLipRegularWith`. -/
lemma MultiprocessProblem.isLipRegularWith_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)]
    (P : MultiprocessProblem E k X) (x_star : ℝ → E) (γ : ℝ) :
    P.IsLipRegularWith x_star γ = (0 < γ ∧ ∀ s : Fin k,
      ContinuousOn (fun q : ℝ × E × X s ↦ P.f s q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × X s ↦ P.φ s q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ v : X s,
        DifferentiableAt ℝ (fun y ↦ P.f s t y v) x ∧ DifferentiableAt ℝ (fun y ↦ P.φ s t y v) x) ∧
      ContinuousOn (fun q : ℝ × E × X s ↦ fderiv ℝ (fun y ↦ P.f s q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × X s ↦ fderiv ℝ (fun y ↦ P.φ s q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ}) := by rfl

/-- Equivalence characterization of `MultiprocessProblem.IsLipRegularWith`. -/
@[simp, grind =]
lemma MultiprocessProblem.isLipRegularWith_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)]
    (P : MultiprocessProblem E k X) (x_star : ℝ → E) (γ : ℝ) :
    P.IsLipRegularWith x_star γ ↔ 0 < γ ∧ ∀ s : Fin k,
      ContinuousOn (fun q : ℝ × E × X s ↦ P.f s q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × X s ↦ P.φ s q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ v : X s,
        DifferentiableAt ℝ (fun y ↦ P.f s t y v) x ∧ DifferentiableAt ℝ (fun y ↦ P.φ s t y v) x) ∧
      ContinuousOn (fun q : ℝ × E × X s ↦ fderiv ℝ (fun y ↦ P.f s q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × X s ↦ fderiv ℝ (fun y ↦ P.φ s q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} := by rfl

/-- Spatial `C¹` regularity around a reference trajectory `x_star`: existence of a tube radius
`γ > 0` on which all mode integrands `f_s`, vector fields `φ_s`, and their spatial Fréchet
derivatives are jointly continuous. -/
def MultiprocessProblem.IsLipRegular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)]
    (P : MultiprocessProblem E k X) (x_star : ℝ → E) : Prop :=
  ∃ γ > 0, ∀ s : Fin k,
    ContinuousOn (fun q : ℝ × E × X s ↦ P.f s q.1 q.2.1 q.2.2)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
    ContinuousOn (fun q : ℝ × E × X s ↦ P.φ s q.1 q.2.1 q.2.2)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
    (∀ t ∈ Icc P.t₀ P.t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ v : X s,
      DifferentiableAt ℝ (fun y ↦ P.f s t y v) x ∧ DifferentiableAt ℝ (fun y ↦ P.φ s t y v) x) ∧
    ContinuousOn (fun q : ℝ × E × X s ↦ fderiv ℝ (fun y ↦ P.f s q.1 y q.2.2) q.2.1)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
    ContinuousOn (fun q : ℝ × E × X s ↦ fderiv ℝ (fun y ↦ P.φ s q.1 y q.2.2) q.2.1)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ}

/-- Definitional unfolding of `MultiprocessProblem.IsLipRegular`. -/
lemma MultiprocessProblem.isLipRegular_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)]
    (P : MultiprocessProblem E k X) (x_star : ℝ → E) :
    P.IsLipRegular x_star = (∃ γ > 0, ∀ s : Fin k,
      ContinuousOn (fun q : ℝ × E × X s ↦ P.f s q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × X s ↦ P.φ s q.1 q.2.1 q.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ v : X s,
        DifferentiableAt ℝ (fun y ↦ P.f s t y v) x ∧ DifferentiableAt ℝ (fun y ↦ P.φ s t y v) x) ∧
      ContinuousOn (fun q : ℝ × E × X s ↦ fderiv ℝ (fun y ↦ P.f s q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} ∧
      ContinuousOn (fun q : ℝ × E × X s ↦ fderiv ℝ (fun y ↦ P.φ s q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ}) := by rfl

/-- Equivalence between `MultiprocessProblem.IsLipRegular` and existence of a radius `γ` satisfying
`MultiprocessProblem.IsLipRegularWith`. -/
@[simp, grind =]
lemma MultiprocessProblem.isLipRegular_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)]
    (P : MultiprocessProblem E k X) (x_star : ℝ → E) :
    P.IsLipRegular x_star ↔ ∃ γ, P.IsLipRegularWith x_star γ := by
  rw [MultiprocessProblem.isLipRegular_def]
  simp only [MultiprocessProblem.isLipRegularWith_iff]

/-- Pontryagin function `H_s(t, x, u_s, p) = ⟪p, φ_s(t, x, u_s)⟫_ℝ - f_s(t, x, u_s)` of the `s`-th
subsystem of a multiprocess control problem. -/
noncomputable def multiprocessModePontryagin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {X : Fin k → Type*}
    (P : MultiprocessProblem E k X) (s : Fin k) (t : ℝ) (x : E) (u_s : X s) (p : E) : ℝ :=
  ⟪p, P.φ s t x u_s⟫_ℝ - P.f s t x u_s

/-- Unapplied definitional unfolding of `multiprocessModePontryagin`. -/
lemma multiprocessModePontryagin_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} (P : MultiprocessProblem E k X) :
    multiprocessModePontryagin P = fun s t x u_s p ↦ ⟪p, P.φ s t x u_s⟫_ℝ - P.f s t x u_s := by rfl

/-- Evaluation of `multiprocessModePontryagin`. -/
@[simp, grind =]
lemma multiprocessModePontryagin_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} (P : MultiprocessProblem E k X) (s : Fin k) (t : ℝ) (x : E)
    (u_s : X s) (p : E) :
    multiprocessModePontryagin P s t x u_s p = ⟪p, P.φ s t x u_s⟫_ℝ - P.f s t x u_s := by rfl

/-- Composite Pontryagin function `H^M(t, x, u, p, 𝒜) = χ_𝒜(t) ∘ H(t, x, u, p)` of a multiprocess
control problem. -/
@[expose]
noncomputable def multiprocessPontryagin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {X : Fin k → Type*} {I : Set ℝ}
    (P : MultiprocessProblem E k X) (A : PartitionK k I) (t : ℝ) (x : E)
    (u : ∀ s : Fin k, X s) (p : E) : ℝ :=
  partitionCompose A (fun s τ y v ↦ multiprocessModePontryagin P s τ y v p) t x u

/-- Unapplied definitional unfolding of `multiprocessPontryagin`. -/
lemma multiprocessPontryagin_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} {I : Set ℝ} (P : MultiprocessProblem E k X) (A : PartitionK k I) :
    multiprocessPontryagin P A = fun t x u p ↦
      partitionCompose A (fun s τ y v ↦ multiprocessModePontryagin P s τ y v p) t x u := rfl

/-- Evaluation of `multiprocessPontryagin`. -/
@[simp, grind =]
lemma multiprocessPontryagin_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} {I : Set ℝ} (P : MultiprocessProblem E k X) (A : PartitionK k I)
    (t : ℝ) (x : E) (u : ∀ s : Fin k, X s) (p : E) :
    multiprocessPontryagin P A t x u p =
      partitionCompose A (fun s τ y v ↦ multiprocessModePontryagin P s τ y v p) t x u := rfl

/-- On component `A.part s`, `multiprocessPontryagin` reduces to
`multiprocessModePontryagin P s`. -/
theorem multiprocessPontryagin_apply_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {X : Fin k → Type*} {I : Set ℝ}
    (P : MultiprocessProblem E k X) (A : PartitionK k I) {t : ℝ} {x : E}
    {u : ∀ s : Fin k, X s} {p : E} {s : Fin k} (hs : t ∈ A.part s) :
    multiprocessPontryagin P A t x u p = multiprocessModePontryagin P s t x (u s) p := by
  rw [multiprocessPontryagin_apply, partitionCompose_apply_of_mem A _ hs]

/-- At any `t ∈ I`, `multiprocessPontryagin` splits as `⟪p, χ_A ∘ φ⟫_ℝ - χ_A ∘ f`. -/
theorem multiprocessPontryagin_eq_inner_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {X : Fin k → Type*} {I : Set ℝ}
    (P : MultiprocessProblem E k X) (A : PartitionK k I) {t : ℝ} (ht : t ∈ I)
    (x : E) (u : ∀ s : Fin k, X s) (p : E) :
    multiprocessPontryagin P A t x u p =
      ⟪p, partitionCompose A P.φ t x u⟫_ℝ - partitionCompose A P.f t x u := by
  obtain ⟨s, hs, _⟩ := A.existsUnique_mem ht
  rw [multiprocessPontryagin_apply_of_mem P A hs, multiprocessModePontryagin_apply,
    partitionCompose_apply_of_mem A P.φ hs, partitionCompose_apply_of_mem A P.f hs]

/-- Multiprocess Hamiltonian `ℋ^M(t, x, p) = sup_{s, u_s ∈ U_s} H_s(t, x, u_s, p)`. -/
noncomputable def multiprocessHamiltonian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {X : Fin k → Type*}
    (P : MultiprocessProblem E k X) (t : ℝ) (x : E) (p : E) : ℝ :=
  sSup {r : ℝ | ∃ s : Fin k, ∃ v ∈ P.U s, r = multiprocessModePontryagin P s t x v p}

/-- Unapplied definitional unfolding of `multiprocessHamiltonian`. -/
lemma multiprocessHamiltonian_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} (P : MultiprocessProblem E k X) :
    multiprocessHamiltonian P = fun t x p ↦
      sSup {r : ℝ | ∃ s : Fin k, ∃ v ∈ P.U s, r = multiprocessModePontryagin P s t x v p} := by rfl

/-- Evaluation of `multiprocessHamiltonian`. -/
@[simp, grind =]
lemma multiprocessHamiltonian_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} (P : MultiprocessProblem E k X) (t : ℝ) (x : E) (p : E) :
    multiprocessHamiltonian P t x p =
      sSup {r : ℝ | ∃ s : Fin k, ∃ v ∈ P.U s, r = multiprocessModePontryagin P s t x v p} := by rfl

/-- Every admissible mode-control pair `(s, v)` with `v ∈ P.U s` is bounded above by
`multiprocessHamiltonian P t x p` whenever the mode-control Pontryagin values are bounded above. -/
theorem le_multiprocessHamiltonian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {X : Fin k → Type*} (P : MultiprocessProblem E k X) {t : ℝ} {x p : E}
    (s : Fin k) {v : X s} (hv : v ∈ P.U s)
    (hbdd : BddAbove {r : ℝ | ∃ j : Fin k, ∃ w ∈ P.U j,
      r = multiprocessModePontryagin P j t x w p}) :
    multiprocessModePontryagin P s t x v p ≤ multiprocessHamiltonian P t x p := by
  rw [multiprocessHamiltonian_apply]
  exact le_csSup hbdd ⟨s, v, hv, rfl⟩

end ProblemSetup

/-! ### `k`-Fold Partition Needle Surgery -/

section PartitionNeedleSurgery

/-- The empty set is a piecewise composite interval. -/
theorem IsPiecewiseCompositeInterval.of_empty : IsPiecewiseCompositeInterval ∅ :=
  ⟨∅, by simp, by simp⟩

/-- A half-open interval `[c, d)` with `c < d` is a piecewise composite interval. -/
theorem IsPiecewiseCompositeInterval.of_Ico {c d : ℝ} (hcd : c < d) :
    IsPiecewiseCompositeInterval (Ico c d) :=
  ⟨{(c, d, false)}, by simp [hcd], by simp⟩

/-- Binary union of piecewise composite intervals is a piecewise composite interval. -/
theorem IsPiecewiseCompositeInterval.union {S₁ S₂ : Set ℝ}
    (h₁ : IsPiecewiseCompositeInterval S₁) (h₂ : IsPiecewiseCompositeInterval S₂) :
    IsPiecewiseCompositeInterval (S₁ ∪ S₂) := by
  classical
  obtain ⟨F₁, hlt₁, rfl⟩ := h₁
  obtain ⟨F₂, hlt₂, rfl⟩ := h₂
  refine ⟨F₁ ∪ F₂, fun p hp ↦ ?_, Finset.set_biUnion_union F₁ F₂ _ |>.symm⟩
  exact (Finset.mem_union.mp hp).elim (hlt₁ p) (hlt₂ p)

private lemma single_piece_sdiff_Ico {a b c d : ℝ} {closed : Bool} (hab : a < b) (hbd : b ≠ d) :
    IsPiecewiseCompositeInterval ((if closed then Icc a b else Ico a b) \ Ico c d) := by
  have hsplit : (if closed then Icc a b else Ico a b) \ Ico c d =
      ((if closed then Icc a b else Ico a b) ∩ Iio c) ∪
        ((if closed then Icc a b else Ico a b) ∩ Ici d) := by
    ext x
    simp only [Set.mem_sdiff, mem_Ico, mem_union, mem_inter_iff, mem_Iio, mem_Ici]
    exact ⟨fun ⟨hx, hnot⟩ ↦ (lt_or_ge x c).imp (fun hxc ↦ ⟨hx, hxc⟩)
        (fun hcx ↦ ⟨hx, le_of_not_gt fun hxd ↦ hnot ⟨hcx, hxd⟩⟩),
      fun h ↦ h.elim (fun ⟨hx, hxc⟩ ↦ ⟨hx, fun hc ↦ (not_le_of_gt hxc) hc.1⟩)
        (fun ⟨hx, hdx⟩ ↦ ⟨hx, fun hc ↦ (not_lt_of_ge hdx) hc.2⟩)⟩
  rw [hsplit]
  refine IsPiecewiseCompositeInterval.union ?_ ?_
  · cases closed
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show Ico a b ∩ Iio c = Ico a (min b c) by ext x; simp [mem_Ico]]
      rcases lt_or_ge a (min b c) with hlt | hge
      · exact IsPiecewiseCompositeInterval.of_Ico hlt
      · rw [Ico_eq_empty (not_lt_of_ge hge)]; exact IsPiecewiseCompositeInterval.of_empty
    · simp only [↓reduceIte]
      rcases lt_or_ge b c with hbc | hcb
      · rw [inter_eq_self_of_subset_left (s := Icc a b) (t := Iio c)
          fun _ hx ↦ hx.2.trans_lt hbc]
        exact ⟨{(a, b, true)}, by simp [hab], by simp⟩
      · have heq : Icc a b ∩ Iio c = Ico a c := by
          ext x; simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
          exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.le.trans hcb⟩, h.2⟩⟩
        rw [heq]
        rcases lt_or_ge a c with hac | hca
        · exact IsPiecewiseCompositeInterval.of_Ico hac
        · rw [Ico_eq_empty (not_lt_of_ge hca)]; exact IsPiecewiseCompositeInterval.of_empty
  · cases closed
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show Ico a b ∩ Ici d = Ico (max a d) b by ext x; simp [mem_Ico, max_le_iff]]
      rcases lt_or_ge (max a d) b with hlt | hge
      · exact IsPiecewiseCompositeInterval.of_Ico hlt
      · rw [Ico_eq_empty (not_lt_of_ge hge)]; exact IsPiecewiseCompositeInterval.of_empty
    · simp only [↓reduceIte]
      rw [show Icc a b ∩ Ici d = Icc (max a d) b by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_Ici, max_le_iff]; tauto]
      rcases lt_or_gt_of_ne hbd.symm with hdb | hbd_lt
      · exact ⟨{(max a d, b, true)}, by simp [max_lt hab hdb], by simp⟩
      · rw [Icc_eq_empty (not_le_of_gt (hbd_lt.trans_le (le_max_right a d)))]
        exact IsPiecewiseCompositeInterval.of_empty

/-- For any piecewise composite interval `S`, there exists a finite set `E ⊆ ℝ` of right endpoints
such that whenever `d ∉ E`, removing `[c, d)` preserves `IsPiecewiseCompositeInterval`. -/
theorem IsPiecewiseCompositeInterval.exists_finset_sdiff_Ico {S : Set ℝ}
    (hS : IsPiecewiseCompositeInterval S) :
    ∃ E : Finset ℝ, ∀ c d : ℝ, d ∉ E → IsPiecewiseCompositeInterval (S \ Ico c d) := by
  classical
  obtain ⟨F, hF_lt, rfl⟩ := hS
  refine ⟨F.image (fun p ↦ p.2.1), fun c d hd ↦ ?_⟩
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Set.empty_sdiff]
    exact IsPiecewiseCompositeInterval.of_empty
  | @insert p₀ F' hp₀ ih =>
    have hlt₀ : p₀.1 < p₀.2.1 := hF_lt p₀ (Finset.mem_insert_self p₀ F')
    have hbd₀ : p₀.2.1 ≠ d := fun hpd ↦
      hd (Finset.mem_image.mpr ⟨p₀, Finset.mem_insert_self p₀ F', hpd⟩)
    rw [Finset.set_biUnion_insert, Set.union_sdiff_distrib]
    exact (single_piece_sdiff_Ico hlt₀ hbd₀).union
      (ih (fun p hp ↦ hF_lt p (Finset.mem_insert_of_mem hp))
        (fun hm ↦ hd (Finset.image_subset_image (Finset.subset_insert p₀ F') hm)))

/-- Partition surgery `PartitionK.needleSwitch`: modifies a `k`-fold partition `A : PartitionK k I`
by switching the active mode on `[c, d) ⊆ I` (`c < d`) to `s₀ : Fin k`. -/
@[expose]
noncomputable def PartitionK.needleSwitch {k : ℕ} {I : Set ℝ} (A : PartitionK k I) (s₀ : Fin k)
    (c d : ℝ) (hcd : c < d) (hsub : Ico c d ⊆ I)
    (hrem : ∀ j : Fin k, IsPiecewiseCompositeInterval (A.part j \ Ico c d)) :
    PartitionK k I where
  part j := (A.part j \ Ico c d) ∪ (if j = s₀ then Ico c d else ∅)
  piecewise j := by
    split_ifs with hjs
    · exact (hrem j).union (IsPiecewiseCompositeInterval.of_Ico hcd)
    · rw [union_empty]; exact hrem j
  iUnion_eq := by
    ext t
    simp only [mem_iUnion, mem_union, Set.mem_sdiff]
    by_cases ht : t ∈ Ico c d
    · exact ⟨fun _ ↦ hsub ht, fun _ ↦ ⟨s₀, Or.inr (by simp [ht])⟩⟩
    · refine ⟨fun ⟨j, h⟩ ↦ ?_, fun htI ↦ ?_⟩
      · rcases h with ⟨hj, _⟩ | hj'
        · rw [← A.iUnion_eq, mem_iUnion]; exact ⟨j, hj⟩
        · split_ifs at hj' <;> [exact (ht hj').elim; exact hj'.elim]
      · rw [← A.iUnion_eq, mem_iUnion] at htI
        obtain ⟨j, hj⟩ := htI
        exact ⟨j, Or.inl ⟨hj, ht⟩⟩
  pairwise_disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun t hti htj ↦ by
    simp only [mem_union, Set.mem_sdiff] at hti htj
    by_cases ht : t ∈ Ico c d
    · have hi : i = s₀ := by
        rcases hti with ⟨_, hnot⟩ | hi'
        · exact (hnot ht).elim
        · by_contra hne; simp [hne] at hi'
      have hj : j = s₀ := by
        rcases htj with ⟨_, hnot⟩ | hj'
        · exact (hnot ht).elim
        · by_contra hne; simp [hne] at hj'
      exact hij (hi.trans hj.symm)
    · have hti' : t ∈ A.part i := by
        rcases hti with ⟨h1, _⟩ | h2
        · exact h1
        · split_ifs at h2 <;> [exact (ht h2).elim; exact h2.elim]
      have htj' : t ∈ A.part j := by
        rcases htj with ⟨h1, _⟩ | h2
        · exact h1
        · split_ifs at h2 <;> [exact (ht h2).elim; exact h2.elim]
      exact (A.pairwise_disjoint hij).notMem_of_mem_left hti' htj'

/-- Component formula for `PartitionK.needleSwitch`. -/
@[simp, grind =]
lemma PartitionK.needleSwitch_part {k : ℕ} {I : Set ℝ} (A : PartitionK k I) (s₀ : Fin k)
    (c d : ℝ) (hcd : c < d) (hsub : Ico c d ⊆ I)
    (hrem : ∀ j : Fin k, IsPiecewiseCompositeInterval (A.part j \ Ico c d)) (j : Fin k) :
    (A.needleSwitch s₀ c d hcd hsub hrem).part j =
      (A.part j \ Ico c d) ∪ (if j = s₀ then Ico c d else ∅) := rfl

/-- Inside `[c, d)`, `PartitionK.needleSwitch` selects mode `s₀`. -/
theorem partitionCompose_needleSwitch_of_mem_Ico {k : ℕ} {I : Set ℝ} {X Y : Type*}
    {U : Fin k → Type*} [AddCommMonoid Y] (A : PartitionK k I) (s₀ : Fin k)
    {c d : ℝ} (hcd : c < d) (hsub : Ico c d ⊆ I)
    (hrem : ∀ j : Fin k, IsPiecewiseCompositeInterval (A.part j \ Ico c d))
    (h : ∀ s : Fin k, ℝ → X → U s → Y) {t : ℝ} (ht : t ∈ Ico c d) (x : X)
    (u : ∀ s : Fin k, U s) :
    partitionCompose (A.needleSwitch s₀ c d hcd hsub hrem) h t x u = h s₀ t x (u s₀) :=
  partitionCompose_apply_of_mem _ h (by simp [ht])

/-- Outside `[c, d)`, `PartitionK.needleSwitch` agrees with `A`. -/
theorem partitionCompose_needleSwitch_of_notMem_Ico {k : ℕ} {I : Set ℝ} {X Y : Type*}
    {U : Fin k → Type*} [AddCommMonoid Y] (A : PartitionK k I) (s₀ : Fin k)
    {c d : ℝ} (hcd : c < d) (hsub : Ico c d ⊆ I)
    (hrem : ∀ j : Fin k, IsPiecewiseCompositeInterval (A.part j \ Ico c d))
    (h : ∀ s : Fin k, ℝ → X → U s → Y) {t : ℝ} (ht : t ∉ Ico c d) (x : X)
    (u : ∀ s : Fin k, U s) :
    partitionCompose (A.needleSwitch s₀ c d hcd hsub hrem) h t x u =
      partitionCompose A h t x u := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : t ∈ (A.needleSwitch s₀ c d hcd hsub hrem).part j ↔ t ∈ A.part j := by
    rw [PartitionK.needleSwitch_part]
    by_cases hjs : j = s₀ <;> simp [hjs, ht]
  by_cases hm : t ∈ A.part j
  · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem (mt hiff.mp hm), Set.indicator_of_notMem hm]

/-- Outside a finite set `S ⊆ (t₀, t₁)` of partition endpoints, every `τ ∈ (t₀, t₁) \ S` admits an
open neighborhood `(c₀, d₀) ⊆ [t₀, t₁]` covered by a single component `A.part j₀` and satisfies
`IsPiecewiseCompositeInterval (A.part j \ Ico c τ)` for every `c` and every `j : Fin k`. -/
theorem PartitionK.exists_finset_needleSwitch {k : ℕ} {t₀ t₁ : ℝ}
    (A : PartitionK k (Icc t₀ t₁)) :
    ∃ S : Finset ℝ, (S : Set ℝ) ⊆ Ioo t₀ t₁ ∧
      ∀ τ ∈ Ioo t₀ t₁ \ (S : Set ℝ),
        (∃ c₀ d₀ : ℝ, ∃ j₀ : Fin k, t₀ ≤ c₀ ∧ c₀ < τ ∧ τ < d₀ ∧ d₀ ≤ t₁ ∧
          Ioo c₀ d₀ ⊆ A.part j₀) ∧
        ∀ c : ℝ, ∀ j : Fin k, IsPiecewiseCompositeInterval (A.part j \ Ico c τ) := by
  classical
  have hsdiff : ∀ j : Fin k, ∃ E : Finset ℝ, ∀ c d : ℝ,
      d ∉ E → IsPiecewiseCompositeInterval (A.part j \ Ico c d) :=
    fun j ↦ IsPiecewiseCompositeInterval.exists_finset_sdiff_Ico (A.piecewise j)
  choose F _ hF_eq using A.piecewise
  choose E hE using hsdiff
  let S_end : Finset ℝ := Finset.univ.biUnion fun j : Fin k ↦
    (F j).image Prod.fst ∪ (F j).image (fun p ↦ p.2.1) ∪ E j
  refine ⟨S_end.filter (· ∈ Ioo t₀ t₁), fun _ hx ↦ (Finset.mem_filter.mp hx).2, fun τ hτ ↦ ?_⟩
  have hτ_not : τ ∉ S_end := fun hm ↦ hτ.2 (Finset.mem_filter.mpr ⟨hm, hτ.1⟩)
  refine ⟨?_, fun c j ↦ hE j c τ fun hm ↦ hτ_not (Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hm⟩)⟩
  let qL := S_end.filter (fun x ↦ t₀ < x ∧ x < τ)
  have hc₀_ex : ∃ c₀, t₀ ≤ c₀ ∧ c₀ < τ ∧ Disjoint (S_end : Set ℝ) (Ioo c₀ τ) := by
    by_cases hq : qL.Nonempty
    · have hm := Finset.mem_filter.mp (qL.max'_mem hq)
      refine ⟨qL.max' hq, hm.2.1.le, hm.2.2, Set.disjoint_left.mpr fun x hxS hx ↦ ?_⟩
      exact (qL.le_max' x (Finset.mem_filter.mpr ⟨hxS, hm.2.1.trans hx.1, hx.2⟩)).not_gt hx.1
    · exact ⟨t₀, le_rfl, hτ.1.1, Set.disjoint_left.mpr fun x hxS hx ↦
        hq ⟨x, Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩⟩⟩
  let qR := S_end.filter (fun x ↦ τ < x ∧ x < t₁)
  have hd₀_ex : ∃ d₀, τ < d₀ ∧ d₀ ≤ t₁ ∧ Disjoint (S_end : Set ℝ) (Ioo τ d₀) := by
    by_cases hq : qR.Nonempty
    · have hm := Finset.mem_filter.mp (qR.min'_mem hq)
      refine ⟨qR.min' hq, hm.2.1, hm.2.2.le, Set.disjoint_left.mpr fun x hxS hx ↦ ?_⟩
      exact (qR.min'_le x (Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2.trans hm.2.2⟩)).not_gt hx.2
    · exact ⟨t₁, hτ.1.2, le_rfl, Set.disjoint_left.mpr fun x hxS hx ↦
        hq ⟨x, Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩⟩⟩
  obtain ⟨c₀, hc₀_ge, hc₀_lt, hdisjL⟩ := hc₀_ex
  obtain ⟨d₀, hd₀_gt, hd₀_le, hdisjR⟩ := hd₀_ex
  have hdisj : Disjoint (S_end : Set ℝ) (Ioo c₀ d₀) := Set.disjoint_left.mpr fun x hxS hx ↦ by
    rcases lt_trichotomy x τ with hlt | rfl | hgt
    · exact Set.disjoint_left.mp hdisjL hxS ⟨hx.1, hlt⟩
    · exact hτ_not hxS
    · exact Set.disjoint_left.mp hdisjR hxS ⟨hgt, hx.2⟩
  have hτ_mem : τ ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hτ.1
  rw [← A.iUnion_eq, mem_iUnion] at hτ_mem
  obtain ⟨j₀, hj₀⟩ := hτ_mem
  rw [hF_eq j₀, Set.mem_iUnion₂] at hj₀
  obtain ⟨p, hp, hτp⟩ := hj₀
  have hp_memS : p.1 ∈ S_end ∧ p.2.1 ∈ S_end :=
    ⟨Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))⟩,
     Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩⟩
  have hp_bds : p.1 ≤ τ ∧ τ ≤ p.2.1 := by
    split_ifs at hτp <;> [exact ⟨hτp.1, hτp.2⟩; exact ⟨hτp.1, hτp.2.le⟩]
  have hp1_le : p.1 ≤ c₀ := by
    by_contra! hlt
    exact (Set.disjoint_left.mp hdisj hp_memS.1) ⟨hlt, hp_bds.1.trans_lt hd₀_gt⟩
  have hd₀_le_p2 : d₀ ≤ p.2.1 := by
    by_contra! hlt
    exact (Set.disjoint_left.mp hdisj hp_memS.2) ⟨hc₀_lt.trans_le hp_bds.2, hlt⟩
  refine ⟨c₀, d₀, j₀, hc₀_ge, hc₀_lt, hd₀_gt, hd₀_le, fun x hx ↦ ?_⟩
  rw [hF_eq j₀, Set.mem_iUnion₂]
  refine ⟨p, hp, ?_⟩
  split_ifs <;> [exact ⟨hp1_le.trans hx.1.le, hx.2.le.trans hd₀_le_p2⟩;
    exact ⟨hp1_le.trans hx.1.le, hx.2.trans_le hd₀_le_p2⟩]

end PartitionNeedleSurgery

/-! ### Composite Regularity, Piecewise-`C¹` Inner Products, and Adjoint Equation -/

section RegularityAndAdjoint

private lemma isPiecewiseContinuousOn_jump_at {Y : Type*} [TopologicalSpace Y] {g : ℝ → Y}
    {a b r : ℝ} (hg : IsPiecewiseContinuousOn g a b) (hr : r ∈ Ioo a b) :
    ContinuousWithinAt g (Ici r) r ∧ ∃ l : Y, Tendsto g (𝓝[<] r) (𝓝 l) := by
  classical
  obtain ⟨S, _, hcont, hjump⟩ := hg
  by_cases hrs : r ∈ S
  · exact hjump r hrs
  · have hc := hcont r ⟨Ioo_subset_Icc_self hr, hrs⟩
    refine ⟨hc.mono_of_mem_nhdsWithin ?_, g r, hc.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
        (tendsto_id.mono_left nhdsWithin_le_nhds) ?_)⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr.2), self_mem_nhdsWithin] with u hub hur
      exact ⟨hr.1.le.trans hur, hub.le⟩
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr.1), self_mem_nhdsWithin] with u hua hur
      exact ⟨hua.le, hur.le.trans hr.2.le⟩

private lemma isPiecewiseContinuousOn_pi {ι : Type*} [Finite ι] {Y : ι → Type*}
    [∀ i, TopologicalSpace (Y i)] {g : ∀ i, ℝ → Y i} {a b : ℝ}
    (hg : ∀ i, IsPiecewiseContinuousOn (g i) a b) :
    IsPiecewiseContinuousOn (fun t i ↦ g i t) a b := by
  classical
  cases nonempty_fintype ι
  choose S hS hcont hjump using hg
  let S_all : Finset ℝ := Finset.univ.biUnion S
  have hS_sub : (S_all : Set ℝ) ⊆ Ioo a b := fun r hr ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hr; exact hS i hi
  refine ⟨S_all, hS_sub, fun t ht ↦ continuousWithinAt_pi.mpr fun i ↦
    hcont i t ⟨ht.1, fun hm ↦ ht.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hm⟩)⟩,
    fun r hr ↦ ?_⟩
  have hRL := fun i ↦ isPiecewiseContinuousOn_jump_at ⟨S i, hS i, hcont i, hjump i⟩ (hS_sub hr)
  choose l hl using fun i ↦ (hRL i).2
  exact ⟨continuousWithinAt_pi.mpr fun i ↦ (hRL i).1, l, tendsto_pi_nhds.mpr hl⟩

/-- The pointwise pair `t ↦ (f₁ t, f₂ t)` of two piecewise continuous functions on `[a, b]` is
piecewise continuous on `[a, b]`. -/
theorem isPiecewiseContinuousOn_prodMk {Y₁ Y₂ : Type*}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {f₁ : ℝ → Y₁} {f₂ : ℝ → Y₂} {a b : ℝ}
    (h₁ : IsPiecewiseContinuousOn f₁ a b) (h₂ : IsPiecewiseContinuousOn f₂ a b) :
    IsPiecewiseContinuousOn (fun t ↦ (f₁ t, f₂ t)) a b := by
  classical
  obtain ⟨S₁, hS₁, hcont₁, hjump₁⟩ := h₁
  obtain ⟨S₂, hS₂, hcont₂, hjump₂⟩ := h₂
  have hsub : ((S₁ ∪ S₂ : Finset ℝ) : Set ℝ) ⊆ Ioo a b := by simpa using union_subset hS₁ hS₂
  refine ⟨S₁ ∪ S₂, hsub, fun t ht ↦ ?_, fun r hr ↦ ?_⟩
  · simp only [Finset.coe_union, Set.mem_sdiff] at ht
    exact (hcont₁ t ⟨ht.1, fun h ↦ ht.2 (Or.inl h)⟩).prodMk
      (hcont₂ t ⟨ht.1, fun h ↦ ht.2 (Or.inr h)⟩)
  · obtain ⟨hR₁, l₁, hL₁⟩ := isPiecewiseContinuousOn_jump_at ⟨S₁, hS₁, hcont₁, hjump₁⟩ (hsub hr)
    obtain ⟨hR₂, l₂, hL₂⟩ := isPiecewiseContinuousOn_jump_at ⟨S₂, hS₂, hcont₂, hjump₂⟩ (hsub hr)
    exact ⟨hR₁.prodMk hR₂, (l₁, l₂), hL₁.prodMk_nhds hL₂⟩

/-- Composition `t ↦ G t (x t) (v t)` along a continuous trajectory `x` inside the `γ`-tube around
`x_star` and a piecewise continuous control `v` is piecewise continuous on `[a, b]`. -/
theorem isPiecewiseContinuousOn_comp_tube {E Y Z : Type*} [NormedAddCommGroup E]
    [TopologicalSpace Y] [TopologicalSpace Z] {G : ℝ → E → Y → Z} {x x_star : ℝ → E}
    {v : ℝ → Y} {a b γ : ℝ} (hx : ContinuousOn x (Icc a b))
    (hx_tube : ∀ t ∈ Icc a b, ‖x t - x_star t‖ < γ) (hv : IsPiecewiseContinuousOn v a b)
    (hG : ContinuousOn (fun q : ℝ × E × Y ↦ G q.1 q.2.1 q.2.2)
      {q | q.1 ∈ Icc a b ∧ ‖q.2.1 - x_star q.1‖ < γ}) :
    IsPiecewiseContinuousOn (fun t ↦ G t (x t) (v t)) a b := by
  obtain ⟨S, hS, hcont, hjump⟩ := hv
  let D : Set (ℝ × E × Y) := {q | q.1 ∈ Icc a b ∧ ‖q.2.1 - x_star q.1‖ < γ}
  let G_tup : ℝ × E × Y → Z := fun q ↦ G q.1 q.2.1 q.2.2
  change ContinuousOn G_tup D at hG
  refine ⟨S, hS, fun t ht ↦ ?_, fun r hr ↦ ?_⟩
  · have hmap : MapsTo (fun u ↦ (u, x u, v u)) (Icc a b) D := fun u hu ↦ ⟨hu, hx_tube u hu⟩
    exact ContinuousWithinAt.comp (f := fun u ↦ (u, x u, v u)) (g := G_tup) (hG _ (hmap ht.1))
      (continuousWithinAt_id.prodMk ((hx t ht.1).prodMk (hcont t ht))) hmap
  · have hr_Ioo : r ∈ Ioo a b := hS hr
    have hr_Icc : r ∈ Icc a b := Ioo_subset_Icc_self hr_Ioo
    obtain ⟨hR_v, l, hL_v⟩ := hjump r hr
    have hsub : Ici r ∩ Iic b ⊆ Icc a b := fun u hu ↦ ⟨hr_Ioo.1.le.trans hu.1, hu.2⟩
    have hR_comp : ContinuousWithinAt (fun u ↦ G u (x u) (v u)) (Ici r ∩ Iic b) r :=
      ContinuousWithinAt.comp (f := fun u ↦ (u, x u, v u)) (g := G_tup)
        (hG _ ⟨hr_Icc, hx_tube r hr_Icc⟩)
        (continuousWithinAt_id.prodMk (((hx r hr_Icc).mono hsub).prodMk
          (hR_v.mono inter_subset_left)))
        fun u hu ↦ ⟨hsub hu, hx_tube u (hsub hu)⟩
    have hR : ContinuousWithinAt (fun u ↦ G u (x u) (v u)) (Ici r) r :=
      hR_comp.mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hr_Ioo.2)))
    have hL_x : Tendsto x (𝓝[<] r) (𝓝 (x r)) :=
      (hx r hr_Icc).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
        (tendsto_id.mono_left nhdsWithin_le_nhds) (by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr_Ioo.1), self_mem_nhdsWithin]
            with u hua hur
          exact ⟨hua.le, hur.le.trans hr_Ioo.2.le⟩))
    have hL_tup : Tendsto (fun u ↦ (u, x u, v u)) (𝓝[<] r) (𝓝 (r, x r, l)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (hL_x.prodMk_nhds hL_v)
    have hmem_D : ∀ᶠ u in 𝓝[<] r, (u, x u, v u) ∈ D := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr_Ioo.1), self_mem_nhdsWithin]
        with u hua hur
      exact ⟨⟨hua.le, hur.le.trans hr_Ioo.2.le⟩, hx_tube u ⟨hua.le, hur.le.trans hr_Ioo.2.le⟩⟩
    exact ⟨hR, G r (x r) l, (hG (r, x r, l) ⟨hr_Icc, hx_tube r hr_Icc⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hL_tup hmem_D)⟩

/-- The pointwise real inner product `t ↦ ⟪g₁ t, g₂ t⟫_ℝ` of two piecewise-`C¹` functions on
`[a, b]` is piecewise-`C¹` on `[a, b]`. -/
theorem isPiecewiseC1On_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g₁ g₂ : ℝ → E} {a b : ℝ} (h₁ : TauCeti.IsPiecewiseC1On g₁ a b)
    (h₂ : TauCeti.IsPiecewiseC1On g₂ a b) :
    TauCeti.IsPiecewiseC1On (fun t ↦ ⟪g₁ t, g₂ t⟫_ℝ) a b := by
  classical
  obtain ⟨p₁, hp₁, hC₁⟩ := h₁.exists_breakpoints
  obtain ⟨p₂, hp₂, hC₂⟩ := h₂.exists_breakpoints
  refine TauCeti.IsPiecewiseC1On.of_breakpoints (h₁.continuousOn.inner h₂.continuousOn)
    (p₁ ∪ p₂) (by simpa using union_subset hp₁ hp₂) fun c d hcd hdisj ↦ ?_
  simp only [Finset.coe_union, disjoint_union_left] at hdisj
  exact (hC₁ c d hcd hdisj.1).inner (𝕜 := ℝ) (hC₂ c d hcd hdisj.2)

/-- Fundamental theorem of calculus on `[a, b]` for a piecewise-`C¹` function `y` whose derivative
equals `g` outside a finite set `S`: `g` is interval integrable and
`∫ s in a..b, g s = y b - y a`. -/
theorem intervalIntegral_eq_sub_of_isPiecewiseC1On {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {y g : ℝ → F} {a b : ℝ}
    (hy : TauCeti.IsPiecewiseC1On y a b) (hab : a ≤ b)
    {S : Finset ℝ} (hS : ∀ t ∈ Ioo a b \ (S : Set ℝ), HasDerivAt y (g t) t) :
    IntervalIntegrable g volume a b ∧ ∫ s in a..b, g s = y b - y a := by
  have hderiv_int : IntervalIntegrable (deriv y) volume a b := hy.intervalIntegrable_deriv
  have hae : ∀ᵐ s ∂volume, s ∉ ((S : Set ℝ) ∪ {a, b}) :=
    compl_mem_ae_iff.mpr (by
      simpa using (S.finite_toSet.union (Set.toFinite {a, b})).measure_zero volume)
  have hae_uIoc : ∀ᵐ s ∂volume, s ∈ uIoc a b → g s = deriv y s := by
    filter_upwards [hae] with s hs_not hs_mem
    rw [uIoc_of_le hab] at hs_mem
    exact ((hS s ⟨⟨hs_mem.1, hs_mem.2.lt_of_ne fun h ↦ hs_not (Or.inr (Or.inr h))⟩,
      fun h ↦ hs_not (Or.inl h)⟩).deriv).symm
  have hg_int : IntervalIntegrable g volume a b :=
    hderiv_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (hae_uIoc.mono fun s hs hmem ↦ (hs hmem).symm))
  refine ⟨hg_int, (intervalIntegral.integral_congr_ae hae_uIoc).trans ?_⟩
  obtain ⟨p, _, hC1⟩ := hy.exists_breakpoints
  rw [uIcc_of_le hab] at hC1
  exact TauCeti.Icc_induction_of_disjoint_Ioo (p := p) (s := Icc a b)
    (Q := fun c d ↦ ∫ s in c..d, deriv y s = y d - y c)
    (fun c d hcd hsub hdisj ↦ by
      have hC1_cd := hC1 c d hsub hdisj
      exact intervalIntegral.integral_deriv_eq_sub_uIoo
        (uIcc_of_le hcd ▸ hC1_cd.continuousOn)
        (fun s hs ↦ by
          rw [uIoo_of_le hcd] at hs
          exact (hC1_cd.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 hs.2))
        (hderiv_int.mono_set (uIcc_subset_uIcc
          (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr hcd))
          (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr hcd)))))
    (fun c m d hcm hmd hsub h1 h2 ↦ by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hderiv_int.mono_set (uIcc_subset_uIcc
          (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr (hcm.trans hmd)))
          (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩)))
        (hderiv_int.mono_set (uIcc_subset_uIcc
          (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩)
          (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr (hcm.trans hmd))))), h1, h2]
      abel) hab Subset.rfl

private lemma continuousOn_sum_fin {α Z : Type*} [TopologicalSpace α] [AddCommMonoid Z]
    [TopologicalSpace Z] [ContinuousAdd Z] {s : Set α} {k : ℕ} {g : Fin k → α → Z}
    (hg : ∀ j : Fin k, ContinuousOn (g j) s) :
    ContinuousOn (fun x ↦ ∑ j : Fin k, g j x) s := by
  induction Finset.univ (α := Fin k) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | @insert j S hj ih => simp only [Finset.sum_insert hj]; exact (hg j).add ih

/-- A `k`-fold partition-composed vector field `partitionCompose A h` inherits uniform Volterra
`C¹` regularity on `volterraStripS x_star a b γ₀` from tube continuity and spatial `C¹`
regularity of its mode components. -/
theorem isVolterraUniformC1On_partitionCompose {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)]
    {h : ∀ s : Fin k, ℝ → E → X s → E} {a b γ₀ γ : ℝ}
    (A : PartitionK k (Icc a b)) {u : ∀ s : Fin k, ℝ → X s} {x_star : ℝ → E}
    (hab : a < b) (hγ₀ : 0 < γ₀) (hγ : γ₀ < γ) (hx_star : ContinuousOn x_star (Icc a b))
    (hu : ∀ s : Fin k, IsPiecewiseContinuousOn (u s) a b)
    (hh_cont : ∀ s : Fin k, ContinuousOn (fun q : ℝ × E × X s ↦ h s q.1 q.2.1 q.2.2)
      {q | q.1 ∈ Icc a b ∧ ‖q.2.1 - x_star q.1‖ < γ})
    (hh_diff : ∀ s : Fin k, ∀ t ∈ Icc a b, ∀ x : E, ‖x - x_star t‖ < γ → ∀ v : X s,
      DifferentiableAt ℝ (fun y ↦ h s t y v) x)
    (hhx_cont : ∀ s : Fin k,
      ContinuousOn (fun q : ℝ × E × X s ↦ fderiv ℝ (fun y ↦ h s q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc a b ∧ ‖q.2.1 - x_star q.1‖ < γ}) :
    ∃ L > 0, ∃ M > 0,
      IsVolterraUniformC1On (fun _ s x ↦ partitionCompose A h s x (fun j ↦ u j s))
        (fun _ s x ↦ partitionComposeDeriv A h s x (fun j ↦ u j s))
        (volterraStripS x_star a b γ₀) a b L M := by
  let F_big : ℝ → ℝ → E → ((Fin k → ℝ) × (∀ s : Fin k, X s)) → E :=
    fun _ s x w ↦ ∑ j : Fin k, w.1 j • h j s x (w.2 j)
  let Fx_big : ℝ → ℝ → E → ((Fin k → ℝ) × (∀ s : Fin k, X s)) → (E →L[ℝ] E) :=
    fun _ s x w ↦ ∑ j : Fin k, w.1 j • fderiv ℝ (fun y ↦ h j s y (w.2 j)) x
  let w_ctrl : ℝ → (Fin k → ℝ) × (∀ s : Fin k, X s) := fun s ↦
    (fun j ↦ (A.part j).indicator (fun _ ↦ (1 : ℝ)) s, fun j ↦ u j s)
  have hw_pc : IsPiecewiseContinuousOn w_ctrl a b :=
    isPiecewiseContinuousOn_prodMk
      (isPiecewiseContinuousOn_pi fun j ↦ A.indicator_isPiecewiseContinuousOn hab j)
      (isPiecewiseContinuousOn_pi hu)
  let D_big : Set (ℝ × ℝ × E × ((Fin k → ℝ) × (∀ s : Fin k, X s))) :=
    {q | q.1 ∈ Icc a b ∧ q.2.1 ∈ Icc a b ∧ ‖q.2.2.1 - x_star q.2.1‖ < γ}
  have hproj_cont (j : Fin k) :
      Continuous (fun q : ℝ × ℝ × E × ((Fin k → ℝ) × (∀ s : Fin k, X s)) ↦
        (q.2.1, q.2.2.1, q.2.2.2.2 j)) := by fun_prop
  have hwt_cont (j : Fin k) :
      Continuous (fun q : ℝ × ℝ × E × ((Fin k → ℝ) × (∀ s : Fin k, X s)) ↦ q.2.2.2.1 j) := by
    fun_prop
  have hF_cont : ContinuousOn (fun q ↦ F_big q.1 q.2.1 q.2.2.1 q.2.2.2) D_big :=
    continuousOn_sum_fin fun j ↦ (hwt_cont j).continuousOn.smul
      ((hh_cont j).comp (hproj_cont j).continuousOn fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩)
  have hFx_cont : ContinuousOn (fun q ↦ Fx_big q.1 q.2.1 q.2.2.1 q.2.2.2) D_big :=
    continuousOn_sum_fin fun j ↦ (hwt_cont j).continuousOn.smul
      ((hhx_cont j).comp (hproj_cont j).continuousOn fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩)
  have hderiv : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ x : E, ‖x - x_star s‖ < γ →
      ∀ w : (Fin k → ℝ) × (∀ s : Fin k, X s),
        HasFDerivAt (fun y ↦ F_big t s y w) (Fx_big t s x w) x := fun _ _ s hs x hx w ↦
    (HasFDerivAt.sum fun j _ ↦
      ((hh_diff j s hs x hx (w.2 j)).hasFDerivAt).const_smul (w.1 j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [F_big])
  obtain ⟨L, hL, M, hM, hU⟩ := isVolterraUniformC1On_comp_of_proper hab hγ₀ hγ hx_star hw_pc
    hF_cont hFx_cont hderiv
  have heq_F : (fun t s x ↦ F_big t s x (w_ctrl s)) =
      (fun _ s x ↦ partitionCompose A h s x (fun j ↦ u j s)) := by
    ext _ s x; dsimp only [F_big, w_ctrl]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    classical
    by_cases hm : s ∈ A.part j <;> simp [Set.indicator, hm]
  have heq_Fx : (fun t s x ↦ Fx_big t s x (w_ctrl s)) =
      (fun _ s x ↦ partitionComposeDeriv A h s x (fun j ↦ u j s)) := by
    ext _ s x v
    change (∑ j : Fin k, ((A.part j).indicator (fun _ ↦ (1 : ℝ)) s •
        fderiv ℝ (fun y ↦ h j s y (u j s)) x)) v =
      (∑ j : Fin k, (A.part j).indicator (fun τ ↦ fderiv ℝ (fun y ↦ h j τ y (u j s)) x) s) v
    simp only [sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    classical
    by_cases hm : s ∈ A.part j <;> simp [Set.indicator, hm]
  rw [heq_F, heq_Fx] at hU
  exact ⟨L, hL, M, hM, hU⟩

/-- Uniform boundedness and equicontinuity on `volterraStripS` of the spatial Fréchet derivative
`partitionComposeDeriv A f` for a scalar-valued integrand family `f`. -/
theorem uniform_fderiv_scalar_partitionCompose {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {k : ℕ} {X : Fin k → Type*} [∀ s, TopologicalSpace (X s)]
    {f : ∀ s : Fin k, ℝ → E → X s → ℝ} {a b γ₀ γ : ℝ}
    (A : PartitionK k (Icc a b)) {u : ∀ s : Fin k, ℝ → X s} {x_star : ℝ → E}
    (hab : a < b) (hγ₀ : 0 < γ₀) (hγ : γ₀ < γ) (hx_star : ContinuousOn x_star (Icc a b))
    (hu : ∀ s : Fin k, IsPiecewiseContinuousOn (u s) a b)
    (hf_cont : ∀ s : Fin k, ContinuousOn (fun q : ℝ × E × X s ↦ f s q.1 q.2.1 q.2.2)
      {q | q.1 ∈ Icc a b ∧ ‖q.2.1 - x_star q.1‖ < γ})
    (hf_diff : ∀ s : Fin k, ∀ t ∈ Icc a b, ∀ x : E, ‖x - x_star t‖ < γ → ∀ v : X s,
      DifferentiableAt ℝ (fun y ↦ f s t y v) x)
    (hfx_cont : ∀ s : Fin k,
      ContinuousOn (fun q : ℝ × E × X s ↦ fderiv ℝ (fun y ↦ f s q.1 y q.2.2) q.2.1)
        {q | q.1 ∈ Icc a b ∧ ‖q.2.1 - x_star q.1‖ < γ}) :
    ∃ M > 0,
      (∀ s ∈ Icc a b, ∀ x : E, ‖x - x_star s‖ ≤ γ₀ →
        ‖partitionComposeDeriv A f s x (fun j ↦ u j s)‖ ≤ M) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ x : E, ‖x - x_star s‖ ≤ γ₀ → ‖x - x_star s‖ < δ →
        ‖partitionComposeDeriv A f s x (fun j ↦ u j s) -
          partitionComposeDeriv A f s (x_star s) (fun j ↦ u j s)‖ < ε) := by
  let inl₁ : ℝ →L[ℝ] ℝ × E := ContinuousLinearMap.inl ℝ ℝ E
  let snd₂ : ℝ × E →L[ℝ] E := ContinuousLinearMap.snd ℝ ℝ E
  let f_lift : ∀ s : Fin k, ℝ → (ℝ × E) → X s → (ℝ × E) := fun s t rx v ↦ (f s t rx.2 v, 0)
  let rx_star : ℝ → ℝ × E := fun t ↦ (0, x_star t)
  have hrx_star : ContinuousOn rx_star (Icc a b) := continuousOn_const.prodMk hx_star
  have hnorm_snd {rx : ℝ × E} {t : ℝ} (h : ‖rx - rx_star t‖ < γ) : ‖rx.2 - x_star t‖ < γ :=
    (norm_snd_le (rx - rx_star t)).trans_lt h
  have hf_lift_deriv : ∀ s : Fin k, ∀ t ∈ Icc a b, ∀ rx : ℝ × E, ‖rx - rx_star t‖ < γ →
      ∀ v : X s, HasFDerivAt (fun ry ↦ f_lift s t ry v)
        (inl₁.comp ((fderiv ℝ (fun y ↦ f s t y v) rx.2).comp snd₂)) rx := fun s t ht rx hrx v ↦
    inl₁.hasFDerivAt.comp rx
      (((hf_diff s t ht rx.2 (hnorm_snd hrx) v).hasFDerivAt).comp rx snd₂.hasFDerivAt)
  let D_rx (s : Fin k) : Set (ℝ × (ℝ × E) × X s) :=
    {q | q.1 ∈ Icc a b ∧ ‖q.2.1 - rx_star q.1‖ < γ}
  have hf_lift_cont : ∀ s : Fin k,
      ContinuousOn (fun q : ℝ × (ℝ × E) × X s ↦ f_lift s q.1 q.2.1 q.2.2) (D_rx s) := fun s ↦ by
    have hproj : Continuous (fun q : ℝ × (ℝ × E) × X s ↦ (q.1, q.2.1.2, q.2.2)) := by fun_prop
    exact ((hf_cont s).comp (s := D_rx s) hproj.continuousOn
      fun _ hq ↦ ⟨hq.1, hnorm_snd hq.2⟩).prodMk continuousOn_const
  have hfx_lift_cont : ∀ s : Fin k,
      ContinuousOn (fun q : ℝ × (ℝ × E) × X s ↦ fderiv ℝ (fun ry ↦ f_lift s q.1 ry q.2.2) q.2.1)
        (D_rx s) := fun s ↦ by
    have hproj : Continuous (fun q : ℝ × (ℝ × E) × X s ↦ (q.1, q.2.1.2, q.2.2)) := by fun_prop
    have hlin : Continuous (fun L : E →L[ℝ] ℝ ↦ inl₁.comp (L.comp snd₂)) :=
      (ContinuousLinearMap.compL ℝ (ℝ × E) ℝ (ℝ × E) inl₁).continuous.comp
        ((ContinuousLinearMap.compL ℝ (ℝ × E) E ℝ).flip snd₂).continuous
    exact (hlin.comp_continuousOn ((hfx_cont s).comp (s := D_rx s) hproj.continuousOn
      fun _ hq ↦ ⟨hq.1, hnorm_snd hq.2⟩)).congr
      fun q hq ↦ (hf_lift_deriv s q.1 hq.1 q.2.1 hq.2 q.2.2).fderiv
  obtain ⟨_, _, M, hM, hU⟩ := isVolterraUniformC1On_partitionCompose A hab hγ₀ hγ hrx_star hu
    hf_lift_cont (fun s t ht rx hrx v ↦ (hf_lift_deriv s t ht rx hrx v).differentiableAt)
    hfx_lift_cont
  have happly_fst (s : ℝ) (hs : s ∈ Icc a b) (x : E) (hx : ‖x - x_star s‖ ≤ γ₀) (dx : E) :
      (partitionComposeDeriv A f_lift s (0, x) (fun j ↦ u j s) (0, dx)).1 =
        partitionComposeDeriv A f s x (fun j ↦ u j s) dx := by
    obtain ⟨j, hj, _⟩ := A.existsUnique_mem hs
    rw [partitionComposeDeriv_apply_of_mem A f_lift hj, partitionComposeDeriv_apply_of_mem A f hj]
    have hrx : ‖((0 : ℝ), x) - rx_star s‖ < γ :=
      (show ‖((0 : ℝ), x) - rx_star s‖ = ‖x - x_star s‖ by simp [rx_star, Prod.norm_def]).trans_lt
        (hx.trans_lt hγ)
    rw [(hf_lift_deriv j s hs (0, x) hrx (u j s)).fderiv]; rfl
  refine ⟨M, hM, fun s hs x hx ↦ ?_, fun ε hε ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ hM.le fun dx ↦ ?_
    rw [← happly_fst s hs x hx dx]
    have hmem : (a, s, ((0 : ℝ), x)) ∈ volterraStripS rx_star a b γ₀ :=
      ⟨left_mem_Icc.mpr hab.le, hs, by simpa [rx_star, Prod.norm_def] using hx⟩
    calc ‖(partitionComposeDeriv A f_lift s (0, x) (fun j ↦ u j s) (0, dx)).1‖
        ≤ ‖partitionComposeDeriv A f_lift s (0, x) (fun j ↦ u j s)‖ * ‖((0 : ℝ), dx)‖ :=
          (norm_fst_le _).trans (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ M * ‖dx‖ := by
          rw [show ‖((0 : ℝ), dx)‖ = ‖dx‖ by simp [Prod.norm_def]]
          exact mul_le_mul_of_nonneg_right (hU.2.2.2.1 a s (0, x) hmem) (norm_nonneg dx)
  · obtain ⟨δ, hδ, hunif⟩ := hU.2.2.2.2 (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hs x hx hlt ↦ ?_⟩
    have hmem₁ : (a, s, ((0 : ℝ), x)) ∈ volterraStripS rx_star a b γ₀ :=
      ⟨left_mem_Icc.mpr hab.le, hs, by simpa [rx_star, Prod.norm_def] using hx⟩
    have hmem₂ : (a, s, rx_star s) ∈ volterraStripS rx_star a b γ₀ :=
      ⟨left_mem_Icc.mpr hab.le, hs, by simp [hγ₀.le]⟩
    have hdiff_lt := hunif a s (0, x) (rx_star s) hmem₁ hmem₂
      (by simpa [rx_star, Prod.norm_def] using hlt)
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun dx ↦ ?_)
      (half_lt_self hε)
    rw [sub_apply, ← happly_fst s hs x hx dx, ← happly_fst s hs (x_star s) (by simp [hγ₀.le]) dx]
    calc ‖((partitionComposeDeriv A f_lift s (0, x) (fun j ↦ u j s) -
            partitionComposeDeriv A f_lift s (rx_star s) (fun j ↦ u j s)) (0, dx)).1‖
        ≤ ‖partitionComposeDeriv A f_lift s (0, x) (fun j ↦ u j s) -
            partitionComposeDeriv A f_lift s (rx_star s) (fun j ↦ u j s)‖ * ‖((0 : ℝ), dx)‖ :=
          (norm_fst_le _).trans (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ (ε / 2) * ‖dx‖ := by
          rw [show ‖((0 : ℝ), dx)‖ = ‖dx‖ by simp [Prod.norm_def]]
          exact mul_le_mul_of_nonneg_right hdiff_lt.le (norm_nonneg dx)

/-- Spatial gradient of the composite Pontryagin function
`y ↦ multiprocessPontryagin P A t y u_t q` expressed in terms of the adjoint of
`partitionComposeDeriv A P.φ` and the Riesz dual of `partitionComposeDeriv A P.f`. -/
theorem hasGradientAt_multiprocessPontryagin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ} {X : Fin k → Type*}
    {I : Set ℝ} (P : MultiprocessProblem E k X) (A : PartitionK k I)
    {t : ℝ} (ht : t ∈ I) {x : E} {u_t : ∀ s : Fin k, X s} (q : E)
    (hdiff : ∀ s : Fin k, DifferentiableAt ℝ (fun y ↦ P.f s t y (u_t s)) x ∧
      DifferentiableAt ℝ (fun y ↦ P.φ s t y (u_t s)) x) :
    HasGradientAt (fun y ↦ multiprocessPontryagin P A t y u_t q)
      (ContinuousLinearMap.adjoint (partitionComposeDeriv A P.φ t x u_t) q -
        (toDual ℝ E).symm (partitionComposeDeriv A P.f t x u_t)) x := by
  have hφ_fd := hasFDerivAt_partitionCompose A P.φ ht fun s ↦ (hdiff s).2
  have hf_fd := hasFDerivAt_partitionCompose A P.f ht fun s ↦ (hdiff s).1
  have hsub_fd : HasFDerivAt (fun y ↦ multiprocessPontryagin P A t y u_t q)
      ((toDual ℝ E q).comp (partitionComposeDeriv A P.φ t x u_t) -
        partitionComposeDeriv A P.f t x u_t) x :=
    (((toDual ℝ E q).hasFDerivAt.comp x hφ_fd).sub hf_fd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ multiprocessPontryagin_eq_inner_sub P A ht y u_t q)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsub_fd using 1
  ext v
  simp only [map_sub, sub_apply, ContinuousLinearMap.comp_apply, toDual_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, toDual_symm_apply]

/-- Existence and uniqueness of the piecewise-`C¹` adjoint trajectory `p ∈ PC₁([t₀, t₁], E)` for
an admissible regular multiprocess `(x_star, u_star, A_star)` with terminal transversality
condition `p(t₁) = 0`. -/
theorem existsUnique_multiprocess_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : ℕ} {X : Fin k → Type*}
    [∀ s, TopologicalSpace (X s)] (P : MultiprocessProblem E k X)
    {x_star : ℝ → E} {u_star : ∀ s : Fin k, ℝ → X s} {A_star : PartitionK k (Icc P.t₀ P.t₁)}
    (hAdm : P.IsAdmissible x_star u_star A_star) (hLip : P.IsLipRegular x_star) :
    ∃ p : ℝ → E,
      TauCeti.IsPiecewiseC1On p P.t₀ P.t₁ ∧
      p P.t₁ = 0 ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t =
        -gradient (fun x ↦ multiprocessPontryagin P A_star t x (fun s ↦ u_star s t) (p t))
          (x_star t)) ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧
        ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
          HasDerivAt p
            (-gradient (fun x ↦ multiprocessPontryagin P A_star t x (fun s ↦ u_star s t) (p t))
              (x_star t)) t) ∧
      (∀ q : ℝ → E, TauCeti.IsPiecewiseC1On q P.t₀ P.t₁ → q P.t₁ = 0 →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
          HasDerivAt q
            (-gradient (fun x ↦ multiprocessPontryagin P A_star t x (fun s ↦ u_star s t) (q t))
              (x_star t)) t) →
        EqOn q p (Icc P.t₀ P.t₁)) := by
  rw [MultiprocessProblem.isAdmissible_iff] at hAdm
  obtain ⟨ht, hx_pc1, hu_adm, _, _⟩ := hAdm
  rw [MultiprocessProblem.isLipRegular_iff] at hLip
  obtain ⟨γ, hLipγ⟩ := hLip
  rw [MultiprocessProblem.isLipRegularWith_iff] at hLipγ
  obtain ⟨hγ, hreg⟩ := hLipγ
  have hx_cont : ContinuousOn x_star (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hx_pc1.continuousOn
  have hx_zero : ∀ t ∈ Icc P.t₀ P.t₁, ‖x_star t - x_star t‖ < γ := fun _ _ ↦ by simp [hγ]
  have hΦx_pc : IsPiecewiseContinuousOn
      (fun t ↦ partitionComposeDeriv A_star P.φ t (x_star t) (fun s ↦ u_star s t)) P.t₀ P.t₁ :=
    partitionCompose_isPiecewiseContinuousOn ht A_star
      (fun s τ y v ↦ fderiv ℝ (fun z ↦ P.φ s τ z v) y) x_star u_star fun s ↦
      isPiecewiseContinuousOn_comp_tube
        (G := fun τ y v ↦ fderiv ℝ (fun z ↦ P.φ s τ z v) y)
        hx_cont hx_zero (hu_adm s).1 (hreg s).2.2.2.2
  have hFx_pc : IsPiecewiseContinuousOn
      (fun t ↦ partitionComposeDeriv A_star P.f t (x_star t) (fun s ↦ u_star s t)) P.t₀ P.t₁ :=
    partitionCompose_isPiecewiseContinuousOn ht A_star
      (fun s τ y v ↦ fderiv ℝ (fun z ↦ P.f s τ z v) y) x_star u_star fun s ↦
      isPiecewiseContinuousOn_comp_tube
        (G := fun τ y v ↦ fderiv ℝ (fun z ↦ P.f s τ z v) y)
        hx_cont hx_zero (hu_adm s).1 (hreg s).2.2.2.1
  let A_op : ℝ → E →L[ℝ] E := fun t ↦
    -ContinuousLinearMap.adjoint
      (partitionComposeDeriv A_star P.φ t (x_star t) (fun s ↦ u_star s t))
  let a_vec : ℝ → E := fun t ↦
    (toDual ℝ E).symm (partitionComposeDeriv A_star P.f t (x_star t) (fun s ↦ u_star s t))
  have hA_pc : IsPiecewiseContinuousOn A_op P.t₀ P.t₁ :=
    (hΦx_pc.comp_continuous ContinuousLinearMap.adjoint.continuous).neg
  have ha_pc : IsPiecewiseContinuousOn a_vec P.t₀ P.t₁ :=
    hFx_pc.comp_continuous (toDual ℝ E).symm.continuous
  have hgrad_eq : ∀ t ∈ Icc P.t₀ P.t₁, ∀ r : E,
      A_op t r + a_vec t =
        -gradient (fun x ↦ multiprocessPontryagin P A_star t x (fun s ↦ u_star s t) r)
          (x_star t) := by
    intro t ht_mem r
    rw [(hasGradientAt_multiprocessPontryagin P A_star ht_mem r
      fun s ↦ (hreg s).2.2.1 t ht_mem (x_star t) (hx_zero t ht_mem) (u_star s t)).gradient]
    dsimp only [A_op, a_vec]
    rw [neg_apply]; abel
  obtain ⟨p, hp_pc1, hp_t1, hp_pw, ⟨F, hF_sub, hp_hd⟩, hp_uniq⟩ :=
    existsUnique_isPiecewiseC1On_linearODE ht hA_pc ha_pc 0 (right_mem_Icc.mpr ht.le)
  refine ⟨p, hp_pc1, hp_t1, fun t ht_mem ↦ by rw [hp_pw t ht_mem, hgrad_eq t ht_mem (p t)],
    ⟨F, hF_sub, fun t ht_mem ↦ ?_⟩, fun q hq_pc1 hq_t1 ⟨Fq, hFq⟩ ↦
      hp_uniq q hq_pc1 hq_t1 ⟨Fq, fun t ht_mem ↦ ?_⟩⟩
  · rw [← hgrad_eq t (Ioo_subset_Icc_self ht_mem.1) (p t)]; exact hp_hd t ht_mem
  · rw [hgrad_eq t (Ioo_subset_Icc_self ht_mem.1) (q t)]; exact hFq t ht_mem

end RegularityAndAdjoint

end Papers.arxiv_2503_07134
