module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Naik, Lorenz Biegler, Russell Bent,
   Robert Parker, "Variable aggregation for nonlinear optimization problems",
   arXiv:2502.13869 (v3), https://arxiv.org/abs/2502.13869. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13869.IncidenceGraph
public import Papers.arxiv_2502_13869.SemilinearElimination

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structure-Preserving Constraint Filters, Sequential Substitution, and Reduced-Space Synthesis

This module formalizes under standard Lean axioms the constraint-filtering subroutines, strict
inclusion hierarchy, multi-step sequential symbolic variable substitution along valid aggregation
lists, structure-preserving variable elimination guarantees (fixed-variable, degree-2, linear
degree-2, and equal-coefficient degree-2), concrete examples, and the end-to-end synthesis
connecting algebraic expression nonlinear programs to semilinear forward substitution and
reduced-space global/local optimality equivalences from Sections 2.4, 3.2, 3.3, and Table 2 of
`arXiv:2502.13869v3` ("Variable aggregation for nonlinear optimization problems").

## Main declarations

* Filters & hierarchy: `IsDegree2Constraint`, `filterConstraintsDegree2`,
  `IsLinearDegree2Constraint`, `filterConstraintsLinearDegree2`, `IsEqualCoeffConstraint`,
  `filterConstraintsEqualCoeff`, `IsFixedVarConstraint`, `filterConstraintsFixedVar`,
  `isFixedVarConstraint_iff_isAffine`, `table2_filter_strict_hierarchy`.
* Sequential substitution: `AlgExpr.mem_linearVars_substVar_of_notMem`, `substSystemStep`,
  `substSystem`, `substExprAlong`, `IsValidAggregationList.tail_substSystemStep`,
  `notMem_allVars_substExprAlong_of_mem`, `eval_substExprAlong_eq_of_eval_eq_zero`,
  `eval_substExprAlong_eq_zero_iff`.
* Structure preservation: `allVars_substExprAlong_subset_sdiff_of_fixedVar`,
  `card_allVars_substExprAlong_le_of_degree2`, `isAffine_substExprAlong_of_linearDegree2`,
  `abs_fderiv_substVar_eq_of_equalCoeff`, `fderiv_substVar_eq_of_neg_linCoeff`,
  `d2Example_card_reduction_and_nonlinearity`, `ld2Example_coeff_scaling`.
* Reduced-space synthesis: `AlgExprNLP`, `algAggGDef`, `contDiff_algAggGDef`,
  `algAggGDef_strictLowerTriangular`, `AlgExprNLP.toPartitionedNLP`, `AlgExprNLP.reducedSpaceNLP`,
  `AlgExprNLP.toConstrainedNLP_isFeasible_mergeUV_iff`,
  `AlgExprNLP.toConstrainedNLP_isGlobalMinimizer_mergeUV_iff`,
  `AlgExprNLP.toConstrainedNLP_isLocalMinimizer_mergeUV_iff`.

## Source correspondence

* Section 3.2 (`\label{sec:fixed_var_elimination}`), Table 2 (`\label{tab:filters}`), and
  Section 3.3 (`\label{sec:no-fill agg}`): constraint filters, strict inclusion chain, LD1/D2/LD2/
  ECD2 preservation theorems, and concrete substitution examples.
* Section 2.4 (`\label{sec:aggregation}`, Lemma 1 `\label{lma:semilinear}`) synthesized with
  Sections 2.2–2.3: `substSystem`, `substExprAlong`, `AlgExprNLP`, `algAggGDef`, and reduced-space
  feasibility, global optimality, and local optimality equivalences.

-/

public section

namespace Papers.arxiv_2502_13869

open Filter Set
open scoped Matrix Topology

/-! ### 1. Constraint Filters, Inclusion Hierarchy, and Strict Separation Witnesses -/

section ConstraintFilters

section GeneralRing

variable {R X ι : Type*} [CommRing R] [DecidableEq X]

/-- Structural predicate for degree-at-most-2 algebraic constraints (`|allVars(e)| ≤ 2`). -/
def IsDegree2Constraint (e : AlgExpr R X) : Prop := e.allVars.card ≤ 2

theorem isDegree2Constraint_def (e : AlgExpr R X) :
    IsDegree2Constraint e = (e.allVars.card ≤ 2) := by rfl

@[simp, grind =] theorem isDegree2Constraint_iff {e : AlgExpr R X} :
    IsDegree2Constraint e ↔ e.allVars.card ≤ 2 := by rfl

/-- Subroutine filtering `C_sub` to constraints with at most two participating variables. -/
def filterConstraintsDegree2 (C : ι → AlgExpr R X) (C_sub : Finset ι) : Finset ι :=
  C_sub.filter fun c ↦ (C c).allVars.card ≤ 2

theorem filterConstraintsDegree2_def (C : ι → AlgExpr R X) (C_sub : Finset ι) :
    filterConstraintsDegree2 C C_sub = C_sub.filter fun c ↦ (C c).allVars.card ≤ 2 := by rfl

@[simp, grind =] theorem mem_filterConstraintsDegree2 {C : ι → AlgExpr R X} {C_sub : Finset ι}
    {c : ι} : c ∈ filterConstraintsDegree2 C C_sub ↔ c ∈ C_sub ∧ IsDegree2Constraint (C c) := by
  simp [filterConstraintsDegree2_def]

/-- Subroutine filtering `C_sub` to degree-at-most-2 constraints returns a subset of `C_sub`. -/
theorem filterConstraintsDegree2_subset (C : ι → AlgExpr R X) (C_sub : Finset ι) :
    filterConstraintsDegree2 C C_sub ⊆ C_sub := Finset.filter_subset _ _

/-- Structural predicate for syntactically affine constraints with at most two variables. -/
def IsLinearDegree2Constraint (e : AlgExpr R X) : Prop := e.IsAffine ∧ e.allVars.card ≤ 2

theorem isLinearDegree2Constraint_def (e : AlgExpr R X) :
    IsLinearDegree2Constraint e = (e.IsAffine ∧ e.allVars.card ≤ 2) := by rfl

@[simp, grind =] theorem isLinearDegree2Constraint_iff {e : AlgExpr R X} :
    IsLinearDegree2Constraint e ↔ e.IsAffine ∧ e.allVars.card ≤ 2 := by rfl

theorem IsLinearDegree2Constraint.isAffine {e : AlgExpr R X} (h : IsLinearDegree2Constraint e) :
    e.IsAffine := (isLinearDegree2Constraint_iff.mp h).1

theorem IsLinearDegree2Constraint.isDegree2Constraint {e : AlgExpr R X}
    (h : IsLinearDegree2Constraint e) : IsDegree2Constraint e :=
  isDegree2Constraint_iff.mpr (isLinearDegree2Constraint_iff.mp h).2

/-- Subroutine filtering `C_sub` to syntactically affine constraints with at most two variables. -/
def filterConstraintsLinearDegree2 (C : ι → AlgExpr R X) (C_sub : Finset ι) : Finset ι :=
  C_sub.filter fun c ↦ (C c).nonlinVars = ∅ ∧ (C c).allVars.card ≤ 2

theorem filterConstraintsLinearDegree2_def (C : ι → AlgExpr R X) (C_sub : Finset ι) :
    filterConstraintsLinearDegree2 C C_sub =
      C_sub.filter fun c ↦ (C c).nonlinVars = ∅ ∧ (C c).allVars.card ≤ 2 := by rfl

@[simp, grind =] theorem mem_filterConstraintsLinearDegree2 {C : ι → AlgExpr R X}
    {C_sub : Finset ι} {c : ι} :
    c ∈ filterConstraintsLinearDegree2 C C_sub ↔
      c ∈ C_sub ∧ IsLinearDegree2Constraint (C c) := by simp [filterConstraintsLinearDegree2_def]

/-- Every linear degree-2 constraint passes the degree-2 constraint filter. -/
theorem filterConstraintsLinearDegree2_subset_degree2 (C : ι → AlgExpr R X) (C_sub : Finset ι) :
    filterConstraintsLinearDegree2 C C_sub ⊆ filterConstraintsDegree2 C C_sub := fun _ hc ↦
  mem_filterConstraintsDegree2.mpr ⟨(mem_filterConstraintsLinearDegree2.mp hc).1,
    (mem_filterConstraintsLinearDegree2.mp hc).2.isDegree2Constraint⟩

end GeneralRing

section DecidableRing

variable {R X ι : Type*} [CommRing R] [DecidableEq R] [DecidableEq X]

/-- Structural predicate for fixed-variable constraints (`|allVars(e)| = 1 = |linearVars(e)|`). -/
def IsFixedVarConstraint (e : AlgExpr R X) : Prop :=
  e.allVars.card = 1 ∧ e.linearVars.card = 1

theorem isFixedVarConstraint_def (e : AlgExpr R X) :
    IsFixedVarConstraint e = (e.allVars.card = 1 ∧ e.linearVars.card = 1) := by rfl

@[simp, grind =] theorem isFixedVarConstraint_iff {e : AlgExpr R X} :
    IsFixedVarConstraint e ↔ e.allVars.card = 1 ∧ e.linearVars.card = 1 := by rfl

/-- Equivalent affine characterization of fixed-variable constraints. -/
theorem isFixedVarConstraint_iff_isAffine {e : AlgExpr R X} :
    IsFixedVarConstraint e ↔ e.IsAffine ∧ e.allVars.card = 1 ∧ e.linearVars.Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨_, ha, hne⟩ ↦ ?_⟩
  · obtain ⟨ha, hl⟩ := isFixedVarConstraint_iff.mp h
    have heq : e.linearVars = e.allVars :=
      Finset.eq_of_subset_of_card_le e.linearVars_subset_allVars (by omega)
    have hdisj : Disjoint e.allVars e.nonlinVars := heq ▸ e.disjoint_linearVars_nonlinVars
    have hempty : e.nonlinVars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
      Finset.disjoint_left.mp hdisj (e.nonlinVars_subset_allVars hx) hx
    exact ⟨AlgExpr.isAffine_iff.mpr hempty, ha, Finset.card_pos.mp (by omega)⟩
  · have := Finset.card_le_card e.linearVars_subset_allVars
    have := Finset.card_pos.mpr hne
    exact isFixedVarConstraint_iff.mpr ⟨ha, by omega⟩

theorem IsFixedVarConstraint.isAffine {e : AlgExpr R X} (h : IsFixedVarConstraint e) :
    e.IsAffine := (isFixedVarConstraint_iff_isAffine.mp h).1

theorem IsFixedVarConstraint.isLinearDegree2Constraint {e : AlgExpr R X}
    (h : IsFixedVarConstraint e) : IsLinearDegree2Constraint e :=
  isLinearDegree2Constraint_iff.mpr
    ⟨h.isAffine, by have := (isFixedVarConstraint_iff.mp h).1; omega⟩

/-- Subroutine filtering `C_sub` to fixed-variable constraints. -/
def filterConstraintsFixedVar (C : ι → AlgExpr R X) (C_sub : Finset ι) : Finset ι :=
  C_sub.filter fun c ↦ (C c).allVars.card = 1 ∧ (C c).linearVars.card = 1

theorem filterConstraintsFixedVar_def (C : ι → AlgExpr R X) (C_sub : Finset ι) :
    filterConstraintsFixedVar C C_sub =
      C_sub.filter fun c ↦ (C c).allVars.card = 1 ∧ (C c).linearVars.card = 1 := by rfl

@[simp, grind =] theorem mem_filterConstraintsFixedVar {C : ι → AlgExpr R X}
    {C_sub : Finset ι} {c : ι} :
    c ∈ filterConstraintsFixedVar C C_sub ↔ c ∈ C_sub ∧ IsFixedVarConstraint (C c) := by
  simp [filterConstraintsFixedVar_def]

/-- Every fixed-variable constraint passes the linear degree-2 filter. -/
theorem filterConstraintsFixedVar_subset_linearDegree2 (C : ι → AlgExpr R X) (C_sub : Finset ι) :
    filterConstraintsFixedVar C C_sub ⊆ filterConstraintsLinearDegree2 C C_sub := fun _ hc ↦
  mem_filterConstraintsLinearDegree2.mpr ⟨(mem_filterConstraintsFixedVar.mp hc).1,
    (mem_filterConstraintsFixedVar.mp hc).2.isLinearDegree2Constraint⟩

end DecidableRing

section RealEqualCoeff

variable {X ι : Type*} [DecidableEq X]

/-- Structural predicate for equal-coefficient degree-2 constraints over `ℝ`: syntactically affine
with at most two variables and equal-magnitude linear coefficients across its variables. -/
def IsEqualCoeffConstraint (e : AlgExpr ℝ X) : Prop :=
  e.IsAffine ∧ e.allVars.card ≤ 2 ∧
    ∀ x ∈ e.allVars, ∀ y ∈ e.allVars, |e.linCoeff x| = |e.linCoeff y|

theorem isEqualCoeffConstraint_def (e : AlgExpr ℝ X) :
    IsEqualCoeffConstraint e = (e.IsAffine ∧ e.allVars.card ≤ 2 ∧
      ∀ x ∈ e.allVars, ∀ y ∈ e.allVars, |e.linCoeff x| = |e.linCoeff y|) := by rfl

@[simp, grind =] theorem isEqualCoeffConstraint_iff {e : AlgExpr ℝ X} :
    IsEqualCoeffConstraint e ↔ e.IsAffine ∧ e.allVars.card ≤ 2 ∧
      ∀ x ∈ e.allVars, ∀ y ∈ e.allVars, |e.linCoeff x| = |e.linCoeff y| := by rfl

theorem IsEqualCoeffConstraint.isLinearDegree2Constraint {e : AlgExpr ℝ X}
    (h : IsEqualCoeffConstraint e) : IsLinearDegree2Constraint e :=
  isLinearDegree2Constraint_iff.mpr
    ⟨(isEqualCoeffConstraint_iff.mp h).1, (isEqualCoeffConstraint_iff.mp h).2.1⟩

theorem IsEqualCoeffConstraint.isAffine {e : AlgExpr ℝ X} (h : IsEqualCoeffConstraint e) :
    e.IsAffine := h.isLinearDegree2Constraint.isAffine

theorem IsFixedVarConstraint.isEqualCoeffConstraint {e : AlgExpr ℝ X}
    (h : IsFixedVarConstraint e) : IsEqualCoeffConstraint e := by
  have hlin := h.isLinearDegree2Constraint
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp (isFixedVarConstraint_iff.mp h).1
  refine isEqualCoeffConstraint_iff.mpr
    ⟨hlin.isAffine, (isLinearDegree2Constraint_iff.mp hlin).2, fun x hx y hy ↦ ?_⟩
  rw [hz₀] at hx hy; rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]

/-- Subroutine filtering a real constraint subset `C_sub` to equal-coefficient constraints. -/
noncomputable def filterConstraintsEqualCoeff (C : ι → AlgExpr ℝ X) (C_sub : Finset ι) :
    Finset ι :=
  @Finset.filter ι (fun c ↦ IsEqualCoeffConstraint (C c)) (fun _ ↦ Classical.propDecidable _) C_sub

theorem filterConstraintsEqualCoeff_def (C : ι → AlgExpr ℝ X) (C_sub : Finset ι) :
    filterConstraintsEqualCoeff C C_sub = @Finset.filter ι (fun c ↦ IsEqualCoeffConstraint (C c))
      (fun _ ↦ Classical.propDecidable _) C_sub := by rfl

@[simp, grind =] theorem mem_filterConstraintsEqualCoeff {C : ι → AlgExpr ℝ X}
    {C_sub : Finset ι} {c : ι} :
    c ∈ filterConstraintsEqualCoeff C C_sub ↔ c ∈ C_sub ∧ IsEqualCoeffConstraint (C c) := by
  rw [filterConstraintsEqualCoeff_def, @Finset.mem_filter]

/-- Every fixed-variable constraint over `ℝ` passes the equal-coefficient filter. -/
theorem filterConstraintsFixedVar_subset_equalCoeff (C : ι → AlgExpr ℝ X)
    (C_sub : Finset ι) :
    filterConstraintsFixedVar C C_sub ⊆ filterConstraintsEqualCoeff C C_sub := fun _ hc ↦
  mem_filterConstraintsEqualCoeff.mpr ⟨(mem_filterConstraintsFixedVar.mp hc).1,
    (mem_filterConstraintsFixedVar.mp hc).2.isEqualCoeffConstraint⟩

/-- Every equal-coefficient constraint passes the linear degree-2 filter. -/
theorem filterConstraintsEqualCoeff_subset_linearDegree2 (C : ι → AlgExpr ℝ X) (C_sub : Finset ι) :
    filterConstraintsEqualCoeff C C_sub ⊆ filterConstraintsLinearDegree2 C C_sub := fun _ hc ↦
  mem_filterConstraintsLinearDegree2.mpr ⟨(mem_filterConstraintsEqualCoeff.mp hc).1,
    (mem_filterConstraintsEqualCoeff.mp hc).2.isLinearDegree2Constraint⟩

end RealEqualCoeff

section Table2Witnesses

/-- Concrete nonlinear degree-2 constraint `y - 2x^2` on `Fin 2` (`x = 0`, `y = 1`). -/
def table2Degree2Example : AlgExpr ℝ (Fin 2) :=
  .sub (.var 1) (.mul (.const 2) (.pow (.var 0) 2))

/-- Concrete linear degree-2 constraint `y - (2x + 3)` on `Fin 2` (`x = 0`, `y = 1`). -/
def table2LinearDegree2Example : AlgExpr ℝ (Fin 2) :=
  .sub (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 3))

/-- Concrete equal-coefficient degree-2 constraint `y - (x + 4)` on `Fin 2` (`x = 0`, `y = 1`). -/
def table2EqualCoeffExample : AlgExpr ℝ (Fin 2) := .sub (.var 1) (.add (.var 0) (.const 4))

/-- Concrete fixed-variable constraint `y - 1` on `Fin 2` (`x = 0`, `y = 1`). -/
def table2FixedVarExample : AlgExpr ℝ (Fin 2) := .sub (.var 1) (.const 1)

/-- Four-constraint benchmark family collecting the four canonical filter-separating examples. -/
def table2System : Fin 4 → AlgExpr ℝ (Fin 2)
  | 0 => table2Degree2Example
  | 1 => table2LinearDegree2Example
  | 2 => table2EqualCoeffExample
  | 3 => table2FixedVarExample

/-- Individual separation witnesses for each adjacent pair of constraint predicates. -/
theorem table2_examples_separation :
    (IsDegree2Constraint table2Degree2Example ∧
      ¬ IsLinearDegree2Constraint table2Degree2Example) ∧
    (IsLinearDegree2Constraint table2LinearDegree2Example ∧
      ¬ IsEqualCoeffConstraint table2LinearDegree2Example) ∧
    (IsEqualCoeffConstraint table2EqualCoeffExample ∧
      ¬ IsFixedVarConstraint table2EqualCoeffExample) ∧
    IsFixedVarConstraint table2FixedVarExample := by
  refine ⟨⟨isDegree2Constraint_iff.mpr (Finset.card_le_univ _), ?_⟩,
    ⟨isLinearDegree2Constraint_iff.mpr
      ⟨(AlgExpr.isAffine_sub _ _).mpr ⟨AlgExpr.isAffine_var _,
        (AlgExpr.isAffine_add _ _).mpr ⟨AlgExpr.isAffine_const_mul _ (AlgExpr.isAffine_var _),
          AlgExpr.isAffine_const _⟩⟩, Finset.card_le_univ _⟩, ?_⟩,
    ⟨isEqualCoeffConstraint_iff.mpr
      ⟨(AlgExpr.isAffine_sub _ _).mpr ⟨AlgExpr.isAffine_var _,
        (AlgExpr.isAffine_add _ _).mpr ⟨AlgExpr.isAffine_var _, AlgExpr.isAffine_const _⟩⟩,
        Finset.card_le_univ _, fun x _ y _ ↦ ?_⟩, ?_⟩, ?_⟩
  · rw [isLinearDegree2Constraint_iff, AlgExpr.isAffine_iff]; rintro ⟨hnl, _⟩
    have h0 : (0 : Fin 2) ∈ table2Degree2Example.nonlinVars := by
      simp [table2Degree2Example, AlgExpr.nonlinVars_mul, AlgExpr.nonlinVars_pow]
    exact Finset.notMem_empty _ (hnl ▸ h0)
  · rw [isEqualCoeffConstraint_iff]; rintro ⟨_, _, heq⟩
    have habs := heq 0 (by simp [table2LinearDegree2Example]) 1
      (by simp [table2LinearDegree2Example])
    norm_num [table2LinearDegree2Example, AlgExpr.linCoeff_mul] at habs
  · fin_cases x <;> fin_cases y <;> norm_num [table2EqualCoeffExample]
  · rw [isFixedVarConstraint_iff]; rintro ⟨hcard, _⟩
    have hall : table2EqualCoeffExample.allVars = ({0, 1} : Finset (Fin 2)) := by
      ext z; fin_cases z <;> simp [table2EqualCoeffExample]
    rw [hall] at hcard; norm_num at hcard
  · rw [isFixedVarConstraint_iff]
    have hall : table2FixedVarExample.allVars = ({1} : Finset (Fin 2)) := by
      ext z; fin_cases z <;> simp [table2FixedVarExample]
    have hlin : table2FixedVarExample.linearVars = ({1} : Finset (Fin 2)) := by
      ext z; fin_cases z <;> simp [table2FixedVarExample]
    rw [hall, hlin]; simp

/-- Strict inclusion chain across all four constraint-filtering subroutines on `table2System`. -/
theorem table2_filter_strict_hierarchy :
    filterConstraintsFixedVar table2System Finset.univ ⊂
        filterConstraintsEqualCoeff table2System Finset.univ ∧
      filterConstraintsEqualCoeff table2System Finset.univ ⊂
        filterConstraintsLinearDegree2 table2System Finset.univ ∧
      filterConstraintsLinearDegree2 table2System Finset.univ ⊂
        filterConstraintsDegree2 table2System Finset.univ := by
  obtain ⟨⟨hd2, hnd2⟩, ⟨hld2, hnld2⟩, ⟨hec, hnec⟩, _⟩ := table2_examples_separation
  refine ⟨Finset.ssubset_iff_subset_ne.mpr
      ⟨filterConstraintsFixedVar_subset_equalCoeff table2System Finset.univ, fun heq ↦ ?_⟩,
    Finset.ssubset_iff_subset_ne.mpr
      ⟨filterConstraintsEqualCoeff_subset_linearDegree2 table2System Finset.univ, fun heq ↦ ?_⟩,
    Finset.ssubset_iff_subset_ne.mpr
      ⟨filterConstraintsLinearDegree2_subset_degree2 table2System Finset.univ, fun heq ↦ ?_⟩⟩
  · have h2 : (2 : Fin 4) ∈ filterConstraintsEqualCoeff table2System Finset.univ :=
      mem_filterConstraintsEqualCoeff.mpr ⟨Finset.mem_univ _, hec⟩
    rw [← heq, mem_filterConstraintsFixedVar] at h2; exact hnec h2.2
  · have h1 : (1 : Fin 4) ∈ filterConstraintsLinearDegree2 table2System Finset.univ :=
      mem_filterConstraintsLinearDegree2.mpr ⟨Finset.mem_univ _, hld2⟩
    rw [← heq, mem_filterConstraintsEqualCoeff] at h1; exact hnld2 h1.2
  · have h0 : (0 : Fin 4) ∈ filterConstraintsDegree2 table2System Finset.univ :=
      mem_filterConstraintsDegree2.mpr ⟨Finset.mem_univ _, hd2⟩
    rw [← heq, mem_filterConstraintsLinearDegree2] at h0; exact hnd2 h0.2

end Table2Witnesses

end ConstraintFilters

/-! ### 2. Substitution Non-Interference and Sequential Symbolic Elimination -/

namespace AlgExpr

section SubstNonInterference

variable {R X : Type*} [CommRing R] [DecidableEq X]

/-- Substituting `rep` for `y` never introduces a variable `x` outside `e.allVars ∪ rep.allVars`. -/
theorem notMem_allVars_substVar_of_notMem {e rep : AlgExpr R X} {x y : X}
    (hxe : x ∉ e.allVars) (hxrep : x ∉ rep.allVars) : x ∉ (e.substVar y rep).allVars := by
  intro hx; have hsub := e.allVars_substVar_subset y rep hx
  split_ifs at hsub with hy
  · exact (Finset.mem_union.mp hsub).elim (fun h ↦ hxe (Finset.mem_of_mem_erase h)) hxrep
  · exact hxe hsub

/-- If `y ∉ rep.allVars`, substituting `rep` for `y` eliminates `y` from `allVars`. -/
theorem notMem_allVars_substVar_self_of_notMem {e rep : AlgExpr R X} {y : X}
    (hyrep : y ∉ rep.allVars) : y ∉ (e.substVar y rep).allVars := by
  intro hy; have hsub := e.allVars_substVar_subset y rep hy
  split_ifs at hsub with hye
  · exact (Finset.mem_union.mp hsub).elim (Finset.notMem_erase y e.allVars) hyrep
  · exact hye hsub

private theorem constVal_substVar_of_allVars_eq_empty {e : AlgExpr R X} (he : e.allVars = ∅)
    (y : X) (rep : AlgExpr R X) : (e.substVar y rep).constVal = e.constVal := by
  rw [constVal_eq_eval_zero, eval_substVar, eval_eq_constVal_of_allVars_empty he]

/-- If `x ∉ e.nonlinVars`, `x ≠ y`, and `x ∉ rep.allVars`, substituting `rep` for `y` keeps `x`
outside `nonlinVars` and preserves `linCoeff x`. -/
theorem nonlinVars_and_linCoeff_substVar_of_notMem {e rep : AlgExpr R X} {x y : X}
    (hxe : x ∉ e.nonlinVars) (hxy : x ≠ y) (hxrep : x ∉ rep.allVars) :
    x ∉ (e.substVar y rep).nonlinVars ∧ (e.substVar y rep).linCoeff x = e.linCoeff x := by
  induction e with
  | const c => simp
  | var z =>
    by_cases hzy : z = y
    · subst hzy; simp only [substVar_var, ↓reduceIte, linCoeff_var, hxy]
      exact ⟨fun h ↦ hxrep (rep.nonlinVars_subset_allVars h),
        rep.linCoeff_eq_zero_of_notMem_allVars hxrep⟩
    · simp [substVar_var, hzy]
  | neg e₁ ih => obtain ⟨hnl, hlc⟩ := ih (by simpa using hxe); simp [hnl, hlc]
  | add e₁ e₂ ih₁ ih₂ =>
    rw [nonlinVars_add, Finset.mem_union, not_or] at hxe
    obtain ⟨hnl₁, hlc₁⟩ := ih₁ hxe.1; obtain ⟨hnl₂, hlc₂⟩ := ih₂ hxe.2
    simp [hnl₁, hnl₂, hlc₁, hlc₂]
  | sub e₁ e₂ ih₁ ih₂ =>
    rw [nonlinVars_sub, Finset.mem_union, not_or] at hxe
    obtain ⟨hnl₁, hlc₁⟩ := ih₁ hxe.1; obtain ⟨hnl₂, hlc₂⟩ := ih₂ hxe.2
    simp [hnl₁, hnl₂, hlc₁, hlc₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [substVar_mul]
    by_cases h₁ : e₁.allVars = ∅
    · have h₁' : (e₁.substVar y rep).allVars = ∅ := by
        rw [e₁.allVars_substVar_of_notMem (by simp [h₁]) rep, h₁]
      obtain ⟨hnl₂, hlc₂⟩ := ih₂ (by simpa [nonlinVars_mul, h₁] using hxe)
      simp [nonlinVars_mul, linCoeff_mul, h₁, h₁',
        constVal_substVar_of_allVars_eq_empty h₁ y rep, hnl₂, hlc₂]
    · by_cases h₂ : e₂.allVars = ∅
      · have h₂' : (e₂.substVar y rep).allVars = ∅ := by
          rw [e₂.allVars_substVar_of_notMem (by simp [h₂]) rep, h₂]
        obtain ⟨hnl₁, hlc₁⟩ := ih₁ (by simpa [nonlinVars_mul, h₁, h₂] using hxe)
        by_cases h₁' : (e₁.substVar y rep).allVars = ∅
        · have hx₂' : x ∉ (e₂.substVar y rep).allVars := by simp [h₂']
          have hx₁' : x ∉ (e₁.substVar y rep).allVars := by simp [h₁']
          have hlc₂_zero := (e₂.substVar y rep).linCoeff_eq_zero_of_notMem_allVars hx₂'
          have hlc₁_zero : e₁.linCoeff x = 0 :=
            hlc₁ ▸ (e₁.substVar y rep).linCoeff_eq_zero_of_notMem_allVars hx₁'
          simp only [nonlinVars_mul, linCoeff_mul, h₁, h₂, h₁', ↓reduceIte,
            hlc₂_zero, hlc₁_zero, mul_zero]
          exact ⟨fun h ↦ hx₂' ((e₂.substVar y rep).nonlinVars_subset_allVars h), trivial⟩
        · simp [nonlinVars_mul, linCoeff_mul, h₁, h₂, h₁', h₂',
            constVal_substVar_of_allVars_eq_empty h₂ y rep, hnl₁, hlc₁]
      · have hx_both : x ∉ e₁.allVars ∧ x ∉ e₂.allVars := by
          simpa [nonlinVars_mul, h₁, h₂, Finset.mem_union, not_or] using hxe
        have hx₁' := notMem_allVars_substVar_of_notMem (y := y) hx_both.1 hxrep
        have hx₂' := notMem_allVars_substVar_of_notMem (y := y) hx_both.2 hxrep
        have hxmul : x ∉ ((e₁.substVar y rep).mul (e₂.substVar y rep)).allVars := by
          simp [hx₁', hx₂']
        refine ⟨fun h ↦ hxmul
          (((e₁.substVar y rep).mul (e₂.substVar y rep)).nonlinVars_subset_allVars h), ?_⟩
        rw [((e₁.substVar y rep).mul (e₂.substVar y rep)).linCoeff_eq_zero_of_notMem_allVars hxmul]
        simp [linCoeff_mul, h₁, h₂]
  | pow e₁ d ih =>
    rw [substVar_pow]; rcases d with _ | _ | k
    · simp [nonlinVars_pow, linCoeff_pow]
    · obtain ⟨hnl, hlc⟩ := ih (by simpa [nonlinVars_pow] using hxe)
      simp [nonlinVars_pow, linCoeff_pow, hnl, hlc]
    · have hx₁' := notMem_allVars_substVar_of_notMem (y := y)
        (by simpa [nonlinVars_pow] using hxe) hxrep
      simp [nonlinVars_pow, linCoeff_pow, hx₁']

/-- Substituting `rep` for `y ≠ x` with `x ∉ rep.allVars` preserves linear participation and the
exact linear coefficient of `x`. -/
theorem mem_linearVars_substVar_of_notMem [DecidableEq R] {e rep : AlgExpr R X} {x y : X}
    (hx : x ∈ e.linearVars) (hxy : x ≠ y) (hxrep : x ∉ rep.allVars) :
    x ∈ (e.substVar y rep).linearVars ∧ (e.substVar y rep).linCoeff x = e.linCoeff x := by
  obtain ⟨_, hxnl, hxlc⟩ := mem_linearVars.mp hx
  obtain ⟨hnl', hlc'⟩ := nonlinVars_and_linCoeff_substVar_of_notMem hxnl hxy hxrep
  have hall' : x ∈ (e.substVar y rep).allVars := by
    by_contra hnot; exact hxlc (hlc' ▸ (e.substVar y rep).linCoeff_eq_zero_of_notMem_allVars hnot)
  exact ⟨mem_linearVars.mpr ⟨hall', hnl', hlc' ▸ hxlc⟩, hlc'⟩

/-- Explicit linear coefficient of `cExpr.definingExpr y` at `x ≠ y` outside `cExpr.nonlinVars`. -/
theorem linCoeff_definingExpr_of_ne {K : Type*} [Field K] {cExpr : AlgExpr K X} {x y : X}
    (hxnl : x ∉ cExpr.nonlinVars) (hxy : x ≠ y) :
    (cExpr.definingExpr y).linCoeff x = -(cExpr.linCoeff y)⁻¹ * cExpr.linCoeff x := by
  have hlc := (nonlinVars_and_linCoeff_substVar_of_notMem (rep := .const 0) hxnl hxy (by simp)).2
  simp [definingExpr_def, linCoeff_mul, hlc]

end SubstNonInterference

end AlgExpr

section SequentialSubstitution

variable {K X ι : Type*} [Field K] [DecidableEq X]

/-- Single forward-substitution step on `C`: replace `p.1` by `(C p.2).definingExpr p.1`. -/
def substSystemStep (C : ι → AlgExpr K X) (p : X × ι) : ι → AlgExpr K X :=
  fun d ↦ (C d).substVar p.1 ((C p.2).definingExpr p.1)
theorem substSystemStep_def (C : ι → AlgExpr K X) (p : X × ι) :
    substSystemStep C p = fun d ↦ (C d).substVar p.1 ((C p.2).definingExpr p.1) := by rfl
@[simp, grind =] theorem substSystemStep_apply (C : ι → AlgExpr K X) (p : X × ι) (d : ι) :
    substSystemStep C p d = (C d).substVar p.1 ((C p.2).definingExpr p.1) := by rfl

/-- Multi-step symbolic variable elimination folding `substSystemStep` along `M`. -/
def substSystem (C : ι → AlgExpr K X) (M : List (X × ι)) : ι → AlgExpr K X :=
  M.foldl substSystemStep C
theorem substSystem_def (C : ι → AlgExpr K X) (M : List (X × ι)) :
    substSystem C M = M.foldl substSystemStep C := by rfl
@[simp, grind =] theorem substSystem_nil (C : ι → AlgExpr K X) : substSystem C [] = C := by rfl
@[simp, grind =] theorem substSystem_cons (C : ι → AlgExpr K X) (p : X × ι) (tl : List (X × ι)) :
    substSystem C (p :: tl) = substSystem (substSystemStep C p) tl := by rfl
@[simp] theorem substSystem_append (C : ι → AlgExpr K X) (M₁ M₂ : List (X × ι)) :
    substSystem C (M₁ ++ M₂) = substSystem (substSystem C M₁) M₂ := by simp [substSystem_def]

/-- Sequential symbolic substitution applying defining expressions along `M` to `e`. -/
def substExprAlong (C : ι → AlgExpr K X) : List (X × ι) → AlgExpr K X → AlgExpr K X
  | [], e => e
  | p :: tl, e =>
      substExprAlong (substSystemStep C p) tl (e.substVar p.1 ((C p.2).definingExpr p.1))
@[simp, grind =] theorem substExprAlong_nil (C : ι → AlgExpr K X) (e : AlgExpr K X) :
    substExprAlong C [] e = e := by rfl
@[simp, grind =] theorem substExprAlong_cons (C : ι → AlgExpr K X) (p : X × ι)
    (tl : List (X × ι)) (e : AlgExpr K X) :
    substExprAlong C (p :: tl) e =
      substExprAlong (substSystemStep C p) tl (e.substVar p.1 ((C p.2).definingExpr p.1)) := by rfl

/-- Each constraint of `substSystem C M` equals `substExprAlong C M` on that initial constraint. -/
theorem substSystem_eq_substExprAlong (C : ι → AlgExpr K X) (M : List (X × ι)) (d : ι) :
    substSystem C M d = substExprAlong C M (C d) := by
  induction M generalizing C with
  | nil => rfl
  | cons p tl ih => rw [substSystem_cons, substExprAlong_cons, ih]; rfl

@[simp] theorem substExprAlong_append (C : ι → AlgExpr K X) (M₁ M₂ : List (X × ι))
    (e : AlgExpr K X) :
    substExprAlong C (M₁ ++ M₂) e =
      substExprAlong (substSystem C M₁) M₂ (substExprAlong C M₁ e) := by
  induction M₁ generalizing C e with
  | nil => rfl
  | cons p tl ih =>
    rw [List.cons_append, substExprAlong_cons, substSystem_cons, substExprAlong_cons, ih]

/-- Variables absent from both `e` and all defining constraints along `M` remain absent. -/
theorem notMem_allVars_substExprAlong_of_notMem (C : ι → AlgExpr K X) (M : List (X × ι))
    (e : AlgExpr K X) {y : X} (hye : y ∉ e.allVars) (hyM : ∀ p ∈ M, y ∉ (C p.2).allVars) :
    y ∉ (substExprAlong C M e).allVars := by
  induction M generalizing C e with
  | nil => exact hye
  | cons p tl ih =>
    have hyrep : y ∉ ((C p.2).definingExpr p.1).allVars := fun h ↦
      hyM p List.mem_cons_self
        (Finset.mem_of_mem_erase ((C p.2).allVars_definingExpr_subset p.1 h))
    rw [substExprAlong_cons]
    refine ih (substSystemStep C p) _ (AlgExpr.notMem_allVars_substVar_of_notMem hye hyrep)
      fun q hq ↦ ?_
    rw [substSystemStep_apply]
    exact AlgExpr.notMem_allVars_substVar_of_notMem (hyM q (List.mem_cons_of_mem p hq)) hyrep

/-- **Complete variable elimination**: for every `p ∈ M`, `p.1 ∉ (substExprAlong C M e).allVars`. -/
theorem notMem_allVars_substExprAlong_of_mem (C : ι → AlgExpr K X) (M : List (X × ι))
    (e : AlgExpr K X) {p : X × ι} (hp : p ∈ M) : p.1 ∉ (substExprAlong C M e).allVars := by
  induction M generalizing C e with
  | nil => cases hp
  | cons hd tl ih =>
    rcases List.mem_cons.mp hp with rfl | htl
    · rw [substExprAlong_cons]
      have hrep := (C p.2).notMem_allVars_definingExpr p.1
      refine notMem_allVars_substExprAlong_of_notMem (substSystemStep C p) tl _
        (AlgExpr.notMem_allVars_substVar_self_of_notMem hrep) fun q _ ↦ ?_
      rw [substSystemStep_apply]; exact AlgExpr.notMem_allVars_substVar_self_of_notMem hrep
    · rw [substExprAlong_cons]; exact ih (substSystemStep C hd) _ htl

/-- Eliminating syntactically affine defining constraints preserves affineness of `e`. -/
theorem isAffine_substExprAlong_of_isAffine (C : ι → AlgExpr K X) (M : List (X × ι))
    (hAff : ∀ p ∈ M, (C p.2).IsAffine) {e : AlgExpr K X} (he : e.IsAffine) :
    (substExprAlong C M e).IsAffine := by
  induction M generalizing C e with
  | nil => exact he
  | cons p tl ih =>
    have hrep := AlgExpr.isAffine_definingExpr (hAff p List.mem_cons_self) p.1
    rw [substExprAlong_cons]
    refine ih (substSystemStep C p) (fun q hq ↦ ?_) (AlgExpr.isAffine_substVar he hrep p.1)
    rw [substSystemStep_apply]
    exact AlgExpr.isAffine_substVar (hAff q (List.mem_cons_of_mem p hq)) hrep p.1

section ValidListPreservation

variable [DecidableEq K] {C : ι → AlgExpr K X} {X_sub : Finset X} {C_sub : Finset ι}
  {M : List (X × ι)}

/-- Along any valid aggregation list `M`, no eliminated variable `M[j].1` with `i ≤ j` participates
in `(C M[i].2).definingExpr M[i].1`. -/
theorem IsValidAggregationList.notMem_definingExpr_of_le
    (hM : IsValidAggregationList C X_sub C_sub M) {i j : ℕ}
    (hi : i < M.length) (hj : j < M.length) (hij : i ≤ j) :
    (M[j]'hj).1 ∉ ((C (M[i]'hi).2).definingExpr (M[i]'hi).1).allVars := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact (C (M[i]'hi).2).notMem_allVars_definingExpr (M[i]'hi).1
  · exact fun hmem ↦ hM.notMem_allVars_of_lt hi hj hlt
      (Finset.mem_of_mem_erase ((C (M[i]'hi).2).allVars_definingExpr_subset _ hmem))

/-- **Triangular tail-validity**: after substituting the head pair `p` of a valid aggregation list
`p :: tl`, the tail `tl` remains a valid aggregation list for `substSystemStep C p`. -/
theorem IsValidAggregationList.tail_substSystemStep {p : X × ι} {tl : List (X × ι)}
    (hM : IsValidAggregationList C X_sub C_sub (p :: tl)) :
    IsValidAggregationList (substSystemStep C p) X_sub C_sub tl := by
  have hnd_fst := hM.nodup_fst; rw [List.map_cons, List.nodup_cons] at hnd_fst
  have hnd_snd := hM.nodup_snd; rw [List.map_cons, List.nodup_cons] at hnd_snd
  have hq_not_rep : ∀ q ∈ tl, q.1 ≠ p.1 ∧ q.1 ∉ ((C p.2).definingExpr p.1).allVars := by
    intro q hq
    have hne : q.1 ≠ p.1 := fun heq ↦ hnd_fst.1 (heq ▸ List.mem_map_of_mem hq)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hnot := hM.notMem_allVars_of_lt (i := 0) (j := k + 1)
      (Nat.succ_pos _) (Nat.succ_lt_succ hk) (Nat.succ_pos k)
    exact ⟨hne, fun hmem ↦
      hnot (Finset.mem_of_mem_erase ((C p.2).allVars_definingExpr_subset p.1 hmem))⟩
  refine (isValidAggregationList_def _ _ _ _).mpr ⟨hnd_fst.2, hnd_snd.2, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨hne, hnot_rep⟩ := hq_not_rep q hq
    have hq_mem := List.mem_cons_of_mem p hq
    refine ⟨hM.fst_mem hq_mem, hM.snd_mem hq_mem, ?_⟩
    rw [substSystemStep_apply]
    exact (AlgExpr.mem_linearVars_substVar_of_notMem (hM.mem_linearVars hq_mem) hne hnot_rep).1
  · intro i j hi hj hij; rw [substSystemStep_apply]
    exact AlgExpr.notMem_allVars_substVar_of_notMem
      (hM.notMem_allVars_of_lt (i := i + 1) (j := j + 1)
        (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))
      (hq_not_rep (tl[j]'hj) (List.getElem_mem hj)).2

/-- **Exact evaluation preservation on zeros**: if `(C p.2).eval z = 0` for all `p ∈ M` along a
valid aggregation list `M`, then `(substExprAlong C M e).eval z = e.eval z`. -/
theorem eval_substExprAlong_eq_of_eval_eq_zero
    (hM : IsValidAggregationList C X_sub C_sub M) (e : AlgExpr K X) {z : X → K}
    (hz : ∀ p ∈ M, (C p.2).eval z = 0) : (substExprAlong C M e).eval z = e.eval z := by
  induction M generalizing C e with
  | nil => rfl
  | cons p tl ih =>
    have hp_eq := ((C p.2).eval_eq_zero_iff_eq_definingExpr
      (hM.mem_linearVars List.mem_cons_self) z).mp (hz p List.mem_cons_self)
    have hupd : Function.update z p.1 (((C p.2).definingExpr p.1).eval z) = z := by
      ext w; by_cases hw : w = p.1 <;> simp [hw, hp_eq]
    rw [substExprAlong_cons, ih hM.tail_substSystemStep]
    · rw [AlgExpr.eval_substVar, hupd]
    · intro q hq; rw [substSystemStep_apply, AlgExpr.eval_substVar, hupd]
      exact hz q (List.mem_cons_of_mem p hq)

/-- **Exact algebraic solution equivalence**: under `(C p.2).eval z = 0` for all `p ∈ M`,
`(substExprAlong C M e).eval z = 0` holds if and only if `e.eval z = 0` holds. -/
theorem eval_substExprAlong_eq_zero_iff
    (hM : IsValidAggregationList C X_sub C_sub M) (e : AlgExpr K X) (z : X → K) :
    ((∀ p ∈ M, (C p.2).eval z = 0) ∧ (substExprAlong C M e).eval z = 0) ↔
      ((∀ p ∈ M, (C p.2).eval z = 0) ∧ e.eval z = 0) :=
  and_congr_right fun hz ↦ by rw [eval_substExprAlong_eq_of_eval_eq_zero hM e hz]

end ValidListPreservation

end SequentialSubstitution

/-! ### 3. Structure-Preserving Aggregation Guarantees (LD1, D2, LD2, ECD2) and Examples -/

section StructurePreservation

section GeneralField

variable {K X ι : Type*} [Field K] [DecidableEq K] [DecidableEq X]
  {C : ι → AlgExpr K X} {X_sub : Finset X} {C_sub : Finset ι} {M : List (X × ι)}

private theorem allVars_definingExpr_eq_empty_of_fixedVar {e : AlgExpr K X} {x : X}
    (h : IsFixedVarConstraint e) (hx : x ∈ e.allVars) : (e.definingExpr x).allVars = ∅ := by
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp (isFixedVarConstraint_iff.mp h).1
  have hxz : x = z₀ := Finset.mem_singleton.mp (hz₀ ▸ hx)
  have herase : e.allVars.erase x = ∅ := by simp [hz₀, hxz]
  exact Finset.subset_empty.mp (herase ▸ e.allVars_definingExpr_subset x)

/-- Fixed-variable constraints in the tail remain fixed-variable after substituting the head. -/
theorem isFixedVarConstraint_substSystemStep {p : X × ι} {tl : List (X × ι)}
    (hM : IsValidAggregationList C X_sub C_sub (p :: tl))
    (hFix : ∀ r ∈ p :: tl, IsFixedVarConstraint (C r.2)) :
    ∀ q ∈ tl, IsFixedVarConstraint (substSystemStep C p q.2) := by
  intro q hq
  have hq_fix := hFix q (List.mem_cons_of_mem p hq)
  have hrep_empty := allVars_definingExpr_eq_empty_of_fixedVar (hFix p List.mem_cons_self)
    (hM.mem_allVars List.mem_cons_self)
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp (isFixedVarConstraint_iff.mp hq_fix).1
  have hqz : q.1 = z₀ :=
    Finset.mem_singleton.mp (hz₀ ▸ hM.mem_allVars (List.mem_cons_of_mem p hq))
  have hnd := hM.nodup_fst; rw [List.map_cons, List.nodup_cons] at hnd
  have hp_not_q : p.1 ∉ (C q.2).allVars := by
    rw [hz₀, Finset.mem_singleton]; exact hqz ▸ fun heq ↦ hnd.1 (heq ▸ List.mem_map_of_mem hq)
  have hall : (substSystemStep C p q.2).allVars = (C q.2).allVars := by
    rw [substSystemStep_apply, (C q.2).allVars_substVar_of_notMem hp_not_q]
  exact isFixedVarConstraint_iff_isAffine.mpr
    ⟨AlgExpr.isAffine_substVar hq_fix.isAffine
      (AlgExpr.isAffine_of_allVars_eq_empty hrep_empty) p.1,
      hall ▸ (isFixedVarConstraint_iff.mp hq_fix).1,
      ⟨q.1, hM.tail_substSystemStep.mem_linearVars hq⟩⟩

/-- **Fixed-variable (LD1) variable-set shrinkage**: fixed-variable elimination introduces no new
variables and removes all eliminated variables from `e.allVars`. -/
theorem allVars_substExprAlong_subset_sdiff_of_fixedVar
    (hM : IsValidAggregationList C X_sub C_sub M)
    (hFix : ∀ p ∈ M, IsFixedVarConstraint (C p.2)) (e : AlgExpr K X) :
    (substExprAlong C M e).allVars ⊆ e.allVars \ (M.map Prod.fst).toFinset := by
  induction M generalizing C e with
  | nil => simp
  | cons p tl ih =>
    have hrep_empty := allVars_definingExpr_eq_empty_of_fixedVar (hFix p List.mem_cons_self)
      (hM.mem_allVars List.mem_cons_self)
    have hstep_sub : (e.substVar p.1 ((C p.2).definingExpr p.1)).allVars ⊆ e.allVars.erase p.1 := by
      refine (e.allVars_substVar_subset p.1 _).trans ?_
      by_cases hp : p.1 ∈ e.allVars
      · simp [hp, hrep_empty]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp, Finset.erase_eq_of_notMem hp]
    rw [substExprAlong_cons]
    refine (ih hM.tail_substSystemStep (isFixedVarConstraint_substSystemStep hM hFix) _).trans ?_
    intro x hx; rw [Finset.mem_sdiff, List.mem_toFinset] at hx ⊢
    obtain ⟨hx_ne, hx_mem⟩ := Finset.mem_erase.mp (hstep_sub hx.1)
    exact ⟨hx_mem, by simp [hx_ne, hx.2]⟩

/-- **Fixed-variable (LD1) incidence non-increase**. -/
theorem card_allVars_substExprAlong_le_of_fixedVar (hM : IsValidAggregationList C X_sub C_sub M)
    (hFix : ∀ p ∈ M, IsFixedVarConstraint (C p.2)) (e : AlgExpr K X) :
    (substExprAlong C M e).allVars.card ≤ e.allVars.card :=
  Finset.card_le_card
    ((allVars_substExprAlong_subset_sdiff_of_fixedVar hM hFix e).trans Finset.sdiff_subset)

/-- **Fixed-variable (LD1) strict incidence decrease** whenever some `p ∈ M` participates in `e`. -/
theorem card_allVars_substExprAlong_lt_of_fixedVar (hM : IsValidAggregationList C X_sub C_sub M)
    (hFix : ∀ p ∈ M, IsFixedVarConstraint (C p.2)) {e : AlgExpr K X}
    (hex : ∃ p ∈ M, p.1 ∈ e.allVars) : (substExprAlong C M e).allVars.card < e.allVars.card := by
  obtain ⟨p, hpM, hpe⟩ := hex
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨(allVars_substExprAlong_subset_sdiff_of_fixedVar hM hFix e).trans Finset.sdiff_subset,
      fun heq ↦ notMem_allVars_substExprAlong_of_mem C M e hpM (heq ▸ hpe)⟩)

/-- **Fixed-variable (LD1) linearity preservation**. -/
theorem isAffine_substExprAlong_of_fixedVar (_hM : IsValidAggregationList C X_sub C_sub M)
    (hFix : ∀ p ∈ M, IsFixedVarConstraint (C p.2)) {e : AlgExpr K X} (he : e.IsAffine) :
    (substExprAlong C M e).IsAffine :=
  isAffine_substExprAlong_of_isAffine C M (fun p hp ↦ (hFix p hp).isAffine) he

/-- **Degree-2 (D2) multi-step incidence preservation**: eliminating any valid aggregation list of
degree-at-most-2 constraints never increases `e.allVars.card`. -/
theorem card_allVars_substExprAlong_le_of_degree2 (hM : IsValidAggregationList C X_sub C_sub M)
    (hDeg2 : ∀ p ∈ M, IsDegree2Constraint (C p.2)) (e : AlgExpr K X) :
    (substExprAlong C M e).allVars.card ≤ e.allVars.card := by
  induction M generalizing C e with
  | nil => exact le_rfl
  | cons p tl ih =>
    have hp_card := isDegree2Constraint_iff.mp (hDeg2 p List.mem_cons_self)
    have hrep_card : ((C p.2).definingExpr p.1).allVars.card ≤ 1 := by
      have := Finset.card_le_card ((C p.2).allVars_definingExpr_subset p.1)
      have := Finset.card_erase_of_mem (hM.mem_allVars List.mem_cons_self)
      omega
    have hDeg2_tl : ∀ q ∈ tl, IsDegree2Constraint (substSystemStep C p q.2) := fun q hq ↦ by
      rw [isDegree2Constraint_iff, substSystemStep_apply]
      exact (AlgExpr.card_allVars_substVar_le hrep_card (C q.2) p.1).trans
        (isDegree2Constraint_iff.mp (hDeg2 q (List.mem_cons_of_mem p hq)))
    rw [substExprAlong_cons]
    exact (ih hM.tail_substSystemStep hDeg2_tl _).trans
      (AlgExpr.card_allVars_substVar_le hrep_card e p.1)

/-- **Linear degree-2 (LD2) multi-step incidence preservation**. -/
theorem card_allVars_substExprAlong_le_of_linearDegree2
    (hM : IsValidAggregationList C X_sub C_sub M)
    (hLD2 : ∀ p ∈ M, IsLinearDegree2Constraint (C p.2)) (e : AlgExpr K X) :
    (substExprAlong C M e).allVars.card ≤ e.allVars.card :=
  card_allVars_substExprAlong_le_of_degree2 hM (fun p hp ↦ (hLD2 p hp).isDegree2Constraint) e

/-- **Linear degree-2 (LD2) multi-step linearity preservation**. -/
theorem isAffine_substExprAlong_of_linearDegree2 (_hM : IsValidAggregationList C X_sub C_sub M)
    (hLD2 : ∀ p ∈ M, IsLinearDegree2Constraint (C p.2)) {e : AlgExpr K X} (he : e.IsAffine) :
    (substExprAlong C M e).IsAffine :=
  isAffine_substExprAlong_of_isAffine C M (fun p hp ↦ (hLD2 p hp).isAffine) he

end GeneralField

section PaperExamplesAndECD2

/-- Defining constraint `y - (x^2 + 2)` on `Fin 3` (`x = 0`, `y = 1`, `w = 2`). -/
def d2DefiningExample : AlgExpr ℝ (Fin 3) := .sub (.var 1) (.add (.pow (.var 0) 2) (.const 2))

/-- Target affine constraint `w - (x + y)` on `Fin 3` (`x = 0`, `y = 1`, `w = 2`). -/
def d2TargetExample : AlgExpr ℝ (Fin 3) := .sub (.var 2) (.add (.var 0) (.var 1))

/-- Result of substituting `y ← x^2 + 2` from `d2DefiningExample` into `d2TargetExample`. -/
noncomputable def d2SubstitutedExample : AlgExpr ℝ (Fin 3) :=
  d2TargetExample.substVar 1 (d2DefiningExample.definingExpr 1)

/-- Degree-2 aggregation of `y - (x^2 + 2) = 0` into `w - (x + y) = 0` reduces `allVars.card` from
`3` to `2` (`w - (x^2 + x + 2) = 0`) while introducing nonlinearity into an affine constraint. -/
theorem d2Example_card_reduction_and_nonlinearity :
    IsDegree2Constraint d2DefiningExample ∧ d2TargetExample.allVars.card = 3 ∧
      d2SubstitutedExample.allVars.card = 2 ∧ d2TargetExample.IsAffine ∧
      ¬ d2SubstitutedExample.IsAffine ∧
      ∀ z : Fin 3 → ℝ, d2SubstitutedExample.eval z = z 2 - ((z 0) ^ 2 + z 0 + 2) := by
  have hall_def : d2DefiningExample.allVars = ({0, 1} : Finset (Fin 3)) := by
    ext v; fin_cases v <;> simp [d2DefiningExample]
  have hall_tgt : d2TargetExample.allVars = ({0, 1, 2} : Finset (Fin 3)) := by
    ext v; fin_cases v <;> simp [d2TargetExample]
  have hall_sub : d2SubstitutedExample.allVars = ({0, 2} : Finset (Fin 3)) := by
    ext v; fin_cases v <;>
      simp [d2SubstitutedExample, d2TargetExample, d2DefiningExample, AlgExpr.definingExpr_def]
  refine ⟨isDegree2Constraint_iff.mpr (by rw [hall_def]; decide), by rw [hall_tgt]; decide,
    by rw [hall_sub]; decide, AlgExpr.isAffine_iff.mpr (by simp [d2TargetExample]), ?_, fun z ↦ ?_⟩
  · rw [AlgExpr.isAffine_iff]; intro hnl
    have h0 : (0 : Fin 3) ∈ d2SubstitutedExample.nonlinVars := by
      simp [d2SubstitutedExample, d2TargetExample, d2DefiningExample, AlgExpr.definingExpr_def,
        AlgExpr.nonlinVars_mul, AlgExpr.nonlinVars_pow]
    exact Finset.notMem_empty _ (hnl ▸ h0)
  · simp [d2SubstitutedExample, d2TargetExample, d2DefiningExample, AlgExpr.eval_definingExpr,
      AlgExpr.linCoeff_pow]
    ring

/-- Defining constraint `y - (100x + 1)` on `Fin 3` (`x = 0`, `y = 1`, `w = 2`). -/
def ld2DefiningExample : AlgExpr ℝ (Fin 3) :=
  .sub (.var 1) (.add (.mul (.const 100) (.var 0)) (.const 1))

/-- Target linear constraint `w - 2y` on `Fin 3` (`x = 0`, `y = 1`, `w = 2`). -/
def ld2TargetExample : AlgExpr ℝ (Fin 3) := .sub (.var 2) (.mul (.const 2) (.var 1))

/-- Result of substituting `y ← 100x + 1` from `ld2DefiningExample` into `ld2TargetExample`. -/
noncomputable def ld2SubstitutedExample : AlgExpr ℝ (Fin 3) :=
  ld2TargetExample.substVar 1 (ld2DefiningExample.definingExpr 1)

/-- Linear degree-2 aggregation of `y - (100x + 1) = 0` into `w - 2y = 0` preserves linearity while
changing linear coefficients from `[1, -2]` to `[1, -200]` (`w - (200x + 2) = 0`). -/
theorem ld2Example_coeff_scaling :
    IsLinearDegree2Constraint ld2DefiningExample ∧ ld2TargetExample.IsAffine ∧
      ld2SubstitutedExample.IsAffine ∧ ld2TargetExample.linCoeff 2 = 1 ∧
      ld2TargetExample.linCoeff 1 = -2 ∧ ld2SubstitutedExample.linCoeff 2 = 1 ∧
      ld2SubstitutedExample.linCoeff 0 = -200 ∧
      ∀ z : Fin 3 → ℝ, ld2SubstitutedExample.eval z = z 2 - (200 * z 0 + 2) := by
  have hdef_aff : ld2DefiningExample.IsAffine :=
    (AlgExpr.isAffine_sub _ _).mpr ⟨AlgExpr.isAffine_var _,
      (AlgExpr.isAffine_add _ _).mpr ⟨AlgExpr.isAffine_const_mul _ (AlgExpr.isAffine_var _),
        AlgExpr.isAffine_const _⟩⟩
  have hall : ld2DefiningExample.allVars = ({0, 1} : Finset (Fin 3)) := by
    ext v; fin_cases v <;> simp [ld2DefiningExample]
  have htgt_aff : ld2TargetExample.IsAffine := (AlgExpr.isAffine_sub _ _).mpr
    ⟨AlgExpr.isAffine_var _, AlgExpr.isAffine_const_mul _ (AlgExpr.isAffine_var _)⟩
  refine ⟨isLinearDegree2Constraint_iff.mpr ⟨hdef_aff, by rw [hall]; decide⟩, htgt_aff,
    AlgExpr.isAffine_substVar htgt_aff (AlgExpr.isAffine_definingExpr hdef_aff 1) 1,
    by norm_num [ld2TargetExample, AlgExpr.linCoeff_mul],
    by norm_num [ld2TargetExample, AlgExpr.linCoeff_mul],
    by norm_num [ld2SubstitutedExample, ld2TargetExample, ld2DefiningExample,
      AlgExpr.definingExpr_def, AlgExpr.linCoeff_mul],
    by norm_num [ld2SubstitutedExample, ld2TargetExample, ld2DefiningExample,
      AlgExpr.definingExpr_def, AlgExpr.linCoeff_mul], fun z ↦ ?_⟩
  simp [ld2SubstitutedExample, ld2TargetExample, ld2DefiningExample, AlgExpr.eval_definingExpr,
    AlgExpr.linCoeff_mul]; ring

section ECD2

variable {X ι : Type*} [DecidableEq X]

/-- **ECD2 multi-step incidence preservation**. -/
theorem card_allVars_substExprAlong_le_of_equalCoeff
    {C : ι → AlgExpr ℝ X} {X_sub : Finset X} {C_sub : Finset ι} {M : List (X × ι)}
    (hM : IsValidAggregationList C X_sub C_sub M)
    (hEC : ∀ p ∈ M, IsEqualCoeffConstraint (C p.2)) (e : AlgExpr ℝ X) :
    (substExprAlong C M e).allVars.card ≤ e.allVars.card :=
  card_allVars_substExprAlong_le_of_linearDegree2 hM
    (fun p hp ↦ (hEC p hp).isLinearDegree2Constraint) e

/-- **ECD2 multi-step linearity preservation**. -/
theorem isAffine_substExprAlong_of_equalCoeff {C : ι → AlgExpr ℝ X} {M : List (X × ι)}
    (hEC : ∀ p ∈ M, IsEqualCoeffConstraint (C p.2)) {e : AlgExpr ℝ X} (he : e.IsAffine) :
    (substExprAlong C M e).IsAffine :=
  isAffine_substExprAlong_of_isAffine C M (fun p hp ↦ (hEC p hp).isAffine) he

private theorem allVars_eq_pair_of_degree2 {cExpr : AlgExpr ℝ X} {x y : X}
    (hDeg2 : IsDegree2Constraint cExpr) (hy_c : y ∈ cExpr.allVars)
    (hx_c : x ∈ cExpr.allVars.erase y) : cExpr.allVars = {x, y} := by
  obtain ⟨hxy, hx_mem⟩ := Finset.mem_erase.mp hx_c
  have hsub : ({x, y} : Finset X) ⊆ cExpr.allVars := fun w hw ↦
    (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hx_mem) (fun h ↦ Finset.mem_singleton.mp h ▸ hy_c)
  exact (Finset.eq_of_subset_of_card_le hsub
    (by have := isDegree2Constraint_iff.mp hDeg2; have := Finset.card_pair hxy; omega)).symm

/-- If `e` already contains both variables `x` and `y` of a degree-2 constraint `cExpr`,
substituting `cExpr.definingExpr y` for `y` strictly decreases `e.allVars.card` by at least `1`. -/
theorem card_allVars_substVar_add_one_le_of_degree2 {cExpr e : AlgExpr ℝ X} {x y : X}
    (hDeg2 : IsDegree2Constraint cExpr) (hy_c : y ∈ cExpr.allVars)
    (hx_c : x ∈ cExpr.allVars.erase y) (hx_e : x ∈ e.allVars) (hy_e : y ∈ e.allVars) :
    (e.substVar y (cExpr.definingExpr y)).allVars.card + 1 ≤ e.allVars.card := by
  have hc_eq := allVars_eq_pair_of_degree2 hDeg2 hy_c hx_c
  refine AlgExpr.card_allVars_substVar_add_one_le hy_e fun w hw ↦ ?_
  have hw_er := cExpr.allVars_definingExpr_subset y hw
  rw [hc_eq, Finset.mem_erase] at hw_er
  rcases Finset.mem_insert.mp hw_er.2 with rfl | hwy
  · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx_c).1, hx_e⟩
  · exact absurd (Finset.mem_singleton.mp hwy) hw_er.1

section ECD2Jacobian

variable [Finite X]

/-- Under an equal-coefficient constraint `cExpr` solved for `y ∈ cExpr.linearVars`, the partial
derivative of `cExpr.definingExpr y` with respect to `x ∈ cExpr.allVars.erase y` has unit
magnitude everywhere. -/
theorem abs_fderiv_definingExpr_eq_one_of_equalCoeff
    {cExpr : AlgExpr ℝ X} {x y : X} (hEC : IsEqualCoeffConstraint cExpr)
    (hy : y ∈ cExpr.linearVars) (hx : x ∈ cExpr.allVars.erase y) (z : X → ℝ) :
    |fderiv ℝ (fun w : X → ℝ ↦ (cExpr.definingExpr y).eval w) z (Pi.single x 1)| = 1 := by
  have hy_ne := cExpr.linCoeff_ne_zero_of_mem_linearVars hy
  have hx_not_nl : x ∉ (cExpr.definingExpr y).nonlinVars := by
    rw [AlgExpr.isAffine_iff.mp (AlgExpr.isAffine_definingExpr hEC.isAffine y)]
    exact Finset.notMem_empty x
  have hc_not_nl : x ∉ cExpr.nonlinVars := by
    rw [AlgExpr.isAffine_iff.mp hEC.isAffine]; exact Finset.notMem_empty x
  have habs_eq := (isEqualCoeffConstraint_iff.mp hEC).2.2 x (Finset.mem_erase.mp hx).2 y
    (cExpr.linearVars_subset_allVars hy)
  rw [(cExpr.definingExpr y).fderiv_eval_single_of_notMem_nonlinVars hx_not_nl z,
    AlgExpr.linCoeff_definingExpr_of_ne hc_not_nl (Finset.mem_erase.mp hx).1,
    abs_mul, abs_neg, abs_inv, habs_eq, inv_mul_cancel₀ (abs_ne_zero.mpr hy_ne)]

/-- When `cExpr` is affine with `cExpr.linCoeff x = -cExpr.linCoeff y`, the partial derivative of
`cExpr.definingExpr y` with respect to `x` equals `1` everywhere. -/
theorem fderiv_definingExpr_eq_one_of_neg_linCoeff
    {cExpr : AlgExpr ℝ X} {x y : X} (hAff : cExpr.IsAffine) (hy : y ∈ cExpr.linearVars)
    (hxy : x ≠ y) (hneg : cExpr.linCoeff x = -cExpr.linCoeff y) (z : X → ℝ) :
    fderiv ℝ (fun w : X → ℝ ↦ (cExpr.definingExpr y).eval w) z (Pi.single x 1) = 1 := by
  have hx_not_nl : x ∉ (cExpr.definingExpr y).nonlinVars := by
    rw [AlgExpr.isAffine_iff.mp (AlgExpr.isAffine_definingExpr hAff y)]; exact Finset.notMem_empty x
  have hc_not_nl : x ∉ cExpr.nonlinVars := by
    rw [AlgExpr.isAffine_iff.mp hAff]; exact Finset.notMem_empty x
  rw [(cExpr.definingExpr y).fderiv_eval_single_of_notMem_nonlinVars hx_not_nl z,
    AlgExpr.linCoeff_definingExpr_of_ne hc_not_nl hxy, hneg, neg_mul_neg,
    inv_mul_cancel₀ (cExpr.linCoeff_ne_zero_of_mem_linearVars hy)]

/-- **ECD2 Jacobian magnitude preservation**: substituting `cExpr.definingExpr y` into `e` with
`x ∉ e.allVars` preserves the Jacobian entry magnitude (`|∂e_new/∂x| = |∂e/∂y|`). -/
theorem abs_fderiv_substVar_eq_of_equalCoeff {cExpr : AlgExpr ℝ X}
    (e : AlgExpr ℝ X) {x y : X} (hEC : IsEqualCoeffConstraint cExpr) (hy : y ∈ cExpr.linearVars)
    (hx_c : x ∈ cExpr.allVars.erase y) (hx_e : x ∉ e.allVars) (z : X → ℝ) :
    |fderiv ℝ (fun w : X → ℝ ↦ (e.substVar y (cExpr.definingExpr y)).eval w) z (Pi.single x 1)| =
      |fderiv ℝ (fun u : X → ℝ ↦ e.eval u)
        (Function.update z y ((cExpr.definingExpr y).eval z)) (Pi.single y 1)| := by
  rw [AlgExpr.fderiv_eval_substVar_single_of_notMem_allVars e (cExpr.definingExpr y)
      (Finset.mem_erase.mp hx_c).1 hx_e z,
    abs_mul, abs_fderiv_definingExpr_eq_one_of_equalCoeff hEC hy hx_c z, mul_one]

/-- **ECD2 exact Jacobian entry preservation**: for `cExpr.linCoeff x = -cExpr.linCoeff y`,
substituting `cExpr.definingExpr y` into `e` with `x ∉ e.allVars` preserves the signed Jacobian
entry (`∂e_new/∂x = ∂e/∂y`). -/
theorem fderiv_substVar_eq_of_neg_linCoeff {cExpr : AlgExpr ℝ X}
    (e : AlgExpr ℝ X) {x y : X} (hAff : cExpr.IsAffine) (hy : y ∈ cExpr.linearVars) (hxy : x ≠ y)
    (hneg : cExpr.linCoeff x = -cExpr.linCoeff y) (hx_e : x ∉ e.allVars) (z : X → ℝ) :
    fderiv ℝ (fun w : X → ℝ ↦ (e.substVar y (cExpr.definingExpr y)).eval w) z (Pi.single x 1) =
      fderiv ℝ (fun u : X → ℝ ↦ e.eval u)
        (Function.update z y ((cExpr.definingExpr y).eval z)) (Pi.single y 1) := by
  rw [AlgExpr.fderiv_eval_substVar_single_of_notMem_allVars e (cExpr.definingExpr y) hxy hx_e z,
    fderiv_definingExpr_eq_one_of_neg_linCoeff hAff hy hxy hneg z, mul_one]

/-- Under any degree-2 constraint on `{x, y}`, substituting `cExpr.definingExpr y` into `e` leaves
all partial derivatives with respect to `w ∉ ({x, y} : Finset X)` unchanged. -/
theorem fderiv_substVar_eq_of_notMem_pair_of_degree2 {cExpr : AlgExpr ℝ X} (e : AlgExpr ℝ X)
    {x y w : X} (hDeg2 : IsDegree2Constraint cExpr) (hy_c : y ∈ cExpr.allVars)
    (hx_c : x ∈ cExpr.allVars.erase y) (hw : w ∉ ({x, y} : Finset X)) (z : X → ℝ) :
    fderiv ℝ (fun u : X → ℝ ↦ (e.substVar y (cExpr.definingExpr y)).eval u) z (Pi.single w 1) =
      fderiv ℝ (fun u : X → ℝ ↦ e.eval u)
        (Function.update z y ((cExpr.definingExpr y).eval z)) (Pi.single w 1) := by
  have hc_eq := allVars_eq_pair_of_degree2 hDeg2 hy_c hx_c
  exact AlgExpr.fderiv_eval_substVar_single_of_notMem_rep e (cExpr.definingExpr y)
    (fun h ↦ hw (by simp [h]))
    (fun hmem ↦ hw (hc_eq ▸ Finset.mem_of_mem_erase (cExpr.allVars_definingExpr_subset y hmem))) z

end ECD2Jacobian

end ECD2

end PaperExamplesAndECD2

end StructurePreservation

/-! ### 4. End-to-End Synthesis: Algebraic NLPs, Semilinear Forward Substitution, and Optimality -/

section EndToEndSynthesis

section IndexSplitting

variable {n mG : ℕ}

/-- Set of retained (independent) variable indices outside `M`. -/
def remVarSet (M : List (Fin n × Fin mG)) : Finset (Fin n) :=
  Finset.univ \ (M.map Prod.fst).toFinset

theorem remVarSet_def (M : List (Fin n × Fin mG)) :
    remVarSet M = Finset.univ \ (M.map Prod.fst).toFinset := by rfl

/-- Set of retained equality-constraint indices outside `M`. -/
def remConSet (M : List (Fin n × Fin mG)) : Finset (Fin mG) :=
  Finset.univ \ (M.map Prod.snd).toFinset

theorem remConSet_def (M : List (Fin n × Fin mG)) :
    remConSet M = Finset.univ \ (M.map Prod.snd).toFinset := by rfl

theorem remVarSet_card_add_length {M : List (Fin n × Fin mG)} (hnd : (M.map Prod.fst).Nodup) :
    (remVarSet M).card + M.length = n := by
  have helim : (M.map Prod.fst).toFinset.card = M.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [remVarSet_def, ← helim, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_fin]

theorem remConSet_card_add_length {M : List (Fin n × Fin mG)} (hnd : (M.map Prod.snd).Nodup) :
    (remConSet M).card + M.length = mG := by
  have helim : (M.map Prod.snd).toFinset.card = M.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [remConSet_def, ← helim, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_fin]

private noncomputable def splitMapEquiv {α : Type*} {N : ℕ} (f : α → Fin N) {M : List α}
    (hnd : (M.map f).Nodup) : Fin (Finset.univ \ (M.map f).toFinset).card ⊕ Fin M.length ≃ Fin N :=
  Equiv.ofBijective
    (Sum.elim (fun i ↦ (Finset.univ \ (M.map f).toFinset).orderEmbOfFin rfl i)
      (fun j ↦ f (M[j.1]'j.2)))
    ⟨by
      have hdisj : ∀ (i : Fin (Finset.univ \ (M.map f).toFinset).card) (j : Fin M.length),
          (Finset.univ \ (M.map f).toFinset).orderEmbOfFin rfl i ≠ f (M[j.1]'j.2) :=
        fun i j heq ↦ by
          have hmem := Finset.orderEmbOfFin_mem (Finset.univ \ (M.map f).toFinset) rfl i
          rw [Finset.mem_sdiff, List.mem_toFinset] at hmem
          exact hmem.2 (heq ▸ List.mem_map_of_mem (List.getElem_mem j.2))
      rintro (i₁ | j₁) (i₂ | j₂) heq
      · exact congrArg Sum.inl
          (((Finset.univ \ (M.map f).toFinset).orderEmbOfFin rfl).injective heq)
      · exact absurd heq (hdisj i₁ j₂)
      · exact absurd heq.symm (hdisj i₂ j₁)
      · have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hj_eq : (⟨j₁.1, by simp⟩ : Fin (M.map f).length) = ⟨j₂.1, by simp⟩ :=
          hinj (by simpa using heq)
        exact congrArg Sum.inr (Fin.ext (Fin.mk.inj hj_eq)),
     fun k ↦ by
      by_cases hk : k ∈ (M.map f).toFinset
      · obtain ⟨p, hpM, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpM
        exact ⟨Sum.inr ⟨j, hj⟩, rfl⟩
      · have hmem : k ∈ Finset.univ \ (M.map f).toFinset :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
        refine ⟨Sum.inl (((Finset.univ \ (M.map f).toFinset).orderIsoOfFin rfl).symm ⟨k, hmem⟩),
          ?_⟩
        simp only [Sum.elim_inl, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]⟩

variable {M : List (Fin n × Fin mG)}

/-- Canonical index bijection partitioning `Fin n` into retained and eliminated variables. -/
noncomputable def varSplitEquiv (hnd : (M.map Prod.fst).Nodup) :
    Fin (remVarSet M).card ⊕ Fin M.length ≃ Fin n := splitMapEquiv Prod.fst hnd
@[simp] theorem varSplitEquiv_inl (hnd : (M.map Prod.fst).Nodup) (i : Fin (remVarSet M).card) :
    varSplitEquiv hnd (Sum.inl i) = (remVarSet M).orderEmbOfFin rfl i := by rfl
@[simp] theorem varSplitEquiv_inr (hnd : (M.map Prod.fst).Nodup) (j : Fin M.length) :
    varSplitEquiv hnd (Sum.inr j) = (M[j.1]'j.2).1 := by rfl

/-- Canonical index bijection partitioning `Fin mG` into retained and eliminated equalities. -/
noncomputable def conSplitEquiv (hnd : (M.map Prod.snd).Nodup) :
    Fin (remConSet M).card ⊕ Fin M.length ≃ Fin mG := splitMapEquiv Prod.snd hnd
@[simp] theorem conSplitEquiv_inl (hnd : (M.map Prod.snd).Nodup) (i : Fin (remConSet M).card) :
    conSplitEquiv hnd (Sum.inl i) = (remConSet M).orderEmbOfFin rfl i := by rfl
@[simp] theorem conSplitEquiv_inr (hnd : (M.map Prod.snd).Nodup) (j : Fin M.length) :
    conSplitEquiv hnd (Sum.inr j) = (M[j.1]'j.2).2 := by rfl

/-- Coordinate assembly combining `u : Fin (remVarSet M).card → ℝ` and `v : Fin M.length → ℝ`. -/
noncomputable def mergeUV (hnd : (M.map Prod.fst).Nodup)
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) : Fin n → ℝ :=
  fun k ↦ Sum.elim u v ((varSplitEquiv hnd).symm k)
theorem mergeUV_def (hnd : (M.map Prod.fst).Nodup)
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    mergeUV hnd u v = fun k ↦ Sum.elim u v ((varSplitEquiv hnd).symm k) := by rfl

/-- Projection extracting the retained-variable vector `u` from `z : Fin n → ℝ`. -/
noncomputable def extractU (M : List (Fin n × Fin mG)) (z : Fin n → ℝ) :
    Fin (remVarSet M).card → ℝ := fun i ↦ z ((remVarSet M).orderEmbOfFin rfl i)
theorem extractU_def (M : List (Fin n × Fin mG)) (z : Fin n → ℝ) :
    extractU M z = fun i ↦ z ((remVarSet M).orderEmbOfFin rfl i) := by rfl

/-- Projection extracting the eliminated-variable vector `v` in `M`-order from `z : Fin n → ℝ`. -/
def extractV (M : List (Fin n × Fin mG)) (z : Fin n → ℝ) : Fin M.length → ℝ :=
  fun j ↦ z (M[j.1]'j.2).1
theorem extractV_def (M : List (Fin n × Fin mG)) (z : Fin n → ℝ) :
    extractV M z = fun j ↦ z (M[j.1]'j.2).1 := by rfl

@[simp] theorem mergeUV_apply_rem (hnd : (M.map Prod.fst).Nodup)
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) (i : Fin (remVarSet M).card) :
    mergeUV hnd u v ((remVarSet M).orderEmbOfFin rfl i) = u i := by
  have hsymm := (varSplitEquiv hnd).symm_apply_eq.mpr (varSplitEquiv_inl hnd i).symm
  rw [mergeUV_def]; dsimp only; rw [hsymm]; rfl
@[simp] theorem mergeUV_apply_elim (hnd : (M.map Prod.fst).Nodup)
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) (j : Fin M.length) :
    mergeUV hnd u v (M[j.1]'j.2).1 = v j := by
  have hsymm := (varSplitEquiv hnd).symm_apply_eq.mpr (varSplitEquiv_inr hnd j).symm
  rw [mergeUV_def]; dsimp only; rw [hsymm]; rfl
@[simp] theorem extractU_mergeUV (hnd : (M.map Prod.fst).Nodup)
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    extractU M (mergeUV hnd u v) = u := funext fun i ↦ mergeUV_apply_rem hnd u v i
@[simp] theorem extractV_mergeUV (hnd : (M.map Prod.fst).Nodup)
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    extractV M (mergeUV hnd u v) = v := funext fun j ↦ mergeUV_apply_elim hnd u v j

@[simp] theorem mergeUV_extract (hnd : (M.map Prod.fst).Nodup) (z : Fin n → ℝ) :
    mergeUV hnd (extractU M z) (extractV M z) = z := by
  ext k; obtain ⟨s, rfl⟩ := (varSplitEquiv hnd).surjective k
  rcases s with i | j <;> simp [extractU_def, extractV_def]

theorem mergeUV_update_v (hnd : (M.map Prod.fst).Nodup)
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) (j : Fin M.length) (val : ℝ) :
    mergeUV hnd u (Function.update v j val) =
      Function.update (mergeUV hnd u v) (M[j.1]'j.2).1 val := by
  ext k; obtain ⟨s, rfl⟩ := (varSplitEquiv hnd).surjective k
  rcases s with i | j'
  · have hne : varSplitEquiv hnd (Sum.inl i) ≠ varSplitEquiv hnd (Sum.inr j) :=
      (varSplitEquiv hnd).injective.ne Sum.inl_ne_inr
    rw [varSplitEquiv_inl, varSplitEquiv_inr] at hne
    rw [varSplitEquiv_inl, Function.update_of_ne hne, mergeUV_apply_rem, mergeUV_apply_rem]
  · by_cases hjj : j' = j
    · subst hjj
      rw [varSplitEquiv_inr, mergeUV_apply_elim, Function.update_self, Function.update_self]
    · have hne : varSplitEquiv hnd (Sum.inr j') ≠ varSplitEquiv hnd (Sum.inr j) :=
        (varSplitEquiv hnd).injective.ne (Sum.inr_injective.ne hjj)
      rw [varSplitEquiv_inr, varSplitEquiv_inr] at hne
      rw [varSplitEquiv_inr, mergeUV_apply_elim, Function.update_of_ne hjj,
        Function.update_of_ne hne, mergeUV_apply_elim]

/-- Smoothness (`C^∞`) of the coordinate assembly map `(u, v) ↦ mergeUV hnd u v`. -/
theorem contDiff_mergeUV (hnd : (M.map Prod.fst).Nodup) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin (remVarSet M).card → ℝ) × (Fin M.length → ℝ) ↦ mergeUV hnd p.1 p.2) := by
  refine contDiff_pi.mpr fun k ↦ ?_; simp only [mergeUV_def]
  rcases (varSplitEquiv hnd).symm k with i | j
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).contDiff.comp contDiff_fst
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).contDiff.comp contDiff_snd

theorem continuous_mergeUV (hnd : (M.map Prod.fst).Nodup) :
    Continuous
      (fun p : (Fin (remVarSet M).card → ℝ) × (Fin M.length → ℝ) ↦ mergeUV hnd p.1 p.2) :=
  (contDiff_mergeUV hnd).continuous

theorem continuous_extractUV (M : List (Fin n × Fin mG)) :
    Continuous (fun z : Fin n → ℝ ↦ (extractU M z, extractV M z)) :=
  (continuous_pi fun _ ↦ continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)

/-- Semilinear defining function `g^{\mathrm{def}}(u, v)` induced by `C` and `M`. -/
noncomputable def algAggGDef (C : Fin mG → AlgExpr ℝ (Fin n))
    (hM : IsValidAggregationList C Finset.univ Finset.univ M)
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) : Fin M.length → ℝ :=
  fun i ↦ ((C (M[i.1]'i.2).2).definingExpr (M[i.1]'i.2).1).eval (mergeUV hM.nodup_fst u v)

theorem algAggGDef_def (C : Fin mG → AlgExpr ℝ (Fin n))
    (hM : IsValidAggregationList C Finset.univ Finset.univ M)
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    algAggGDef C hM u v = fun i ↦
      ((C (M[i.1]'i.2).2).definingExpr (M[i.1]'i.2).1).eval (mergeUV hM.nodup_fst u v) := by rfl

@[simp, grind =] theorem algAggGDef_apply (C : Fin mG → AlgExpr ℝ (Fin n))
    (hM : IsValidAggregationList C Finset.univ Finset.univ M)
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) (i : Fin M.length) :
    algAggGDef C hM u v i =
      ((C (M[i.1]'i.2).2).definingExpr (M[i.1]'i.2).1).eval (mergeUV hM.nodup_fst u v) := by rfl

/-- **Smoothness (`C^∞`) of `algAggGDef`**. -/
theorem contDiff_algAggGDef (C : Fin mG → AlgExpr ℝ (Fin n))
    (hM : IsValidAggregationList C Finset.univ Finset.univ M) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : (Fin (remVarSet M).card → ℝ) × (Fin M.length → ℝ) ↦ algAggGDef C hM p.1 p.2) :=
  contDiff_pi.mpr fun i ↦
    (((C (M[i.1]'i.2).2).definingExpr (M[i.1]'i.2).1).contDiff_eval).comp
      (contDiff_mergeUV hM.nodup_fst)

theorem differentiable_algAggGDef (C : Fin mG → AlgExpr ℝ (Fin n))
    (hM : IsValidAggregationList C Finset.univ Finset.univ M)
    (u : Fin (remVarSet M).card → ℝ) (i : Fin M.length) :
    Differentiable ℝ (fun v : Fin M.length → ℝ ↦ algAggGDef C hM u v i) :=
  (((contDiff_pi.mp (contDiff_algAggGDef C hM)) i).comp
    (contDiff_const.prodMk contDiff_id)).differentiable (by decide)

/-- **Strict lower triangularity of `(varConstraintJacobian (algAggGDef C hM u) v)ᵀ`**. -/
theorem algAggGDef_strictLowerTriangular (C : Fin mG → AlgExpr ℝ (Fin n))
    (hM : IsValidAggregationList C Finset.univ Finset.univ M)
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ)
    (i j : Fin M.length) (hij : i ≤ j) :
    (varConstraintJacobian (algAggGDef C hM u) v)ᵀ i j = 0 := by
  rw [varConstraintJacobian_transpose_apply]
  have hnot := hM.notMem_definingExpr_of_le i.2 j.2 hij
  have hline : HasDerivAt (fun t : ℝ ↦ v + t • Pi.single j (1 : ℝ)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add v
  have hcomp := ((differentiable_algAggGDef C hM u i v).hasFDerivAt).comp_hasDerivAt_of_eq
    (0 : ℝ) hline (by simp)
  have hconst_eq : ((fun w : Fin M.length → ℝ ↦ algAggGDef C hM u w i) ∘
      fun t : ℝ ↦ v + t • Pi.single j (1 : ℝ)) = fun _ : ℝ ↦ algAggGDef C hM u v i := by
    ext t
    have hupd_v : v + t • Pi.single j (1 : ℝ) = Function.update v j (v j + t) := by
      ext l; by_cases hlj : l = j <;> simp [hlj]
    simp only [Function.comp_apply, hupd_v, algAggGDef_apply, mergeUV_update_v,
      AlgExpr.eval_update_of_notMem_allVars hnot]
  rw [hconst_eq] at hcomp; exact hcomp.unique (hasDerivAt_const 0 (algAggGDef C hM u v i))

end IndexSplitting

/-- Nonlinear optimization problem specified syntactically via algebraic expression trees. -/
@[ext]
structure AlgExprNLP (n mG mH : ℕ) where
  /-- Algebraic expression for the objective function `f(z)`. -/
  obj : AlgExpr ℝ (Fin n)
  /-- Algebraic expressions for the equality constraints `g_i(z) = 0`. -/
  eqExpr : Fin mG → AlgExpr ℝ (Fin n)
  /-- Algebraic expressions for the inequality constraints `h_j(z) ≤ 0`. -/
  ineqExpr : Fin mH → AlgExpr ℝ (Fin n)
  /-- Extended-real lower bounds `z^l`. -/
  lowerBound : Fin n → EReal
  /-- Extended-real upper bounds `z^u`. -/
  upperBound : Fin n → EReal

namespace AlgExprNLP

variable {n mG mH : ℕ} (P : AlgExprNLP n mG mH)

/-- Full-space `ConstrainedNLP n mG mH` obtained by evaluating the algebraic expressions of `P`. -/
def toConstrainedNLP : ConstrainedNLP n mG mH where
  obj z := P.obj.eval z
  eqCon z i := (P.eqExpr i).eval z
  ineqCon z j := (P.ineqExpr j).eval z
  lowerBound := P.lowerBound
  upperBound := P.upperBound

@[simp, grind =] theorem toConstrainedNLP_obj (z : Fin n → ℝ) :
    P.toConstrainedNLP.obj z = P.obj.eval z := by rfl
@[simp, grind =] theorem toConstrainedNLP_eqCon (z : Fin n → ℝ) (i : Fin mG) :
    P.toConstrainedNLP.eqCon z i = (P.eqExpr i).eval z := by rfl
@[simp, grind =] theorem toConstrainedNLP_ineqCon (z : Fin n → ℝ) (j : Fin mH) :
    P.toConstrainedNLP.ineqCon z j = (P.ineqExpr j).eval z := by rfl
@[simp] theorem toConstrainedNLP_lowerBound : P.toConstrainedNLP.lowerBound = P.lowerBound := by
  rfl
@[simp] theorem toConstrainedNLP_upperBound : P.toConstrainedNLP.upperBound = P.upperBound := by
  rfl

section WithAggregationList

variable {M : List (Fin n × Fin mG)}
  (hM : IsValidAggregationList P.eqExpr Finset.univ Finset.univ M)

/-- Semilinear `PartitionedNLP` induced by `P` and any valid aggregation list `M` on `P.eqExpr`. -/
noncomputable def toPartitionedNLP :
    PartitionedNLP (remVarSet M).card M.length (remConSet M).card mH where
  obj u v := P.obj.eval (mergeUV hM.nodup_fst u v)
  eqConBar u v k :=
    (P.eqExpr ((remConSet M).orderEmbOfFin rfl k)).eval (mergeUV hM.nodup_fst u v)
  eqConElim := semilinearConstraint (algAggGDef P.eqExpr hM)
  ineqCon u v j := (P.ineqExpr j).eval (mergeUV hM.nodup_fst u v)
  uLower i := P.lowerBound ((remVarSet M).orderEmbOfFin rfl i)
  uUpper i := P.upperBound ((remVarSet M).orderEmbOfFin rfl i)
  vLower j := P.lowerBound (M[j.1]'j.2).1
  vUpper j := P.upperBound (M[j.1]'j.2).1

@[simp, grind =] theorem toPartitionedNLP_obj
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    (P.toPartitionedNLP hM).obj u v = P.obj.eval (mergeUV hM.nodup_fst u v) := by rfl
@[simp] theorem toPartitionedNLP_eqConElim :
    (P.toPartitionedNLP hM).eqConElim = semilinearConstraint (algAggGDef P.eqExpr hM) := by rfl
@[simp] theorem toPartitionedNLP_ineqCon
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    (P.toPartitionedNLP hM).ineqCon u v =
      P.toConstrainedNLP.ineqCon (mergeUV hM.nodup_fst u v) := by rfl

/-- Explicit reduced-space `ConstrainedNLP` obtained from `P` and `hM` via `semilinearElimMap`. -/
noncomputable def reducedSpaceNLP : ConstrainedNLP (remVarSet M).card (remConSet M).card
    (mH + (P.toPartitionedNLP hM).numAddedIneq) :=
  (P.toPartitionedNLP hM).toReducedSpaceNLP (semilinearElimMap (algAggGDef P.eqExpr hM))

theorem reducedSpaceNLP_def : P.reducedSpaceNLP hM =
    (P.toPartitionedNLP hM).toReducedSpaceNLP (semilinearElimMap (algAggGDef P.eqExpr hM)) := by
  rfl

/-- Nonsingularity everywhere of the eliminated equality Jacobian for any valid aggregation list. -/
theorem isUnit_varConstraintJacobian_toPartitionedNLP
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    IsUnit (varConstraintJacobian ((P.toPartitionedNLP hM).eqConElim u) v) := by
  rw [toPartitionedNLP_eqConElim]
  exact isUnit_varConstraintJacobian_semilinearConstraint
    (differentiable_algAggGDef P.eqExpr hM) (algAggGDef_strictLowerTriangular P.eqExpr hM) u v

private theorem eqCon_mergeUV_eq_zero_iff
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    P.toConstrainedNLP.eqCon (mergeUV hM.nodup_fst u v) = 0 ↔
      (P.toPartitionedNLP hM).eqConBar u v = 0 ∧ (P.toPartitionedNLP hM).eqConElim u v = 0 := by
  have helim_iff : ∀ j : Fin M.length,
      (P.eqExpr (M[j.1]'j.2).2).eval (mergeUV hM.nodup_fst u v) = 0 ↔
        (P.toPartitionedNLP hM).eqConElim u v j = 0 := fun j ↦ by
    rw [(P.eqExpr (M[j.1]'j.2).2).eval_eq_zero_iff_eq_definingExpr
        (hM.mem_linearVars (List.getElem_mem j.2)),
      mergeUV_apply_elim, toPartitionedNLP_eqConElim, semilinearConstraint_apply,
      algAggGDef_apply, sub_eq_zero]
  refine ⟨fun heq ↦ ⟨funext fun k ↦ congrFun heq _,
      funext fun j ↦ (helim_iff j).mp (congrFun heq _)⟩, fun ⟨hbar, helim⟩ ↦ ?_⟩
  ext c; obtain ⟨s, rfl⟩ := (conSplitEquiv hM.nodup_snd).surjective c
  rcases s with k | j
  · rw [conSplitEquiv_inl]; exact congrFun hbar k
  · rw [conSplitEquiv_inr, toConstrainedNLP_eqCon]; exact (helim_iff j).mpr (congrFun helim j)

private theorem withinBounds_mergeUV_iff
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    WithinBounds P.lowerBound P.upperBound (mergeUV hM.nodup_fst u v) ↔
      WithinBounds (P.toPartitionedNLP hM).uLower (P.toPartitionedNLP hM).uUpper u ∧
        WithinBounds (P.toPartitionedNLP hM).vLower (P.toPartitionedNLP hM).vUpper v := by
  simp only [withinBounds_iff, toPartitionedNLP]
  refine ⟨fun hb ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨hU, hV⟩ k ↦ ?_⟩
  · have h := hb ((remVarSet M).orderEmbOfFin rfl i); rwa [mergeUV_apply_rem] at h
  · have h := hb (M[j.1]'j.2).1; rwa [mergeUV_apply_elim] at h
  · obtain ⟨s, rfl⟩ := (varSplitEquiv hM.nodup_fst).surjective k
    rcases s with i | j
    · rw [varSplitEquiv_inl, mergeUV_apply_rem]; exact hU i
    · rw [varSplitEquiv_inr, mergeUV_apply_elim]; exact hV j

/-- Full-space feasibility of `mergeUV` is equivalent to partitioned feasibility of `(u, v)`. -/
theorem toConstrainedNLP_isFeasible_mergeUV_iff_partitioned
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    P.toConstrainedNLP.IsFeasible (mergeUV hM.nodup_fst u v) ↔
      (P.toPartitionedNLP hM).IsFeasible (u, v) := by
  simp only [ConstrainedNLP.isFeasible_iff, PartitionedNLP.isFeasible_iff,
    toConstrainedNLP_lowerBound, toConstrainedNLP_upperBound, P.eqCon_mergeUV_eq_zero_iff hM u v,
    P.withinBounds_mergeUV_iff hM u v, toPartitionedNLP_ineqCon, and_assoc]

private theorem isGlobalMinimizer_mergeUV_iff_partitioned
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    P.toConstrainedNLP.IsGlobalMinimizer (mergeUV hM.nodup_fst u v) ↔
      (P.toPartitionedNLP hM).IsGlobalMinimizer (u, v) := by
  rw [ConstrainedNLP.isGlobalMinimizer_iff, PartitionedNLP.isGlobalMinimizer_iff,
    P.toConstrainedNLP_isFeasible_mergeUV_iff_partitioned hM u v]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h z hz ↦ ?_⟩
  · exact h ((P.toConstrainedNLP_isFeasible_mergeUV_iff_partitioned hM q.1 q.2).mpr hq)
  · have hqf : (extractU M z, extractV M z) ∈ (P.toPartitionedNLP hM).feasibleSet := by
      rw [PartitionedNLP.mem_feasibleSet_iff,
        ← P.toConstrainedNLP_isFeasible_mergeUV_iff_partitioned hM, mergeUV_extract]
      exact hz
    simpa [toPartitionedNLP_obj, mergeUV_extract] using h hqf

private theorem isLocalMinimizer_mergeUV_iff_partitioned
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    P.toConstrainedNLP.IsLocalMinimizer (mergeUV hM.nodup_fst u v) ↔
      (P.toPartitionedNLP hM).IsLocalMinimizer (u, v) := by
  rw [ConstrainedNLP.isLocalMinimizer_iff, PartitionedNLP.isLocalMinimizer_iff,
    P.toConstrainedNLP_isFeasible_mergeUV_iff_partitioned hM u v]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htend : Tendsto
        (fun q : (Fin (remVarSet M).card → ℝ) × (Fin M.length → ℝ) ↦ mergeUV hM.nodup_fst q.1 q.2)
        (𝓝[(P.toPartitionedNLP hM).feasibleSet] (u, v))
        (𝓝[P.toConstrainedNLP.feasibleSet] (mergeUV hM.nodup_fst u v)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_mergeUV hM.nodup_fst).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun q hq ↦
            (P.toConstrainedNLP_isFeasible_mergeUV_iff_partitioned hM q.1 q.2).mpr hq⟩
    exact (htend.eventually h).mono fun q hq ↦ by simpa [toPartitionedNLP_obj] using hq
  · have hpt : (extractU M (mergeUV hM.nodup_fst u v), extractV M (mergeUV hM.nodup_fst u v)) =
        (u, v) := by simp
    have htend : Tendsto (fun z : Fin n → ℝ ↦ (extractU M z, extractV M z))
        (𝓝[P.toConstrainedNLP.feasibleSet] (mergeUV hM.nodup_fst u v))
        (𝓝[(P.toPartitionedNLP hM).feasibleSet] (u, v)) := by
      rw [← hpt]; refine tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_extractUV M).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_iff.mpr <| Filter.Eventually.of_forall fun z hz ↦ ?_⟩
      rw [PartitionedNLP.mem_feasibleSet_iff,
        ← P.toConstrainedNLP_isFeasible_mergeUV_iff_partitioned hM, mergeUV_extract]
      exact hz
    exact (htend.eventually h).mono fun z hz ↦ by
      simpa [toPartitionedNLP_obj, mergeUV_extract] using hz

/-- **End-to-end full-to-reduced feasibility equivalence**. -/
theorem toConstrainedNLP_isFeasible_mergeUV_iff
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    P.toConstrainedNLP.IsFeasible (mergeUV hM.nodup_fst u v) ↔
      (P.reducedSpaceNLP hM).IsFeasible u ∧ v = semilinearElimMap (algAggGDef P.eqExpr hM) u := by
  rw [P.toConstrainedNLP_isFeasible_mergeUV_iff_partitioned hM, reducedSpaceNLP_def]
  exact (P.toPartitionedNLP hM).semilinear_isFeasible_iff (P.toPartitionedNLP_eqConElim hM)
    (differentiable_algAggGDef P.eqExpr hM) (algAggGDef_strictLowerTriangular P.eqExpr hM) u v

/-- **End-to-end full-to-reduced global optimality equivalence**. -/
theorem toConstrainedNLP_isGlobalMinimizer_mergeUV_iff
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    P.toConstrainedNLP.IsGlobalMinimizer (mergeUV hM.nodup_fst u v) ↔
      (P.reducedSpaceNLP hM).IsGlobalMinimizer u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u := by
  rw [P.isGlobalMinimizer_mergeUV_iff_partitioned hM, reducedSpaceNLP_def]
  exact (P.toPartitionedNLP hM).semilinear_isGlobalMinimizer_iff (P.toPartitionedNLP_eqConElim hM)
    (differentiable_algAggGDef P.eqExpr hM) (algAggGDef_strictLowerTriangular P.eqExpr hM) u v

/-- **End-to-end full-to-reduced local optimality equivalence**. -/
theorem toConstrainedNLP_isLocalMinimizer_mergeUV_iff
    (u : Fin (remVarSet M).card → ℝ) (v : Fin M.length → ℝ) :
    P.toConstrainedNLP.IsLocalMinimizer (mergeUV hM.nodup_fst u v) ↔
      (P.reducedSpaceNLP hM).IsLocalMinimizer u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u := by
  rw [P.isLocalMinimizer_mergeUV_iff_partitioned hM, reducedSpaceNLP_def]
  exact (P.toPartitionedNLP hM).semilinear_isLocalMinimizer_iff (P.toPartitionedNLP_eqConElim hM)
    (differentiable_algAggGDef P.eqExpr hM) (algAggGDef_strictLowerTriangular P.eqExpr hM)
    (contDiff_algAggGDef P.eqExpr hM) u v

/-- **Symbolic-analytic elimination agreement**: evaluating `substExprAlong P.eqExpr M e` at
`mergeUV hM.nodup_fst u v₀` equals evaluating `e` along
`semilinearElimMap (algAggGDef P.eqExpr hM) u`. -/
theorem eval_substExprAlong_mergeUV_eq
    (e : AlgExpr ℝ (Fin n)) (u : Fin (remVarSet M).card → ℝ) (v₀ : Fin M.length → ℝ) :
    (substExprAlong P.eqExpr M e).eval (mergeUV hM.nodup_fst u v₀) =
      e.eval (mergeUV hM.nodup_fst u (semilinearElimMap (algAggGDef P.eqExpr hM) u)) := by
  let vStar := semilinearElimMap (algAggGDef P.eqExpr hM) u
  have hfp := semilinearElimMap_eq_gDef (differentiable_algAggGDef P.eqExpr hM)
    (algAggGDef_strictLowerTriangular P.eqExpr hM) u
  have hz_zero : ∀ p ∈ M, (P.eqExpr p.2).eval (mergeUV hM.nodup_fst u vStar) = 0 := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    rw [(P.eqExpr (M[j]'hj).2).eval_eq_zero_iff_eq_definingExpr (hM.mem_linearVars hp)]
    have hj_fp := congrFun hfp ⟨j, hj⟩; rw [algAggGDef_apply] at hj_fp
    exact (mergeUV_apply_elim hM.nodup_fst u vStar ⟨j, hj⟩).trans hj_fp
  have hcongr : (substExprAlong P.eqExpr M e).eval (mergeUV hM.nodup_fst u v₀) =
      (substExprAlong P.eqExpr M e).eval (mergeUV hM.nodup_fst u vStar) := by
    refine AlgExpr.eval_congr_allVars fun k hk ↦ ?_
    obtain ⟨s, rfl⟩ := (varSplitEquiv hM.nodup_fst).surjective k
    rcases s with i | j
    · rw [varSplitEquiv_inl, mergeUV_apply_rem, mergeUV_apply_rem]
    · rw [varSplitEquiv_inr] at hk
      exact absurd hk (notMem_allVars_substExprAlong_of_mem P.eqExpr M e (List.getElem_mem j.2))
  rw [hcongr, eval_substExprAlong_eq_of_eval_eq_zero hM e hz_zero]

/-- The reduced-space objective coincides identically with evaluating
`substExprAlong P.eqExpr M P.obj` at `mergeUV hM.nodup_fst u 0`. -/
theorem reducedSpaceNLP_obj_eq_substExprAlong (u : Fin (remVarSet M).card → ℝ) :
    (P.reducedSpaceNLP hM).obj u =
      (substExprAlong P.eqExpr M P.obj).eval (mergeUV hM.nodup_fst u 0) := by
  rw [reducedSpaceNLP_def, PartitionedNLP.toReducedSpaceNLP_obj, toPartitionedNLP_obj,
    P.eval_substExprAlong_mergeUV_eq hM P.obj u 0]

end WithAggregationList

end AlgExprNLP

/-- Concrete 3-variable cascaded nonlinear `AlgExprNLP` witness (`z₀` independent, `z₁ = 2z₀ + 1`,
`z₂ = z₀^2 + z₁^2`, minimizing `(z₀ - 1)^2 + z₂^2` subject to `z₀ ≥ 0`). -/
noncomputable def cascadedAlgExprNLP : AlgExprNLP 3 2 1 where
  obj := .add (.pow (.sub (.var 0) (.const 1)) 2) (.pow (.var 2) 2)
  eqExpr c :=
    if c = 0 then .sub (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1))
    else .sub (.var 2) (.add (.pow (.var 0) 2) (.pow (.var 1) 2))
  ineqExpr _ := .neg (.var 0)
  lowerBound _ := ⊥
  upperBound _ := ⊤

/-- Two-step valid aggregation list `[(1, 0), (2, 1)]` for `cascadedAlgExprNLP`. -/
def cascadedAggList : List (Fin 3 × Fin 2) := [(1, 0), (2, 1)]

/-- Joint non-vacuity witness verifying `IsValidAggregationList`, nonsingular eliminated Jacobian,
and full-to-reduced feasibility equivalence on `cascadedAlgExprNLP`. -/
theorem cascadedAlgExprNLP_valid_and_nonsingular :
    ∃ hM : IsValidAggregationList cascadedAlgExprNLP.eqExpr Finset.univ Finset.univ
        cascadedAggList,
      (∀ u v, IsUnit
        (varConstraintJacobian ((cascadedAlgExprNLP.toPartitionedNLP hM).eqConElim u) v)) ∧
      ∃ u₀ : Fin (remVarSet cascadedAggList).card → ℝ,
        (cascadedAlgExprNLP.reducedSpaceNLP hM).IsFeasible u₀ := by
  have hM : IsValidAggregationList cascadedAlgExprNLP.eqExpr Finset.univ Finset.univ
      cascadedAggList := by
    rw [isValidAggregationList_def]
    refine ⟨by decide, by decide, fun p hp ↦ ?_, fun i j hi hj hij ↦ ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp'
      · refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
        simp [cascadedAlgExprNLP, AlgExpr.nonlinVars_mul, AlgExpr.linCoeff_mul]
      · rcases List.mem_singleton.mp hp' with rfl
        refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
        simp [cascadedAlgExprNLP, AlgExpr.nonlinVars_pow, AlgExpr.linCoeff_pow]
    · have hi0 : i = 0 := by simp [cascadedAggList] at hi hj; omega
      have hj1 : j = 1 := by simp [cascadedAggList] at hi hj; omega
      subst hi0 hj1; simp [cascadedAggList, cascadedAlgExprNLP]
  refine ⟨hM, cascadedAlgExprNLP.isUnit_varConstraintJacobian_toPartitionedNLP hM, ?_⟩
  let z₀ : Fin 3 → ℝ := ![0, 1, 1]
  have hz₀_feas : cascadedAlgExprNLP.toConstrainedNLP.IsFeasible z₀ := by
    rw [ConstrainedNLP.isFeasible_iff]; refine ⟨?_, ?_, withinBounds_bot_top z₀⟩
    · ext c; fin_cases c <;> norm_num [cascadedAlgExprNLP, z₀]
    · intro j; fin_cases j; norm_num [cascadedAlgExprNLP, z₀]
  rw [← mergeUV_extract hM.nodup_fst z₀,
    cascadedAlgExprNLP.toConstrainedNLP_isFeasible_mergeUV_iff hM] at hz₀_feas
  exact ⟨extractU cascadedAggList z₀, hz₀_feas.1⟩

end EndToEndSynthesis

end Papers.arxiv_2502_13869
