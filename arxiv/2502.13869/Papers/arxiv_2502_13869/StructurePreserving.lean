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

public import Papers.arxiv_2502_13869.MatchingAggregation
public import Papers.arxiv_2502_13869.AlgebraicElimination

/-!
# Single-Round Fixed-Variable and Structure-Preserving Aggregation Algorithms

This module formalizes under standard Lean axioms the four constraint-filtered single-round
variable-aggregation algorithms (linear degree-1 fixed-variable aggregation LD1, nonlinear degree-2
aggregation D2, linear degree-2 aggregation LD2, and equal-coefficient degree-2 aggregation ECD2),
variable-restriction invariance on filtered subsystems, single-round fixed-variable completeness,
block-size-1 decomposability, the duplicate fixed-variable redundancy/infeasibility dichotomy, and
end-to-end reduced-space nonlinear programming optimality equivalences from Sections 3.2 and 3.3 of
`arXiv:2502.13869v3` ("Variable aggregation for nonlinear optimization problems").

## Main declarations

* Single-round algorithms & subsystem restriction:
  `Papers.«arxiv-2502.13869».isLinearMatching_inter_biUnion_allVars_iff`,
  `Papers.«arxiv-2502.13869».linearMatchingAggregationList_eq_nil_iff`,
  `Papers.«arxiv-2502.13869».linearMatchingAggregationList_eq_singleton_of_unique_edge`,
  `Papers.«arxiv-2502.13869».degree1AggregationList`,
  `Papers.«arxiv-2502.13869».degree1AggregationSet`,
  `Papers.«arxiv-2502.13869».degreeTwoAggregationList`,
  `Papers.«arxiv-2502.13869».degreeTwoAggregationSet`,
  `Papers.«arxiv-2502.13869».linearDegreeTwoAggregationList`,
  `Papers.«arxiv-2502.13869».linearDegreeTwoAggregationSet`,
  `Papers.«arxiv-2502.13869».equalCoeff_subsystem_var_restriction`,
  `Papers.«arxiv-2502.13869».equalCoeffAggregationList`,
  `Papers.«arxiv-2502.13869».equalCoeffAggregationSet`.
* Fixed-variable single-round completeness & decomposability:
  `Papers.«arxiv-2502.13869».fixedVarsIn`,
  `Papers.«arxiv-2502.13869».forall_card_eq_one_degree1`,
  `Papers.«arxiv-2502.13869».degree1AggregationSet_eq_and_card_eq_fixedVarsIn`,
  `Papers.«arxiv-2502.13869».exists_mem_degree1AggregationSet_iff`,
  `Papers.«arxiv-2502.13869».fixedVar_pair_redundant_or_infeasible`.
* Single-round preservation & end-to-end NLP synthesis:
  `Papers.«arxiv-2502.13869».AlgExprNLP.degree1ReducedNLP`,
  `Papers.«arxiv-2502.13869».AlgExprNLP.degreeTwoReducedNLP`,
  `Papers.«arxiv-2502.13869».AlgExprNLP.linearDegreeTwoReducedNLP`,
  `Papers.«arxiv-2502.13869».AlgExprNLP.equalCoeffReducedNLP`,
  `Papers.«arxiv-2502.13869».AlgExprNLP.degree1ReducedNLP_equivalences`,
  `Papers.«arxiv-2502.13869».AlgExprNLP.degreeTwoReducedNLP_equivalences`,
  `Papers.«arxiv-2502.13869».AlgExprNLP.linearDegreeTwoReducedNLP_equivalences`,
  `Papers.«arxiv-2502.13869».AlgExprNLP.equalCoeffReducedNLP_equivalences`.

## Source correspondence

* Section 3.2 (`\label{sec:fixed_var_elimination}`, Algorithm 3 `\label{alg:fixed_variable}`):
  `degree1AggregationList`, `degree1AggregationSet`, single-round completeness, block-size-1
  decomposability, and duplicate fixed-variable redundancy/infeasibility dichotomy.
* Section 3.3 (`\label{sec:no-fill agg}`, Algorithms 4–6 `\label{alg:nonlinear-degree2}`,
  `\label{alg:linear-linking}`, `\label{alg:trivial}`): `degreeTwoAggregationList`,
  `linearDegreeTwoAggregationList`, `equalCoeffAggregationList`, filtered variable-restriction
  invariance, single-round preservation guarantees, and reduced-space NLP optimality equivalences.

-/

public section

namespace Papers.arxiv_2502_13869

/-! ### 1. Filter-Based Single-Round Aggregation Methods (LD1, D2, LD2, ECD2) -/

section FilteredSingleRound

section GeneralRing

variable {R X ι : Type*} [CommRing R] [DecidableEq R] [DecidableEq X]

/-- Restricting the candidate variable set `X_sub` to variables actually participating in `C'`
preserves the family of linear variable-constraint matchings identically. -/
theorem isLinearMatching_inter_biUnion_allVars_iff (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C' : Finset ι) (M : Finset (X × ι)) :
    IsLinearMatching C (X_sub ∩ C'.biUnion fun c ↦ (C c).allVars) C' M ↔
      IsLinearMatching C X_sub C' M := by
  simp only [isLinearMatching_iff, Finset.mem_inter, Finset.mem_biUnion]
  refine and_congr_left fun _ ↦ forall₂_congr fun p _ ↦
    ⟨fun ⟨⟨hx, _⟩, hc, hlin⟩ ↦ ⟨hx, hc, hlin⟩,
     fun ⟨hx, hc, hlin⟩ ↦ ⟨⟨hx, p.2, hc, (C p.2).linearVars_subset_allVars hlin⟩, hc, hlin⟩⟩

/-- Restricting `X_sub` to variables participating in `C'` preserves maximum linear matchings. -/
theorem isMaximumLinearMatching_inter_biUnion_allVars_iff (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C' : Finset ι) (M : Finset (X × ι)) :
    IsMaximumLinearMatching C (X_sub ∩ C'.biUnion fun c ↦ (C c).allVars) C' M ↔
      IsMaximumLinearMatching C X_sub C' M := by
  simp only [isMaximumLinearMatching_iff, isLinearMatching_inter_biUnion_allVars_iff]

/-- Restricting `X_sub` to variables participating in `C'` preserves maximum matching size. -/
theorem card_maximumLinearMatching_inter_biUnion_allVars (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C' : Finset ι) :
    (maximumLinearMatching C (X_sub ∩ C'.biUnion fun c ↦ (C c).allVars) C').card =
      (maximumLinearMatching C X_sub C').card :=
  ((isMaximumLinearMatching_inter_biUnion_allVars_iff C X_sub C' _).mp
    (isMaximumLinearMatching_maximumLinearMatching C
      (X_sub ∩ C'.biUnion fun c ↦ (C c).allVars) C')).card_eq
    (isMaximumLinearMatching_maximumLinearMatching C X_sub C')

end GeneralRing

section DecidableIdx

variable {R X ι : Type*} [CommRing R] [DecidableEq R] [DecidableEq X] [DecidableEq ι]

private theorem isValidAggregationList_of_subset (C : ι → AlgExpr R X)
    (X_sub : Finset X) {C' C_sub : Finset ι} (hsub : C' ⊆ C_sub) :
    IsValidAggregationList C X_sub C_sub
      (linearMatchingAggregationList C (isLinearMatching_maximumLinearMatching C X_sub C')) :=
  (isValidAggregationList_linearMatchingAggregationList C
    (isLinearMatching_maximumLinearMatching C X_sub C')).mono Finset.Subset.rfl hsub

private theorem snd_mem_of_mem_linearMatchingAggregationList (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C' : Finset ι) {p : X × ι}
    (hp : p ∈ linearMatchingAggregationList C
      (isLinearMatching_maximumLinearMatching C X_sub C')) : p.2 ∈ C' :=
  (isValidAggregationList_linearMatchingAggregationList C
    (isLinearMatching_maximumLinearMatching C X_sub C')).snd_mem hp

/-- `linearMatchingAggregationList` on `maximumLinearMatching C X_sub C'` is empty if and only if
no constraint in `C'` has a linear variable in `X_sub`. -/
theorem linearMatchingAggregationList_eq_nil_iff (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C' : Finset ι) :
    linearMatchingAggregationList C
        (isLinearMatching_maximumLinearMatching C X_sub C') = [] ↔
      ∀ c ∈ C', ∀ x ∈ X_sub, x ∉ (C c).linearVars := by
  have hMax := isMaximumLinearMatching_maximumLinearMatching C X_sub C'
  set M_L := maximumLinearMatching C X_sub C'
  have hM := hMax.isLinearMatching
  constructor
  · intro hnil c hc x hx hxlin
    have hsingle : IsLinearMatching C X_sub C' {(x, c)} := by
      rw [isLinearMatching_iff]
      refine ⟨fun p hp ↦ ?_, by simp, by simp⟩
      rcases Finset.mem_singleton.mp hp with rfl; exact ⟨hx, hc, hxlin⟩
    have hcard_pos : 1 ≤ M_L.card := by simpa using hMax.card_le hsingle
    have hbounds := linearMatchingAggregationSet_card_bounds C hM
    have hagg_zero : (linearMatchingAggregationSet C hM).card = 0 := by
      rw [card_linearMatchingAggregationSet_eq_length, hnil, List.length_nil]
    have hnil_blocks : incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd = [] :=
      List.eq_nil_of_length_eq_zero (by omega)
    have hsum := sum_map_card_incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd
    rw [hnil_blocks] at hsum; simp at hsum; omega
  · intro hno
    have hML_empty : M_L = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      hno p.2 (hM.snd_mem hp) p.1 (hM.fst_mem hp) (hM.mem_linearVars hp)
    have hcard0 : M_L.card = 0 := by rw [hML_empty, Finset.card_empty]
    have hlen := hMax.length_validAggregationList_le
      (isValidAggregationList_linearMatchingAggregationList C hM)
    exact List.eq_nil_of_length_eq_zero (by omega)

/-- When `(x₀, c₀)` is the unique linear incidence edge between `X_sub` and `C'`,
`linearMatchingAggregationList` on `maximumLinearMatching C X_sub C'` returns `[(x₀, c₀)]`. -/
theorem linearMatchingAggregationList_eq_singleton_of_unique_edge (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C' : Finset ι) {x₀ : X} {c₀ : ι}
    (hx₀ : x₀ ∈ X_sub) (hc₀ : c₀ ∈ C') (hlin₀ : x₀ ∈ (C c₀).linearVars)
    (huniq : ∀ c ∈ C', ∀ x ∈ X_sub, x ∈ (C c).linearVars → x = x₀ ∧ c = c₀) :
    linearMatchingAggregationList C
      (isLinearMatching_maximumLinearMatching C X_sub C') = [(x₀, c₀)] := by
  have hval := isValidAggregationList_linearMatchingAggregationList C
    (isLinearMatching_maximumLinearMatching C X_sub C')
  have hmem_eq : ∀ p ∈ linearMatchingAggregationList C
      (isLinearMatching_maximumLinearMatching C X_sub C'), p = (x₀, c₀) := fun p hp ↦ by
    obtain ⟨hx, hc⟩ := huniq p.2 (hval.snd_mem hp) p.1 (hval.fst_mem hp) (hval.mem_linearVars hp)
    exact Prod.ext hx hc
  have hne : linearMatchingAggregationList C
      (isLinearMatching_maximumLinearMatching C X_sub C') ≠ [] := fun hnil ↦
    (linearMatchingAggregationList_eq_nil_iff C X_sub C').mp hnil c₀ hc₀ x₀ hx₀ hlin₀
  have hnd := hval.nodup
  generalize linearMatchingAggregationList C
    (isLinearMatching_maximumLinearMatching C X_sub C') = L at hmem_eq hne hnd
  rcases L with _ | ⟨p, _ | ⟨q, tl⟩⟩
  · exact absurd rfl hne
  · rw [hmem_eq p List.mem_cons_self]
  · rw [hmem_eq p List.mem_cons_self, hmem_eq q (List.mem_cons_of_mem p List.mem_cons_self)] at hnd
    exact absurd List.mem_cons_self (List.nodup_cons.mp hnd).1

/-- Ordered elimination list returned by the linear degree-1 (LD1) fixed-variable method. -/
noncomputable def degree1AggregationList (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) : List (X × ι) :=
  linearMatchingAggregationList C
    (isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsFixedVar C C_sub))

theorem degree1AggregationList_def (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι) :
    degree1AggregationList C X_sub C_sub =
      linearMatchingAggregationList C
        (isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsFixedVar C C_sub)) := by
  rfl

/-- Finite aggregation set returned by the linear degree-1 (LD1) fixed-variable method. -/
noncomputable def degree1AggregationSet (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) : Finset (X × ι) :=
  linearMatchingMethod C X_sub (filterConstraintsFixedVar C C_sub)

theorem degree1AggregationSet_def (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι) :
    degree1AggregationSet C X_sub C_sub =
      linearMatchingMethod C X_sub (filterConstraintsFixedVar C C_sub) := by rfl

@[simp] theorem degree1AggregationSet_eq_toFinset (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    degree1AggregationSet C X_sub C_sub = (degree1AggregationList C X_sub C_sub).toFinset := by
  rw [degree1AggregationSet_def, linearMatchingMethod_def, linearMatchingAggregationSet_def,
    degree1AggregationList_def]

/-- `degree1AggregationList` is a valid lower-triangular aggregation list on `(X_sub, C_sub)`. -/
theorem isValidAggregationList_degree1AggregationList (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    IsValidAggregationList C X_sub C_sub (degree1AggregationList C X_sub C_sub) :=
  isValidAggregationList_of_subset C X_sub
    ((filterConstraintsFixedVar_subset_linearDegree2 C C_sub).trans
      ((filterConstraintsLinearDegree2_subset_degree2 C C_sub).trans
        (filterConstraintsDegree2_subset C C_sub)))

/-- `degree1AggregationSet` is a linear matching on `(X_sub, C_sub)`. -/
theorem isLinearMatching_degree1AggregationSet (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    IsLinearMatching C X_sub C_sub (degree1AggregationSet C X_sub C_sub) := by
  rw [degree1AggregationSet_eq_toFinset]
  exact (isValidAggregationList_degree1AggregationList C X_sub C_sub).isLinearMatching_toFinset

/-- Every pair `(x, c)` in `degree1AggregationList` lies in `filterConstraintsFixedVar C C_sub`. -/
theorem mem_filterConstraintsFixedVar_of_mem_degree1AggregationList {C : ι → AlgExpr R X}
    {X_sub : Finset X} {C_sub : Finset ι} {p : X × ι}
    (hp : p ∈ degree1AggregationList C X_sub C_sub) :
    p.2 ∈ filterConstraintsFixedVar C C_sub :=
  snd_mem_of_mem_linearMatchingAggregationList C X_sub _ hp

/-- Every defining constraint selected by `degree1AggregationList` satisfies
`IsFixedVarConstraint`. -/
theorem isFixedVarConstraint_of_mem_degree1AggregationList {C : ι → AlgExpr R X}
    {X_sub : Finset X} {C_sub : Finset ι} {p : X × ι}
    (hp : p ∈ degree1AggregationList C X_sub C_sub) : IsFixedVarConstraint (C p.2) :=
  (mem_filterConstraintsFixedVar.mp
    (mem_filterConstraintsFixedVar_of_mem_degree1AggregationList hp)).2

/-- Every defining constraint in `degree1AggregationSet` satisfies `IsFixedVarConstraint`. -/
theorem isFixedVarConstraint_of_mem_degree1AggregationSet {C : ι → AlgExpr R X}
    {X_sub : Finset X} {C_sub : Finset ι} {p : X × ι}
    (hp : p ∈ degree1AggregationSet C X_sub C_sub) : IsFixedVarConstraint (C p.2) := by
  rw [degree1AggregationSet_eq_toFinset, List.mem_toFinset] at hp
  exact isFixedVarConstraint_of_mem_degree1AggregationList hp

/-- Matching cardinality bounds (`n_block ≤ n_agg ≤ n_match`) for `degree1AggregationSet`. -/
theorem degree1AggregationSet_card_bounds (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    let hM := isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsFixedVar C C_sub)
    (incidenceBlockTriangularize C (maximumLinearMatching C X_sub
      (filterConstraintsFixedVar C C_sub)) hM.injOn_fst hM.injOn_snd).length ≤
        (degree1AggregationSet C X_sub C_sub).card ∧
      (degree1AggregationSet C X_sub C_sub).card ≤
        (maximumLinearMatching C X_sub (filterConstraintsFixedVar C C_sub)).card :=
  matching_bounds_maximumLinearMatching C X_sub (filterConstraintsFixedVar C C_sub)

/-- Ordered elimination list returned by the nonlinear degree-2 (D2) aggregation method. -/
noncomputable def degreeTwoAggregationList (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) : List (X × ι) :=
  linearMatchingAggregationList C
    (isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsDegree2 C C_sub))

theorem degreeTwoAggregationList_def (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι) :
    degreeTwoAggregationList C X_sub C_sub =
      linearMatchingAggregationList C
        (isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsDegree2 C C_sub)) := by
  rfl

/-- Finite aggregation set returned by the nonlinear degree-2 (D2) aggregation method. -/
noncomputable def degreeTwoAggregationSet (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) : Finset (X × ι) :=
  linearMatchingMethod C X_sub (filterConstraintsDegree2 C C_sub)

theorem degreeTwoAggregationSet_def (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι) :
    degreeTwoAggregationSet C X_sub C_sub =
      linearMatchingMethod C X_sub (filterConstraintsDegree2 C C_sub) := by rfl

@[simp] theorem degreeTwoAggregationSet_eq_toFinset (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    degreeTwoAggregationSet C X_sub C_sub = (degreeTwoAggregationList C X_sub C_sub).toFinset := by
  rw [degreeTwoAggregationSet_def, linearMatchingMethod_def, linearMatchingAggregationSet_def,
    degreeTwoAggregationList_def]

/-- `degreeTwoAggregationList` is a valid lower-triangular aggregation list on `(X_sub, C_sub)`. -/
theorem isValidAggregationList_degreeTwoAggregationList (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    IsValidAggregationList C X_sub C_sub (degreeTwoAggregationList C X_sub C_sub) :=
  isValidAggregationList_of_subset C X_sub (filterConstraintsDegree2_subset C C_sub)

/-- `degreeTwoAggregationSet` is a linear matching on `(X_sub, C_sub)`. -/
theorem isLinearMatching_degreeTwoAggregationSet (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    IsLinearMatching C X_sub C_sub (degreeTwoAggregationSet C X_sub C_sub) := by
  rw [degreeTwoAggregationSet_eq_toFinset]
  exact (isValidAggregationList_degreeTwoAggregationList C X_sub C_sub).isLinearMatching_toFinset

/-- Every defining constraint selected by `degreeTwoAggregationList` satisfies
`IsDegree2Constraint`. -/
theorem isDegree2Constraint_of_mem_degreeTwoAggregationList {C : ι → AlgExpr R X}
    {X_sub : Finset X} {C_sub : Finset ι} {p : X × ι}
    (hp : p ∈ degreeTwoAggregationList C X_sub C_sub) : IsDegree2Constraint (C p.2) :=
  (mem_filterConstraintsDegree2.mp
    (snd_mem_of_mem_linearMatchingAggregationList C X_sub _ hp)).2

/-- Every defining constraint in `degreeTwoAggregationSet` satisfies `IsDegree2Constraint`. -/
theorem isDegree2Constraint_of_mem_degreeTwoAggregationSet {C : ι → AlgExpr R X}
    {X_sub : Finset X} {C_sub : Finset ι} {p : X × ι}
    (hp : p ∈ degreeTwoAggregationSet C X_sub C_sub) : IsDegree2Constraint (C p.2) := by
  rw [degreeTwoAggregationSet_eq_toFinset, List.mem_toFinset] at hp
  exact isDegree2Constraint_of_mem_degreeTwoAggregationList hp

/-- Matching cardinality bounds (`n_block ≤ n_agg ≤ n_match`) for `degreeTwoAggregationSet`. -/
theorem degreeTwoAggregationSet_card_bounds (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    let hM := isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsDegree2 C C_sub)
    (incidenceBlockTriangularize C (maximumLinearMatching C X_sub
      (filterConstraintsDegree2 C C_sub)) hM.injOn_fst hM.injOn_snd).length ≤
        (degreeTwoAggregationSet C X_sub C_sub).card ∧
      (degreeTwoAggregationSet C X_sub C_sub).card ≤
        (maximumLinearMatching C X_sub (filterConstraintsDegree2 C C_sub)).card :=
  matching_bounds_maximumLinearMatching C X_sub (filterConstraintsDegree2 C C_sub)

/-- Ordered elimination list returned by the linear degree-2 (LD2) aggregation method. -/
noncomputable def linearDegreeTwoAggregationList (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) : List (X × ι) :=
  linearMatchingAggregationList C
    (isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsLinearDegree2 C C_sub))

theorem linearDegreeTwoAggregationList_def (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    linearDegreeTwoAggregationList C X_sub C_sub =
      linearMatchingAggregationList C
        (isLinearMatching_maximumLinearMatching C X_sub
          (filterConstraintsLinearDegree2 C C_sub)) := by rfl

/-- Finite aggregation set returned by the linear degree-2 (LD2) aggregation method. -/
noncomputable def linearDegreeTwoAggregationSet (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) : Finset (X × ι) :=
  linearMatchingMethod C X_sub (filterConstraintsLinearDegree2 C C_sub)

theorem linearDegreeTwoAggregationSet_def (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    linearDegreeTwoAggregationSet C X_sub C_sub =
      linearMatchingMethod C X_sub (filterConstraintsLinearDegree2 C C_sub) := by rfl

@[simp] theorem linearDegreeTwoAggregationSet_eq_toFinset (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    linearDegreeTwoAggregationSet C X_sub C_sub =
      (linearDegreeTwoAggregationList C X_sub C_sub).toFinset := by
  rw [linearDegreeTwoAggregationSet_def, linearMatchingMethod_def, linearMatchingAggregationSet_def,
    linearDegreeTwoAggregationList_def]

/-- `linearDegreeTwoAggregationList` is a valid lower-triangular aggregation list on
`(X_sub, C_sub)`. -/
theorem isValidAggregationList_linearDegreeTwoAggregationList (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    IsValidAggregationList C X_sub C_sub (linearDegreeTwoAggregationList C X_sub C_sub) :=
  isValidAggregationList_of_subset C X_sub
    ((filterConstraintsLinearDegree2_subset_degree2 C C_sub).trans
      (filterConstraintsDegree2_subset C C_sub))

/-- `linearDegreeTwoAggregationSet` is a linear matching on `(X_sub, C_sub)`. -/
theorem isLinearMatching_linearDegreeTwoAggregationSet (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    IsLinearMatching C X_sub C_sub (linearDegreeTwoAggregationSet C X_sub C_sub) := by
  rw [linearDegreeTwoAggregationSet_eq_toFinset]
  exact
    (isValidAggregationList_linearDegreeTwoAggregationList C X_sub C_sub).isLinearMatching_toFinset

/-- Every defining constraint selected by `linearDegreeTwoAggregationList` satisfies
`IsLinearDegree2Constraint`. -/
theorem isLinearDegree2Constraint_of_mem_linearDegreeTwoAggregationList {C : ι → AlgExpr R X}
    {X_sub : Finset X} {C_sub : Finset ι} {p : X × ι}
    (hp : p ∈ linearDegreeTwoAggregationList C X_sub C_sub) :
    IsLinearDegree2Constraint (C p.2) :=
  (mem_filterConstraintsLinearDegree2.mp
    (snd_mem_of_mem_linearMatchingAggregationList C X_sub _ hp)).2

/-- Every defining constraint in `linearDegreeTwoAggregationSet` satisfies
`IsLinearDegree2Constraint`. -/
theorem isLinearDegree2Constraint_of_mem_linearDegreeTwoAggregationSet {C : ι → AlgExpr R X}
    {X_sub : Finset X} {C_sub : Finset ι} {p : X × ι}
    (hp : p ∈ linearDegreeTwoAggregationSet C X_sub C_sub) :
    IsLinearDegree2Constraint (C p.2) := by
  rw [linearDegreeTwoAggregationSet_eq_toFinset, List.mem_toFinset] at hp
  exact isLinearDegree2Constraint_of_mem_linearDegreeTwoAggregationList hp

/-- Matching cardinality bounds (`n_block ≤ n_agg ≤ n_match`) for
`linearDegreeTwoAggregationSet`. -/
theorem linearDegreeTwoAggregationSet_card_bounds (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    let hM := isLinearMatching_maximumLinearMatching C X_sub
      (filterConstraintsLinearDegree2 C C_sub)
    (incidenceBlockTriangularize C (maximumLinearMatching C X_sub
      (filterConstraintsLinearDegree2 C C_sub)) hM.injOn_fst hM.injOn_snd).length ≤
        (linearDegreeTwoAggregationSet C X_sub C_sub).card ∧
      (linearDegreeTwoAggregationSet C X_sub C_sub).card ≤
        (maximumLinearMatching C X_sub (filterConstraintsLinearDegree2 C C_sub)).card :=
  matching_bounds_maximumLinearMatching C X_sub (filterConstraintsLinearDegree2 C C_sub)

end DecidableIdx

section RealEqualCoeff

variable {X ι : Type*} [DecidableEq X]

/-- Restricting `X_sub` to variables appearing in `filterConstraintsEqualCoeff C C_sub` preserves
the linear matching family and maximum linear matching cardinality identically. -/
theorem equalCoeff_subsystem_var_restriction (C : ι → AlgExpr ℝ X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    let C' := filterConstraintsEqualCoeff C C_sub
    (∀ M, IsLinearMatching C (X_sub ∩ C'.biUnion fun c ↦ (C c).allVars) C' M ↔
      IsLinearMatching C X_sub C' M) ∧
    (maximumLinearMatching C (X_sub ∩ C'.biUnion fun c ↦ (C c).allVars) C').card =
      (maximumLinearMatching C X_sub C').card :=
  ⟨isLinearMatching_inter_biUnion_allVars_iff C X_sub _,
    card_maximumLinearMatching_inter_biUnion_allVars C X_sub _⟩

variable [DecidableEq ι]

/-- Ordered elimination list returned by the equal-coefficient degree-2 (ECD2) method over `ℝ`. -/
noncomputable def equalCoeffAggregationList (C : ι → AlgExpr ℝ X) (X_sub : Finset X)
    (C_sub : Finset ι) : List (X × ι) :=
  linearMatchingAggregationList C
    (isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsEqualCoeff C C_sub))

theorem equalCoeffAggregationList_def (C : ι → AlgExpr ℝ X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    equalCoeffAggregationList C X_sub C_sub =
      linearMatchingAggregationList C
        (isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsEqualCoeff C C_sub)) := by
  rfl

/-- Finite aggregation set returned by the equal-coefficient degree-2 (ECD2) method over `ℝ`. -/
noncomputable def equalCoeffAggregationSet (C : ι → AlgExpr ℝ X) (X_sub : Finset X)
    (C_sub : Finset ι) : Finset (X × ι) :=
  linearMatchingMethod C X_sub (filterConstraintsEqualCoeff C C_sub)

theorem equalCoeffAggregationSet_def (C : ι → AlgExpr ℝ X) (X_sub : Finset X) (C_sub : Finset ι) :
    equalCoeffAggregationSet C X_sub C_sub =
      linearMatchingMethod C X_sub (filterConstraintsEqualCoeff C C_sub) := by rfl

@[simp] theorem equalCoeffAggregationSet_eq_toFinset (C : ι → AlgExpr ℝ X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    equalCoeffAggregationSet C X_sub C_sub =
      (equalCoeffAggregationList C X_sub C_sub).toFinset := by
  rw [equalCoeffAggregationSet_def, linearMatchingMethod_def, linearMatchingAggregationSet_def,
    equalCoeffAggregationList_def]

/-- `equalCoeffAggregationList` is a valid lower-triangular aggregation list on `(X_sub, C_sub)`. -/
theorem isValidAggregationList_equalCoeffAggregationList (C : ι → AlgExpr ℝ X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    IsValidAggregationList C X_sub C_sub (equalCoeffAggregationList C X_sub C_sub) :=
  isValidAggregationList_of_subset C X_sub
    ((filterConstraintsEqualCoeff_subset_linearDegree2 C C_sub).trans
      ((filterConstraintsLinearDegree2_subset_degree2 C C_sub).trans
        (filterConstraintsDegree2_subset C C_sub)))

/-- `equalCoeffAggregationSet` is a linear matching on `(X_sub, C_sub)`. -/
theorem isLinearMatching_equalCoeffAggregationSet (C : ι → AlgExpr ℝ X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    IsLinearMatching C X_sub C_sub (equalCoeffAggregationSet C X_sub C_sub) := by
  rw [equalCoeffAggregationSet_eq_toFinset]
  exact (isValidAggregationList_equalCoeffAggregationList C X_sub C_sub).isLinearMatching_toFinset

/-- Every defining constraint selected by `equalCoeffAggregationList` satisfies
`IsEqualCoeffConstraint`. -/
theorem isEqualCoeffConstraint_of_mem_equalCoeffAggregationList {C : ι → AlgExpr ℝ X}
    {X_sub : Finset X} {C_sub : Finset ι} {p : X × ι}
    (hp : p ∈ equalCoeffAggregationList C X_sub C_sub) : IsEqualCoeffConstraint (C p.2) :=
  (mem_filterConstraintsEqualCoeff.mp
    (snd_mem_of_mem_linearMatchingAggregationList C X_sub _ hp)).2

/-- Every defining constraint in `equalCoeffAggregationSet` satisfies `IsEqualCoeffConstraint`. -/
theorem isEqualCoeffConstraint_of_mem_equalCoeffAggregationSet {C : ι → AlgExpr ℝ X}
    {X_sub : Finset X} {C_sub : Finset ι} {p : X × ι}
    (hp : p ∈ equalCoeffAggregationSet C X_sub C_sub) : IsEqualCoeffConstraint (C p.2) := by
  rw [equalCoeffAggregationSet_eq_toFinset, List.mem_toFinset] at hp
  exact isEqualCoeffConstraint_of_mem_equalCoeffAggregationList hp

/-- Matching cardinality bounds (`n_block ≤ n_agg ≤ n_match`) for `equalCoeffAggregationSet`. -/
theorem equalCoeffAggregationSet_card_bounds (C : ι → AlgExpr ℝ X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    let hM := isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsEqualCoeff C C_sub)
    (incidenceBlockTriangularize C (maximumLinearMatching C X_sub
      (filterConstraintsEqualCoeff C C_sub)) hM.injOn_fst hM.injOn_snd).length ≤
        (equalCoeffAggregationSet C X_sub C_sub).card ∧
      (equalCoeffAggregationSet C X_sub C_sub).card ≤
        (maximumLinearMatching C X_sub (filterConstraintsEqualCoeff C C_sub)).card :=
  matching_bounds_maximumLinearMatching C X_sub (filterConstraintsEqualCoeff C C_sub)

end RealEqualCoeff

end FilteredSingleRound

/-! ### 2. Fixed-Variable Single-Round Completeness and Block-Size-1 Decomposability -/

section FixedVarCompleteness

section RingCompleteness

variable {R X ι : Type*} [CommRing R] [DecidableEq R] [DecidableEq X]

/-- In a fixed-variable constraint, `linearVars` coincides with `allVars`. -/
theorem IsFixedVarConstraint.linearVars_eq_allVars {e : AlgExpr R X} (h : IsFixedVarConstraint e) :
    e.linearVars = e.allVars := by
  obtain ⟨ha, hl⟩ := isFixedVarConstraint_iff.mp h
  exact Finset.eq_of_subset_of_card_le e.linearVars_subset_allVars (by omega)

/-- Subset of candidate variables `x ∈ X_sub` that appear in at least one fixed-variable constraint
`c ∈ filterConstraintsFixedVar C C_sub`. -/
def fixedVarsIn (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι) : Finset X :=
  X_sub.filter fun x ↦ ∃ c ∈ filterConstraintsFixedVar C C_sub, x ∈ (C c).allVars

theorem fixedVarsIn_def (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι) :
    fixedVarsIn C X_sub C_sub =
      X_sub.filter fun x ↦ ∃ c ∈ filterConstraintsFixedVar C C_sub, x ∈ (C c).allVars := by rfl

@[simp, grind =] theorem mem_fixedVarsIn {C : ι → AlgExpr R X} {X_sub : Finset X}
    {C_sub : Finset ι} {x : X} :
    x ∈ fixedVarsIn C X_sub C_sub ↔
      x ∈ X_sub ∧ ∃ c ∈ filterConstraintsFixedVar C C_sub, x ∈ (C c).allVars := by
  simp [fixedVarsIn_def]

private theorem image_fst_maximumLinearMatching_fixedVar (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    (maximumLinearMatching C X_sub (filterConstraintsFixedVar C C_sub)).image Prod.fst =
      fixedVarsIn C X_sub C_sub := by
  classical
  set C' := filterConstraintsFixedVar C C_sub
  set F := fixedVarsIn C X_sub C_sub
  have hMax := isMaximumLinearMatching_maximumLinearMatching C X_sub C'
  set M_L := maximumLinearMatching C X_sub C'
  have hM := hMax.isLinearMatching
  have hsub : M_L.image Prod.fst ⊆ F := fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact mem_fixedVarsIn.mpr ⟨hM.fst_mem hp, p.2, hM.snd_mem hp, hM.mem_allVars hp⟩
  let pick : {x // x ∈ F} → ι := fun x ↦ Classical.choose (mem_fixedVarsIn.mp x.2).2
  have hpick_mem : ∀ x : {x // x ∈ F}, pick x ∈ C' ∧ x.1 ∈ (C (pick x)).allVars :=
    fun x ↦ Classical.choose_spec (mem_fixedVarsIn.mp x.2).2
  let M₀ : Finset (X × ι) := F.attach.image fun x ↦ (x.1, pick x)
  have hM₀_lin : IsLinearMatching C X_sub C' M₀ := by
    rw [isLinearMatching_iff]
    refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun p₁ hp₁ p₂ hp₂ heq ↦ ?_⟩
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hc, hall⟩ := hpick_mem x
      exact ⟨(mem_fixedVarsIn.mp x.2).1, hc,
        (mem_filterConstraintsFixedVar.mp hc).2.linearVars_eq_allVars.symm ▸ hall⟩
    · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₂)
      rcases Subtype.ext heq with rfl; rfl
    · obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₁)
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp₂)
      dsimp only at heq
      obtain ⟨hc₁, hall₁⟩ := hpick_mem x₁
      obtain ⟨_, hall₂⟩ := hpick_mem x₂
      rw [← heq] at hall₂
      have hcard1 := (isFixedVarConstraint_iff.mp (mem_filterConstraintsFixedVar.mp hc₁).2).1
      rcases Subtype.ext (Finset.card_le_one.mp hcard1.le x₁.1 hall₁ x₂.1 hall₂) with rfl; rfl
  have hM₀_card : M₀.card = F.card := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Prod.mk.inj h).1),
      Finset.card_attach]
  have hle_card : F.card ≤ M_L.card := hM₀_card ▸ hMax.card_le hM₀_lin
  have himg_card : (M_L.image Prod.fst).card = M_L.card := Finset.card_image_of_injOn hM.injOn_fst
  exact Finset.eq_of_subset_of_card_le hsub (himg_card ▸ hle_card)

variable [DecidableEq ι]

/-- Every diagonal block in `incidenceBlockTriangularize` for any linear matching on
`filterConstraintsFixedVar C C_sub` has size `1`. -/
theorem forall_card_eq_one_of_linearMatching_fixedVar (C : ι → AlgExpr R X)
    {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub (filterConstraintsFixedVar C C_sub) M_L) :
    ∀ T ∈ incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd, T.card = 1 := by
  rw [← exists_lowerTriangular_incidenceMatrix_iff_forall_card_eq_one C M_L
    hM.injOn_fst hM.injOn_snd (fun _ hp ↦ hM.mem_allVars hp)]
  have hcard := card_edgeBlockCols_eq_of_injOn_fst M_L hM.injOn_fst
  let eX : Fin M_L.card ≃ Digraph.edgeBlockCols M_L :=
    (finCongr hcard.symm).trans (Fintype.equivFin (Digraph.edgeBlockCols M_L)).symm
  let eC : Fin M_L.card ≃ Digraph.edgeBlockRows M_L :=
    eX.trans (matchingEquiv M_L hM.injOn_fst hM.injOn_snd)
  refine ⟨eX, eC, fun i j hij ↦ ?_⟩
  have hne_ij : i ≠ j := fun h ↦ hij.ne (congrArg OrderDual.toDual h.symm)
  change incidenceMatrix C (eC i).1 (eX j).1 = 0
  rw [incidenceMatrix_eq_zero_iff]
  have hmem : ((eX i).1, (eC i).1) ∈ M_L := matchingEquiv_mem M_L hM.injOn_fst hM.injOn_snd (eX i)
  have hfix : IsFixedVarConstraint (C (eC i).1) :=
    (mem_filterConstraintsFixedVar.mp (hM.snd_mem hmem)).2
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp (isFixedVarConstraint_iff.mp hfix).1
  have hxi : (eX i).1 = z₀ := Finset.mem_singleton.mp (hz₀ ▸ hM.mem_allVars hmem)
  intro hxj
  have hxj' : (eX j).1 = z₀ := Finset.mem_singleton.mp (hz₀ ▸ hxj)
  exact hne_ij (eX.injective (Subtype.ext (hxi.trans hxj'.symm)))

/-- Every diagonal block in `incidenceBlockTriangularize` for `degree1` has cardinality `1`. -/
theorem forall_card_eq_one_degree1 (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι) :
    let hM := isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsFixedVar C C_sub)
    ∀ T ∈ incidenceBlockTriangularize C
      (maximumLinearMatching C X_sub (filterConstraintsFixedVar C C_sub))
      hM.injOn_fst hM.injOn_snd, T.card = 1 :=
  forall_card_eq_one_of_linearMatching_fixedVar C
    (isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsFixedVar C C_sub))

/-- **Single-Round Fixed-Variable Tightness & Decomposability**: `degree1AggregationSet` coincides
with `maximumLinearMatching` on `filterConstraintsFixedVar`, and `n_block = n_agg = n_match =
(fixedVarsIn C X_sub C_sub).card`. -/
theorem degree1AggregationSet_eq_and_card_eq_fixedVarsIn (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    let C' := filterConstraintsFixedVar C C_sub
    let M_L := maximumLinearMatching C X_sub C'
    let hM := isLinearMatching_maximumLinearMatching C X_sub C'
    degree1AggregationSet C X_sub C_sub = M_L ∧
      (incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd).length =
        (degree1AggregationSet C X_sub C_sub).card ∧
      (degree1AggregationSet C X_sub C_sub).card = (fixedVarsIn C X_sub C_sub).card := by
  dsimp only
  have hM := isLinearMatching_maximumLinearMatching C X_sub (filterConstraintsFixedVar C C_sub)
  obtain ⟨hnb, hnagg, heq⟩ := card_linearMatchingAggregationSet_of_forall_card_eq_one C hM
    (forall_card_eq_one_degree1 C X_sub C_sub)
  rw [degree1AggregationSet_def, linearMatchingMethod_def]
  have hcard_ML : (maximumLinearMatching C X_sub (filterConstraintsFixedVar C C_sub)).card =
      (fixedVarsIn C X_sub C_sub).card := by
    rw [← image_fst_maximumLinearMatching_fixedVar C X_sub C_sub,
      Finset.card_image_of_injOn hM.injOn_fst]
  exact ⟨heq, hnb, hnagg.trans hcard_ML⟩

/-- **Single-Round Fixed-Variable Completeness**: a variable `x` is matched by
`degree1AggregationSet C X_sub C_sub` if and only if `x ∈ X_sub` and `x` participates in at least
one fixed-variable constraint `c ∈ filterConstraintsFixedVar C C_sub`. -/
theorem exists_mem_degree1AggregationSet_iff (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) (x : X) :
    (∃ c, (x, c) ∈ degree1AggregationSet C X_sub C_sub) ↔
      x ∈ X_sub ∧ ∃ c ∈ filterConstraintsFixedVar C C_sub, x ∈ (C c).allVars := by
  obtain ⟨heq, -, -⟩ := degree1AggregationSet_eq_and_card_eq_fixedVarsIn C X_sub C_sub
  rw [heq, ← mem_fixedVarsIn, ← image_fst_maximumLinearMatching_fixedVar]
  simp only [Finset.mem_image, Prod.exists, exists_and_right, exists_eq_right]

/-- List form of single-round fixed-variable completeness for `degree1AggregationList`. -/
theorem exists_mem_degree1AggregationList_iff (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) (x : X) :
    (∃ c, (x, c) ∈ degree1AggregationList C X_sub C_sub) ↔
      x ∈ X_sub ∧ ∃ c ∈ filterConstraintsFixedVar C C_sub, x ∈ (C c).allVars := by
  simpa [degree1AggregationSet_eq_toFinset] using
    exists_mem_degree1AggregationSet_iff C X_sub C_sub x

end RingCompleteness

section FieldCompleteness

variable {K X ι : Type*} [Field K] [DecidableEq K] [DecidableEq X]

/-- If two fixed-variable constraints `c₁, c₂` both involve the same variable `x`, then either
`c₂` is redundant whenever `c₁` holds (`∀ z, (C c₁).eval z = 0 → (C c₂).eval z = 0`) or the pair
has no common root (`¬ ∃ z, (C c₁).eval z = 0 ∧ (C c₂).eval z = 0`). -/
theorem fixedVar_pair_redundant_or_infeasible {C : ι → AlgExpr K X} {c₁ c₂ : ι} {x : X}
    (hc₁ : IsFixedVarConstraint (C c₁)) (hc₂ : IsFixedVarConstraint (C c₂))
    (hx₁ : x ∈ (C c₁).allVars) (hx₂ : x ∈ (C c₂).allVars) :
    (∀ z : X → K, (C c₁).eval z = 0 → (C c₂).eval z = 0) ∨
      ¬ ∃ z : X → K, (C c₁).eval z = 0 ∧ (C c₂).eval z = 0 := by
  have hl₁ : x ∈ (C c₁).linearVars := hc₁.linearVars_eq_allVars.symm ▸ hx₁
  have hl₂ : x ∈ (C c₂).linearVars := hc₂.linearVars_eq_allVars.symm ▸ hx₂
  have hempty₁ : ((C c₁).definingExpr x).allVars = ∅ := by
    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp (isFixedVarConstraint_iff.mp hc₁).1
    have hxz : x = z₀ := Finset.mem_singleton.mp (hz₀ ▸ hx₁)
    have herase : (C c₁).allVars.erase x = ∅ := by simp [hz₀, hxz]
    exact Finset.subset_empty.mp (herase ▸ (C c₁).allVars_definingExpr_subset x)
  have hempty₂ : ((C c₂).definingExpr x).allVars = ∅ := by
    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp (isFixedVarConstraint_iff.mp hc₂).1
    have hxz : x = z₀ := Finset.mem_singleton.mp (hz₀ ▸ hx₂)
    have herase : (C c₂).allVars.erase x = ∅ := by simp [hz₀, hxz]
    exact Finset.subset_empty.mp (herase ▸ (C c₂).allVars_definingExpr_subset x)
  by_cases hval : ((C c₁).definingExpr x).constVal = ((C c₂).definingExpr x).constVal
  · left; intro z hz₁
    rw [(C c₁).eval_eq_zero_iff_eq_definingExpr hl₁,
      AlgExpr.eval_eq_constVal_of_allVars_empty hempty₁] at hz₁
    rw [(C c₂).eval_eq_zero_iff_eq_definingExpr hl₂,
      AlgExpr.eval_eq_constVal_of_allVars_empty hempty₂, ← hval, hz₁]
  · right; rintro ⟨z, hz₁, hz₂⟩
    rw [(C c₁).eval_eq_zero_iff_eq_definingExpr hl₁,
      AlgExpr.eval_eq_constVal_of_allVars_empty hempty₁] at hz₁
    rw [(C c₂).eval_eq_zero_iff_eq_definingExpr hl₂,
      AlgExpr.eval_eq_constVal_of_allVars_empty hempty₂] at hz₂
    exact hval (hz₁.symm.trans hz₂)

variable [DecidableEq ι]

/-- Single-round `degree1AggregationList` eliminates every fixed variable in `X_sub` from any
expression `e`. -/
theorem notMem_allVars_substExprAlong_degree1_of_mem_fixedVarsIn (C : ι → AlgExpr K X)
    (X_sub : Finset X) (C_sub : Finset ι) (e : AlgExpr K X) {x : X}
    (hx : x ∈ fixedVarsIn C X_sub C_sub) :
    x ∉ (substExprAlong C (degree1AggregationList C X_sub C_sub) e).allVars := by
  obtain ⟨c, hc⟩ := (exists_mem_degree1AggregationList_iff C X_sub C_sub x).mpr
    (mem_fixedVarsIn.mp hx)
  exact notMem_allVars_substExprAlong_of_mem C _ e hc

end FieldCompleteness

end FixedVarCompleteness

/-! ### 3. Single-Round Structural Preservation and End-to-End Reduced-Space NLP Synthesis -/

section SingleRoundPreservationAndNLP

section FieldPreservation

variable {K X ι : Type*} [Field K] [DecidableEq K] [DecidableEq X] [DecidableEq ι]

/-- Single-round LD1 strictly shrinks `allVars` within `e.allVars` without introducing fill-in. -/
theorem allVars_substExprAlong_degree1_subset (C : ι → AlgExpr K X) (X_sub : Finset X)
    (C_sub : Finset ι) (e : AlgExpr K X) :
    (substExprAlong C (degree1AggregationList C X_sub C_sub) e).allVars ⊆
      e.allVars \ ((degree1AggregationList C X_sub C_sub).map Prod.fst).toFinset :=
  allVars_substExprAlong_subset_sdiff_of_fixedVar
    (isValidAggregationList_degree1AggregationList C X_sub C_sub)
    (fun _ hp ↦ isFixedVarConstraint_of_mem_degree1AggregationList hp) e

/-- Single-round LD1 never increases the number of variables in `e`. -/
theorem card_allVars_substExprAlong_degree1_le (C : ι → AlgExpr K X) (X_sub : Finset X)
    (C_sub : Finset ι) (e : AlgExpr K X) :
    (substExprAlong C (degree1AggregationList C X_sub C_sub) e).allVars.card ≤ e.allVars.card :=
  card_allVars_substExprAlong_le_of_fixedVar
    (isValidAggregationList_degree1AggregationList C X_sub C_sub)
    (fun _ hp ↦ isFixedVarConstraint_of_mem_degree1AggregationList hp) e

/-- Single-round LD1 preserves syntactic affineness. -/
theorem isAffine_substExprAlong_degree1 (C : ι → AlgExpr K X) (X_sub : Finset X)
    (C_sub : Finset ι) {e : AlgExpr K X} (he : e.IsAffine) :
    (substExprAlong C (degree1AggregationList C X_sub C_sub) e).IsAffine :=
  isAffine_substExprAlong_of_fixedVar
    (isValidAggregationList_degree1AggregationList C X_sub C_sub)
    (fun _ hp ↦ isFixedVarConstraint_of_mem_degree1AggregationList hp) he

/-- Single-round D2 never increases the number of variables in `e`. -/
theorem card_allVars_substExprAlong_degreeTwo_le (C : ι → AlgExpr K X) (X_sub : Finset X)
    (C_sub : Finset ι) (e : AlgExpr K X) :
    (substExprAlong C (degreeTwoAggregationList C X_sub C_sub) e).allVars.card ≤
      e.allVars.card :=
  card_allVars_substExprAlong_le_of_degree2
    (isValidAggregationList_degreeTwoAggregationList C X_sub C_sub)
    (fun _ hp ↦ isDegree2Constraint_of_mem_degreeTwoAggregationList hp) e

/-- Single-round LD2 never increases the number of variables in `e`. -/
theorem card_allVars_substExprAlong_linearDegreeTwo_le (C : ι → AlgExpr K X) (X_sub : Finset X)
    (C_sub : Finset ι) (e : AlgExpr K X) :
    (substExprAlong C (linearDegreeTwoAggregationList C X_sub C_sub) e).allVars.card ≤
      e.allVars.card :=
  card_allVars_substExprAlong_le_of_linearDegree2
    (isValidAggregationList_linearDegreeTwoAggregationList C X_sub C_sub)
    (fun _ hp ↦ isLinearDegree2Constraint_of_mem_linearDegreeTwoAggregationList hp) e

/-- Single-round LD2 preserves syntactic affineness. -/
theorem isAffine_substExprAlong_linearDegreeTwo (C : ι → AlgExpr K X) (X_sub : Finset X)
    (C_sub : Finset ι) {e : AlgExpr K X} (he : e.IsAffine) :
    (substExprAlong C (linearDegreeTwoAggregationList C X_sub C_sub) e).IsAffine :=
  isAffine_substExprAlong_of_linearDegree2
    (isValidAggregationList_linearDegreeTwoAggregationList C X_sub C_sub)
    (fun _ hp ↦ isLinearDegree2Constraint_of_mem_linearDegreeTwoAggregationList hp) he

end FieldPreservation

section RealEqualCoeffPreservation

variable {X ι : Type*} [DecidableEq X] [DecidableEq ι]

/-- Single-round ECD2 never increases the number of variables in `e`. -/
theorem card_allVars_substExprAlong_equalCoeff_le (C : ι → AlgExpr ℝ X) (X_sub : Finset X)
    (C_sub : Finset ι) (e : AlgExpr ℝ X) :
    (substExprAlong C (equalCoeffAggregationList C X_sub C_sub) e).allVars.card ≤
      e.allVars.card :=
  card_allVars_substExprAlong_le_of_equalCoeff
    (isValidAggregationList_equalCoeffAggregationList C X_sub C_sub)
    (fun _ hp ↦ isEqualCoeffConstraint_of_mem_equalCoeffAggregationList hp) e

/-- Single-round ECD2 preserves syntactic affineness. -/
theorem isAffine_substExprAlong_equalCoeff (C : ι → AlgExpr ℝ X) (X_sub : Finset X)
    (C_sub : Finset ι) {e : AlgExpr ℝ X} (he : e.IsAffine) :
    (substExprAlong C (equalCoeffAggregationList C X_sub C_sub) e).IsAffine :=
  isAffine_substExprAlong_of_equalCoeff
    (fun _ hp ↦ isEqualCoeffConstraint_of_mem_equalCoeffAggregationList hp) he

end RealEqualCoeffPreservation

namespace AlgExprNLP

variable {n mG mH : ℕ} (P : AlgExprNLP n mG mH)
  (X_sub : Finset (Fin n)) (C_sub : Finset (Fin mG))

/-- Validity witness lifting `degree1AggregationList P.eqExpr X_sub C_sub` to `Finset.univ`. -/
theorem isValid_degree1_univ :
    IsValidAggregationList P.eqExpr Finset.univ Finset.univ
      (degree1AggregationList P.eqExpr X_sub C_sub) :=
  (isValidAggregationList_degree1AggregationList P.eqExpr X_sub C_sub).mono
    (Finset.subset_univ _) (Finset.subset_univ _)

/-- Validity witness lifting `degreeTwoAggregationList P.eqExpr X_sub C_sub` to `Finset.univ`. -/
theorem isValid_degreeTwo_univ :
    IsValidAggregationList P.eqExpr Finset.univ Finset.univ
      (degreeTwoAggregationList P.eqExpr X_sub C_sub) :=
  (isValidAggregationList_degreeTwoAggregationList P.eqExpr X_sub C_sub).mono
    (Finset.subset_univ _) (Finset.subset_univ _)

/-- Validity witness lifting `linearDegreeTwoAggregationList P.eqExpr X_sub C_sub` to
`Finset.univ`. -/
theorem isValid_linearDegreeTwo_univ :
    IsValidAggregationList P.eqExpr Finset.univ Finset.univ
      (linearDegreeTwoAggregationList P.eqExpr X_sub C_sub) :=
  (isValidAggregationList_linearDegreeTwoAggregationList P.eqExpr X_sub C_sub).mono
    (Finset.subset_univ _) (Finset.subset_univ _)

/-- Validity witness lifting `equalCoeffAggregationList P.eqExpr X_sub C_sub` to `Finset.univ`. -/
theorem isValid_equalCoeff_univ :
    IsValidAggregationList P.eqExpr Finset.univ Finset.univ
      (equalCoeffAggregationList P.eqExpr X_sub C_sub) :=
  (isValidAggregationList_equalCoeffAggregationList P.eqExpr X_sub C_sub).mono
    (Finset.subset_univ _) (Finset.subset_univ _)

/-- Reduced-space `ConstrainedNLP` induced by single-round LD1 on `(X_sub, C_sub)`. -/
noncomputable def degree1ReducedNLP :
    ConstrainedNLP (remVarSet (degree1AggregationList P.eqExpr X_sub C_sub)).card
      (remConSet (degree1AggregationList P.eqExpr X_sub C_sub)).card
      (mH + (P.toPartitionedNLP (P.isValid_degree1_univ X_sub C_sub)).numAddedIneq) :=
  P.reducedSpaceNLP (P.isValid_degree1_univ X_sub C_sub)

theorem degree1ReducedNLP_def :
    P.degree1ReducedNLP X_sub C_sub = P.reducedSpaceNLP (P.isValid_degree1_univ X_sub C_sub) := by
  rfl

/-- Reduced-space `ConstrainedNLP` induced by single-round D2 on `(X_sub, C_sub)`. -/
noncomputable def degreeTwoReducedNLP :
    ConstrainedNLP (remVarSet (degreeTwoAggregationList P.eqExpr X_sub C_sub)).card
      (remConSet (degreeTwoAggregationList P.eqExpr X_sub C_sub)).card
      (mH + (P.toPartitionedNLP (P.isValid_degreeTwo_univ X_sub C_sub)).numAddedIneq) :=
  P.reducedSpaceNLP (P.isValid_degreeTwo_univ X_sub C_sub)

theorem degreeTwoReducedNLP_def :
    P.degreeTwoReducedNLP X_sub C_sub =
      P.reducedSpaceNLP (P.isValid_degreeTwo_univ X_sub C_sub) := by rfl

/-- Reduced-space `ConstrainedNLP` induced by single-round LD2 on `(X_sub, C_sub)`. -/
noncomputable def linearDegreeTwoReducedNLP :
    ConstrainedNLP (remVarSet (linearDegreeTwoAggregationList P.eqExpr X_sub C_sub)).card
      (remConSet (linearDegreeTwoAggregationList P.eqExpr X_sub C_sub)).card
      (mH + (P.toPartitionedNLP (P.isValid_linearDegreeTwo_univ X_sub C_sub)).numAddedIneq) :=
  P.reducedSpaceNLP (P.isValid_linearDegreeTwo_univ X_sub C_sub)

theorem linearDegreeTwoReducedNLP_def :
    P.linearDegreeTwoReducedNLP X_sub C_sub =
      P.reducedSpaceNLP (P.isValid_linearDegreeTwo_univ X_sub C_sub) := by rfl

/-- Reduced-space `ConstrainedNLP` induced by single-round ECD2 on `(X_sub, C_sub)`. -/
noncomputable def equalCoeffReducedNLP :
    ConstrainedNLP (remVarSet (equalCoeffAggregationList P.eqExpr X_sub C_sub)).card
      (remConSet (equalCoeffAggregationList P.eqExpr X_sub C_sub)).card
      (mH + (P.toPartitionedNLP (P.isValid_equalCoeff_univ X_sub C_sub)).numAddedIneq) :=
  P.reducedSpaceNLP (P.isValid_equalCoeff_univ X_sub C_sub)

theorem equalCoeffReducedNLP_def :
    P.equalCoeffReducedNLP X_sub C_sub =
      P.reducedSpaceNLP (P.isValid_equalCoeff_univ X_sub C_sub) := by rfl

/-- Full-to-reduced feasibility, global optimality, and local optimality equivalences for LD1. -/
theorem degree1ReducedNLP_equivalences
    (u : Fin (remVarSet (degree1AggregationList P.eqExpr X_sub C_sub)).card → ℝ)
    (v : Fin (degree1AggregationList P.eqExpr X_sub C_sub).length → ℝ) :
    let hM := P.isValid_degree1_univ X_sub C_sub
    (P.toConstrainedNLP.IsFeasible (mergeUV hM.nodup_fst u v) ↔
      (P.degree1ReducedNLP X_sub C_sub).IsFeasible u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u) ∧
    (P.toConstrainedNLP.IsGlobalMinimizer (mergeUV hM.nodup_fst u v) ↔
      (P.degree1ReducedNLP X_sub C_sub).IsGlobalMinimizer u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u) ∧
    (P.toConstrainedNLP.IsLocalMinimizer (mergeUV hM.nodup_fst u v) ↔
      (P.degree1ReducedNLP X_sub C_sub).IsLocalMinimizer u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u) :=
  ⟨P.toConstrainedNLP_isFeasible_mergeUV_iff (P.isValid_degree1_univ X_sub C_sub) u v,
    P.toConstrainedNLP_isGlobalMinimizer_mergeUV_iff (P.isValid_degree1_univ X_sub C_sub) u v,
    P.toConstrainedNLP_isLocalMinimizer_mergeUV_iff (P.isValid_degree1_univ X_sub C_sub) u v⟩

/-- Full-to-reduced feasibility, global optimality, and local optimality equivalences for D2. -/
theorem degreeTwoReducedNLP_equivalences
    (u : Fin (remVarSet (degreeTwoAggregationList P.eqExpr X_sub C_sub)).card → ℝ)
    (v : Fin (degreeTwoAggregationList P.eqExpr X_sub C_sub).length → ℝ) :
    let hM := P.isValid_degreeTwo_univ X_sub C_sub
    (P.toConstrainedNLP.IsFeasible (mergeUV hM.nodup_fst u v) ↔
      (P.degreeTwoReducedNLP X_sub C_sub).IsFeasible u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u) ∧
    (P.toConstrainedNLP.IsGlobalMinimizer (mergeUV hM.nodup_fst u v) ↔
      (P.degreeTwoReducedNLP X_sub C_sub).IsGlobalMinimizer u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u) ∧
    (P.toConstrainedNLP.IsLocalMinimizer (mergeUV hM.nodup_fst u v) ↔
      (P.degreeTwoReducedNLP X_sub C_sub).IsLocalMinimizer u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u) :=
  ⟨P.toConstrainedNLP_isFeasible_mergeUV_iff (P.isValid_degreeTwo_univ X_sub C_sub) u v,
    P.toConstrainedNLP_isGlobalMinimizer_mergeUV_iff (P.isValid_degreeTwo_univ X_sub C_sub) u v,
    P.toConstrainedNLP_isLocalMinimizer_mergeUV_iff (P.isValid_degreeTwo_univ X_sub C_sub) u v⟩

/-- Full-to-reduced feasibility, global optimality, and local optimality equivalences for LD2. -/
theorem linearDegreeTwoReducedNLP_equivalences
    (u : Fin (remVarSet (linearDegreeTwoAggregationList P.eqExpr X_sub C_sub)).card → ℝ)
    (v : Fin (linearDegreeTwoAggregationList P.eqExpr X_sub C_sub).length → ℝ) :
    let hM := P.isValid_linearDegreeTwo_univ X_sub C_sub
    (P.toConstrainedNLP.IsFeasible (mergeUV hM.nodup_fst u v) ↔
      (P.linearDegreeTwoReducedNLP X_sub C_sub).IsFeasible u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u) ∧
    (P.toConstrainedNLP.IsGlobalMinimizer (mergeUV hM.nodup_fst u v) ↔
      (P.linearDegreeTwoReducedNLP X_sub C_sub).IsGlobalMinimizer u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u) ∧
    (P.toConstrainedNLP.IsLocalMinimizer (mergeUV hM.nodup_fst u v) ↔
      (P.linearDegreeTwoReducedNLP X_sub C_sub).IsLocalMinimizer u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u) :=
  ⟨P.toConstrainedNLP_isFeasible_mergeUV_iff (P.isValid_linearDegreeTwo_univ X_sub C_sub) u v,
    P.toConstrainedNLP_isGlobalMinimizer_mergeUV_iff
      (P.isValid_linearDegreeTwo_univ X_sub C_sub) u v,
    P.toConstrainedNLP_isLocalMinimizer_mergeUV_iff
      (P.isValid_linearDegreeTwo_univ X_sub C_sub) u v⟩

/-- Full-to-reduced feasibility, global optimality, and local optimality equivalences for ECD2. -/
theorem equalCoeffReducedNLP_equivalences
    (u : Fin (remVarSet (equalCoeffAggregationList P.eqExpr X_sub C_sub)).card → ℝ)
    (v : Fin (equalCoeffAggregationList P.eqExpr X_sub C_sub).length → ℝ) :
    let hM := P.isValid_equalCoeff_univ X_sub C_sub
    (P.toConstrainedNLP.IsFeasible (mergeUV hM.nodup_fst u v) ↔
      (P.equalCoeffReducedNLP X_sub C_sub).IsFeasible u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u) ∧
    (P.toConstrainedNLP.IsGlobalMinimizer (mergeUV hM.nodup_fst u v) ↔
      (P.equalCoeffReducedNLP X_sub C_sub).IsGlobalMinimizer u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u) ∧
    (P.toConstrainedNLP.IsLocalMinimizer (mergeUV hM.nodup_fst u v) ↔
      (P.equalCoeffReducedNLP X_sub C_sub).IsLocalMinimizer u ∧
        v = semilinearElimMap (algAggGDef P.eqExpr hM) u) :=
  ⟨P.toConstrainedNLP_isFeasible_mergeUV_iff (P.isValid_equalCoeff_univ X_sub C_sub) u v,
    P.toConstrainedNLP_isGlobalMinimizer_mergeUV_iff (P.isValid_equalCoeff_univ X_sub C_sub) u v,
    P.toConstrainedNLP_isLocalMinimizer_mergeUV_iff (P.isValid_equalCoeff_univ X_sub C_sub) u v⟩

end AlgExprNLP

end SingleRoundPreservationAndNLP

end Papers.arxiv_2502_13869
