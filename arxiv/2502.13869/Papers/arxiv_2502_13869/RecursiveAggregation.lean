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

public import Papers.arxiv_2502_13869.StructurePreserving

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Round Recursive and Two-Stage Structure-Preserving Variable Aggregation

This module formalizes under standard Lean axioms the multi-round recursive fixed-variable
elimination procedure, the two-stage recursive structure-preserving aggregation procedures
(recursive fixed-variable Stage 1 followed by recursive D2, LD2, or ECD2 Stage 2), fixed-point
termination postconditions, multi-round solution-set and structural preservation invariants, and
concrete multi-round cascading elimination witnesses from Sections 3.2 and 3.3 of
`arXiv:2502.13869v3` ("Variable aggregation for nonlinear optimization problems").

## Main declarations

* Multi-round traces & invariants:
  `Papers.«arxiv-2502.13869».MultiRoundResult`,
  `Papers.«arxiv-2502.13869».MultiRoundResult.append`,
  `Papers.«arxiv-2502.13869».elimDefiningEqs`,
  `Papers.«arxiv-2502.13869».IsStructuredMultiRound`,
  `Papers.«arxiv-2502.13869».IsStructuredMultiRound.zeroSet_iff`,
  `Papers.«arxiv-2502.13869».IsStructuredMultiRound.allVars_subset_sdiff_of_fixedVar`,
  `Papers.«arxiv-2502.13869».IsStructuredMultiRound.card_allVars_le_of_degree2`,
  `Papers.«arxiv-2502.13869».IsStructuredMultiRound.isAffine_of_linearDegree2`.
* Terminating recursive drivers & two-stage procedures:
  `Papers.«arxiv-2502.13869».recursiveAggregateAux`,
  `Papers.«arxiv-2502.13869».recursiveAggregate`,
  `Papers.«arxiv-2502.13869».recursiveAggregate_unfold`,
  `Papers.«arxiv-2502.13869».recursiveAggregate_spec`,
  `Papers.«arxiv-2502.13869».recursiveFixedVarEliminate`,
  `Papers.«arxiv-2502.13869».recursiveFixedVarEliminate_properties`,
  `Papers.«arxiv-2502.13869».twoStageDegreeTwo`,
  `Papers.«arxiv-2502.13869».twoStageDegreeTwo_properties`,
  `Papers.«arxiv-2502.13869».twoStageLinearDegreeTwo`,
  `Papers.«arxiv-2502.13869».twoStageLinearDegreeTwo_properties`,
  `Papers.«arxiv-2502.13869».twoStageEqualCoeff`,
  `Papers.«arxiv-2502.13869».twoStageEqualCoeff_properties`.
* Cascading multi-round elimination witnesses:
  `Papers.«arxiv-2502.13869».cascadingFixedVarSystem`,
  `Papers.«arxiv-2502.13869».cascadingFixedVarSystem_two_rounds`,
  `Papers.«arxiv-2502.13869».cascadingDegree2System`,
  `Papers.«arxiv-2502.13869».cascadingDegree2System_two_rounds`,
  `Papers.«arxiv-2502.13869».cascadingDegree2System_three_rounds`.

## Source correspondence

* Section 3.2 (`\label{sec:fixed_var_elimination}`, lines 782–788): recursive fixed-variable
  elimination until no fixed variables remain (`recursiveFixedVarEliminate`,
  `recursiveFixedVarEliminate_properties`, `cascadingFixedVarSystem_two_rounds`).
* Section 3.3 (`\label{sec:no-fill agg}`, lines 836–854): two-stage structure-preserving
  procedures combining recursive fixed-variable aggregation with recursive two-variable aggregation
  (`twoStageDegreeTwo`, `twoStageLinearDegreeTwo`, `twoStageEqualCoeff`,
  `cascadingDegree2System_two_rounds`, `cascadingDegree2System_three_rounds`).

-/

public section

namespace Papers.arxiv_2502_13869

/-! ### 1. Multi-Round Recursive Aggregation Traces and Structural Invariants -/

section MultiRoundAndTwoStage

/-- Output state of a multi-round recursive variable-aggregation procedure: final substituted
constraint system `sys`, remaining candidate variables `remVars`, remaining candidate constraints
`remCons`, and the chronological sequence `rounds` of per-round elimination lists. -/
structure MultiRoundResult (K X ι : Type*) where
  /-- Final substituted constraint family after all rounds. -/
  sys : ι → AlgExpr K X
  /-- Remaining candidate variables after all rounds. -/
  remVars : Finset X
  /-- Remaining candidate constraint indices after all rounds. -/
  remCons : Finset ι
  /-- Chronological sequence of per-round variable-constraint elimination lists. -/
  rounds : List (List (X × ι))

/-- Sequential composition of two multi-round runs where `r₂` continues from `r₁`'s terminal state.
-/
def MultiRoundResult.append {K X ι : Type*} (r₁ r₂ : MultiRoundResult K X ι) :
    MultiRoundResult K X ι where
  sys := r₂.sys
  remVars := r₂.remVars
  remCons := r₂.remCons
  rounds := r₁.rounds ++ r₂.rounds

@[simp] theorem MultiRoundResult.append_sys {K X ι : Type*} (r₁ r₂ : MultiRoundResult K X ι) :
    (r₁.append r₂).sys = r₂.sys := by rfl

@[simp] theorem MultiRoundResult.append_remVars {K X ι : Type*} (r₁ r₂ : MultiRoundResult K X ι) :
    (r₁.append r₂).remVars = r₂.remVars := by rfl

@[simp] theorem MultiRoundResult.append_remCons {K X ι : Type*} (r₁ r₂ : MultiRoundResult K X ι) :
    (r₁.append r₂).remCons = r₂.remCons := by rfl

@[simp] theorem MultiRoundResult.append_rounds {K X ι : Type*} (r₁ r₂ : MultiRoundResult K X ι) :
    (r₁.append r₂).rounds = r₁.rounds ++ r₂.rounds := by rfl

section StructuredTrace

variable {K X ι : Type*} [Field K] [DecidableEq X]

/-- Per-round defining equations `z x = ((C_round c).definingExpr x).eval z` accumulated across
`rounds`. -/
def elimDefiningEqs (C : ι → AlgExpr K X) : List (List (X × ι)) → (X → K) → Prop
  | [], _ => True
  | M :: rest, z =>
      (∀ p ∈ M, z p.1 = ((C p.2).definingExpr p.1).eval z) ∧
        elimDefiningEqs (substSystem C M) rest z

@[simp] theorem elimDefiningEqs_nil (C : ι → AlgExpr K X) (z : X → K) :
    elimDefiningEqs C [] z := trivial

@[simp] theorem elimDefiningEqs_cons (C : ι → AlgExpr K X) (M : List (X × ι))
    (rest : List (List (X × ι))) (z : X → K) :
    elimDefiningEqs C (M :: rest) z ↔
      (∀ p ∈ M, z p.1 = ((C p.2).definingExpr p.1).eval z) ∧
        elimDefiningEqs (substSystem C M) rest z := by rfl

variable [DecidableEq K] [DecidableEq ι]

/-- Inductive validity and per-round structural predicate for a multi-round elimination sequence
`rounds` starting from `(C, X_sub, C_sub)`. -/
def IsStructuredMultiRound (P : AlgExpr K X → Prop) (C : ι → AlgExpr K X)
    (X_sub : Finset X) (C_sub : Finset ι) : List (List (X × ι)) → Prop
  | [] => True
  | M :: rest =>
      IsValidAggregationList C X_sub C_sub M ∧ (∀ p ∈ M, P (C p.2)) ∧
        IsStructuredMultiRound P (substSystem C M)
          (X_sub \ (M.map Prod.fst).toFinset) (C_sub \ (M.map Prod.snd).toFinset) rest

@[simp] theorem isStructuredMultiRound_nil (P : AlgExpr K X → Prop) (C : ι → AlgExpr K X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    IsStructuredMultiRound P C X_sub C_sub [] := trivial

@[simp] theorem isStructuredMultiRound_cons (P : AlgExpr K X → Prop) (C : ι → AlgExpr K X)
    (X_sub : Finset X) (C_sub : Finset ι) (M : List (X × ι)) (rest : List (List (X × ι))) :
    IsStructuredMultiRound P C X_sub C_sub (M :: rest) ↔
      IsValidAggregationList C X_sub C_sub M ∧ (∀ p ∈ M, P (C p.2)) ∧
        IsStructuredMultiRound P (substSystem C M)
          (X_sub \ (M.map Prod.fst).toFinset) (C_sub \ (M.map Prod.snd).toFinset) rest := by rfl

/-- Monotonicity of `IsStructuredMultiRound` in the structural constraint predicate `P`. -/
theorem IsStructuredMultiRound.mono {P₁ P₂ : AlgExpr K X → Prop} (himp : ∀ e, P₁ e → P₂ e)
    {C : ι → AlgExpr K X} {X_sub : Finset X} {C_sub : Finset ι} {rounds : List (List (X × ι))}
    (h : IsStructuredMultiRound P₁ C X_sub C_sub rounds) :
    IsStructuredMultiRound P₂ C X_sub C_sub rounds := by
  induction rounds generalizing C X_sub C_sub with
  | nil => trivial
  | cons M rest ih => exact ⟨h.1, fun p hp ↦ himp _ (h.2.1 p hp), ih h.2.2⟩

private theorem finset_sdiff_sdiff {α : Type*} [DecidableEq α] (s a b : Finset α) :
    (s \ a) \ b = s \ (a ∪ b) := by ext x; simp [and_assoc]

/-- Concatenation of two structured multi-round traces preserves `IsStructuredMultiRound`. -/
theorem IsStructuredMultiRound.append {P : AlgExpr K X → Prop} {C : ι → AlgExpr K X}
    {X_sub : Finset X} {C_sub : Finset ι} {rounds₁ rounds₂ : List (List (X × ι))}
    (h₁ : IsStructuredMultiRound P C X_sub C_sub rounds₁)
    (h₂ : IsStructuredMultiRound P (substSystem C rounds₁.flatten)
      (X_sub \ (rounds₁.flatten.map Prod.fst).toFinset)
      (C_sub \ (rounds₁.flatten.map Prod.snd).toFinset) rounds₂) :
    IsStructuredMultiRound P C X_sub C_sub (rounds₁ ++ rounds₂) := by
  induction rounds₁ generalizing C X_sub C_sub with
  | nil => simpa using h₂
  | cons M rest ih =>
    refine ⟨h₁.1, h₁.2.1, ih h₁.2.2 ?_⟩
    simpa only [List.flatten_cons, substSystem_append, List.map_append, List.toFinset_append,
      finset_sdiff_sdiff] using h₂

/-- Every pair `(x, c)` in `rounds.flatten` lies in `X_sub × C_sub`, with distinct eliminated
variables and distinct eliminated constraints across all rounds. -/
theorem IsStructuredMultiRound.nodup_and_mem {P : AlgExpr K X → Prop} {C : ι → AlgExpr K X}
    {X_sub : Finset X} {C_sub : Finset ι} {rounds : List (List (X × ι))}
    (h : IsStructuredMultiRound P C X_sub C_sub rounds) :
    (rounds.flatten.map Prod.fst).Nodup ∧ (rounds.flatten.map Prod.snd).Nodup ∧
      ∀ p ∈ rounds.flatten, p.1 ∈ X_sub ∧ p.2 ∈ C_sub := by
  induction rounds generalizing C X_sub C_sub with
  | nil => simp
  | cons M rest ih =>
    obtain ⟨hM, _, hrest⟩ := h
    obtain ⟨hnd_fst, hnd_snd, hmem_rest⟩ := ih hrest
    simp only [List.flatten_cons, List.map_append, List.nodup_append, List.mem_append]
    refine ⟨⟨hM.nodup_fst, hnd_fst, fun x hx₁ y hy₂ hxy ↦ ?_⟩,
      ⟨hM.nodup_snd, hnd_snd, fun c hc₁ d hd₂ hcd ↦ ?_⟩, ?_⟩
    · subst hxy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy₂
      exact (Finset.mem_sdiff.mp (hmem_rest q hq).1).2 (List.mem_toFinset.mpr hx₁)
    · subst hcd
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd₂
      exact (Finset.mem_sdiff.mp (hmem_rest q hq).2).2 (List.mem_toFinset.mpr hc₁)
    · rintro p (hpM | hpR)
      · exact ⟨hM.fst_mem hpM, hM.snd_mem hpM⟩
      · exact ⟨(Finset.mem_sdiff.mp (hmem_rest p hpR).1).1,
          (Finset.mem_sdiff.mp (hmem_rest p hpR).2).1⟩

/-- **Multi-round evaluation and defining-equation equivalence**: along any valid multi-round
sequence `rounds`, `elimDefiningEqs C rounds z` holds if and only if `(C p.2).eval z = 0` for all
`p ∈ rounds.flatten`, and under this condition `(substExprAlong C rounds.flatten e).eval z =
e.eval z` for every expression `e`. -/
theorem IsStructuredMultiRound.elimDefiningEqs_iff_and_eval_eq {P : AlgExpr K X → Prop}
    {C : ι → AlgExpr K X} {X_sub : Finset X} {C_sub : Finset ι} {rounds : List (List (X × ι))}
    (h : IsStructuredMultiRound P C X_sub C_sub rounds) (z : X → K) :
    (elimDefiningEqs C rounds z ↔ ∀ p ∈ rounds.flatten, (C p.2).eval z = 0) ∧
      ((∀ p ∈ rounds.flatten, (C p.2).eval z = 0) →
        ∀ e : AlgExpr K X, (substExprAlong C rounds.flatten e).eval z = e.eval z) := by
  induction rounds generalizing C X_sub C_sub with
  | nil => simp
  | cons M rest ih =>
    obtain ⟨hM, _, hrest⟩ := h
    obtain ⟨hiff_rest, heval_rest⟩ := ih hrest
    have hM_def : (∀ p ∈ M, z p.1 = ((C p.2).definingExpr p.1).eval z) ↔
        ∀ p ∈ M, (C p.2).eval z = 0 :=
      forall₂_congr fun p hp ↦
        ((C p.2).eval_eq_zero_iff_eq_definingExpr (hM.mem_linearVars hp) z).symm
    have hbridge : ∀ hzM : ∀ p ∈ M, (C p.2).eval z = 0,
        (∀ q ∈ rest.flatten, (substSystem C M q.2).eval z = 0) ↔
          ∀ q ∈ rest.flatten, (C q.2).eval z = 0 :=
      fun hzM ↦ forall₂_congr fun q _ ↦ by
        rw [substSystem_eq_substExprAlong, eval_substExprAlong_eq_of_eval_eq_zero hM _ hzM]
    refine ⟨?_, fun hz e ↦ ?_⟩
    · rw [elimDefiningEqs_cons, hM_def, hiff_rest, List.flatten_cons]
      simp only [List.mem_append, or_imp, forall_and]
      exact and_congr_right hbridge
    · simp only [List.flatten_cons, List.mem_append, or_imp, forall_and] at hz
      rw [List.flatten_cons, substExprAlong_append,
        heval_rest ((hbridge hz.1).mpr hz.2),
        eval_substExprAlong_eq_of_eval_eq_zero hM e hz.1]

/-- **Global multi-round zero-set equivalence**: `z` satisfies all constraints `c ∈ C_sub` of `C`
if and only if `z` satisfies all remaining substituted constraints and `elimDefiningEqs C rounds z`.
-/
theorem IsStructuredMultiRound.zeroSet_iff {P : AlgExpr K X → Prop}
    {C : ι → AlgExpr K X} {X_sub : Finset X} {C_sub : Finset ι} {rounds : List (List (X × ι))}
    (h : IsStructuredMultiRound P C X_sub C_sub rounds) (z : X → K) :
    (∀ c ∈ C_sub, (C c).eval z = 0) ↔
      (∀ c ∈ C_sub \ (rounds.flatten.map Prod.snd).toFinset,
        (substSystem C rounds.flatten c).eval z = 0) ∧
        elimDefiningEqs C rounds z := by
  obtain ⟨hdef_iff, heval_eq⟩ := h.elimDefiningEqs_iff_and_eval_eq z
  obtain ⟨-, -, hmem⟩ := h.nodup_and_mem
  rw [hdef_iff]
  constructor
  · intro hz
    have hz_elim : ∀ p ∈ rounds.flatten, (C p.2).eval z = 0 := fun p hp ↦ hz p.2 (hmem p hp).2
    refine ⟨fun c hc ↦ ?_, hz_elim⟩
    rw [substSystem_eq_substExprAlong, heval_eq hz_elim]
    exact hz c (Finset.mem_sdiff.mp hc).1
  · rintro ⟨hz_rem, hz_elim⟩ c hc
    by_cases hcelim : c ∈ (rounds.flatten.map Prod.snd).toFinset
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcelim)
      exact hz_elim p hp
    · have hc_rem := hz_rem c (Finset.mem_sdiff.mpr ⟨hc, hcelim⟩)
      rwa [substSystem_eq_substExprAlong, heval_eq hz_elim] at hc_rem

/-- Multi-round fixed-variable elimination introduces zero fill-in. -/
theorem IsStructuredMultiRound.allVars_subset_sdiff_of_fixedVar {C : ι → AlgExpr K X}
    {X_sub : Finset X} {C_sub : Finset ι} {rounds : List (List (X × ι))}
    (h : IsStructuredMultiRound IsFixedVarConstraint C X_sub C_sub rounds) (e : AlgExpr K X) :
    (substExprAlong C rounds.flatten e).allVars ⊆
      e.allVars \ (rounds.flatten.map Prod.fst).toFinset := by
  induction rounds generalizing C X_sub C_sub e with
  | nil => simp
  | cons M rest ih =>
    obtain ⟨hM, hFix, hrest⟩ := h
    rw [List.flatten_cons, substExprAlong_append]
    intro x hx
    have hx_rest := Finset.mem_sdiff.mp (ih hrest (substExprAlong C M e) hx)
    have hx_M := Finset.mem_sdiff.mp (allVars_substExprAlong_subset_sdiff_of_fixedVar hM hFix e
      hx_rest.1)
    rw [Finset.mem_sdiff, List.map_append, List.toFinset_append, Finset.mem_union, not_or]
    exact ⟨hx_M.1, hx_M.2, hx_rest.2⟩

/-- Multi-round degree-2 elimination never increases `allVars.card` on any expression `e`. -/
theorem IsStructuredMultiRound.card_allVars_le_of_degree2 {C : ι → AlgExpr K X}
    {X_sub : Finset X} {C_sub : Finset ι} {rounds : List (List (X × ι))}
    (h : IsStructuredMultiRound IsDegree2Constraint C X_sub C_sub rounds) (e : AlgExpr K X) :
    (substExprAlong C rounds.flatten e).allVars.card ≤ e.allVars.card := by
  induction rounds generalizing C X_sub C_sub e with
  | nil => simp
  | cons M rest ih =>
    obtain ⟨hM, hD2, hrest⟩ := h
    rw [List.flatten_cons, substExprAlong_append]
    exact (ih hrest _).trans (card_allVars_substExprAlong_le_of_degree2 hM hD2 e)

/-- Multi-round linear degree-2 elimination preserves syntactic affineness across all rounds. -/
theorem IsStructuredMultiRound.isAffine_of_linearDegree2 {C : ι → AlgExpr K X}
    {X_sub : Finset X} {C_sub : Finset ι} {rounds : List (List (X × ι))}
    (h : IsStructuredMultiRound IsLinearDegree2Constraint C X_sub C_sub rounds)
    {e : AlgExpr K X} (he : e.IsAffine) :
    (substExprAlong C rounds.flatten e).IsAffine := by
  induction rounds generalizing C X_sub C_sub e with
  | nil => simpa using he
  | cons M rest ih =>
    obtain ⟨hM, hLD2, hrest⟩ := h
    rw [List.flatten_cons, substExprAlong_append]
    exact ih hrest (isAffine_substExprAlong_of_linearDegree2 hM hLD2 he)

end StructuredTrace

/-! ### 2. Terminating Multi-Round Driver and Two-Stage Structure-Preserving Procedures -/

section RecursiveDriver

variable {K X ι : Type*} [Field K] [DecidableEq X] [DecidableEq ι]

/-- Fuel-bounded auxiliary multi-round driver iterating `step` until `step` returns `[]` or fuel
exhausts. -/
def recursiveAggregateAux (step : (ι → AlgExpr K X) → Finset X → Finset ι → List (X × ι)) :
    ℕ → (ι → AlgExpr K X) → Finset X → Finset ι → MultiRoundResult K X ι
  | 0, C_curr, X_rem, C_rem => ⟨C_curr, X_rem, C_rem, []⟩
  | fuel + 1, C_curr, X_rem, C_rem =>
      let M := step C_curr X_rem C_rem
      if M.isEmpty then ⟨C_curr, X_rem, C_rem, []⟩
      else
        let next := recursiveAggregateAux step fuel (substSystem C_curr M)
          (X_rem \ (M.map Prod.fst).toFinset) (C_rem \ (M.map Prod.snd).toFinset)
        ⟨next.sys, next.remVars, next.remCons, M :: next.rounds⟩

/-- Terminating multi-round variable-aggregation driver seeded with exact fuel `X_sub.card`. -/
def recursiveAggregate (step : (ι → AlgExpr K X) → Finset X → Finset ι → List (X × ι))
    (C : ι → AlgExpr K X) (X_sub : Finset X) (C_sub : Finset ι) : MultiRoundResult K X ι :=
  recursiveAggregateAux step X_sub.card C X_sub C_sub

theorem recursiveAggregate_def (step : (ι → AlgExpr K X) → Finset X → Finset ι → List (X × ι))
    (C : ι → AlgExpr K X) (X_sub : Finset X) (C_sub : Finset ι) :
    recursiveAggregate step C X_sub C_sub =
      recursiveAggregateAux step X_sub.card C X_sub C_sub := by rfl

variable [DecidableEq K]

omit [DecidableEq ι] in
private theorem card_sdiff_lt_of_valid_nonempty {C : ι → AlgExpr K X} {X_sub : Finset X}
    {C_sub : Finset ι} {M : List (X × ι)} (hM : IsValidAggregationList C X_sub C_sub M)
    (hne : M ≠ []) : (X_sub \ (M.map Prod.fst).toFinset).card < X_sub.card := by
  rcases M with _ | ⟨p, tl⟩
  · exact absurd rfl hne
  · refine Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩)
    have hpX : p.1 ∈ X_sub := hM.fst_mem List.mem_cons_self
    rw [← heq, Finset.mem_sdiff] at hpX
    exact hpX.2 (List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self))

private theorem recursiveAggregateAux_eq_of_card_le
    {step : (ι → AlgExpr K X) → Finset X → Finset ι → List (X × ι)}
    (hstep : ∀ C' X' C_s', IsValidAggregationList C' X' C_s' (step C' X' C_s')) :
    ∀ {fuel₁ fuel₂ : ℕ} (C_curr : ι → AlgExpr K X) (X_rem : Finset X) (C_rem : Finset ι),
      X_rem.card ≤ fuel₁ → X_rem.card ≤ fuel₂ →
      recursiveAggregateAux step fuel₁ C_curr X_rem C_rem =
        recursiveAggregateAux step fuel₂ C_curr X_rem C_rem
  | 0, 0, _, _, _, _, _ => rfl
  | 0, _ + 1, C_curr, X_rem, C_rem, h₁, _ => by
      rcases Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h₁) with rfl
      have hlen := (hstep C_curr ∅ C_rem).length_le_min
      simp only [Finset.card_empty, Nat.zero_min, Nat.le_zero] at hlen
      simp [recursiveAggregateAux, List.eq_nil_of_length_eq_zero hlen]
  | _ + 1, 0, C_curr, X_rem, C_rem, _, h₂ => by
      rcases Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h₂) with rfl
      have hlen := (hstep C_curr ∅ C_rem).length_le_min
      simp only [Finset.card_empty, Nat.zero_min, Nat.le_zero] at hlen
      simp [recursiveAggregateAux, List.eq_nil_of_length_eq_zero hlen]
  | _ + 1, _ + 1, C_curr, X_rem, C_rem, h₁, h₂ => by
      simp only [recursiveAggregateAux]
      split_ifs with hemp
      · rfl
      · have hlt := card_sdiff_lt_of_valid_nonempty (hstep C_curr X_rem C_rem) (by simpa using hemp)
        rw [recursiveAggregateAux_eq_of_card_le hstep _ _ _ (Nat.le_of_lt_succ (hlt.trans_le h₁))
          (Nat.le_of_lt_succ (hlt.trans_le h₂))]

/-- Exact fuel-free unfolding equation for `recursiveAggregate` under any valid `step` rule. -/
theorem recursiveAggregate_unfold
    {step : (ι → AlgExpr K X) → Finset X → Finset ι → List (X × ι)}
    (hstep : ∀ C' X' C_s', IsValidAggregationList C' X' C_s' (step C' X' C_s'))
    (C : ι → AlgExpr K X) (X_sub : Finset X) (C_sub : Finset ι) :
    recursiveAggregate step C X_sub C_sub =
      let M := step C X_sub C_sub
      if M = [] then ⟨C, X_sub, C_sub, []⟩
      else
        let next := recursiveAggregate step (substSystem C M)
          (X_sub \ (M.map Prod.fst).toFinset) (C_sub \ (M.map Prod.snd).toFinset)
        ⟨next.sys, next.remVars, next.remCons, M :: next.rounds⟩ := by
  rw [recursiveAggregate_def,
    recursiveAggregateAux_eq_of_card_le hstep C X_sub C_sub le_rfl (Nat.le_succ _)]
  simp only [recursiveAggregateAux, List.isEmpty_iff]
  split_ifs with hnil
  · rfl
  · have hlt := card_sdiff_lt_of_valid_nonempty (hstep C X_sub C_sub) hnil
    rw [recursiveAggregate_def,
      recursiveAggregateAux_eq_of_card_le hstep _ _ _ (Nat.le_of_lt_succ (hlt.trans_le
        (Nat.le_succ _))) le_rfl]

/-- **Universal Properties of `recursiveAggregate`**: fixed-point postcondition `step r.sys ... =
[]`, nonempty rounds, `IsStructuredMultiRound P`, and exact expression of `r.sys`, `r.remVars`, and
`r.remCons` in terms of `r.rounds.flatten`. -/
theorem recursiveAggregate_spec {P : AlgExpr K X → Prop}
    {step : (ι → AlgExpr K X) → Finset X → Finset ι → List (X × ι)}
    (hstep : ∀ C' X' C_s', IsValidAggregationList C' X' C_s' (step C' X' C_s'))
    (hP : ∀ C' X' C_s', ∀ p ∈ step C' X' C_s', P (C' p.2))
    (C : ι → AlgExpr K X) (X_sub : Finset X) (C_sub : Finset ι) :
    let r := recursiveAggregate step C X_sub C_sub
    step r.sys r.remVars r.remCons = [] ∧
      (∀ M ∈ r.rounds, M ≠ []) ∧
      IsStructuredMultiRound P C X_sub C_sub r.rounds ∧
      r.sys = substSystem C r.rounds.flatten ∧
      r.remVars = X_sub \ (r.rounds.flatten.map Prod.fst).toFinset ∧
      r.remCons = C_sub \ (r.rounds.flatten.map Prod.snd).toFinset := by
  suffices ∀ (fuel : ℕ) (C_curr : ι → AlgExpr K X) (X_rem : Finset X) (C_rem : Finset ι),
      X_rem.card ≤ fuel →
      let r := recursiveAggregateAux step fuel C_curr X_rem C_rem
      step r.sys r.remVars r.remCons = [] ∧ (∀ M ∈ r.rounds, M ≠ []) ∧
        IsStructuredMultiRound P C_curr X_rem C_rem r.rounds ∧
        r.sys = substSystem C_curr r.rounds.flatten ∧
        r.remVars = X_rem \ (r.rounds.flatten.map Prod.fst).toFinset ∧
        r.remCons = C_rem \ (r.rounds.flatten.map Prod.snd).toFinset from
    this X_sub.card C X_sub C_sub le_rfl
  intro fuel; induction fuel with
  | zero =>
    intro C_curr X_rem C_rem hle
    rcases Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle) with rfl
    have hlen := (hstep C_curr ∅ C_rem).length_le_min
    simp only [Finset.card_empty, Nat.zero_min, Nat.le_zero] at hlen
    simp [recursiveAggregateAux, List.eq_nil_of_length_eq_zero hlen]
  | succ fuel ih =>
    intro C_curr X_rem C_rem hle
    simp only [recursiveAggregateAux, List.isEmpty_iff]
    split_ifs with hnil
    · simp [hnil]
    · have hlt := card_sdiff_lt_of_valid_nonempty (hstep C_curr X_rem C_rem) hnil
      obtain ⟨hfp, hne, hstr, hsys, hvars, hcons⟩ := ih (substSystem C_curr
        (step C_curr X_rem C_rem)) (X_rem \ ((step C_curr X_rem C_rem).map Prod.fst).toFinset)
        (C_rem \ ((step C_curr X_rem C_rem).map Prod.snd).toFinset)
        (Nat.le_of_lt_succ (hlt.trans_le hle))
      refine ⟨hfp, fun M hM ↦ ?_, ⟨hstep _ _ _, hP _ _ _, hstr⟩, ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hM with rfl | hM'; exacts [hnil, hne M hM']
      · simp only [List.flatten_cons, substSystem_append, hsys]
      · simp only [List.flatten_cons, List.map_append, List.toFinset_append,
          finset_sdiff_sdiff, hvars]
      · simp only [List.flatten_cons, List.map_append, List.toFinset_append,
          finset_sdiff_sdiff, hcons]

/-- Recursive fixed-variable elimination procedure iterating `degree1AggregationList` until no
fixed variables remain in `remVars`. -/
noncomputable def recursiveFixedVarEliminate (C : ι → AlgExpr K X) (X_sub : Finset X)
    (C_sub : Finset ι) : MultiRoundResult K X ι :=
  recursiveAggregate degree1AggregationList C X_sub C_sub

theorem recursiveFixedVarEliminate_def (C : ι → AlgExpr K X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    recursiveFixedVarEliminate C X_sub C_sub =
      recursiveAggregate degree1AggregationList C X_sub C_sub := by rfl

/-- Two-stage incidence-preserving D2 aggregation procedure (`recursiveFixedVarEliminate` followed
by recursive `degreeTwoAggregationList`). -/
noncomputable def twoStageDegreeTwo (C : ι → AlgExpr K X) (X_sub : Finset X)
    (C_sub : Finset ι) : MultiRoundResult K X ι :=
  let r₁ := recursiveFixedVarEliminate C X_sub C_sub
  r₁.append (recursiveAggregate degreeTwoAggregationList r₁.sys r₁.remVars r₁.remCons)

theorem twoStageDegreeTwo_def (C : ι → AlgExpr K X) (X_sub : Finset X) (C_sub : Finset ι) :
    twoStageDegreeTwo C X_sub C_sub =
      (recursiveFixedVarEliminate C X_sub C_sub).append
        (recursiveAggregate degreeTwoAggregationList
          (recursiveFixedVarEliminate C X_sub C_sub).sys
          (recursiveFixedVarEliminate C X_sub C_sub).remVars
          (recursiveFixedVarEliminate C X_sub C_sub).remCons) := by rfl

/-- Two-stage linearity-preserving LD2 aggregation procedure (`recursiveFixedVarEliminate` followed
by recursive `linearDegreeTwoAggregationList`). -/
noncomputable def twoStageLinearDegreeTwo (C : ι → AlgExpr K X) (X_sub : Finset X)
    (C_sub : Finset ι) : MultiRoundResult K X ι :=
  let r₁ := recursiveFixedVarEliminate C X_sub C_sub
  r₁.append (recursiveAggregate linearDegreeTwoAggregationList r₁.sys r₁.remVars r₁.remCons)

theorem twoStageLinearDegreeTwo_def (C : ι → AlgExpr K X) (X_sub : Finset X) (C_sub : Finset ι) :
    twoStageLinearDegreeTwo C X_sub C_sub =
      (recursiveFixedVarEliminate C X_sub C_sub).append
        (recursiveAggregate linearDegreeTwoAggregationList
          (recursiveFixedVarEliminate C X_sub C_sub).sys
          (recursiveFixedVarEliminate C X_sub C_sub).remVars
          (recursiveFixedVarEliminate C X_sub C_sub).remCons) := by rfl

private theorem twoStage_core_spec {P : AlgExpr K X → Prop}
    {step₂ : (ι → AlgExpr K X) → Finset X → Finset ι → List (X × ι)}
    (himp : ∀ e, IsFixedVarConstraint e → P e)
    (hstep₂ : ∀ C' X' C_s', IsValidAggregationList C' X' C_s' (step₂ C' X' C_s'))
    (hP₂ : ∀ C' X' C_s', ∀ p ∈ step₂ C' X' C_s', P (C' p.2))
    (C : ι → AlgExpr K X) (X_sub : Finset X) (C_sub : Finset ι) :
    let r₁ := recursiveFixedVarEliminate C X_sub C_sub
    let r := r₁.append (recursiveAggregate step₂ r₁.sys r₁.remVars r₁.remCons)
    step₂ r.sys r.remVars r.remCons = [] ∧
      IsStructuredMultiRound P C X_sub C_sub r.rounds ∧
      r.sys = substSystem C r.rounds.flatten ∧
      (∀ p ∈ r.rounds.flatten, ∀ d : ι, p.1 ∉ (r.sys d).allVars) ∧
      (∀ z : X → K, elimDefiningEqs C r.rounds z → ∀ d : ι, (r.sys d).eval z = (C d).eval z) ∧
      (∀ z : X → K, (∀ c ∈ C_sub, (C c).eval z = 0) ↔
        (∀ c ∈ r.remCons, (r.sys c).eval z = 0) ∧ elimDefiningEqs C r.rounds z) := by
  dsimp only; rw [recursiveFixedVarEliminate_def]
  obtain ⟨-, -, hstr₁, hsys₁, hvars₁, hcons₁⟩ := recursiveAggregate_spec
    isValidAggregationList_degree1AggregationList
    (fun _ _ _ _ hp ↦ isFixedVarConstraint_of_mem_degree1AggregationList hp) C X_sub C_sub
  set r₁ := recursiveAggregate degree1AggregationList C X_sub C_sub
  obtain ⟨hfp₂, -, hstr₂, hsys₂, -, hcons₂⟩ := recursiveAggregate_spec hstep₂ hP₂
    r₁.sys r₁.remVars r₁.remCons
  set r₂ := recursiveAggregate step₂ r₁.sys r₁.remVars r₁.remCons
  have hstr_all : IsStructuredMultiRound P C X_sub C_sub (r₁.rounds ++ r₂.rounds) :=
    (hstr₁.mono himp).append (by rwa [← hsys₁, ← hvars₁, ← hcons₁])
  have hsys_all : r₂.sys = substSystem C (r₁.rounds ++ r₂.rounds).flatten := by
    rw [List.flatten_append, substSystem_append, ← hsys₁, hsys₂]
  have hcons_all :
      r₂.remCons = C_sub \ ((r₁.rounds ++ r₂.rounds).flatten.map Prod.snd).toFinset := by
    rw [hcons₂, hcons₁, List.flatten_append, List.map_append, List.toFinset_append,
      finset_sdiff_sdiff]
  simp only [MultiRoundResult.append_sys, MultiRoundResult.append_remVars,
    MultiRoundResult.append_remCons, MultiRoundResult.append_rounds]
  refine ⟨hfp₂, hstr_all, hsys_all, fun p hp d ↦ ?_, fun z hz d ↦ ?_, fun z ↦ ?_⟩
  · rw [hsys_all, substSystem_eq_substExprAlong]
    exact notMem_allVars_substExprAlong_of_mem C _ _ hp
  · obtain ⟨hiff, heval⟩ := hstr_all.elimDefiningEqs_iff_and_eval_eq z
    rw [hsys_all, substSystem_eq_substExprAlong]
    exact heval (hiff.mp hz) (C d)
  · rw [hcons_all, hsys_all]; exact hstr_all.zeroSet_iff z

/-- **Complete specification of `recursiveFixedVarEliminate`**: zero remaining fixed variables in
`remVars`, complete variable elimination across all rounds, solution-set invariance, zero fill-in,
variable-count non-increase, and syntactic affineness preservation. -/
theorem recursiveFixedVarEliminate_properties (C : ι → AlgExpr K X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    let r := recursiveFixedVarEliminate C X_sub C_sub
    (∀ c ∈ filterConstraintsFixedVar r.sys r.remCons, ∀ x ∈ r.remVars,
      x ∉ (r.sys c).linearVars ∧ x ∉ (r.sys c).allVars) ∧
      fixedVarsIn r.sys r.remVars r.remCons = ∅ ∧
      (∀ p ∈ r.rounds.flatten, ∀ d : ι, p.1 ∉ (r.sys d).allVars) ∧
      (∀ z : X → K, elimDefiningEqs C r.rounds z → ∀ d : ι, (r.sys d).eval z = (C d).eval z) ∧
      (∀ z : X → K, (∀ c ∈ C_sub, (C c).eval z = 0) ↔
        (∀ c ∈ r.remCons, (r.sys c).eval z = 0) ∧ elimDefiningEqs C r.rounds z) ∧
      (∀ d : ι, (r.sys d).allVars ⊆ (C d).allVars \ (r.rounds.flatten.map Prod.fst).toFinset ∧
        (r.sys d).allVars.card ≤ (C d).allVars.card ∧
        ((C d).IsAffine → (r.sys d).IsAffine)) := by
  dsimp only; rw [recursiveFixedVarEliminate_def]
  obtain ⟨hfp, -, hstr, hsys, -, hcons⟩ := recursiveAggregate_spec
    isValidAggregationList_degree1AggregationList
    (fun _ _ _ _ hp ↦ isFixedVarConstraint_of_mem_degree1AggregationList hp) C X_sub C_sub
  set r := recursiveAggregate degree1AggregationList C X_sub C_sub
  rw [degree1AggregationList_def] at hfp
  have hno_lin := (linearMatchingAggregationList_eq_nil_iff _ _ _).mp hfp
  have hno_both : ∀ c ∈ filterConstraintsFixedVar r.sys r.remCons, ∀ x ∈ r.remVars,
      x ∉ (r.sys c).linearVars ∧ x ∉ (r.sys c).allVars := fun c hc x hx ↦
    ⟨hno_lin c hc x hx, (mem_filterConstraintsFixedVar.mp hc).2.linearVars_eq_allVars ▸
      hno_lin c hc x hx⟩
  have hfix_empty : fixedVarsIn r.sys r.remVars r.remCons = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      obtain ⟨hx_rem, c, hc, hx_all⟩ := mem_fixedVarsIn.mp hx
      exact (hno_both c hc x hx_rem).2 hx_all
  refine ⟨hno_both, hfix_empty, fun p hp d ↦ ?_, fun z hz d ↦ ?_, fun z ↦ ?_, fun d ↦ ?_⟩
  · rw [hsys, substSystem_eq_substExprAlong]
    exact notMem_allVars_substExprAlong_of_mem C _ _ hp
  · obtain ⟨hiff, heval⟩ := hstr.elimDefiningEqs_iff_and_eval_eq z
    rw [hsys, substSystem_eq_substExprAlong]; exact heval (hiff.mp hz) (C d)
  · rw [hcons, hsys]; exact hstr.zeroSet_iff z
  · rw [hsys, substSystem_eq_substExprAlong]
    exact ⟨hstr.allVars_subset_sdiff_of_fixedVar (C d),
      (hstr.mono fun _ h ↦
        h.isLinearDegree2Constraint.isDegree2Constraint).card_allVars_le_of_degree2 (C d),
      (hstr.mono fun _ h ↦ h.isLinearDegree2Constraint).isAffine_of_linearDegree2⟩

/-- **Complete specification of `twoStageDegreeTwo`**: fixed-point postcondition on degree-2 linear
variables, complete variable elimination across both stages, solution-set invariance, and universal
variable-count non-increase `(r.sys d).allVars.card ≤ (C d).allVars.card`. -/
theorem twoStageDegreeTwo_properties (C : ι → AlgExpr K X) (X_sub : Finset X) (C_sub : Finset ι) :
    let r := twoStageDegreeTwo C X_sub C_sub
    (∀ c ∈ filterConstraintsDegree2 r.sys r.remCons, ∀ x ∈ r.remVars,
      x ∉ (r.sys c).linearVars) ∧
      (∀ p ∈ r.rounds.flatten, ∀ d : ι, p.1 ∉ (r.sys d).allVars) ∧
      (∀ z : X → K, elimDefiningEqs C r.rounds z → ∀ d : ι, (r.sys d).eval z = (C d).eval z) ∧
      (∀ z : X → K, (∀ c ∈ C_sub, (C c).eval z = 0) ↔
        (∀ c ∈ r.remCons, (r.sys c).eval z = 0) ∧ elimDefiningEqs C r.rounds z) ∧
      (∀ d : ι, (r.sys d).allVars.card ≤ (C d).allVars.card) := by
  dsimp only; rw [twoStageDegreeTwo_def]
  obtain ⟨hfp, hstr, hsys, helim, heval, hzero⟩ := twoStage_core_spec
    (fun _ h ↦ h.isLinearDegree2Constraint.isDegree2Constraint)
    isValidAggregationList_degreeTwoAggregationList
    (fun _ _ _ _ hp ↦ isDegree2Constraint_of_mem_degreeTwoAggregationList hp) C X_sub C_sub
  rw [degreeTwoAggregationList_def] at hfp
  refine ⟨(linearMatchingAggregationList_eq_nil_iff _ _ _).mp hfp, helim, heval, hzero, fun d ↦ ?_⟩
  rw [MultiRoundResult.append_sys] at hsys ⊢
  rw [hsys, substSystem_eq_substExprAlong]
  exact hstr.card_allVars_le_of_degree2 (C d)

/-- **Complete specification of `twoStageLinearDegreeTwo`**: fixed-point postcondition on linear
degree-2 constraints, complete variable elimination, solution-set invariance, universal
variable-count non-increase, and syntactic affineness preservation across both stages. -/
theorem twoStageLinearDegreeTwo_properties (C : ι → AlgExpr K X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    let r := twoStageLinearDegreeTwo C X_sub C_sub
    (∀ c ∈ filterConstraintsLinearDegree2 r.sys r.remCons, ∀ x ∈ r.remVars,
      x ∉ (r.sys c).linearVars) ∧
      (∀ p ∈ r.rounds.flatten, ∀ d : ι, p.1 ∉ (r.sys d).allVars) ∧
      (∀ z : X → K, elimDefiningEqs C r.rounds z → ∀ d : ι, (r.sys d).eval z = (C d).eval z) ∧
      (∀ z : X → K, (∀ c ∈ C_sub, (C c).eval z = 0) ↔
        (∀ c ∈ r.remCons, (r.sys c).eval z = 0) ∧ elimDefiningEqs C r.rounds z) ∧
      (∀ d : ι, (r.sys d).allVars.card ≤ (C d).allVars.card ∧
        ((C d).IsAffine → (r.sys d).IsAffine)) := by
  dsimp only; rw [twoStageLinearDegreeTwo_def]
  obtain ⟨hfp, hstr, hsys, helim, heval, hzero⟩ := twoStage_core_spec
    (fun _ h ↦ h.isLinearDegree2Constraint)
    isValidAggregationList_linearDegreeTwoAggregationList
    (fun _ _ _ _ hp ↦ isLinearDegree2Constraint_of_mem_linearDegreeTwoAggregationList hp)
    C X_sub C_sub
  rw [linearDegreeTwoAggregationList_def] at hfp
  refine ⟨(linearMatchingAggregationList_eq_nil_iff _ _ _).mp hfp, helim, heval, hzero, fun d ↦ ?_⟩
  rw [MultiRoundResult.append_sys] at hsys ⊢
  rw [hsys, substSystem_eq_substExprAlong]
  exact ⟨(hstr.mono fun _ h ↦ h.isDegree2Constraint).card_allVars_le_of_degree2 (C d),
    hstr.isAffine_of_linearDegree2⟩

end RecursiveDriver

section RealTwoStageEqualCoeff

variable {X ι : Type*} [DecidableEq X] [DecidableEq ι]

/-- Two-stage equal-coefficient degree-2 ECD2 aggregation procedure over `ℝ`
(`recursiveFixedVarEliminate` followed by recursive `equalCoeffAggregationList`). -/
noncomputable def twoStageEqualCoeff (C : ι → AlgExpr ℝ X) (X_sub : Finset X)
    (C_sub : Finset ι) : MultiRoundResult ℝ X ι :=
  let r₁ := recursiveFixedVarEliminate C X_sub C_sub
  r₁.append (recursiveAggregate equalCoeffAggregationList r₁.sys r₁.remVars r₁.remCons)

theorem twoStageEqualCoeff_def (C : ι → AlgExpr ℝ X) (X_sub : Finset X) (C_sub : Finset ι) :
    twoStageEqualCoeff C X_sub C_sub =
      (recursiveFixedVarEliminate C X_sub C_sub).append
        (recursiveAggregate equalCoeffAggregationList
          (recursiveFixedVarEliminate C X_sub C_sub).sys
          (recursiveFixedVarEliminate C X_sub C_sub).remVars
          (recursiveFixedVarEliminate C X_sub C_sub).remCons) := by rfl

/-- **Complete specification of `twoStageEqualCoeff`**: fixed-point postcondition on
equal-coefficient constraints, complete variable elimination, solution-set invariance, universal
variable-count non-increase, and syntactic affineness preservation across both stages. -/
theorem twoStageEqualCoeff_properties (C : ι → AlgExpr ℝ X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    let r := twoStageEqualCoeff C X_sub C_sub
    (∀ c ∈ filterConstraintsEqualCoeff r.sys r.remCons, ∀ x ∈ r.remVars,
      x ∉ (r.sys c).linearVars) ∧
      (∀ p ∈ r.rounds.flatten, ∀ d : ι, p.1 ∉ (r.sys d).allVars) ∧
      (∀ z : X → ℝ, elimDefiningEqs C r.rounds z → ∀ d : ι, (r.sys d).eval z = (C d).eval z) ∧
      (∀ z : X → ℝ, (∀ c ∈ C_sub, (C c).eval z = 0) ↔
        (∀ c ∈ r.remCons, (r.sys c).eval z = 0) ∧ elimDefiningEqs C r.rounds z) ∧
      (∀ d : ι, (r.sys d).allVars.card ≤ (C d).allVars.card ∧
        ((C d).IsAffine → (r.sys d).IsAffine)) := by
  dsimp only; rw [twoStageEqualCoeff_def]
  obtain ⟨hfp, hstr, hsys, helim, heval, hzero⟩ := twoStage_core_spec
    (fun _ h ↦ h.isEqualCoeffConstraint)
    isValidAggregationList_equalCoeffAggregationList
    (fun _ _ _ _ hp ↦ isEqualCoeffConstraint_of_mem_equalCoeffAggregationList hp) C X_sub C_sub
  have hld2 := hstr.mono fun _ h ↦ h.isLinearDegree2Constraint
  rw [equalCoeffAggregationList_def] at hfp
  refine ⟨(linearMatchingAggregationList_eq_nil_iff _ _ _).mp hfp, helim, heval, hzero, fun d ↦ ?_⟩
  rw [MultiRoundResult.append_sys] at hsys ⊢
  rw [hsys, substSystem_eq_substExprAlong]
  exact ⟨(hld2.mono fun _ h ↦ h.isDegree2Constraint).card_allVars_le_of_degree2 (C d),
    hld2.isAffine_of_linearDegree2⟩

end RealTwoStageEqualCoeff

/-! ### 3. Concrete Multi-Round Cascading Elimination Witnesses -/

section CascadingWitnesses

/-- Two-constraint cascading fixed-variable system on `Fin 2`:
`c₀ : x₀ - 2 = 0` and `c₁ : x₁ - 3x₀ - 1 = 0`. -/
def cascadingFixedVarSystem : Fin 2 → AlgExpr ℝ (Fin 2)
  | 0 => .sub (.var 0) (.const 2)
  | 1 => .sub (.sub (.var 1) (.mul (.const 3) (.var 0))) (.const 1)

/-- **Two-Round Cascading Fixed-Variable Witness**: in Round 1, `c₁` has `2` variables so it is
excluded by `filterConstraintsFixedVar`; Round 1 eliminates `(0, 0)`, reducing `c₁` to a
single-variable fixed-variable constraint evaluating to `x₁ - 7`; Round 2 then eliminates `(1, 1)`,
yielding `rounds = [[(0, 0)], [(1, 1)]]` with `remVars = ∅` and `remCons = ∅`. -/
theorem cascadingFixedVarSystem_two_rounds :
    ¬ IsFixedVarConstraint (cascadingFixedVarSystem 1) ∧
      (cascadingFixedVarSystem 1).allVars.card = 2 ∧
      IsFixedVarConstraint (substSystem cascadingFixedVarSystem [(0, 0)] 1) ∧
      (∀ z : Fin 2 → ℝ, (substSystem cascadingFixedVarSystem [(0, 0)] 1).eval z = z 1 - 7) ∧
      (recursiveFixedVarEliminate cascadingFixedVarSystem Finset.univ Finset.univ).rounds =
        [[(0, 0)], [(1, 1)]] ∧
      (recursiveFixedVarEliminate cascadingFixedVarSystem Finset.univ Finset.univ).remVars = ∅ ∧
      (recursiveFixedVarEliminate cascadingFixedVarSystem Finset.univ Finset.univ).remCons = ∅ := by
  have hall₀ : (cascadingFixedVarSystem 0).allVars = ({0} : Finset (Fin 2)) := by
    ext x; fin_cases x <;> simp [cascadingFixedVarSystem]
  have hlin₀ : (cascadingFixedVarSystem 0).linearVars = ({0} : Finset (Fin 2)) := by
    ext x; fin_cases x <;> simp [cascadingFixedVarSystem, AlgExpr.mem_linearVars]
  have hall₁ : (cascadingFixedVarSystem 1).allVars = ({0, 1} : Finset (Fin 2)) := by
    ext x; fin_cases x <;> simp [cascadingFixedVarSystem]
  have hcard₁ : (cascadingFixedVarSystem 1).allVars.card = 2 := by rw [hall₁]; decide
  have hnfix₁ : ¬ IsFixedVarConstraint (cascadingFixedVarSystem 1) := by
    rw [isFixedVarConstraint_iff, hcard₁]; simp
  have hfix₀ : IsFixedVarConstraint (cascadingFixedVarSystem 0) := by
    rw [isFixedVarConstraint_iff, hall₀, hlin₀]; simp
  have hfilt₁ : filterConstraintsFixedVar cascadingFixedVarSystem Finset.univ = {0} := by
    ext c; fin_cases c
    · exact iff_of_true (mem_filterConstraintsFixedVar.mpr ⟨Finset.mem_univ _, hfix₀⟩)
        (Finset.mem_singleton_self 0)
    · exact iff_of_false (fun h ↦ hnfix₁ (mem_filterConstraintsFixedVar.mp h).2) (by decide)
  have hM₁ : degree1AggregationList cascadingFixedVarSystem Finset.univ Finset.univ = [(0, 0)] := by
    rw [degree1AggregationList_def, hfilt₁]
    refine linearMatchingAggregationList_eq_singleton_of_unique_edge cascadingFixedVarSystem
      Finset.univ {0} (Finset.mem_univ 0) (Finset.mem_singleton_self 0) (by simp [hlin₀]) ?_
    intro c hc x _ hxlin
    rcases Finset.mem_singleton.mp hc with rfl
    exact ⟨Finset.mem_singleton.mp (hlin₀ ▸ hxlin), rfl⟩
  set C₁ := substSystem cascadingFixedVarSystem [(0, 0)]
  have hrep₀_empty : ((cascadingFixedVarSystem 0).definingExpr 0).allVars = ∅ := by
    have herase : (cascadingFixedVarSystem 0).allVars.erase 0 = ∅ := by rw [hall₀]; decide
    exact Finset.subset_empty.mp
      (herase ▸ (cascadingFixedVarSystem 0).allVars_definingExpr_subset 0)
  have hlin₁_in_c₁ : (1 : Fin 2) ∈ (cascadingFixedVarSystem 1).linearVars := by
    simp [cascadingFixedVarSystem, AlgExpr.mem_linearVars, AlgExpr.nonlinVars_mul,
      AlgExpr.linCoeff_mul]
  have hC₁_1_eq : C₁ 1 = (cascadingFixedVarSystem 1).substVar 0
      ((cascadingFixedVarSystem 0).definingExpr 0) := by
    simp [C₁, substSystem_cons, substSystem_nil, substSystemStep_apply]
  have hlin₁_C₁ : (1 : Fin 2) ∈ (C₁ 1).linearVars := by
    rw [hC₁_1_eq]
    exact (AlgExpr.mem_linearVars_substVar_of_notMem hlin₁_in_c₁ (by decide)
      (by simp [hrep₀_empty])).1
  have hall₁_C₁ : (C₁ 1).allVars = ({1} : Finset (Fin 2)) := by
    refine Finset.Subset.antisymm (fun x hx ↦ ?_)
      (Finset.singleton_subset_iff.mpr ((C₁ 1).linearVars_subset_allVars hlin₁_C₁))
    rw [hC₁_1_eq] at hx
    have hsub := (cascadingFixedVarSystem 1).allVars_substVar_subset 0
      ((cascadingFixedVarSystem 0).definingExpr 0) hx
    rw [hall₁, hrep₀_empty] at hsub
    simpa using hsub
  have hlin₁_C₁_eq : (C₁ 1).linearVars = ({1} : Finset (Fin 2)) :=
    Finset.Subset.antisymm (hall₁_C₁ ▸ (C₁ 1).linearVars_subset_allVars)
      (Finset.singleton_subset_iff.mpr hlin₁_C₁)
  have hfix₁_C₁ : IsFixedVarConstraint (C₁ 1) := by
    rw [isFixedVarConstraint_iff, hall₁_C₁, hlin₁_C₁_eq]; simp
  have heval_C₁ : ∀ z : Fin 2 → ℝ, (C₁ 1).eval z = z 1 - 7 := fun z ↦ by
    rw [hC₁_1_eq, AlgExpr.eval_substVar, AlgExpr.eval_definingExpr]
    simp [cascadingFixedVarSystem]; ring
  have hfilt₂ : filterConstraintsFixedVar C₁ {1} = {1} := by
    ext c; simp only [mem_filterConstraintsFixedVar, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, hc ▸ hfix₁_C₁⟩⟩
  have hM₂ : degree1AggregationList C₁ {1} {1} = [(1, 1)] := by
    rw [degree1AggregationList_def, hfilt₂]
    refine linearMatchingAggregationList_eq_singleton_of_unique_edge C₁ {1} {1}
      (Finset.mem_singleton_self 1) (Finset.mem_singleton_self 1) (by simp [hlin₁_C₁_eq]) ?_
    intro c hc x hx _
    exact ⟨Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hc⟩
  have hM₃ : degree1AggregationList (substSystem C₁ [(1, 1)]) ∅ ∅ = [] := by
    rw [degree1AggregationList_def, linearMatchingAggregationList_eq_nil_iff]; simp
  have hsdiff₁_fst : (Finset.univ : Finset (Fin 2)) \
      (([(0, 0)] : List (Fin 2 × Fin 2)).map Prod.fst).toFinset = {1} := by decide
  have hsdiff₁_snd : (Finset.univ : Finset (Fin 2)) \
      (([(0, 0)] : List (Fin 2 × Fin 2)).map Prod.snd).toFinset = {1} := by decide
  have hsdiff₂_fst : ({1} : Finset (Fin 2)) \
      (([(1, 1)] : List (Fin 2 × Fin 2)).map Prod.fst).toFinset = ∅ := by decide
  have hsdiff₂_snd : ({1} : Finset (Fin 2)) \
      (([(1, 1)] : List (Fin 2 × Fin 2)).map Prod.snd).toFinset = ∅ := by decide
  have hunf₃ := recursiveAggregate_unfold isValidAggregationList_degree1AggregationList
    (substSystem C₁ [(1, 1)]) ∅ ∅
  rw [hM₃] at hunf₃; dsimp only at hunf₃
  have hunf₂ := recursiveAggregate_unfold isValidAggregationList_degree1AggregationList C₁ {1} {1}
  rw [hM₂] at hunf₂; dsimp only at hunf₂
  rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), hsdiff₂_fst, hsdiff₂_snd, hunf₃] at hunf₂
  have hunf₁ := recursiveAggregate_unfold isValidAggregationList_degree1AggregationList
    cascadingFixedVarSystem Finset.univ Finset.univ
  rw [hM₁] at hunf₁; dsimp only at hunf₁
  rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), hsdiff₁_fst, hsdiff₁_snd, hunf₂] at hunf₁
  refine ⟨hnfix₁, hcard₁, hfix₁_C₁, heval_C₁, ?_, ?_, ?_⟩ <;>
    simp [recursiveFixedVarEliminate_def, hunf₁]

/-- Three-constraint cascading degree-2 system on `Fin 4` (`x = 0`, `y = 1`, `w = 2`, `z = 3`):
`c₀ : y - (x^2 + 2) = 0`, `c₁ : w - (x + y) = 0`, and `c₂ : z - (w + x) = 0`. -/
def cascadingDegree2System : Fin 3 → AlgExpr ℝ (Fin 4)
  | 0 => .sub (.var 1) (.add (.pow (.var 0) 2) (.const 2))
  | 1 => .sub (.var 2) (.add (.var 0) (.var 1))
  | 2 => .sub (.var 3) (.add (.var 2) (.var 0))

private theorem zero_mem_nonlinVars_of_eval_quad {e : AlgExpr ℝ (Fin 4)}
    (hquad : e.eval ![1, 0, 0, 0] + e.eval ![-1, 0, 0, 0] ≠ 2 * e.eval 0) :
    (0 : Fin 4) ∈ e.nonlinVars := by
  by_contra hnot
  have h₁ := AlgExpr.eval_eq_linCoeff_mul_add_eval_update_zero hnot (![1, 0, 0, 0] : Fin 4 → ℝ)
  have h₂ := AlgExpr.eval_eq_linCoeff_mul_add_eval_update_zero hnot (![-1, 0, 0, 0] : Fin 4 → ℝ)
  have hupd₁ : Function.update (![1, 0, 0, 0] : Fin 4 → ℝ) 0 0 = 0 := by
    ext i; fin_cases i <;> simp
  have hupd₂ : Function.update (![-1, 0, 0, 0] : Fin 4 → ℝ) 0 0 = 0 := by
    ext i; fin_cases i <;> simp
  rw [hupd₁] at h₁; rw [hupd₂] at h₂
  simp only [Matrix.cons_val_zero] at h₁ h₂
  exact hquad (by linarith)

private theorem cascadingDegree2_step_facts :
    filterConstraintsFixedVar cascadingDegree2System Finset.univ = ∅ ∧
      (cascadingDegree2System 1).allVars.card = 3 ∧
      (cascadingDegree2System 2).allVars.card = 3 ∧
      filterConstraintsDegree2 cascadingDegree2System Finset.univ = {0} ∧
      (cascadingDegree2System 0).linearVars = {1} ∧
      (substSystem cascadingDegree2System [(1, 0)] 1).allVars = {0, 2} ∧
      (substSystem cascadingDegree2System [(1, 0)] 1).linearVars = {2} ∧
      (substSystem cascadingDegree2System [(1, 0)] 2).allVars = {0, 2, 3} ∧
      (substSystem (substSystem cascadingDegree2System [(1, 0)]) [(2, 1)] 2).allVars = {0, 3} ∧
      (substSystem (substSystem cascadingDegree2System [(1, 0)]) [(2, 1)] 2).linearVars = {3} := by
  have hall₀ : (cascadingDegree2System 0).allVars = ({0, 1} : Finset (Fin 4)) := by
    ext v; fin_cases v <;> simp [cascadingDegree2System]
  have hall₁ : (cascadingDegree2System 1).allVars = ({0, 1, 2} : Finset (Fin 4)) := by
    ext v; fin_cases v <;> simp [cascadingDegree2System]
  have hall₂ : (cascadingDegree2System 2).allVars = ({0, 2, 3} : Finset (Fin 4)) := by
    ext v; fin_cases v <;> simp [cascadingDegree2System]
  have hlin₀ : (cascadingDegree2System 0).linearVars = ({1} : Finset (Fin 4)) := by
    ext v; fin_cases v <;>
      simp [cascadingDegree2System, AlgExpr.mem_linearVars, AlgExpr.nonlinVars_pow,
        AlgExpr.linCoeff_pow]
  have hfilt_fix : filterConstraintsFixedVar cascadingDegree2System Finset.univ = ∅ := by
    ext c; fin_cases c <;> simp [isFixedVarConstraint_iff, hall₀, hall₁, hall₂]
  have hfilt_d2 : filterConstraintsDegree2 cascadingDegree2System Finset.univ = {0} := by
    ext c; fin_cases c <;> simp [isDegree2Constraint_iff, hall₀, hall₁, hall₂]
  set C₁ := substSystem cascadingDegree2System [(1, 0)]
  set rep₁ := (cascadingDegree2System 0).definingExpr 1
  have hrep₁_sub : rep₁.allVars ⊆ ({0} : Finset (Fin 4)) := by
    refine (cascadingDegree2System 0).allVars_definingExpr_subset 1 |>.trans ?_
    rw [hall₀]; decide
  have hC₁_1_subst : C₁ 1 = (cascadingDegree2System 1).substVar 1 rep₁ := by
    simp [C₁, rep₁, substSystem_cons, substSystem_nil, substSystemStep_apply]
  have hC₁_1_eval : ∀ w : Fin 4 → ℝ, (C₁ 1).eval w = w 2 - (w 0 + ((w 0) ^ 2 + 2)) := fun w ↦ by
    rw [hC₁_1_subst, AlgExpr.eval_substVar, AlgExpr.eval_definingExpr]
    simp [cascadingDegree2System, AlgExpr.linCoeff_pow]
  have h0_nl_C₁_1 : (0 : Fin 4) ∈ (C₁ 1).nonlinVars :=
    zero_mem_nonlinVars_of_eval_quad (by norm_num [hC₁_1_eval])
  have h2_lin_C₁_1 : (2 : Fin 4) ∈ (C₁ 1).linearVars := by
    have h2_c1 : (2 : Fin 4) ∈ (cascadingDegree2System 1).linearVars := by
      simp [cascadingDegree2System, AlgExpr.mem_linearVars]
    rw [hC₁_1_subst]
    exact (AlgExpr.mem_linearVars_substVar_of_notMem h2_c1 (by decide)
      (fun h ↦ by have := hrep₁_sub h; revert this; decide)).1
  have hC₁_1_all : (C₁ 1).allVars = ({0, 2} : Finset (Fin 4)) := by
    refine Finset.Subset.antisymm (fun v hv ↦ ?_) ?_
    · rw [hC₁_1_subst] at hv
      have hsub := (cascadingDegree2System 1).allVars_substVar_subset 1 rep₁ hv
      rw [hall₁] at hsub
      simp only [Finset.mem_insert, Finset.mem_singleton, one_ne_zero, false_or, true_or,
        ↓reduceIte, Finset.mem_union] at hsub
      rcases hsub with hv' | hv'
      · fin_cases v <;> simp at hv' ⊢
      · have hv0 : v = 0 := Finset.mem_singleton.mp (hrep₁_sub hv')
        simp [hv0]
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact (C₁ 1).nonlinVars_subset_allVars h0_nl_C₁_1
      · rcases Finset.mem_singleton.mp hv2 with rfl
        exact (C₁ 1).linearVars_subset_allVars h2_lin_C₁_1
  have hC₁_1_lin : (C₁ 1).linearVars = ({2} : Finset (Fin 4)) := by
    refine Finset.Subset.antisymm (fun v hv ↦ ?_) (Finset.singleton_subset_iff.mpr h2_lin_C₁_1)
    have hall_v := hC₁_1_all ▸ (C₁ 1).linearVars_subset_allVars hv
    rcases Finset.mem_insert.mp hall_v with rfl | hv2
    · exact absurd h0_nl_C₁_1 (AlgExpr.mem_linearVars.mp hv).2.1
    · exact hv2
  have hC₁_2_subst : C₁ 2 = (cascadingDegree2System 2).substVar 1 rep₁ := by
    simp [C₁, rep₁, substSystem_cons, substSystem_nil, substSystemStep_apply]
  have hC₁_2_all : (C₁ 2).allVars = ({0, 2, 3} : Finset (Fin 4)) := by
    rw [hC₁_2_subst, (cascadingDegree2System 2).allVars_substVar_of_notMem
      (by rw [hall₂]; decide) rep₁, hall₂]
  have hC₁_2_eval : ∀ w : Fin 4 → ℝ, (C₁ 2).eval w = w 3 - (w 2 + w 0) := fun w ↦ by
    rw [hC₁_2_subst, AlgExpr.eval_substVar]; simp [cascadingDegree2System]
  have h3_lin_C₁_2 : (3 : Fin 4) ∈ (C₁ 2).linearVars := by
    have h3_c2 : (3 : Fin 4) ∈ (cascadingDegree2System 2).linearVars := by
      simp [cascadingDegree2System, AlgExpr.mem_linearVars]
    rw [hC₁_2_subst]
    exact (AlgExpr.mem_linearVars_substVar_of_notMem h3_c2 (by decide)
      (fun h ↦ by have := hrep₁_sub h; revert this; decide)).1
  set C₂ := substSystem C₁ [(2, 1)]
  set rep₂ := (C₁ 1).definingExpr 2
  have hrep₂_sub : rep₂.allVars ⊆ ({0} : Finset (Fin 4)) := by
    refine (C₁ 1).allVars_definingExpr_subset 2 |>.trans ?_
    rw [hC₁_1_all]; decide
  have hC₂_2_subst : C₂ 2 = (C₁ 2).substVar 2 rep₂ := by
    simp [C₂, rep₂, substSystem_cons, substSystem_nil, substSystemStep_apply]
  have hrep₂_eval : ∀ w : Fin 4 → ℝ, rep₂.eval w = w 0 + ((w 0) ^ 2 + 2) := fun w ↦ by
    have hz : (C₁ 1).eval (Function.update w 2 (w 0 + ((w 0) ^ 2 + 2))) = 0 := by
      rw [hC₁_1_eval]; simp
    have hdef := ((C₁ 1).eval_eq_zero_iff_eq_definingExpr h2_lin_C₁_1
      (Function.update w 2 (w 0 + ((w 0) ^ 2 + 2)))).mp hz
    have hupd_rep : rep₂.eval (Function.update w 2 (w 0 + ((w 0) ^ 2 + 2))) = rep₂.eval w :=
      rep₂.eval_update_of_notMem_allVars (fun h ↦ by have := hrep₂_sub h; revert this; decide) _ _
    simpa [rep₂, hupd_rep] using hdef.symm
  have hC₂_2_eval : ∀ w : Fin 4 → ℝ, (C₂ 2).eval w = w 3 - (w 0 + ((w 0) ^ 2 + 2) + w 0) :=
    fun w ↦ by rw [hC₂_2_subst, AlgExpr.eval_substVar, hC₁_2_eval, hrep₂_eval]; simp
  have h0_nl_C₂_2 : (0 : Fin 4) ∈ (C₂ 2).nonlinVars :=
    zero_mem_nonlinVars_of_eval_quad (by norm_num [hC₂_2_eval])
  have h3_lin_C₂_2 : (3 : Fin 4) ∈ (C₂ 2).linearVars := by
    rw [hC₂_2_subst]
    exact (AlgExpr.mem_linearVars_substVar_of_notMem h3_lin_C₁_2 (by decide)
      (fun h ↦ by have := hrep₂_sub h; revert this; decide)).1
  have hC₂_2_all : (C₂ 2).allVars = ({0, 3} : Finset (Fin 4)) := by
    refine Finset.Subset.antisymm (fun v hv ↦ ?_) ?_
    · rw [hC₂_2_subst] at hv
      have hsub := (C₁ 2).allVars_substVar_subset 2 rep₂ hv
      rw [hC₁_2_all] at hsub
      simp only [Finset.mem_insert, Finset.mem_singleton, (by decide : (2 : Fin 4) ≠ 0),
        false_or, true_or, ↓reduceIte, Finset.mem_union] at hsub
      rcases hsub with hv' | hv'
      · fin_cases v <;> simp at hv' ⊢
      · have hv0 : v = 0 := Finset.mem_singleton.mp (hrep₂_sub hv')
        simp [hv0]
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv3
      · exact (C₂ 2).nonlinVars_subset_allVars h0_nl_C₂_2
      · rcases Finset.mem_singleton.mp hv3 with rfl
        exact (C₂ 2).linearVars_subset_allVars h3_lin_C₂_2
  have hC₂_2_lin : (C₂ 2).linearVars = ({3} : Finset (Fin 4)) := by
    refine Finset.Subset.antisymm (fun v hv ↦ ?_) (Finset.singleton_subset_iff.mpr h3_lin_C₂_2)
    have hall_v := hC₂_2_all ▸ (C₂ 2).linearVars_subset_allVars hv
    rcases Finset.mem_insert.mp hall_v with rfl | hv3
    · exact absurd h0_nl_C₂_2 (AlgExpr.mem_linearVars.mp hv).2.1
    · exact hv3
  refine ⟨hfilt_fix, by rw [hall₁]; decide, by rw [hall₂]; decide, hfilt_d2, hlin₀,
    hC₁_1_all, hC₁_1_lin, hC₁_2_all, hC₂_2_all, hC₂_2_lin⟩

/-- **Two-Round Cascading Degree-2 Witness** on candidate variables `{0, 1, 2}` (`{x, y, w}`):
initially `c₁ : w - (x + y)` has `3` variables (excluded by `filterConstraintsDegree2`); Stage 1
performs `0` fixed-variable rounds; Round 1 eliminates `(1, 0)` (`y`), reducing `c₁` to `2`
variables `{x, w}`; Round 2 then eliminates `(2, 1)` (`w`), reducing `c₂` from `3` variables to `2`
variables `{x, z}` and terminating at `rounds = [[(1, 0)], [(2, 1)]]`. -/
theorem cascadingDegree2System_two_rounds :
    ¬ IsDegree2Constraint (cascadingDegree2System 1) ∧
      (cascadingDegree2System 1).allVars.card = 3 ∧
      IsDegree2Constraint (substSystem cascadingDegree2System [(1, 0)] 1) ∧
      (substSystem cascadingDegree2System [(1, 0)] 1).allVars.card = 2 ∧
      (twoStageDegreeTwo cascadingDegree2System ({0, 1, 2} : Finset (Fin 4)) Finset.univ).rounds =
        [[(1, 0)], [(2, 1)]] ∧
      ((twoStageDegreeTwo cascadingDegree2System ({0, 1, 2} : Finset (Fin 4))
        Finset.univ).sys 2).allVars.card = 2 := by
  obtain ⟨hfilt_fix, hc1_3, _, hfilt_d2, hlin₀, hC₁_1_all, hC₁_1_lin, hC₁_2_all, hC₂_2_all,
    hC₂_2_lin⟩ := cascadingDegree2_step_facts
  have hnd2_1 : ¬ IsDegree2Constraint (cascadingDegree2System 1) := by
    rw [isDegree2Constraint_iff, hc1_3]; decide
  have hd2_C₁_1 : IsDegree2Constraint (substSystem cascadingDegree2System [(1, 0)] 1) := by
    rw [isDegree2Constraint_iff, hC₁_1_all]; decide
  have hStage1 : recursiveFixedVarEliminate cascadingDegree2System ({0, 1, 2} : Finset (Fin 4))
      Finset.univ = ⟨cascadingDegree2System, {0, 1, 2}, Finset.univ, []⟩ := by
    rw [recursiveFixedVarEliminate_def,
      recursiveAggregate_unfold isValidAggregationList_degree1AggregationList]
    have hnil : degree1AggregationList cascadingDegree2System ({0, 1, 2} : Finset (Fin 4))
        Finset.univ = [] := by
      rw [degree1AggregationList_def, hfilt_fix, linearMatchingAggregationList_eq_nil_iff]; simp
    simp [hnil]
  set C₁ := substSystem cascadingDegree2System [(1, 0)]
  set C₂ := substSystem C₁ [(2, 1)]
  have hM₁ : degreeTwoAggregationList cascadingDegree2System ({0, 1, 2} : Finset (Fin 4))
      Finset.univ = [(1, 0)] := by
    rw [degreeTwoAggregationList_def, hfilt_d2]
    refine linearMatchingAggregationList_eq_singleton_of_unique_edge cascadingDegree2System
      {0, 1, 2} {0} (by decide) (Finset.mem_singleton_self 0) (by simp [hlin₀]) ?_
    intro c hc x _ hxlin
    rcases Finset.mem_singleton.mp hc with rfl
    exact ⟨Finset.mem_singleton.mp (hlin₀ ▸ hxlin), rfl⟩
  have hfilt_d2_2 : filterConstraintsDegree2 C₁ ({1, 2} : Finset (Fin 3)) = {1} := by
    ext c; simp only [mem_filterConstraintsDegree2, isDegree2Constraint_iff]
    fin_cases c <;> simp [hC₁_1_all, hC₁_2_all]
  have hM₂ : degreeTwoAggregationList C₁ ({0, 2} : Finset (Fin 4)) ({1, 2} : Finset (Fin 3)) =
      [(2, 1)] := by
    rw [degreeTwoAggregationList_def, hfilt_d2_2]
    refine linearMatchingAggregationList_eq_singleton_of_unique_edge C₁ {0, 2} {1}
      (by decide) (Finset.mem_singleton_self 1) (by simp [hC₁_1_lin]) ?_
    intro c hc x _ hxlin
    rcases Finset.mem_singleton.mp hc with rfl
    exact ⟨Finset.mem_singleton.mp (hC₁_1_lin ▸ hxlin), rfl⟩
  have hM₃ : degreeTwoAggregationList C₂ ({0} : Finset (Fin 4)) ({2} : Finset (Fin 3)) = [] := by
    rw [degreeTwoAggregationList_def, linearMatchingAggregationList_eq_nil_iff]
    intro c hc x hx hxlin
    have hc2 : c = 2 := Finset.mem_singleton.mp (filterConstraintsDegree2_subset C₂ {2} hc)
    subst hc2; rw [hC₂_2_lin] at hxlin
    have hx0 := Finset.mem_singleton.mp hx; have hx3 := Finset.mem_singleton.mp hxlin
    exact absurd (hx0.symm.trans hx3) (by decide)
  have hsdiff₁_x : ({0, 1, 2} : Finset (Fin 4)) \
      (([(1, 0)] : List (Fin 4 × Fin 3)).map Prod.fst).toFinset = {0, 2} := by decide
  have hsdiff₁_c : (Finset.univ : Finset (Fin 3)) \
      (([(1, 0)] : List (Fin 4 × Fin 3)).map Prod.snd).toFinset = {1, 2} := by decide
  have hsdiff₂_x : ({0, 2} : Finset (Fin 4)) \
      (([(2, 1)] : List (Fin 4 × Fin 3)).map Prod.fst).toFinset = {0} := by decide
  have hsdiff₂_c : ({1, 2} : Finset (Fin 3)) \
      (([(2, 1)] : List (Fin 4 × Fin 3)).map Prod.snd).toFinset = {2} := by decide
  have hunf₃ := recursiveAggregate_unfold isValidAggregationList_degreeTwoAggregationList
    C₂ {0} {2}
  rw [hM₃] at hunf₃; dsimp only at hunf₃
  have hunf₂ := recursiveAggregate_unfold isValidAggregationList_degreeTwoAggregationList
    C₁ {0, 2} {1, 2}
  rw [hM₂] at hunf₂; dsimp only at hunf₂
  rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), hsdiff₂_x, hsdiff₂_c, hunf₃] at hunf₂
  have hunf₁ := recursiveAggregate_unfold isValidAggregationList_degreeTwoAggregationList
    cascadingDegree2System {0, 1, 2} Finset.univ
  rw [hM₁] at hunf₁; dsimp only at hunf₁
  rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), hsdiff₁_x, hsdiff₁_c, hunf₂] at hunf₁
  have hsys_eq : (twoStageDegreeTwo cascadingDegree2System ({0, 1, 2} : Finset (Fin 4))
      Finset.univ).sys = C₂ := by
    simp [twoStageDegreeTwo_def, hStage1, hunf₁]
  refine ⟨hnd2_1, hc1_3, hd2_C₁_1, by rw [hC₁_1_all]; decide, ?_, ?_⟩
  · simp [twoStageDegreeTwo_def, hStage1, hunf₁]
  · rw [hsys_eq, hC₂_2_all]; decide

/-- **Three-Round Full-System Cascading Degree-2 Witness** on `Finset.univ`: when `z = 3` is also
included in `X_sub`, `twoStageDegreeTwo` cascades through a third round eliminating `(3, 2)` (`z`),
yielding `rounds = [[(1, 0)], [(2, 1)], [(3, 2)]]` with `remVars = {0}` and `remCons = ∅`. -/
theorem cascadingDegree2System_three_rounds :
    (twoStageDegreeTwo cascadingDegree2System Finset.univ Finset.univ).rounds =
      [[(1, 0)], [(2, 1)], [(3, 2)]] ∧
      (twoStageDegreeTwo cascadingDegree2System Finset.univ Finset.univ).remVars = {0} ∧
      (twoStageDegreeTwo cascadingDegree2System Finset.univ Finset.univ).remCons = ∅ := by
  obtain ⟨hfilt_fix, _, _, hfilt_d2, hlin₀, hC₁_1_all, hC₁_1_lin, hC₁_2_all, hC₂_2_all,
    hC₂_2_lin⟩ := cascadingDegree2_step_facts
  have hStage1 : recursiveFixedVarEliminate cascadingDegree2System Finset.univ Finset.univ =
      ⟨cascadingDegree2System, Finset.univ, Finset.univ, []⟩ := by
    rw [recursiveFixedVarEliminate_def,
      recursiveAggregate_unfold isValidAggregationList_degree1AggregationList]
    have hnil : degree1AggregationList cascadingDegree2System Finset.univ Finset.univ = [] := by
      rw [degree1AggregationList_def, hfilt_fix, linearMatchingAggregationList_eq_nil_iff]; simp
    simp [hnil]
  set C₁ := substSystem cascadingDegree2System [(1, 0)]
  set C₂ := substSystem C₁ [(2, 1)]
  have hM₁ : degreeTwoAggregationList cascadingDegree2System Finset.univ Finset.univ =
      [(1, 0)] := by
    rw [degreeTwoAggregationList_def, hfilt_d2]
    refine linearMatchingAggregationList_eq_singleton_of_unique_edge cascadingDegree2System
      Finset.univ {0} (Finset.mem_univ 1) (Finset.mem_singleton_self 0) (by simp [hlin₀]) ?_
    intro c hc x _ hxlin
    rcases Finset.mem_singleton.mp hc with rfl
    exact ⟨Finset.mem_singleton.mp (hlin₀ ▸ hxlin), rfl⟩
  have hfilt_d2_2 : filterConstraintsDegree2 C₁ ({1, 2} : Finset (Fin 3)) = {1} := by
    ext c; simp only [mem_filterConstraintsDegree2, isDegree2Constraint_iff]
    fin_cases c <;> simp [hC₁_1_all, hC₁_2_all]
  have hM₂ : degreeTwoAggregationList C₁ ({0, 2, 3} : Finset (Fin 4)) ({1, 2} : Finset (Fin 3)) =
      [(2, 1)] := by
    rw [degreeTwoAggregationList_def, hfilt_d2_2]
    refine linearMatchingAggregationList_eq_singleton_of_unique_edge C₁ {0, 2, 3} {1}
      (by decide) (Finset.mem_singleton_self 1) (by simp [hC₁_1_lin]) ?_
    intro c hc x _ hxlin
    rcases Finset.mem_singleton.mp hc with rfl
    exact ⟨Finset.mem_singleton.mp (hC₁_1_lin ▸ hxlin), rfl⟩
  have hfilt_d2_3 : filterConstraintsDegree2 C₂ ({2} : Finset (Fin 3)) = {2} := by
    ext c; simp only [mem_filterConstraintsDegree2, isDegree2Constraint_iff, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, ?_⟩⟩
    subst hc; rw [hC₂_2_all]; decide
  have hM₃ : degreeTwoAggregationList C₂ ({0, 3} : Finset (Fin 4)) ({2} : Finset (Fin 3)) =
      [(3, 2)] := by
    rw [degreeTwoAggregationList_def, hfilt_d2_3]
    refine linearMatchingAggregationList_eq_singleton_of_unique_edge C₂ {0, 3} {2}
      (by decide) (Finset.mem_singleton_self 2) (by simp [hC₂_2_lin]) ?_
    intro c hc x _ hxlin
    rcases Finset.mem_singleton.mp hc with rfl
    exact ⟨Finset.mem_singleton.mp (hC₂_2_lin ▸ hxlin), rfl⟩
  have hM₄ : degreeTwoAggregationList (substSystem C₂ [(3, 2)]) ({0} : Finset (Fin 4)) ∅ = [] := by
    rw [degreeTwoAggregationList_def, linearMatchingAggregationList_eq_nil_iff]
    intro c hc; exact absurd (filterConstraintsDegree2_subset _ ∅ hc) (Finset.notMem_empty c)
  have hsdiff₁_x : (Finset.univ : Finset (Fin 4)) \
      (([(1, 0)] : List (Fin 4 × Fin 3)).map Prod.fst).toFinset = {0, 2, 3} := by decide
  have hsdiff₁_c : (Finset.univ : Finset (Fin 3)) \
      (([(1, 0)] : List (Fin 4 × Fin 3)).map Prod.snd).toFinset = {1, 2} := by decide
  have hsdiff₂_x : ({0, 2, 3} : Finset (Fin 4)) \
      (([(2, 1)] : List (Fin 4 × Fin 3)).map Prod.fst).toFinset = {0, 3} := by decide
  have hsdiff₂_c : ({1, 2} : Finset (Fin 3)) \
      (([(2, 1)] : List (Fin 4 × Fin 3)).map Prod.snd).toFinset = {2} := by decide
  have hsdiff₃_x : ({0, 3} : Finset (Fin 4)) \
      (([(3, 2)] : List (Fin 4 × Fin 3)).map Prod.fst).toFinset = {0} := by decide
  have hsdiff₃_c : ({2} : Finset (Fin 3)) \
      (([(3, 2)] : List (Fin 4 × Fin 3)).map Prod.snd).toFinset = ∅ := by decide
  have hunf₄ := recursiveAggregate_unfold isValidAggregationList_degreeTwoAggregationList
    (substSystem C₂ [(3, 2)]) {0} ∅
  rw [hM₄] at hunf₄; dsimp only at hunf₄
  have hunf₃ := recursiveAggregate_unfold isValidAggregationList_degreeTwoAggregationList
    C₂ {0, 3} {2}
  rw [hM₃] at hunf₃; dsimp only at hunf₃
  rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), hsdiff₃_x, hsdiff₃_c, hunf₄] at hunf₃
  have hunf₂ := recursiveAggregate_unfold isValidAggregationList_degreeTwoAggregationList
    C₁ {0, 2, 3} {1, 2}
  rw [hM₂] at hunf₂; dsimp only at hunf₂
  rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), hsdiff₂_x, hsdiff₂_c, hunf₃] at hunf₂
  have hunf₁ := recursiveAggregate_unfold isValidAggregationList_degreeTwoAggregationList
    cascadingDegree2System Finset.univ Finset.univ
  rw [hM₁] at hunf₁; dsimp only at hunf₁
  rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), hsdiff₁_x, hsdiff₁_c, hunf₂] at hunf₁
  refine ⟨?_, ?_, ?_⟩ <;> simp [twoStageDegreeTwo_def, hStage1, hunf₁]

end CascadingWitnesses

end MultiRoundAndTwoStage

end Papers.arxiv_2502_13869
