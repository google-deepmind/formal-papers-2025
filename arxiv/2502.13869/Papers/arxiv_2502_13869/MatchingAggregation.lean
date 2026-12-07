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
public import Papers.arxiv_2502_13869.MaxAggregationProblem

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Greedy and Linear-Matching Variable Aggregation Heuristics and Cardinality Bounds

This module formalizes under standard Lean axioms the concrete algebraic realization of encoded
maximum-aggregation instances, the greedy variable-aggregation heuristic, the linear-matching
block-triangular aggregation heuristic, the block-count and matching-size cardinality bounds,
decomposable and `≤ 2 × 2` block-size tightness criteria, and concrete algebraic witnesses over
`ℝ` from Sections 3.1, 3.1.1, 3.1.2, and 5.1 of `arXiv:2502.13869v3` ("Variable aggregation for
nonlinear optimization problems").

## Main declarations

* `Papers.«arxiv-2502.13869».MaxAggregationInstance.toAlgExprSystem`,
  `Papers.«arxiv-2502.13869».bipartiteIncidence_toAlgExprSystem`,
  `Papers.«arxiv-2502.13869».linearIncidence_toAlgExprSystem`,
  `Papers.«arxiv-2502.13869».mem_maxAggregationLanguage_iff_exists_isValidAggregationList`.
* `Papers.«arxiv-2502.13869».greedyStep`, `Papers.«arxiv-2502.13869».greedyAggregationList`,
  `Papers.«arxiv-2502.13869».greedyAggregation`, `Papers.«arxiv-2502.13869».greedyAggregationSet`,
  `Papers.«arxiv-2502.13869».isValidAggregationList_greedyAggregationList`,
  `Papers.«arxiv-2502.13869».isValidAggregationList_greedyAggregation`,
  `Papers.«arxiv-2502.13869».length_greedyAggregationList_le`,
  `Papers.«arxiv-2502.13869».one_le_length_greedyAggregationList`,
  `Papers.«arxiv-2502.13869».one_le_card_greedyAggregationSet`.
* `Papers.«arxiv-2502.13869».IsMaximumLinearMatching`,
  `Papers.«arxiv-2502.13869».maximumLinearMatching`,
  `Papers.«arxiv-2502.13869».isMaximumLinearMatching_maximumLinearMatching`,
  `Papers.«arxiv-2502.13869».linearMatchingAggregationList`,
  `Papers.«arxiv-2502.13869».linearMatchingAggregationSet`,
  `Papers.«arxiv-2502.13869».linearMatchingMethod`,
  `Papers.«arxiv-2502.13869».isValidAggregationList_linearMatchingAggregationList`,
  `Papers.«arxiv-2502.13869».linearMatchingAggregationSet_card_bounds`,
  `Papers.«arxiv-2502.13869».matching_bounds_maximumLinearMatching`.
* `Papers.«arxiv-2502.13869».card_linearMatchingAggregationSet_of_forall_card_eq_one`,
  `Papers.«arxiv-2502.13869».length_lt_card_of_mem_incidenceBlockTriangularize`,
  `Papers.«arxiv-2502.13869».not_exists_validAggregationList_length_two_of_card_eq_two`,
  `Papers.«arxiv-2502.13869».card_linearMatchingAggregationSet_eq_length_of_forall_card_le_two`,
  `Papers.«arxiv-2502.13869».decomposableThreeSystem`, `Papers.«arxiv-2502.13869».fig4System`,
  `Papers.«arxiv-2502.13869».cyclicThreeSystem`.

## Source correspondence

* Section 3.1 (`\label{thm:np-complete}`): `MaxAggregationInstance.toAlgExprSystem`,
  `mem_maxAggregationLanguage_iff_exists_isValidAggregationList`.
* Section 3.1.1, Algorithm 1 (`\label{alg:greedy}`): `greedyStep`, `greedyAggregationList`,
  `greedyAggregation`, `greedyAggregationSet`, `isValidAggregationList_greedyAggregationList`,
  `length_greedyAggregationList_le`, `one_le_length_greedyAggregationList`.
* Section 3.1.2, Algorithm 2 (`\label{alg:matching}`) and Theorem 2
  (`\label{thm:matching-bounds}`): `IsMaximumLinearMatching`, `maximumLinearMatching`,
  `linearMatchingAggregationList`, `linearMatchingAggregationSet`, `linearMatchingMethod`,
  `isValidAggregationList_linearMatchingAggregationList`,
  `linearMatchingAggregationSet_card_bounds`, `matching_bounds_maximumLinearMatching`.
* Section 3.1.2 (Figure 4, `\label{fig:LM-strategy-schematic}`) and Section 5.1
  (`\label{sec:structural}`): decomposable block-size-1 equality (`decomposableThreeSystem`,
  `3 = n_block = n_agg = n_match`), `≤ 2 × 2` block lower-bound tightness (`fig4System`,
  `3 = n_block = n_agg < n_match = 4`), and strict two-sided separation (`cyclicThreeSystem`,
  `1 = n_block < n_agg = 2 < n_match = 3`).

-/

public section

namespace Papers.arxiv_2502_13869

open scoped Digraph

private theorem injective_fin_of_nodup_map {α β : Type*} {L : List α} {f : α → β}
    (hnd : (L.map f).Nodup) {k : ℕ} (hk : k ≤ L.length) :
    Function.Injective (fun i : Fin k ↦ f (L[i.1]'(Nat.lt_of_lt_of_le i.2 hk))) := by
  intro i j hij
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  exact Fin.ext (Fin.mk.inj (@hinj ⟨i.1, by simp [Nat.lt_of_lt_of_le i.2 hk]⟩
    ⟨j.1, by simp [Nat.lt_of_lt_of_le j.2 hk]⟩ (by simpa using hij)))

/-! ### Section 1: Realization Bridge (`MaxAggregationInstance` ↔ `AlgExpr ℝ`) -/

section RealizationBridge

/-- Canonical realization of an encoded `MaxAggregationInstance` as a finite system of real
algebraic expression trees `Fin I.numCons → AlgExpr ℝ (Fin I.numVars)`. -/
noncomputable def MaxAggregationInstance.toAlgExprSystem (I : MaxAggregationInstance) :
    Fin I.numCons → AlgExpr ℝ (Fin I.numVars) :=
  realizeIncidence (R := ℝ) I.linEdge I.nonlinOnlyEdge

theorem MaxAggregationInstance.toAlgExprSystem_def (I : MaxAggregationInstance) :
    I.toAlgExprSystem = realizeIncidence (R := ℝ) I.linEdge I.nonlinOnlyEdge := by rfl

theorem MaxAggregationInstance.toAlgExprSystem_apply (I : MaxAggregationInstance)
    (c : Fin I.numCons) :
    I.toAlgExprSystem c = realizeIncidence (R := ℝ) I.linEdge I.nonlinOnlyEdge c := by rfl

/-- Syntactic variable participation in `I.toAlgExprSystem c` matches `I.hasEdge x c` exactly. -/
@[simp, grind =]
theorem MaxAggregationInstance.mem_allVars_toAlgExprSystem (I : MaxAggregationInstance)
    (c : Fin I.numCons) (x : Fin I.numVars) :
    x ∈ (I.toAlgExprSystem c).allVars ↔ I.hasEdge x c = true := by
  rw [toAlgExprSystem_apply, mem_allVars_realizeIncidence, I.hasEdge_def]

/-- Linear variable participation in `I.toAlgExprSystem c` matches `I.hasLinEdge x c` exactly. -/
@[grind =]
theorem MaxAggregationInstance.mem_linearVars_toAlgExprSystem
    (I : MaxAggregationInstance) (c : Fin I.numCons) (x : Fin I.numVars) :
    x ∈ (I.toAlgExprSystem c).linearVars ↔ I.hasLinEdge x c = true := by
  rw [toAlgExprSystem_apply, mem_linearVars_realizeIncidence, I.hasLinEdge_def]

/-- Full bipartite incidence of `I.toAlgExprSystem` coincides with `I.hasEdge`. -/
theorem bipartiteIncidence_toAlgExprSystem (I : MaxAggregationInstance)
    (x : Fin I.numVars) (c : Fin I.numCons) :
    bipartiteIncidence I.toAlgExprSystem x c ↔ I.hasEdge x c = true := by simp

/-- Linear bipartite incidence of `I.toAlgExprSystem` coincides with `I.hasLinEdge`. -/
theorem linearIncidence_toAlgExprSystem (I : MaxAggregationInstance)
    (x : Fin I.numVars) (c : Fin I.numCons) :
    linearIncidence I.toAlgExprSystem x c ↔ I.hasLinEdge x c = true := by
  rw [linearIncidence_iff, I.mem_linearVars_toAlgExprSystem]

/-- Existence of a valid aggregation set of size at least `k` for `I` is equivalent to existence
of a valid ordered aggregation list of length at least `k` on the realized `AlgExpr ℝ` constraint
system `I.toAlgExprSystem`. -/
theorem exists_isValidAggregationSet_card_le_iff_exists_isValidAggregationList
    (I : MaxAggregationInstance) (k : ℕ) :
    (∃ M, IsValidAggregationSet I M ∧ k ≤ M.card) ↔
      ∃ M : List (Fin I.numVars × Fin I.numCons),
        IsValidAggregationList I.toAlgExprSystem Finset.univ Finset.univ M ∧ k ≤ M.length := by
  rw [exists_isValidAggregationSet_card_le_iff_orderedWitness]
  constructor
  · rintro ⟨xSeq, cSeq, hW⟩
    rcases isOrderedAggregationWitness_iff.mp hW with ⟨hx, hc, hlin, htri⟩
    let M := (List.finRange k).map fun i ↦ (xSeq i, cSeq i)
    refine ⟨M, isValidAggregationList_def _ _ _ M |>.mpr ⟨?_, ?_, ?_, ?_⟩, by simp [M]⟩
    · simpa [M, List.map_map, Function.comp_def] using (List.nodup_finRange k).map hx
    · simpa [M, List.map_map, Function.comp_def] using (List.nodup_finRange k).map hc
    · intro p hp; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      exact ⟨Finset.mem_univ _, Finset.mem_univ _,
        (I.mem_linearVars_toAlgExprSystem _ _).mpr (hlin i)⟩
    · intro i j hi hj hij
      have hi' : i < k := by simpa [M] using hi
      have hj' : j < k := by simpa [M] using hj
      have hnot : I.hasEdge (xSeq ⟨j, hj'⟩) (cSeq ⟨i, hi'⟩) ≠ true := by
        rw [htri ⟨i, hi'⟩ ⟨j, hj'⟩ hij]; decide
      simpa [M] using hnot
  · rintro ⟨M, hM, hk⟩
    refine ⟨fun i ↦ (M[i.1]'(Nat.lt_of_lt_of_le i.2 hk)).1,
      fun i ↦ (M[i.1]'(Nat.lt_of_lt_of_le i.2 hk)).2,
      isOrderedAggregationWitness_iff.mpr
        ⟨injective_fin_of_nodup_map hM.nodup_fst hk,
         injective_fin_of_nodup_map hM.nodup_snd hk,
         fun i ↦ (I.mem_linearVars_toAlgExprSystem _ _).mp
           (hM.mem_linearVars (List.getElem_mem (Nat.lt_of_lt_of_le i.2 hk))),
         fun i j hij ↦ Bool.eq_false_iff.mpr ((I.mem_allVars_toAlgExprSystem _ _).not.mp
           (hM.notMem_allVars_of_lt
             (Nat.lt_of_lt_of_le i.2 hk) (Nat.lt_of_lt_of_le j.2 hk) hij))⟩⟩

/-- Membership of `I` in `maxAggregationLanguage` holds if and only if the realized `AlgExpr ℝ`
constraint system `I.toAlgExprSystem` admits a valid aggregation list of length at least
`I.target`. -/
theorem mem_maxAggregationLanguage_iff_exists_isValidAggregationList
    (I : MaxAggregationInstance) :
    I ∈ maxAggregationLanguage ↔
      ∃ M : List (Fin I.numVars × Fin I.numCons),
        IsValidAggregationList I.toAlgExprSystem Finset.univ Finset.univ M ∧
          I.target ≤ M.length := by
  rw [mem_maxAggregationLanguage_iff]
  exact exists_isValidAggregationSet_card_le_iff_exists_isValidAggregationList I I.target

end RealizationBridge

/-! ### Section 2: Greedy Variable Aggregation Heuristic (Algorithm 1) -/

section GreedyHeuristic

variable {R X ι : Type*} [CommRing R] [DecidableEq R] [DecidableEq X]

/-- Single outer-loop step of the greedy variable-aggregation heuristic on state `(M, S)` at
constraint `c`: selects the first variable `x` in `X_order` appearing linearly in `C c` with
`x ∉ S`, appends `(x, c)` to `M`, and adds `(C c).allVars` to the forbidden set `S`. -/
def greedyStep (C : ι → AlgExpr R X) (X_order : List X)
    (st : List (X × ι) × Finset X) (c : ι) : List (X × ι) × Finset X :=
  match X_order.find? (fun x ↦ decide (x ∈ (C c).linearVars ∧ x ∉ st.2)) with
  | some x => (st.1 ++ [(x, c)], st.2 ∪ (C c).allVars)
  | none => st

theorem greedyStep_def (C : ι → AlgExpr R X) (X_order : List X)
    (st : List (X × ι) × Finset X) (c : ι) :
    greedyStep C X_order st c =
      match X_order.find? (fun x ↦ decide (x ∈ (C c).linearVars ∧ x ∉ st.2)) with
      | some x => (st.1 ++ [(x, c)], st.2 ∪ (C c).allVars)
      | none => st := by rfl

/-- Ordered variable-constraint elimination list returned by the greedy heuristic over variable
search order `X_order` and constraint iteration order `C_order`. -/
def greedyAggregationList (C : ι → AlgExpr R X) (X_order : List X) (C_order : List ι) :
    List (X × ι) :=
  (C_order.foldl (greedyStep C X_order) ([], ∅)).1

theorem greedyAggregationList_def (C : ι → AlgExpr R X) (X_order : List X) (C_order : List ι) :
    greedyAggregationList C X_order C_order =
      (C_order.foldl (greedyStep C X_order) ([], ∅)).1 := by rfl

@[simp] theorem greedyAggregationList_nil (C : ι → AlgExpr R X) (X_order : List X) :
    greedyAggregationList C X_order [] = [] := by rfl

/-- Finite-set wrapper for the greedy aggregation heuristic using `X_sub.toList` and
`C_sub.toList`. -/
noncomputable def greedyAggregation (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) : List (X × ι) :=
  greedyAggregationList C X_sub.toList C_sub.toList

theorem greedyAggregation_def (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι) :
    greedyAggregation C X_sub C_sub = greedyAggregationList C X_sub.toList C_sub.toList := by rfl

/-- Finite matching of variable-constraint pairs returned by the greedy aggregation heuristic on
`(X_sub, C_sub)`. -/
noncomputable def greedyAggregationSet [DecidableEq ι] (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) : Finset (X × ι) :=
  (greedyAggregation C X_sub C_sub).toFinset

theorem greedyAggregationSet_def [DecidableEq ι] (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    greedyAggregationSet C X_sub C_sub = (greedyAggregation C X_sub C_sub).toFinset := by rfl

private theorem foldl_greedyStep_invariant (C : ι → AlgExpr R X) (X_order : List X)
    (X_sub : Finset X) (C_all : Finset ι) (hX : ∀ x ∈ X_order, x ∈ X_sub) :
    ∀ (cs : List ι) (st : List (X × ι) × Finset X),
      cs.Nodup → (∀ c ∈ cs, c ∈ C_all) → IsValidAggregationList C X_sub C_all st.1 →
      (∀ p ∈ st.1, (C p.2).allVars ⊆ st.2) → (∀ p ∈ st.1, ∀ c ∈ cs, p.2 ≠ c) →
      IsValidAggregationList C X_sub C_all (cs.foldl (greedyStep C X_order) st).1 := by
  intro cs; induction cs with
  | nil => intro st _ _ hvalid _ _; exact hvalid
  | cons c cs ih =>
    intro st hnd hcs_mem hvalid hall hfresh
    rw [List.nodup_cons] at hnd; rw [List.foldl_cons, greedyStep_def]
    cases hfind : X_order.find? (fun x ↦ decide (x ∈ (C c).linearVars ∧ x ∉ st.2)) with
    | none =>
      exact ih st hnd.2 (fun c' hc' ↦ hcs_mem c' (List.mem_cons_of_mem c hc'))
        hvalid hall (fun p hp c' hc' ↦ hfresh p hp c' (List.mem_cons_of_mem c hc'))
    | some x =>
      have hx_ord : x ∈ X_order := List.mem_of_find?_eq_some hfind
      have hx_pred : x ∈ (C c).linearVars ∧ x ∉ st.2 :=
        of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1
      have hvalid' : IsValidAggregationList C X_sub C_all (st.1 ++ [(x, c)]) :=
        (isValidAggregationList_append_singleton _ _ _ _ _).mpr
          ⟨hvalid, hX x hx_ord, hcs_mem c List.mem_cons_self, hx_pred.1,
            fun p hp ↦ hfresh p hp c List.mem_cons_self,
            fun p hp hx_in ↦ hx_pred.2 (hall p hp hx_in)⟩
      have hall' : ∀ p ∈ st.1 ++ [(x, c)], (C p.2).allVars ⊆ st.2 ∪ (C c).allVars := by
        intro p hp; rcases List.mem_append.mp hp with hp_old | hp_new
        · exact (hall p hp_old).trans Finset.subset_union_left
        · rw [List.mem_singleton.mp hp_new]; exact Finset.subset_union_right
      have hfresh' : ∀ p ∈ st.1 ++ [(x, c)], ∀ c' ∈ cs, p.2 ≠ c' := by
        intro p hp c' hc'; rcases List.mem_append.mp hp with hp_old | hp_new
        · exact hfresh p hp_old c' (List.mem_cons_of_mem c hc')
        · rw [List.mem_singleton.mp hp_new]; intro heq; dsimp only at heq; exact hnd.1 (heq ▸ hc')
      exact ih (st.1 ++ [(x, c)], st.2 ∪ (C c).allVars) hnd.2
        (fun c' hc' ↦ hcs_mem c' (List.mem_cons_of_mem c hc')) hvalid' hall' hfresh'

/-- Whenever `C_order` has no duplicate constraints, `greedyAggregationList` returns a valid
lower-triangular linear aggregation list on `(X_order.toFinset, C_order.toFinset)`. -/
theorem isValidAggregationList_greedyAggregationList [DecidableEq ι] (C : ι → AlgExpr R X)
    (X_order : List X) {C_order : List ι} (hC : C_order.Nodup) :
    IsValidAggregationList C X_order.toFinset C_order.toFinset
      (greedyAggregationList C X_order C_order) :=
  foldl_greedyStep_invariant C X_order X_order.toFinset C_order.toFinset
    (fun _ hx ↦ List.mem_toFinset.mpr hx) C_order ([], ∅) hC
    (fun _ hc ↦ List.mem_toFinset.mpr hc) (isValidAggregationList_nil _ _ _)
    (fun _ hp ↦ absurd hp List.not_mem_nil) (fun _ hp ↦ absurd hp List.not_mem_nil)

/-- `greedyAggregation C X_sub C_sub` is always a valid ordered aggregation list on
`(X_sub, C_sub)`. -/
theorem isValidAggregationList_greedyAggregation (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    IsValidAggregationList C X_sub C_sub (greedyAggregation C X_sub C_sub) := by
  classical
  simpa [greedyAggregation_def, Finset.toList_toFinset] using
    isValidAggregationList_greedyAggregationList C X_sub.toList C_sub.nodup_toList

/-- `greedyAggregationSet C X_sub C_sub` is a linear variable-constraint matching on
`(X_sub, C_sub)`. -/
theorem isLinearMatching_greedyAggregationSet [DecidableEq ι] (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    IsLinearMatching C X_sub C_sub (greedyAggregationSet C X_sub C_sub) :=
  (isValidAggregationList_greedyAggregation C X_sub C_sub).isLinearMatching_toFinset

private theorem length_fst_foldl_greedyStep_le (C : ι → AlgExpr R X) (X_order : List X) :
    ∀ (cs : List ι) (st : List (X × ι) × Finset X),
      (cs.foldl (greedyStep C X_order) st).1.length ≤ st.1.length + cs.length := by
  intro cs; induction cs with
  | nil => intro st; simp
  | cons c cs ih =>
    intro st; rw [List.foldl_cons, List.length_cons]
    have hstep : (greedyStep C X_order st c).1.length ≤ st.1.length + 1 := by
      rw [greedyStep_def]; cases X_order.find? _ <;> simp
    exact le_trans (ih (greedyStep C X_order st c)) (by omega)

private theorem le_length_fst_foldl_greedyStep (C : ι → AlgExpr R X) (X_order : List X) :
    ∀ (cs : List ι) (st : List (X × ι) × Finset X),
      st.1.length ≤ (cs.foldl (greedyStep C X_order) st).1.length := by
  intro cs; induction cs with
  | nil => intro st; simp
  | cons c cs ih =>
    intro st; rw [List.foldl_cons]
    have hstep : st.1.length ≤ (greedyStep C X_order st c).1.length := by
      rw [greedyStep_def]; cases X_order.find? _ <;> simp
    exact le_trans hstep (ih (greedyStep C X_order st c))

/-- The greedy heuristic selects at most one variable-constraint pair per constraint in `C_order`.
-/
theorem length_greedyAggregationList_le (C : ι → AlgExpr R X)
    (X_order : List X) (C_order : List ι) :
    (greedyAggregationList C X_order C_order).length ≤ C_order.length := by
  simpa [greedyAggregationList_def] using length_fst_foldl_greedyStep_le C X_order C_order ([], ∅)

/-- The cardinality of `greedyAggregationSet` equals the length of `greedyAggregation`. -/
theorem card_greedyAggregationSet_eq_length [DecidableEq ι] (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    (greedyAggregationSet C X_sub C_sub).card = (greedyAggregation C X_sub C_sub).length :=
  (isValidAggregationList_greedyAggregation C X_sub C_sub).card_toFinset

/-- The cardinality of `greedyAggregationSet C X_sub C_sub` is at most `C_sub.card`. -/
theorem card_greedyAggregationSet_le_card_right [DecidableEq ι] (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    (greedyAggregationSet C X_sub C_sub).card ≤ C_sub.card := by
  rw [card_greedyAggregationSet_eq_length, greedyAggregation_def]
  exact le_trans (length_greedyAggregationList_le C X_sub.toList C_sub.toList)
    (by simp [Finset.length_toList])

/-- The cardinality of `greedyAggregationSet C X_sub C_sub` is bounded by both `X_sub.card` and
`C_sub.card`. -/
theorem card_greedyAggregationSet_le_min [DecidableEq ι] (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    (greedyAggregationSet C X_sub C_sub).card ≤ min X_sub.card C_sub.card := by
  rw [card_greedyAggregationSet_eq_length]
  exact (isValidAggregationList_greedyAggregation C X_sub C_sub).length_le_min

/-- If the first constraint `c₀` encountered in `C_order = c₀ :: cs` contains at least one linear
variable from `X_order`, then `greedyAggregationList` returns at least one pair. -/
theorem one_le_length_greedyAggregationList (C : ι → AlgExpr R X) (X_order : List X)
    (c₀ : ι) (cs : List ι) (hlin : ∃ x ∈ X_order, x ∈ (C c₀).linearVars) :
    1 ≤ (greedyAggregationList C X_order (c₀ :: cs)).length := by
  obtain ⟨x₀, hx₀_ord, hx₀_lin⟩ := hlin
  rw [greedyAggregationList_def, List.foldl_cons]
  have hsome :
      (X_order.find? (fun x ↦ decide (x ∈ (C c₀).linearVars ∧ x ∉ (∅ : Finset X)))).isSome :=
    List.find?_isSome.mpr ⟨x₀, hx₀_ord, decide_eq_true ⟨hx₀_lin, Finset.notMem_empty x₀⟩⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
  have hstep : greedyStep C X_order ([], ∅) c₀ = ([(y, c₀)], ∅ ∪ (C c₀).allVars) := by
    rw [greedyStep_def, hy]; rfl
  rw [hstep]
  simpa using le_length_fst_foldl_greedyStep C X_order cs ([(y, c₀)], ∅ ∪ (C c₀).allVars)

/-- Whenever `C_sub` is nonempty and every constraint in `C_sub` contains at least one linear
variable in `X_sub`, `greedyAggregation C X_sub C_sub` has length at least `1`. -/
theorem one_le_length_greedyAggregation (C : ι → AlgExpr R X)
    {X_sub : Finset X} {C_sub : Finset ι} (hC : C_sub.Nonempty)
    (hlin : ∀ c ∈ C_sub, ∃ x ∈ X_sub, x ∈ (C c).linearVars) :
    1 ≤ (greedyAggregation C X_sub C_sub).length := by
  rw [greedyAggregation_def]
  cases hlist : C_sub.toList with
  | nil =>
    exact absurd (by simpa [Finset.length_toList] using congrArg List.length hlist)
      (Finset.card_ne_zero.mpr hC)
  | cons c₀ cs =>
    obtain ⟨x₀, hx₀, hx₀_lin⟩ := hlin c₀ (Finset.mem_toList.mp (hlist ▸ List.mem_cons_self))
    exact one_le_length_greedyAggregationList C X_sub.toList c₀ cs
      ⟨x₀, Finset.mem_toList.mpr hx₀, hx₀_lin⟩

/-- Whenever `C_sub` is nonempty and every constraint in `C_sub` contains at least one linear
variable in `X_sub`, `greedyAggregationSet C X_sub C_sub` has cardinality at least `1`. -/
theorem one_le_card_greedyAggregationSet [DecidableEq ι] (C : ι → AlgExpr R X)
    {X_sub : Finset X} {C_sub : Finset ι} (hC : C_sub.Nonempty)
    (hlin : ∀ c ∈ C_sub, ∃ x ∈ X_sub, x ∈ (C c).linearVars) :
    1 ≤ (greedyAggregationSet C X_sub C_sub).card := by
  rw [card_greedyAggregationSet_eq_length]; exact one_le_length_greedyAggregation C hC hlin

end GreedyHeuristic

/-! ### Section 3: Linear-Matching Aggregation Algorithm (Algorithm 2) and Bounds (Theorem 2) -/

section LinearMatchingAlgorithm

variable {R X ι : Type*} [CommRing R] [DecidableEq R] [DecidableEq X]

/-- `M_L` is a maximum-cardinality linear matching on `(X_sub, C_sub)` for `C` if `M_L` is a
linear matching and every linear matching `M'` on `(X_sub, C_sub)` has `M'.card ≤ M_L.card`. -/
def IsMaximumLinearMatching (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι)
    (M_L : Finset (X × ι)) : Prop :=
  IsLinearMatching C X_sub C_sub M_L ∧
    ∀ M' : Finset (X × ι), IsLinearMatching C X_sub C_sub M' → M'.card ≤ M_L.card

theorem isMaximumLinearMatching_def (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι)
    (M_L : Finset (X × ι)) :
    IsMaximumLinearMatching C X_sub C_sub M_L ↔
      IsLinearMatching C X_sub C_sub M_L ∧
        ∀ M' : Finset (X × ι), IsLinearMatching C X_sub C_sub M' → M'.card ≤ M_L.card := by rfl

@[simp, grind =]
theorem isMaximumLinearMatching_iff {C : ι → AlgExpr R X} {X_sub : Finset X} {C_sub : Finset ι}
    {M_L : Finset (X × ι)} :
    IsMaximumLinearMatching C X_sub C_sub M_L ↔
      IsLinearMatching C X_sub C_sub M_L ∧
        ∀ M' : Finset (X × ι), IsLinearMatching C X_sub C_sub M' → M'.card ≤ M_L.card := by rfl

namespace IsMaximumLinearMatching

variable {C : ι → AlgExpr R X} {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}

/-- A maximum linear matching is a linear matching. -/
theorem isLinearMatching (h : IsMaximumLinearMatching C X_sub C_sub M_L) :
    IsLinearMatching C X_sub C_sub M_L := h.1

/-- Every linear matching on `(X_sub, C_sub)` has cardinality at most `M_L.card`. -/
theorem card_le (h : IsMaximumLinearMatching C X_sub C_sub M_L) {M' : Finset (X × ι)}
    (hM' : IsLinearMatching C X_sub C_sub M') : M'.card ≤ M_L.card := h.2 M' hM'

/-- Any two maximum linear matchings on `(X_sub, C_sub)` have equal cardinality. -/
theorem card_eq {M₁ M₂ : Finset (X × ι)}
    (h₁ : IsMaximumLinearMatching C X_sub C_sub M₁)
    (h₂ : IsMaximumLinearMatching C X_sub C_sub M₂) : M₁.card = M₂.card :=
  le_antisymm (h₂.card_le h₁.isLinearMatching) (h₁.card_le h₂.isLinearMatching)

/-- Global suboptimality upper bound: the length of any valid aggregation list on `(X_sub, C_sub)`
is bounded above by the cardinality of any maximum linear matching `M_L`. -/
theorem length_validAggregationList_le (h : IsMaximumLinearMatching C X_sub C_sub M_L)
    {M : List (X × ι)} (hM : IsValidAggregationList C X_sub C_sub M) :
    M.length ≤ M_L.card := by
  classical
  rw [← hM.card_toFinset]; exact h.card_le hM.isLinearMatching_toFinset

end IsMaximumLinearMatching

/-- Every finite variable-constraint subsystem `(X_sub, C_sub)` admits a maximum-cardinality
linear matching. -/
theorem exists_isMaximumLinearMatching (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    ∃ M_L : Finset (X × ι), IsMaximumLinearMatching C X_sub C_sub M_L := by
  classical
  let candidates := (X_sub ×ˢ C_sub).powerset.filter (IsLinearMatching C X_sub C_sub)
  have hne : candidates.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isLinearMatching_empty C X_sub C_sub⟩⟩
  obtain ⟨M_L, hM_mem, hM_max⟩ := candidates.exists_max_image Finset.card hne
  exact ⟨M_L, (Finset.mem_filter.mp hM_mem).2, fun M' hM' ↦ hM_max M' (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr fun p hp ↦ Finset.mem_product.mpr ⟨hM'.fst_mem hp, hM'.snd_mem hp⟩,
      hM'⟩)⟩

/-- Canonical maximum-cardinality linear matching on `(X_sub, C_sub)` for `C`. -/
noncomputable def maximumLinearMatching (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) : Finset (X × ι) :=
  Classical.choose (exists_isMaximumLinearMatching C X_sub C_sub)

theorem maximumLinearMatching_def (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι) :
    maximumLinearMatching C X_sub C_sub =
      Classical.choose (exists_isMaximumLinearMatching C X_sub C_sub) := by rfl

/-- `maximumLinearMatching C X_sub C_sub` satisfies `IsMaximumLinearMatching`. -/
theorem isMaximumLinearMatching_maximumLinearMatching (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    IsMaximumLinearMatching C X_sub C_sub (maximumLinearMatching C X_sub C_sub) :=
  Classical.choose_spec (exists_isMaximumLinearMatching C X_sub C_sub)

/-- `maximumLinearMatching C X_sub C_sub` is a linear matching on `(X_sub, C_sub)`. -/
theorem isLinearMatching_maximumLinearMatching (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    IsLinearMatching C X_sub C_sub (maximumLinearMatching C X_sub C_sub) :=
  (isMaximumLinearMatching_maximumLinearMatching C X_sub C_sub).isLinearMatching

/-- The length of every valid aggregation list on `(X_sub, C_sub)` is bounded above by the
cardinality of `maximumLinearMatching C X_sub C_sub`. -/
theorem IsValidAggregationList.length_le_card_maximumLinearMatching
    {C : ι → AlgExpr R X} {X_sub : Finset X} {C_sub : Finset ι} {M : List (X × ι)}
    (hM : IsValidAggregationList C X_sub C_sub M) :
    M.length ≤ (maximumLinearMatching C X_sub C_sub).card :=
  (isMaximumLinearMatching_maximumLinearMatching C X_sub C_sub).length_validAggregationList_le hM

/-- Monotonicity of `IsValidAggregationList` under enlarging the ambient variable and constraint
subsets. -/
theorem IsValidAggregationList.mono {C : ι → AlgExpr R X}
    {X₁ X₂ : Finset X} {C₁ C₂ : Finset ι} {M : List (X × ι)}
    (h : IsValidAggregationList C X₁ C₁ M) (hX : X₁ ⊆ X₂) (hC : C₁ ⊆ C₂) :
    IsValidAggregationList C X₂ C₂ M := by
  rw [isValidAggregationList_def] at h ⊢
  exact ⟨h.1, h.2.1,
    fun p hp ↦ ⟨hX (h.2.2.1 p hp).1, hC (h.2.2.1 p hp).2.1, (h.2.2.1 p hp).2.2⟩, h.2.2.2⟩

/-- Concatenation of two valid aggregation lists preserves `IsValidAggregationList` whenever
their constraints are disjoint and no variable in `L₂` participates in any constraint of `L₁`. -/
theorem isValidAggregationList_append (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) {L₁ L₂ : List (X × ι)}
    (h₁ : IsValidAggregationList C X_sub C_sub L₁)
    (h₂ : IsValidAggregationList C X_sub C_sub L₂)
    (hsnd_ne : ∀ p₁ ∈ L₁, ∀ p₂ ∈ L₂, p₁.2 ≠ p₂.2)
    (htri : ∀ p₁ ∈ L₁, ∀ p₂ ∈ L₂, p₂.1 ∉ (C p₁.2).allVars) :
    IsValidAggregationList C X_sub C_sub (L₁ ++ L₂) := by
  induction L₂ using List.reverseRecOn with
  | nil => simpa using h₁
  | append_singleton M q ih =>
    rcases (isValidAggregationList_append_singleton _ _ _ _ _).mp h₂ with
      ⟨hM, hqX, hqC, hqLin, hsnd_Mq, htri_Mq⟩
    rw [← List.append_assoc, isValidAggregationList_append_singleton]
    refine ⟨ih hM (fun p₁ hp₁ p₂ hp₂ ↦ hsnd_ne p₁ hp₁ p₂ (List.mem_append_left _ hp₂))
        (fun p₁ hp₁ p₂ hp₂ ↦ htri p₁ hp₁ p₂ (List.mem_append_left _ hp₂)),
      hqX, hqC, hqLin, ?_, ?_⟩ <;> intro p hp <;> rcases List.mem_append.mp hp with hp₁ | hpM
    · exact hsnd_ne p hp₁ q (by simp)
    · exact hsnd_Mq p hpM
    · exact htri p hp₁ q (by simp)
    · exact htri_Mq p hpM

private theorem isValidAggregationList_flatten (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) :
    ∀ (ls : List (List (X × ι))), (∀ L ∈ ls, IsValidAggregationList C X_sub C_sub L) →
      (∀ ⦃i j : ℕ⦄ (hi : i < ls.length) (hj : j < ls.length),
        i < j → ∀ p₁ ∈ ls[i], ∀ p₂ ∈ ls[j], p₁.2 ≠ p₂.2 ∧ p₂.1 ∉ (C p₁.2).allVars) →
      IsValidAggregationList C X_sub C_sub ls.flatten := by
  intro ls; induction ls with
  | nil => intro _ _; exact isValidAggregationList_nil C X_sub C_sub
  | cons L rest ih =>
    intro hall hpair; rw [List.flatten_cons]
    have hrest := ih (fun L' hL' ↦ hall L' (List.mem_cons_of_mem L hL'))
      fun i j hi hj hij p₁ hp₁ p₂ hp₂ ↦ hpair (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        (Nat.succ_lt_succ hij) p₁ (by simpa using hp₁) p₂ (by simpa using hp₂)
    have hsep : ∀ p₁ ∈ L, ∀ p₂ ∈ rest.flatten, p₁.2 ≠ p₂.2 ∧ p₂.1 ∉ (C p₁.2).allVars := by
      intro p₁ hp₁ p₂ hp₂
      obtain ⟨L', hL'_mem, hp₂_L'⟩ := List.mem_flatten.mp hp₂
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hL'_mem
      exact hpair (Nat.zero_lt_succ rest.length) (Nat.succ_lt_succ hk) (Nat.zero_lt_succ k)
        p₁ (by simpa using hp₁) p₂ (by simpa using hp₂_L')
    exact isValidAggregationList_append C X_sub C_sub (hall L List.mem_cons_self) hrest
      (fun p₁ hp₁ p₂ hp₂ ↦ (hsep p₁ hp₁ p₂ hp₂).1) (fun p₁ hp₁ p₂ hp₂ ↦ (hsep p₁ hp₁ p₂ hp₂).2)

/-- Ordered aggregation list extracted from a single block `T` by the linear-matching heuristic:
keeps `T.toList` directly when `T.card = 1`, and applies `greedyAggregation` on the block's
columns and rows when `T.card ≠ 1`. -/
noncomputable def linearMatchingBlockList [DecidableEq ι] (C : ι → AlgExpr R X)
    (T : Finset (X × ι)) : List (X × ι) :=
  if T.card = 1 then T.toList
  else greedyAggregation C (Digraph.edgeBlockCols T) (Digraph.edgeBlockRows T)

theorem linearMatchingBlockList_def [DecidableEq ι] (C : ι → AlgExpr R X) (T : Finset (X × ι)) :
    linearMatchingBlockList C T =
      if T.card = 1 then T.toList
      else greedyAggregation C (Digraph.edgeBlockCols T) (Digraph.edgeBlockRows T) := by rfl

/-- Ordered variable-constraint elimination list returned by the linear-matching aggregation
algorithm applied to a linear matching `M_L` on `(X_sub, C_sub)`. -/
noncomputable def linearMatchingAggregationList [DecidableEq ι] (C : ι → AlgExpr R X)
    {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) : List (X × ι) :=
  ((incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd).map fun T ↦
    if T.card = 1 then T.toList
    else greedyAggregation C (Digraph.edgeBlockCols T) (Digraph.edgeBlockRows T)).flatten

theorem linearMatchingAggregationList_def [DecidableEq ι] (C : ι → AlgExpr R X)
    {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) :
    linearMatchingAggregationList C hM =
      ((incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd).map fun T ↦
        if T.card = 1 then T.toList
        else
          greedyAggregation C (Digraph.edgeBlockCols T) (Digraph.edgeBlockRows T)).flatten := by
  rfl

theorem linearMatchingAggregationList_eq_map_blockList [DecidableEq ι] (C : ι → AlgExpr R X)
    {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) :
    linearMatchingAggregationList C hM =
      ((incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd).map
        (linearMatchingBlockList C)).flatten := by rfl

/-- Finite aggregation matching returned by the linear-matching aggregation algorithm applied to a
linear matching `M_L` on `(X_sub, C_sub)`. -/
noncomputable def linearMatchingAggregationSet [DecidableEq ι] (C : ι → AlgExpr R X)
    {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) : Finset (X × ι) :=
  (linearMatchingAggregationList C hM).toFinset

theorem linearMatchingAggregationSet_def [DecidableEq ι] (C : ι → AlgExpr R X)
    {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) :
    linearMatchingAggregationSet C hM = (linearMatchingAggregationList C hM).toFinset := by rfl

/-- Top-level linear-matching aggregation method taking `(X_sub, C_sub)` and instantiating the
algorithm at `maximumLinearMatching C X_sub C_sub`. -/
noncomputable def linearMatchingMethod [DecidableEq ι] (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) : Finset (X × ι) :=
  linearMatchingAggregationSet C (isLinearMatching_maximumLinearMatching C X_sub C_sub)

theorem linearMatchingMethod_def [DecidableEq ι] (C : ι → AlgExpr R X)
    (X_sub : Finset X) (C_sub : Finset ι) :
    linearMatchingMethod C X_sub C_sub =
      linearMatchingAggregationSet C (isLinearMatching_maximumLinearMatching C X_sub C_sub) := by
  rfl

private theorem card_edgeBlockCols_of_mem_incidenceBlockTriangularize [DecidableEq ι]
    {C : ι → AlgExpr R X} {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) {T : Finset (X × ι)}
    (hT : T ∈ incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd) :
    (Digraph.edgeBlockCols T).card = T.card := by
  rw [Digraph.edgeBlockCols_def]
  exact Finset.card_image_of_injOn
    (hM.injOn_fst.mono (Finset.coe_subset.mpr (subset_of_mem_incidenceBlockTriangularize hT)))

private theorem card_edgeBlockRows_of_mem_incidenceBlockTriangularize [DecidableEq ι]
    {C : ι → AlgExpr R X} {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) {T : Finset (X × ι)}
    (hT : T ∈ incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd) :
    (Digraph.edgeBlockRows T).card = T.card := by
  rw [Digraph.edgeBlockRows_def]
  exact Finset.card_image_of_injOn
    (hM.injOn_snd.mono (Finset.coe_subset.mpr (subset_of_mem_incidenceBlockTriangularize hT)))

/-- On every block `T` of `incidenceBlockTriangularize`, `linearMatchingBlockList C T` is a valid
aggregation list on `(Digraph.edgeBlockCols T, Digraph.edgeBlockRows T)`. -/
theorem isValidAggregationList_linearMatchingBlockList [DecidableEq ι]
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) {T : Finset (X × ι)}
    (hT : T ∈ incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd) :
    IsValidAggregationList C (Digraph.edgeBlockCols T) (Digraph.edgeBlockRows T)
      (linearMatchingBlockList C T) := by
  rw [linearMatchingBlockList_def]; split_ifs with h1
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    have hpM : p ∈ M_L :=
      subset_of_mem_incidenceBlockTriangularize hT (Finset.mem_singleton_self p)
    have hsingleton : ({p} : Finset (X × ι)).toList = [] ++ [p] := by simp
    rw [hsingleton, isValidAggregationList_append_singleton]
    exact ⟨isValidAggregationList_nil _ _ _,
      Digraph.mem_edgeBlockCols_iff.mpr ⟨p, Finset.mem_singleton_self p, rfl⟩,
      Digraph.mem_edgeBlockRows_iff.mpr ⟨p, Finset.mem_singleton_self p, rfl⟩,
      hM.mem_linearVars hpM,
      fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  · exact isValidAggregationList_greedyAggregation C
      (Digraph.edgeBlockCols T) (Digraph.edgeBlockRows T)

/-- Every block `T` in `incidenceBlockTriangularize` contributes at least `1` pair to
`linearMatchingBlockList C T`. -/
theorem one_le_length_linearMatchingBlockList [DecidableEq ι]
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) {T : Finset (X × ι)}
    (hT : T ∈ incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd) :
    1 ≤ (linearMatchingBlockList C T).length := by
  rw [linearMatchingBlockList_def]; split_ifs with h1
  · simp [Finset.length_toList, h1]
  · have hRows_ne : (Digraph.edgeBlockRows T).Nonempty := by
      rw [Digraph.edgeBlockRows_def]
      exact (nonempty_of_mem_incidenceBlockTriangularize hT).image Prod.snd
    refine one_le_length_greedyAggregation C hRows_ne fun c hc ↦ ?_
    obtain ⟨p, hpT, rfl⟩ := Digraph.mem_edgeBlockRows_iff.mp hc
    exact ⟨p.1, Digraph.mem_edgeBlockCols_iff.mpr ⟨p, hpT, rfl⟩,
      hM.mem_linearVars (subset_of_mem_incidenceBlockTriangularize hT hpT)⟩

/-- Every block `T` in `incidenceBlockTriangularize` contributes at most `T.card` pairs to
`linearMatchingBlockList C T`. -/
theorem length_linearMatchingBlockList_le_card [DecidableEq ι]
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) {T : Finset (X × ι)}
    (hT : T ∈ incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd) :
    (linearMatchingBlockList C T).length ≤ T.card := by
  rw [linearMatchingBlockList_def]; split_ifs with h1
  · simp [Finset.length_toList]
  · rw [greedyAggregation_def]
    exact (length_greedyAggregationList_le C _ _).trans
      ((Finset.length_toList _).trans
        (card_edgeBlockRows_of_mem_incidenceBlockTriangularize hM hT)).le

/-- Soundness of the linear-matching aggregation heuristic: `linearMatchingAggregationList C hM`
is a valid lower-triangular linear aggregation list on `(X_sub, C_sub)`. -/
theorem isValidAggregationList_linearMatchingAggregationList [DecidableEq ι]
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) :
    IsValidAggregationList C X_sub C_sub (linearMatchingAggregationList C hM) := by
  rw [linearMatchingAggregationList_eq_map_blockList]
  set blocks := incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd
  refine isValidAggregationList_flatten C X_sub C_sub (blocks.map (linearMatchingBlockList C))
    ?_ ?_
  · intro L hL
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hL
    have hTM := subset_of_mem_incidenceBlockTriangularize hT
    exact (isValidAggregationList_linearMatchingBlockList C hM hT).mono
      (fun x hx ↦ by obtain ⟨p, hpT, rfl⟩ := Digraph.mem_edgeBlockCols_iff.mp hx
                     exact hM.fst_mem (hTM hpT))
      (fun c hc ↦ by obtain ⟨p, hpT, rfl⟩ := Digraph.mem_edgeBlockRows_iff.mp hc
                     exact hM.snd_mem (hTM hpT))
  · intro i j hi hj hij p₁ hp₁ p₂ hp₂
    have hi_b : i < blocks.length := by simpa using hi
    have hj_b : j < blocks.length := by simpa using hj
    simp only [List.getElem_map] at hp₁ hp₂
    have hval_i := isValidAggregationList_linearMatchingBlockList C hM (List.getElem_mem hi_b)
    have hval_j := isValidAggregationList_linearMatchingBlockList C hM (List.getElem_mem hj_b)
    obtain ⟨q₁, hq₁, hq₁_snd⟩ := Digraph.mem_edgeBlockRows_iff.mp (hval_i.snd_mem hp₁)
    obtain ⟨q₂, hq₂, hq₂_fst⟩ := Digraph.mem_edgeBlockCols_iff.mp (hval_j.fst_mem hp₂)
    obtain ⟨r₂, hr₂, hr₂_snd⟩ := Digraph.mem_edgeBlockRows_iff.mp (hval_j.snd_mem hp₂)
    refine ⟨fun heq_snd ↦ ?_, ?_⟩
    · have hdisj : Disjoint blocks[i] blocks[j] :=
        List.pairwise_iff_getElem.mp
          (pairwise_disjoint_incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd)
          i j hi_b hj_b hij
      have hqr_eq : q₁ = r₂ := hM.injOn_snd
        (subset_of_mem_incidenceBlockTriangularize (List.getElem_mem hi_b) hq₁)
        (subset_of_mem_incidenceBlockTriangularize (List.getElem_mem hj_b) hr₂)
        (hq₁_snd.trans (heq_snd.trans hr₂_snd.symm))
      exact Finset.disjoint_left.mp hdisj hq₁ (hqr_eq ▸ hr₂)
    · rw [← hq₂_fst, ← hq₁_snd]
      exact notMem_allVars_of_lt_incidenceBlockTriangularize hi_b hj_b hij hq₁ hq₂

/-- `linearMatchingAggregationSet C hM` is a linear variable-constraint matching on
`(X_sub, C_sub)`. -/
theorem isLinearMatching_linearMatchingAggregationSet [DecidableEq ι]
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) :
    IsLinearMatching C X_sub C_sub (linearMatchingAggregationSet C hM) :=
  (isValidAggregationList_linearMatchingAggregationList C hM).isLinearMatching_toFinset

/-- The cardinality of `linearMatchingAggregationSet C hM` equals the length of
`linearMatchingAggregationList C hM`. -/
theorem card_linearMatchingAggregationSet_eq_length [DecidableEq ι]
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) :
    (linearMatchingAggregationSet C hM).card = (linearMatchingAggregationList C hM).length :=
  (isValidAggregationList_linearMatchingAggregationList C hM).card_toFinset

/-- Every variable-constraint pair in `linearMatchingAggregationSet C hM` is a linear incidence
edge in `X_sub × C_sub`. -/
theorem mem_linearMatchingAggregationSet_linearVars [DecidableEq ι]
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) :
    ∀ p ∈ linearMatchingAggregationSet C hM,
      p.1 ∈ X_sub ∧ p.2 ∈ C_sub ∧ p.1 ∈ (C p.2).linearVars :=
  fun _ hp ↦
    have hLM := isLinearMatching_linearMatchingAggregationSet C hM
    ⟨hLM.fst_mem hp, hLM.snd_mem hp, hLM.mem_linearVars hp⟩

/-- `linearMatchingMethod C X_sub C_sub` is a linear matching on `(X_sub, C_sub)`. -/
theorem isLinearMatching_linearMatchingMethod [DecidableEq ι]
    (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι) :
    IsLinearMatching C X_sub C_sub (linearMatchingMethod C X_sub C_sub) :=
  isLinearMatching_linearMatchingAggregationSet C _

private theorem length_le_sum_map {α : Type*} {l : List α} {f : α → ℕ}
    (h : ∀ a ∈ l, 1 ≤ f a) : l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self; have := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx); omega

private theorem sum_map_eq_length {α : Type*} {l : List α} {f : α → ℕ}
    (h : ∀ a ∈ l, f a = 1) : (l.map f).sum = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx), Nat.add_comm]

private theorem le_of_mem_of_length_of_sum {α : Type*} {l : List α} {f : α → ℕ}
    (hpos : ∀ a ∈ l, 1 ≤ f a) {x : α} (hx : x ∈ l) :
    f x + l.length ≤ (l.map f).sum + 1 := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons a tl ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hxtl
    · have := length_le_sum_map fun y hy ↦ hpos y (List.mem_cons_of_mem x hy); omega
    · have := hpos a List.mem_cons_self
      have := ih (fun y hy ↦ hpos y (List.mem_cons_of_mem a hy)) hxtl; omega

private theorem sum_map_le_sum_map {α : Type*} {l : List α} {f g : α → ℕ}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self; have := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx); omega

private theorem sum_map_lt_sum_map {α : Type*} {l : List α} {f g : α → ℕ}
    (hle : ∀ a ∈ l, f a ≤ g a) (hlt : ∃ a ∈ l, f a < g a) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => rcases hlt with ⟨_, hmem, _⟩; exact absurd hmem List.not_mem_nil
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]; rcases hlt with ⟨b, hb, hfb⟩
    rcases List.mem_cons.mp hb with rfl | hbtl
    · have := sum_map_le_sum_map (l := tl) fun x hx ↦ hle x (List.mem_cons_of_mem b hx); omega
    · have := hle a List.mem_cons_self
      have := ih (fun x hx ↦ hle x (List.mem_cons_of_mem a hx)) ⟨b, hbtl, hfb⟩; omega

/-- Cardinality of `linearMatchingAggregationSet C hM` expressed as the sum of block contributions
over `incidenceBlockTriangularize`. -/
theorem card_linearMatchingAggregationSet_eq_sum_blocks [DecidableEq ι]
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) :
    (linearMatchingAggregationSet C hM).card =
      ((incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd).map
        fun T ↦ (linearMatchingBlockList C T).length).sum := by
  rw [card_linearMatchingAggregationSet_eq_length, linearMatchingAggregationList_eq_map_blockList,
    List.length_flatten, List.map_map]; rfl

/-- **Linear-Matching Aggregation Bounds** (general linear-matching form): for any linear matching
`M_L` on `(X_sub, C_sub)`, the cardinality `n_agg` of `linearMatchingAggregationSet C hM`
satisfies `n_block ≤ n_agg ≤ n_match`, where `n_block` is the number of diagonal blocks in
`incidenceBlockTriangularize C M_L` and `n_match = M_L.card`. -/
theorem linearMatchingAggregationSet_card_bounds [DecidableEq ι]
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) :
    (incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd).length ≤
        (linearMatchingAggregationSet C hM).card ∧
      (linearMatchingAggregationSet C hM).card ≤ M_L.card := by
  rw [card_linearMatchingAggregationSet_eq_sum_blocks]
  refine ⟨length_le_sum_map fun T hT ↦ one_le_length_linearMatchingBlockList C hM hT, ?_⟩
  exact (sum_map_le_sum_map fun T hT ↦ length_linearMatchingBlockList_le_card C hM hT).trans_eq
    (sum_map_card_incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd)

/-- **Linear-Matching Aggregation Bounds** (specialized to `maximumLinearMatching`): for
`M_L = maximumLinearMatching C X_sub C_sub`, the cardinality `n_agg` of
`linearMatchingMethod C X_sub C_sub` satisfies `n_block ≤ n_agg ≤ n_match`. -/
theorem matching_bounds_maximumLinearMatching [DecidableEq ι]
    (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι) :
    (incidenceBlockTriangularize C (maximumLinearMatching C X_sub C_sub)
        (isLinearMatching_maximumLinearMatching C X_sub C_sub).injOn_fst
        (isLinearMatching_maximumLinearMatching C X_sub C_sub).injOn_snd).length ≤
        (linearMatchingMethod C X_sub C_sub).card ∧
      (linearMatchingMethod C X_sub C_sub).card ≤
        (maximumLinearMatching C X_sub C_sub).card :=
  linearMatchingAggregationSet_card_bounds C
    (isLinearMatching_maximumLinearMatching C X_sub C_sub)

end LinearMatchingAlgorithm

/-! ### Section 4: Decomposability and `≤ 2 × 2` Block-Size Tightness -/

section BlockTightness

variable {R X ι : Type*} [CommRing R] [DecidableEq R] [DecidableEq X] [DecidableEq ι]

/-- **Perfectly Decomposable Case**: whenever every diagonal block `T` in
`incidenceBlockTriangularize` has size `1`, the block count `n_block`, aggregated count `n_agg`,
and matching size `n_match` all coincide (`n_block = n_agg = M_L.card`), and
`linearMatchingAggregationSet C hM = M_L`. -/
theorem card_linearMatchingAggregationSet_of_forall_card_eq_one
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L)
    (h1 : ∀ T ∈ incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd, T.card = 1) :
    (incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd).length =
        (linearMatchingAggregationSet C hM).card ∧
      (linearMatchingAggregationSet C hM).card = M_L.card ∧
      linearMatchingAggregationSet C hM = M_L := by
  have hsum_len :
      (incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd).length = M_L.card :=
    (sum_map_eq_length h1).symm.trans
      (sum_map_card_incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd)
  have hbounds := linearMatchingAggregationSet_card_bounds C hM
  have hcard_agg : (linearMatchingAggregationSet C hM).card = M_L.card := by omega
  have hsub : linearMatchingAggregationSet C hM ⊆ M_L := by
    intro p hp
    rw [linearMatchingAggregationSet_def, List.mem_toFinset,
      linearMatchingAggregationList_eq_map_blockList, List.mem_flatten] at hp
    obtain ⟨L, hL_mem, hpL⟩ := hp; obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hL_mem
    rw [linearMatchingBlockList_def, ite_eq_left_iff.mpr fun hne ↦ absurd (h1 T hT) hne] at hpL
    exact subset_of_mem_incidenceBlockTriangularize hT (Finset.mem_toList.mp hpL)
  exact ⟨hsum_len.trans hcard_agg.symm, hcard_agg,
    Finset.eq_of_subset_of_card_le hsub hcard_agg.ge⟩

/-- **Irreducible Block Strict Sub-Fullness**: on any diagonal block `T` in
`incidenceBlockTriangularize` with `1 < T.card`, every valid aggregation list `L` restricted to
`(Digraph.edgeBlockCols T, Digraph.edgeBlockRows T)` satisfies `L.length < T.card` (no full-size
lower-triangular elimination exists inside a nontrivial Strong-Hall block). -/
theorem length_lt_card_of_mem_incidenceBlockTriangularize
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) {T : Finset (X × ι)}
    (hT : T ∈ incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd)
    (hgt : 1 < T.card) {L : List (X × ι)}
    (hL : IsValidAggregationList C (Digraph.edgeBlockCols T) (Digraph.edgeBlockRows T) L) :
    L.length < T.card := by
  have hle : L.length ≤ T.card := by
    have hmin := hL.length_le_min
    rw [card_edgeBlockCols_of_mem_incidenceBlockTriangularize hM hT,
      card_edgeBlockRows_of_mem_incidenceBlockTriangularize hM hT, min_self] at hmin
    exact hmin
  by_contra hnot_lt
  have hlen : L.length = T.card := by omega
  have hTM : T ⊆ M_L := subset_of_mem_incidenceBlockTriangularize hT
  have hfstT : Set.InjOn Prod.fst (T : Set (X × ι)) :=
    hM.injOn_fst.mono (Finset.coe_subset.mpr hTM)
  have hsndT : Set.InjOn Prod.snd (T : Set (X × ι)) :=
    hM.injOn_snd.mono (Finset.coe_subset.mpr hTM)
  let toCol : Fin T.card → Digraph.edgeBlockCols T := fun i ↦
    ⟨(L[i.1]'(by omega)).1, hL.fst_mem (List.getElem_mem (by omega))⟩
  let toRow : Fin T.card → Digraph.edgeBlockRows T := fun i ↦
    ⟨(L[i.1]'(by omega)).2, hL.snd_mem (List.getElem_mem (by omega))⟩
  have hinj_col : Function.Injective toCol := fun _ _ hij ↦
    injective_fin_of_nodup_map hL.nodup_fst hlen.symm.le (congrArg Subtype.val hij)
  have hinj_row : Function.Injective toRow := fun _ _ hij ↦
    injective_fin_of_nodup_map hL.nodup_snd hlen.symm.le (congrArg Subtype.val hij)
  let eX := Equiv.ofBijective toCol ((Fintype.bijective_iff_injective_and_card toCol).mpr
    ⟨hinj_col, (Fintype.card_fin T.card).trans (card_edgeBlockCols_eq_of_injOn_fst T hfstT).symm⟩)
  let eC := Equiv.ofBijective toRow ((Fintype.bijective_iff_injective_and_card toRow).mpr
    ⟨hinj_row, (Fintype.card_fin T.card).trans (card_edgeBlockRows_eq_of_injOn_snd T hsndT).symm⟩)
  have hbt_eq_card : (incidenceBlockTriangularize C T hfstT hsndT).length = T.card :=
    (exists_lowerTriangular_incidenceMatrix_iff_length_eq_card C T hfstT hsndT
      fun p hp ↦ hM.mem_allVars (hTM hp)).mp
      ⟨eX, eC, fun _ _ hij ↦ hL.incidenceMatrix_eq_zero_of_lt (by omega) (by omega) hij⟩
  have hbt_eq_one := length_incidenceBlockTriangularize_of_mem hT hfstT hsndT
  omega

/-- On any `2 × 2` block `T ∈ incidenceBlockTriangularize` (`T.card = 2`), no valid aggregation
list on `(Digraph.edgeBlockCols T, Digraph.edgeBlockRows T)` can eliminate `2` variables; every
valid aggregation list on `T` has length at most `1`. -/
theorem not_exists_validAggregationList_length_two_of_card_eq_two
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) {T : Finset (X × ι)}
    (hT : T ∈ incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd)
    (hcard : T.card = 2) :
    ¬ ∃ L : List (X × ι),
      IsValidAggregationList C (Digraph.edgeBlockCols T) (Digraph.edgeBlockRows T) L ∧
        L.length = 2 := by
  rintro ⟨L, hL, hlen⟩
  have := length_lt_card_of_mem_incidenceBlockTriangularize C hM hT (by omega) hL
  omega

/-- Upper-bound equality characterization: `(linearMatchingAggregationSet C hM).card = M_L.card`
holds if and only if every block `T` in `incidenceBlockTriangularize` has size `1`. -/
theorem card_linearMatchingAggregationSet_eq_card_iff_forall_card_eq_one
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L) :
    (linearMatchingAggregationSet C hM).card = M_L.card ↔
      ∀ T ∈ incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd, T.card = 1 := by
  refine ⟨fun heq T hT ↦ ?_,
    fun h1 ↦ (card_linearMatchingAggregationSet_of_forall_card_eq_one C hM h1).2.1⟩
  have hpos := card_pos_of_mem_incidenceBlockTriangularize hT
  by_contra hne1
  have hlt_T := length_lt_card_of_mem_incidenceBlockTriangularize C hM hT (by omega)
    (isValidAggregationList_linearMatchingBlockList C hM hT)
  have hsum_lt := sum_map_lt_sum_map
    (fun B hB ↦ length_linearMatchingBlockList_le_card C hM hB) ⟨T, hT, hlt_T⟩
  rw [← card_linearMatchingAggregationSet_eq_sum_blocks C hM,
    sum_map_card_incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd] at hsum_lt
  omega

/-- **At-Most-`2 × 2` Block Tightness**: whenever every diagonal block `T` in
`incidenceBlockTriangularize` has size `1` or `2` (`T.card ≤ 2`), every block contributes exactly
`1` variable-constraint pair and `linearMatchingAggregationSet` achieves the lower bound
`n_agg = n_block` with equality. -/
theorem card_linearMatchingAggregationSet_eq_length_of_forall_card_le_two
    (C : ι → AlgExpr R X) {X_sub : Finset X} {C_sub : Finset ι} {M_L : Finset (X × ι)}
    (hM : IsLinearMatching C X_sub C_sub M_L)
    (hle2 : ∀ T ∈ incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd, T.card ≤ 2) :
    (linearMatchingAggregationSet C hM).card =
      (incidenceBlockTriangularize C M_L hM.injOn_fst hM.injOn_snd).length := by
  rw [card_linearMatchingAggregationSet_eq_sum_blocks]
  refine sum_map_eq_length fun T hT ↦ ?_
  have hlo := one_le_length_linearMatchingBlockList C hM hT
  have hpos := card_pos_of_mem_incidenceBlockTriangularize hT
  have hle := hle2 T hT
  by_cases h1 : T.card = 1
  · have hup := length_linearMatchingBlockList_le_card C hM hT; omega
  · have hlt := length_lt_card_of_mem_incidenceBlockTriangularize C hM hT (by omega)
      (isValidAggregationList_linearMatchingBlockList C hM hT); omega

end BlockTightness

/-! ### Section 5: Concrete Algebraic Witnesses over `ℝ` -/

section ConcreteWitnesses

private def finEquivSubtypeUniv {n : ℕ} {s : Finset (Fin n)} (hs : s = Finset.univ) :
    Fin n ≃ s where
  toFun x := ⟨x, hs ▸ Finset.mem_univ x⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private theorem edgeBlockCols_and_rows_eq_univ_of_card {n : ℕ}
    {C : Fin n → AlgExpr ℝ (Fin n)} {M_L : Finset (Fin n × Fin n)}
    (hM : IsLinearMatching C Finset.univ Finset.univ M_L) (hcard : M_L.card = n) :
    Digraph.edgeBlockCols M_L = Finset.univ ∧ Digraph.edgeBlockRows M_L = Finset.univ := by
  refine ⟨Finset.eq_univ_of_card _ ?_, Finset.eq_univ_of_card _ ?_⟩
  · rw [Digraph.edgeBlockCols_def, Finset.card_image_of_injOn hM.injOn_fst, hcard,
      Fintype.card_fin]
  · rw [Digraph.edgeBlockRows_def, Finset.card_image_of_injOn hM.injOn_snd, hcard,
      Fintype.card_fin]

private theorem isMaximumLinearMatching_of_card_eq {n : ℕ}
    {C : Fin n → AlgExpr ℝ (Fin n)} {M : Finset (Fin n × Fin n)} (hcard : M.card = n)
    (hfst : Set.InjOn Prod.fst (M : Set (Fin n × Fin n)))
    (hsnd : Set.InjOn Prod.snd (M : Set (Fin n × Fin n)))
    (hlin : ∀ p ∈ M, p.1 ∈ (C p.2).linearVars) :
    IsMaximumLinearMatching C Finset.univ Finset.univ M :=
  ⟨isLinearMatching_iff.mpr ⟨fun p hp ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, hlin p hp⟩,
    hfst, hsnd⟩, fun _ hM' ↦ by simpa [hcard] using hM'.card_le_min⟩

/-- Concrete `3 × 3` nonlinear lower-triangular real algebraic system (`x₀`, `x₁ + x₀²`,
`x₂ + x₁²`) whose maximum linear matching decomposes into three `1 × 1` blocks. -/
def decomposableThreeSystem : Fin 3 → AlgExpr ℝ (Fin 3)
  | 0 => .var 0
  | 1 => .add (.var 1) (.pow (.var 0) 2)
  | 2 => .add (.var 2) (.pow (.var 1) 2)

@[simp] theorem decomposableThreeSystem_zero : decomposableThreeSystem 0 = .var 0 := by rfl
@[simp] theorem decomposableThreeSystem_one :
    decomposableThreeSystem 1 = .add (.var 1) (.pow (.var 0) 2) := by rfl
@[simp] theorem decomposableThreeSystem_two :
    decomposableThreeSystem 2 = .add (.var 2) (.pow (.var 1) 2) := by rfl

/-- Diagonal perfect linear matching `{(0, 0), (1, 1), (2, 2)}` on `decomposableThreeSystem`. -/
def decomposableThreeDiagMatching : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}

theorem decomposableThreeDiagMatching_def :
    decomposableThreeDiagMatching = {(0, 0), (1, 1), (2, 2)} := by rfl

private theorem linearVars_decomposableThreeSystem (c : Fin 3) :
    (decomposableThreeSystem c).linearVars = {c} := by
  fin_cases c <;> (ext x; fin_cases x <;> simp [AlgExpr.nonlinVars_pow, AlgExpr.linCoeff_pow])

/-- `decomposableThreeDiagMatching` is a maximum linear matching of cardinality `3` for
`decomposableThreeSystem`. -/
theorem isMaximumLinearMatching_decomposableThreeDiagMatching :
    IsMaximumLinearMatching decomposableThreeSystem Finset.univ Finset.univ
      decomposableThreeDiagMatching := by
  refine isMaximumLinearMatching_of_card_eq (by decide)
    (by intro p hp q hq heq; revert p q; decide) (by intro p hp q hq heq; revert p q; decide)
    fun p hp ↦ ?_
  rw [linearVars_decomposableThreeSystem]
  simp only [decomposableThreeDiagMatching_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> decide

/-- On `decomposableThreeSystem`, all three quantities in the matching-bounds inequality coincide:
`n_block = n_agg = n_match = 3`. -/
theorem decomposableThreeSystem_matching_bounds_tight :
    (incidenceBlockTriangularize decomposableThreeSystem
        (maximumLinearMatching decomposableThreeSystem Finset.univ Finset.univ)
        (isLinearMatching_maximumLinearMatching
          decomposableThreeSystem Finset.univ Finset.univ).injOn_fst
        (isLinearMatching_maximumLinearMatching
          decomposableThreeSystem Finset.univ Finset.univ).injOn_snd).length = 3 ∧
      (linearMatchingMethod decomposableThreeSystem Finset.univ Finset.univ).card = 3 ∧
      (maximumLinearMatching decomposableThreeSystem Finset.univ Finset.univ).card = 3 := by
  have hMax := isMaximumLinearMatching_maximumLinearMatching
    decomposableThreeSystem Finset.univ Finset.univ
  set M_L := maximumLinearMatching decomposableThreeSystem Finset.univ Finset.univ
  have hM := hMax.isLinearMatching
  have hcardM : M_L.card = 3 :=
    (hMax.card_eq isMaximumLinearMatching_decomposableThreeDiagMatching).trans (by decide)
  obtain ⟨hCols, hRows⟩ := edgeBlockCols_and_rows_eq_univ_of_card hM hcardM
  let eX := (finCongr hcardM).trans (finEquivSubtypeUniv hCols)
  let eC := (finCongr hcardM).trans (finEquivSubtypeUniv hRows)
  have hlow : ((incidenceMatrix decomposableThreeSystem).submatrix
      (Subtype.val ∘ eC) (Subtype.val ∘ eX)).IsLowerTriangular := by
    intro i j hij
    have hij' : finCongr hcardM i < finCongr hcardM j := by simpa using hij
    change incidenceMatrix decomposableThreeSystem (finCongr hcardM i) (finCongr hcardM j) = 0
    rw [incidenceMatrix_eq_zero_iff]
    generalize finCongr hcardM i = a at hij' ⊢; generalize finCongr hcardM j = b at hij' ⊢
    fin_cases a <;> fin_cases b <;> first | exact absurd hij' (by decide) | simp
  have h1 : ∀ T ∈ incidenceBlockTriangularize decomposableThreeSystem M_L
      hM.injOn_fst hM.injOn_snd, T.card = 1 :=
    (exists_lowerTriangular_incidenceMatrix_iff_forall_card_eq_one decomposableThreeSystem M_L
      hM.injOn_fst hM.injOn_snd fun _ hp ↦ hM.mem_allVars hp).mp ⟨eX, eC, hlow⟩
  obtain ⟨hnb, hnagg, -⟩ :=
    card_linearMatchingAggregationSet_of_forall_card_eq_one decomposableThreeSystem hM h1
  exact ⟨hnb.trans (hnagg.trans hcardM), by rwa [linearMatchingMethod_def, hnagg], hcardM⟩

/-- Concrete `4`-variable, `4`-constraint nonlinear real algebraic system featuring a `2 × 2`
mutual linear dependence cycle between variables `0` and `3` (`x₀ - x₃` and `x₃ + x₀`), a
nonlinear dependence `x₁ + x₀²`, and a downstream linear constraint `x₂ - x₁`. -/
def fig4System : Fin 4 → AlgExpr ℝ (Fin 4)
  | 0 => .sub (.var 0) (.var 3)
  | 1 => .add (.var 1) (.pow (.var 0) 2)
  | 2 => .sub (.var 2) (.var 1)
  | 3 => .add (.var 3) (.var 0)

@[simp] theorem fig4System_zero : fig4System 0 = .sub (.var 0) (.var 3) := by rfl
@[simp] theorem fig4System_one : fig4System 1 = .add (.var 1) (.pow (.var 0) 2) := by rfl
@[simp] theorem fig4System_two : fig4System 2 = .sub (.var 2) (.var 1) := by rfl
@[simp] theorem fig4System_three : fig4System 3 = .add (.var 3) (.var 0) := by rfl

/-- Explicit diagonal perfect linear matching `{(0, 0), (1, 1), (2, 2), (3, 3)}` for
`fig4System`. -/
def fig4DiagMatching : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 1), (2, 2), (3, 3)}

theorem fig4DiagMatching_def :
    fig4DiagMatching = {(0, 0), (1, 1), (2, 2), (3, 3)} := by rfl

private theorem linearVars_fig4System :
    (fig4System 0).linearVars = {0, 3} ∧ (fig4System 1).linearVars = {1} ∧
      (fig4System 2).linearVars = {2, 1} ∧ (fig4System 3).linearVars = {3, 0} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext x; fin_cases x <;> simp [AlgExpr.nonlinVars_pow, AlgExpr.linCoeff_pow])

/-- `fig4DiagMatching` is a maximum linear matching of cardinality `4` for `fig4System`. -/
theorem isMaximumLinearMatching_fig4DiagMatching :
    IsMaximumLinearMatching fig4System Finset.univ Finset.univ fig4DiagMatching := by
  have hlin := linearVars_fig4System
  refine isMaximumLinearMatching_of_card_eq (by decide)
    (by intro p hp q hq heq; revert p q; decide) (by intro p hp q hq heq; revert p q; decide)
    fun p hp ↦ ?_
  simp only [fig4DiagMatching_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [hlin.1]; decide
  · rw [hlin.2.1]; decide
  · rw [hlin.2.2.1]; decide
  · rw [hlin.2.2.2]; decide

private def fig4Rank : Fin 4 → ℕ | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0

private theorem allVars_fig4System_eq_of_ne_one_two {x c : Fin 4}
    (hx1 : x ≠ 1) (hx2 : x ≠ 2) (hc1 : c ≠ 1) (hc2 : c ≠ 2) :
    (fig4System c).allVars = (fig4System x).allVars := by
  fin_cases x <;> fin_cases c
  all_goals first | contradiction | rfl | (ext y; fin_cases y <;> simp)

private theorem fig4_blocks_length_and_card_le_two {M_L : Finset (Fin 4 × Fin 4)}
    (hMax : IsMaximumLinearMatching fig4System Finset.univ Finset.univ M_L) :
    (incidenceBlockTriangularize fig4System M_L
        hMax.isLinearMatching.injOn_fst hMax.isLinearMatching.injOn_snd).length = 3 ∧
      ∀ T ∈ incidenceBlockTriangularize fig4System M_L
        hMax.isLinearMatching.injOn_fst hMax.isLinearMatching.injOn_snd, T.card ≤ 2 := by
  have hM := hMax.isLinearMatching
  have hcardM : M_L.card = 4 :=
    (hMax.card_eq isMaximumLinearMatching_fig4DiagMatching).trans (by decide)
  obtain ⟨hCols, hRows⟩ := edgeBlockCols_and_rows_eq_univ_of_card hM hcardM
  let mkCol := finEquivSubtypeUniv hCols
  have hlin := linearVars_fig4System
  have h11 : ((1 : Fin 4), (1 : Fin 4)) ∈ M_L := by
    obtain ⟨⟨x, c⟩, hp, rfl⟩ :=
      Digraph.mem_edgeBlockRows_iff.mp (hRows ▸ Finset.mem_univ (1 : Fin 4))
    have hx : x ∈ ({1} : Finset (Fin 4)) := hlin.2.1 ▸ hM.mem_linearVars hp
    simpa [Finset.mem_singleton.mp hx] using hp
  have h22 : ((2 : Fin 4), (2 : Fin 4)) ∈ M_L := by
    obtain ⟨⟨x, c⟩, hp, rfl⟩ :=
      Digraph.mem_edgeBlockRows_iff.mp (hRows ▸ Finset.mem_univ (2 : Fin 4))
    have hx : x ∈ ({2, 1} : Finset (Fin 4)) := hlin.2.2.1 ▸ hM.mem_linearVars hp
    have hx_ne1 : x ≠ 1 := fun h ↦ absurd (Prod.mk.inj (hM.injOn_fst hp h11 h)).2 (by decide)
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hp
    · exact absurd (Finset.mem_singleton.mp hx1) hx_ne1
  have hall_eq : ∀ b : Digraph.edgeBlockCols M_L,
      (fig4System (matchingEquiv M_L hM.injOn_fst hM.injOn_snd b).1).allVars =
        (fig4System b.1).allVars := by
    intro b; have hmem := matchingEquiv_mem M_L hM.injOn_fst hM.injOn_snd b
    generalize hc : (matchingEquiv M_L hM.injOn_fst hM.injOn_snd b).1 = c at hmem ⊢
    by_cases hb1 : b.1 = 1
    · rw [hb1] at hmem ⊢; rw [(Prod.mk.inj (hM.injOn_fst hmem h11 rfl)).2]
    · by_cases hb2 : b.1 = 2
      · rw [hb2] at hmem ⊢; rw [(Prod.mk.inj (hM.injOn_fst hmem h22 rfl)).2]
      · exact allVars_fig4System_eq_of_ne_one_two hb1 hb2
          (fun h ↦ hb1 (Prod.mk.inj (hM.injOn_snd hmem h11 h)).1)
          (fun h ↦ hb2 (Prod.mk.inj (hM.injOn_snd hmem h22 h)).1)
  let D := incidenceProjectDigraph fig4System M_L hM.injOn_fst hM.injOn_snd
  have hadj_rank :
      ∀ a b : Digraph.edgeBlockCols M_L, D.Adj a b → fig4Rank a.1 ≤ fig4Rank b.1 := by
    intro a b hadj; rw [incidenceProjectDigraph_adj, hall_eq b] at hadj
    generalize hax : a.1 = ax at hadj ⊢; generalize hbx : b.1 = bx at hadj ⊢
    fin_cases ax <;> fin_cases bx <;> simp [fig4Rank] at hadj ⊢
  have hrt_rank : ∀ a b : Digraph.edgeBlockCols M_L,
      Relation.ReflTransGen D.Adj a b → fig4Rank a.1 ≤ fig4Rank b.1 := by
    intro a b hrt; induction hrt with
    | refl => exact le_rfl
    | tail _ hxy ih => exact ih.trans (hadj_rank _ _ hxy)
  have hadj03 : D.Adj (mkCol 0) (mkCol 3) := by
    rw [incidenceProjectDigraph_adj, hall_eq (mkCol 3)]; simp [mkCol, finEquivSubtypeUniv]
  have hadj30 : D.Adj (mkCol 3) (mkCol 0) := by
    rw [incidenceProjectDigraph_adj, hall_eq (mkCol 0)]; simp [mkCol, finEquivSubtypeUniv]
  have hscc03 : D.toSCC (mkCol 0) = D.toSCC (mkCol 3) :=
    Digraph.toSCC_eq_iff.mpr ⟨.single hadj03, .single hadj30⟩
  let f : Fin 3 → D.SCC | 0 => D.toSCC (mkCol 0) | 1 => D.toSCC (mkCol 1) | 2 => D.toSCC (mkCol 2)
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun C ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
      all_goals
        obtain ⟨h1, h2⟩ := Digraph.toSCC_eq_iff.mp hij
        have := le_antisymm (hrt_rank _ _ h1) (hrt_rank _ _ h2)
        simp [mkCol, finEquivSubtypeUniv, fig4Rank] at this
    · obtain ⟨u, rfl⟩ := D.toSCC_surjective C
      rw [show u = mkCol u.1 from Subtype.ext rfl]
      rcases u with ⟨ux, _⟩; fin_cases ux
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨0, hscc03⟩]
  have hlen :
      (incidenceBlockTriangularize fig4System M_L hM.injOn_fst hM.injOn_snd).length = 3 := by
    rw [length_incidenceBlockTriangularize]
    exact (Fintype.card_of_bijective hf_bij).symm.trans (Fintype.card_fin 3)
  refine ⟨hlen, fun T hT ↦ ?_⟩
  have hsum := sum_map_card_incidenceBlockTriangularize fig4System M_L hM.injOn_fst hM.injOn_snd
  have hle := le_of_mem_of_length_of_sum (f := Finset.card)
    (fun B hB ↦ card_pos_of_mem_incidenceBlockTriangularize hB) hT
  rw [hsum, hlen, hcardM] at hle; omega

/-- On `fig4System`, the linear-matching method achieves `3 = n_block = n_agg < n_match = 4`:
the `2 × 2` mutual-dependence cycle between variables `0` and `3` prevents eliminating all `4`
matched variables while every block has size at most `2`. -/
theorem fig4System_matching_bounds_separation :
    (incidenceBlockTriangularize fig4System
        (maximumLinearMatching fig4System Finset.univ Finset.univ)
        (isLinearMatching_maximumLinearMatching fig4System Finset.univ Finset.univ).injOn_fst
        (isLinearMatching_maximumLinearMatching
          fig4System Finset.univ Finset.univ).injOn_snd).length = 3 ∧
      (linearMatchingMethod fig4System Finset.univ Finset.univ).card = 3 ∧
      (maximumLinearMatching fig4System Finset.univ Finset.univ).card = 4 := by
  have hMax := isMaximumLinearMatching_maximumLinearMatching fig4System Finset.univ Finset.univ
  obtain ⟨hlen, hle2⟩ := fig4_blocks_length_and_card_le_two hMax
  refine ⟨hlen, ?_, (hMax.card_eq isMaximumLinearMatching_fig4DiagMatching).trans (by decide)⟩
  rw [linearMatchingMethod_def,
    card_linearMatchingAggregationSet_eq_length_of_forall_card_le_two fig4System _ hle2]
  exact hlen

/-- Concrete `3 × 3` cyclic linear system over `ℝ` (`x₀ + x₂`, `x₁ + x₀`, `x₂ + x₁`) forming a
single Strong-Hall `3 × 3` irreducible block on which the greedy phase eliminates `2` variables,
strictly separating both bounds (`1 = n_block < n_agg = 2 < n_match = 3`). -/
def cyclicThreeSystem : Fin 3 → AlgExpr ℝ (Fin 3)
  | 0 => .add (.var 0) (.var 2)
  | 1 => .add (.var 1) (.var 0)
  | 2 => .add (.var 2) (.var 1)

@[simp] theorem cyclicThreeSystem_zero : cyclicThreeSystem 0 = .add (.var 0) (.var 2) := by rfl
@[simp] theorem cyclicThreeSystem_one : cyclicThreeSystem 1 = .add (.var 1) (.var 0) := by rfl
@[simp] theorem cyclicThreeSystem_two : cyclicThreeSystem 2 = .add (.var 2) (.var 1) := by rfl

/-- Diagonal perfect linear matching `{(0, 0), (1, 1), (2, 2)}` on `cyclicThreeSystem`. -/
def cyclicThreeDiagMatching : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}

theorem cyclicThreeDiagMatching_def :
    cyclicThreeDiagMatching = {(0, 0), (1, 1), (2, 2)} := by rfl

private theorem mem_allVars_cyclicThreeSystem_iff (a b : Fin 3) :
    a ∈ (cyclicThreeSystem b).allVars ↔ Digraph.cyclicRelFinThree a b := by
  fin_cases a <;> fin_cases b <;> simp

private theorem linearVars_eq_allVars_cyclicThreeSystem (b : Fin 3) :
    (cyclicThreeSystem b).linearVars = (cyclicThreeSystem b).allVars := by
  fin_cases b <;> (ext x; fin_cases x <;> simp)

/-- `cyclicThreeDiagMatching` is a maximum linear matching of cardinality `3` for
`cyclicThreeSystem`. -/
theorem isMaximumLinearMatching_cyclicThreeDiagMatching :
    IsMaximumLinearMatching cyclicThreeSystem Finset.univ Finset.univ
      cyclicThreeDiagMatching := by
  refine isMaximumLinearMatching_of_card_eq (by decide)
    (by intro p hp q hq heq; revert p q; decide) (by intro p hp q hq heq; revert p q; decide)
    fun p hp ↦ ?_
  rw [linearVars_eq_allVars_cyclicThreeSystem, mem_allVars_cyclicThreeSystem_iff]
  simp only [cyclicThreeDiagMatching_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp

private theorem two_le_length_greedyAggregationList_cyclicThreeSystem
    (xs cs : List (Fin 3)) (hxs : ∀ x : Fin 3, x ∈ xs) (hlen : cs.length = 3) (hnd : cs.Nodup) :
    2 ≤ (greedyAggregationList cyclicThreeSystem xs cs).length := by
  rcases cs with _ | ⟨c₀, _ | ⟨c₁, cs'⟩⟩
  · simp at hlen
  · simp at hlen
  · have hc₀₁ : c₀ ≠ c₁ := fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
    rw [greedyAggregationList_def, List.foldl_cons, List.foldl_cons]
    have hsome0 :
        (xs.find? (fun x ↦ decide (x ∈ (cyclicThreeSystem c₀).linearVars ∧
          x ∉ (∅ : Finset (Fin 3))))).isSome := by
      rw [List.find?_isSome]
      refine ⟨c₀, hxs c₀, decide_eq_true ⟨?_, Finset.notMem_empty c₀⟩⟩
      rw [linearVars_eq_allVars_cyclicThreeSystem, mem_allVars_cyclicThreeSystem_iff]
      exact .inl rfl
    obtain ⟨y₀, hy₀⟩ := Option.isSome_iff_exists.mp hsome0
    have hstep0 : greedyStep cyclicThreeSystem xs ([], ∅) c₀ =
        ([(y₀, c₀)], ∅ ∪ (cyclicThreeSystem c₀).allVars) := by rw [greedyStep_def, hy₀]; rfl
    rw [hstep0]
    have hw_lin : c₀ + 1 ∈ (cyclicThreeSystem c₁).linearVars := by
      rw [linearVars_eq_allVars_cyclicThreeSystem]; fin_cases c₀ <;> fin_cases c₁ <;> simp_all
    have hw_not : c₀ + 1 ∉ (∅ : Finset (Fin 3)) ∪ (cyclicThreeSystem c₀).allVars := by
      fin_cases c₀ <;> simp
    have hsome1 :
        (xs.find? (fun x ↦ decide (x ∈ (cyclicThreeSystem c₁).linearVars ∧
          x ∉ (∅ : Finset (Fin 3)) ∪ (cyclicThreeSystem c₀).allVars))).isSome :=
      List.find?_isSome.mpr ⟨c₀ + 1, hxs (c₀ + 1), decide_eq_true ⟨hw_lin, hw_not⟩⟩
    obtain ⟨y₁, hy₁⟩ := Option.isSome_iff_exists.mp hsome1
    have hstep1 :
        greedyStep cyclicThreeSystem xs ([(y₀, c₀)], ∅ ∪ (cyclicThreeSystem c₀).allVars) c₁ =
          ([(y₀, c₀), (y₁, c₁)],
            (∅ ∪ (cyclicThreeSystem c₀).allVars) ∪ (cyclicThreeSystem c₁).allVars) := by
      rw [greedyStep_def, hy₁]; rfl
    rw [hstep1]
    simpa using le_length_fst_foldl_greedyStep cyclicThreeSystem xs cs'
      ([(y₀, c₀), (y₁, c₁)],
        (∅ ∪ (cyclicThreeSystem c₀).allVars) ∪ (cyclicThreeSystem c₁).allVars)

/-- On `cyclicThreeSystem`, the linear-matching method achieves strict two-sided separation in the
cardinality bounds: `1 = n_block < n_agg = 2 < n_match = 3`. -/
theorem cyclicThreeSystem_matching_bounds_strict_separation :
    (incidenceBlockTriangularize cyclicThreeSystem
        (maximumLinearMatching cyclicThreeSystem Finset.univ Finset.univ)
        (isLinearMatching_maximumLinearMatching
          cyclicThreeSystem Finset.univ Finset.univ).injOn_fst
        (isLinearMatching_maximumLinearMatching
          cyclicThreeSystem Finset.univ Finset.univ).injOn_snd).length = 1 ∧
      (linearMatchingMethod cyclicThreeSystem Finset.univ Finset.univ).card = 2 ∧
      (maximumLinearMatching cyclicThreeSystem Finset.univ Finset.univ).card = 3 := by
  have hMax := isMaximumLinearMatching_maximumLinearMatching
    cyclicThreeSystem Finset.univ Finset.univ
  set M_L := maximumLinearMatching cyclicThreeSystem Finset.univ Finset.univ
  have hM := hMax.isLinearMatching
  have hcardM : M_L.card = 3 :=
    (hMax.card_eq isMaximumLinearMatching_cyclicThreeDiagMatching).trans (by decide)
  obtain ⟨hCols, hRows⟩ := edgeBlockCols_and_rows_eq_univ_of_card hM hcardM
  let eCol := finEquivSubtypeUniv hCols
  let eRow := (finEquivSubtypeUniv hRows).symm
  let μ : Fin 3 ≃ Fin 3 :=
    (eCol.trans (matchingEquiv M_L hM.injOn_fst hM.injOn_snd)).trans eRow
  have hμ_perf : Digraph.IsPerfectMatchingFor Digraph.cyclicRelFinThree μ := fun x ↦
    (mem_allVars_cyclicThreeSystem_iff _ _).mp
      (hM.mem_allVars (matchingEquiv_mem M_L hM.injOn_fst hM.injOn_snd (eCol x)))
  have hsc_fin : (Digraph.bipartiteProject Digraph.cyclicRelFinThree μ).IsStronglyConnected :=
    (Digraph.isStronglyConnected_bipartiteProject_iff_hasStrongHallProperty hμ_perf).mpr
      Digraph.hasStrongHallProperty_cyclicRelFinThree
  have hmap : (Digraph.bipartiteProject Digraph.cyclicRelFinThree μ).mapEquiv eCol =
      incidenceProjectDigraph cyclicThreeSystem M_L hM.injOn_fst hM.injOn_snd := by
    ext u v
    rw [Digraph.mapEquiv_adj, incidenceProjectDigraph_adj, mem_allVars_cyclicThreeSystem_iff]; rfl
  have hsc :
      (incidenceProjectDigraph
        cyclicThreeSystem M_L hM.injOn_fst hM.injOn_snd).IsStronglyConnected := by
    rw [← hmap, Digraph.isStronglyConnected_mapEquiv_iff]; exact hsc_fin
  have : Nonempty (Digraph.edgeBlockCols M_L) := ⟨eCol 0⟩
  have hlen :
      (incidenceBlockTriangularize
        cyclicThreeSystem M_L hM.injOn_fst hM.injOn_snd).length = 1 := by
    rw [length_incidenceBlockTriangularize]
    exact Digraph.isStronglyConnected_iff_card_scc_eq_one.mp hsc
  obtain ⟨T₀, hbl⟩ := List.length_eq_one_iff.mp hlen
  have hsum := sum_map_card_incidenceBlockTriangularize
    cyclicThreeSystem M_L hM.injOn_fst hM.injOn_snd
  rw [hbl, hcardM] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
  have hT₀_mem :
      T₀ ∈ incidenceBlockTriangularize cyclicThreeSystem M_L hM.injOn_fst hM.injOn_snd :=
    hbl ▸ List.mem_singleton_self T₀
  have hT₀_eq : T₀ = M_L := Finset.eq_of_subset_of_card_le
    (subset_of_mem_incidenceBlockTriangularize hT₀_mem) (hcardM.trans hsum.symm).le
  refine ⟨hlen, ?_, hcardM⟩
  rw [linearMatchingMethod_def, card_linearMatchingAggregationSet_eq_sum_blocks, hbl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  have hlt3 : (linearMatchingBlockList cyclicThreeSystem T₀).length < 3 := by
    simpa [hsum] using length_lt_card_of_mem_incidenceBlockTriangularize cyclicThreeSystem hM
      hT₀_mem (by omega) (isValidAggregationList_linearMatchingBlockList cyclicThreeSystem hM
        hT₀_mem)
  have hge2 : 2 ≤ (linearMatchingBlockList cyclicThreeSystem T₀).length := by
    rw [linearMatchingBlockList_def, ite_eq_right_iff.mpr (by omega), hT₀_eq, hCols, hRows,
      greedyAggregation_def]
    exact two_le_length_greedyAggregationList_cyclicThreeSystem _ _
      (fun x ↦ Finset.mem_toList.mpr (Finset.mem_univ x))
      (by simp [Finset.length_toList]) (Finset.nodup_toList _)
  omega

end ConcreteWitnesses

end Papers.arxiv_2502_13869
