module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denise Graafsma, Bodo Manthey, Alexander
   Skopalik, "Playing Snake on a Graph", arXiv:2506.21281, https://arxiv.org/abs/2506.21281.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.PlanarThreeSATThree
public import CslibFrontier.Computability.Complexity.Problems.SAT.Incidence
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.PairedCompile
import CslibFrontier.Computability.Complexity.Problems.SAT.Planar.Paths
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Logic.Relation

/-!
# Connected Planar 3SAT-3 Compilation and Polytime BFS Spanning Tree

This module bridges `Cslib.Complexity.ThreeSAT` to a **connected**, non-empty, width-`[1..3]`,
occurrence-`[1..3]` planar CNF formula with a supplied integer orthogonal incidence drawing and
a deterministic polynomial-time BFS spanning tree of its incidence graph.

## Main definitions

* `Papers.arxiv_2506_21281.connectCNF`: star-at-`0` CNF connector ensuring connectedness and
  clause width `∈ [1..3]` while preserving `ThreeSAT` membership.
* `Papers.arxiv_2506_21281.toConnectedPlanarThreeSAT`: composed planar compiler.
* `Papers.arxiv_2506_21281.IsConnectedCNF`, `Papers.arxiv_2506_21281.graphAdj`: incidence
  connectivity predicates.
* `Papers.arxiv_2506_21281.bfsEdgeStep`, `Papers.arxiv_2506_21281.bfsSpanningTree`:
  deterministic polynomial-time BFS spanning tree on `Cslib.Complexity.Graph`.

## Main results

* `Papers.arxiv_2506_21281.computableInPolyTime_toConnectedPlanarThreeSAT`: polytime certificate.
* `Papers.arxiv_2506_21281.toConnectedPlanarThreeSAT_props`: satisfiability equivalence,
  width `∈ [1..3]`, occurrence `≤ 3`, planar orthogonal drawing, linear grid side bound, and
  incidence-graph connectivity from vertex `0`.
* `Papers.arxiv_2506_21281.computableInPolyTime_bfsSpanningTree`,
  `Papers.arxiv_2506_21281.bfsSpanningTree_vis_all`, and
  `Papers.arxiv_2506_21281.bfsSpanningTree_foldl_ind`: polytime certificate, full vertex
  coverage on connected graphs, and incremental-addition induction principle for cycle splicing.
-/

public section

namespace Papers.arxiv_2506_21281

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Turing.MultiTapeTM

/-! ### Section 1: CNF Connectivity Predicate and Implication-Cycle Helpers -/

/-- Two variables are adjacent in `φ` if they co-occur in some clause of `φ`. -/
def cnfVarAdj {V : Type*} (φ : CNF V) (u v : V) : Prop :=
  ∃ c ∈ φ, (∃ b, (u, b) ∈ c) ∧ (∃ b, (v, b) ∈ c)

/-- `cnfVarAdj` is symmetric. -/
theorem cnfVarAdj_symm {V : Type*} {φ : CNF V} {u v : V}
    (h : cnfVarAdj φ u v) : cnfVarAdj φ v u := by
  rcases h with ⟨c, hc, hu, hv⟩
  exact ⟨c, hc, hv, hu⟩

private theorem rtg_symm {α : Type*} {r : α → α → Prop} (hs : ∀ a b, r a b → r b a)
    {a b : α} (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (hs _ _ hbc) ih

private theorem mem_of_mem_zipIdx {α : Type*} {l : List α} {a : α} {i : ℕ}
    (h : (a, i) ∈ l.zipIdx) : a ∈ l := by
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h
  rw [List.length_zipIdx] at hj
  rw [List.getElem_zipIdx] at hget
  rw [← (Prod.mk.inj hget).1]
  exact List.getElem_mem hj

/-- A CNF formula is incidence-connected if it is nonempty, has no empty clauses, and every two
occurring variables are joined by a chain of shared clauses. -/
def IsConnectedCNF {V : Type*} (φ : CNF V) : Prop :=
  φ ≠ [] ∧ (∀ c ∈ φ, c ≠ []) ∧
    ∀ u v, u ∈ φ.vars → v ∈ φ.vars → Relation.ReflTransGen (cnfVarAdj φ) u v

/-- Any variable relabeling preserves `IsConnectedCNF`. -/
theorem isConnectedCNF_relabel {V W : Type*} {φ : CNF V} (h : IsConnectedCNF φ) (f : V → W) :
    IsConnectedCNF (φ.relabel f) := by
  rcases h with ⟨hne, hcl, hconn⟩
  refine ⟨by simp [CNF.relabel, hne], fun c hc => ?_, fun w1 w2 hw1 hw2 => ?_⟩
  · rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
    have hdne := hcl d hd
    simp [Clause.relabel, hdne]
  · rw [CNF.vars_relabel] at hw1 hw2
    rcases List.mem_map.mp hw1 with ⟨u1, hu1, rfl⟩
    rcases List.mem_map.mp hw2 with ⟨u2, hu2, rfl⟩
    refine (hconn u1 u2 hu1 hu2).lift f fun a b hab => ?_
    rcases hab with ⟨c, hc, ⟨b1, h1⟩, ⟨b2, h2⟩⟩
    exact ⟨c.relabel f, List.mem_map.mpr ⟨c, hc, rfl⟩,
      ⟨b1, List.mem_map.mpr ⟨(a, b1), h1, rfl⟩⟩,
      ⟨b2, List.mem_map.mpr ⟨(b, b2), h2, rfl⟩⟩⟩

private theorem length_mem_implicationPath {V : Type*} (first cur : V) (rest : List V)
    {c : Clause V} (hc : c ∈ implicationPath first cur rest) : c.length = 2 := by
  induction rest generalizing cur with
  | nil => simp only [implicationPath, List.mem_singleton] at hc; subst hc; rfl
  | cons nxt rs ih =>
    simp only [implicationPath, List.mem_cons] at hc
    rcases hc with rfl | hrest
    · rfl
    · exact ih nxt hrest

private theorem length_mem_implicationCycle {V : Type*} {l : List V} {c : Clause V}
    (hc : c ∈ implicationCycle l) : c.length = 2 := by
  cases l with
  | nil => simp [implicationCycle] at hc
  | cons a t => exact length_mem_implicationPath a a t hc

private theorem var_mem_implicationPath {V : Type*} (first cur : V) (rest : List V)
    {c : Clause V} (hc : c ∈ implicationPath first cur rest) {l : Literal V} (hl : l ∈ c) :
    l.1 = first ∨ l.1 = cur ∨ l.1 ∈ rest := by
  induction rest generalizing cur with
  | nil =>
    simp only [implicationPath, List.mem_singleton] at hc; subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  | cons nxt rs ih =>
    simp only [implicationPath, List.mem_cons] at hc
    rcases hc with rfl | hrest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr List.mem_cons_self)
    · rcases ih nxt hrest with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr (h2 ▸ List.mem_cons_self))
      · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))

private theorem implicationPath_connected {V : Type*} (first cur : V) (rest : List V)
    {φ : CNF V} (hsub : ∀ c ∈ implicationPath first cur rest, c ∈ φ) :
    ∀ v ∈ cur :: rest, Relation.ReflTransGen (cnfVarAdj φ) cur v := by
  induction rest generalizing cur with
  | nil =>
    intro v hv; simp only [List.mem_singleton] at hv; subst hv; exact .refl
  | cons nxt rs ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact .refl
    · have hadj : cnfVarAdj φ cur nxt :=
        ⟨[(cur, false), (nxt, true)], hsub _ (by simp [implicationPath]),
          ⟨false, by simp⟩, ⟨true, by simp⟩⟩
      exact .head hadj (ih nxt (fun c hc => hsub c (by simp [implicationPath, hc])) v hv')

private theorem implicationCycle_connected {V : Type*} (l : List V)
    {φ : CNF V} (hsub : ∀ c ∈ implicationCycle l, c ∈ φ) :
    ∀ u ∈ l, ∀ v ∈ l, Relation.ReflTransGen (cnfVarAdj φ) u v := by
  cases l with
  | nil => intro _ hu; simp at hu
  | cons a t =>
    intro u hu v hv
    have h1 := implicationPath_connected a a t hsub u hu
    have h2 := implicationPath_connected a a t hsub v hv
    exact (rtg_symm (fun _ _ => cnfVarAdj_symm) h1).trans h2

/-! ### Section 2: Star-at-0 Connector `connectCNF` -/

/-- Connect any CNF formula into a nonempty, width-`[1..3]`, incidence-connected CNF formula
preserving `ThreeSAT` membership. -/
@[expose] def connectCNF (φ : CNF ℕ) : CNF ℕ :=
  if φ.isEmpty then [[(0, true)]]
  else if !(φ.all fun c => decide (1 ≤ c.length && c.length ≤ 3)) then
    [[(0, true)], [(0, false)]]
  else
    let φ' := φ.relabel (· + 1)
    φ' ++ [[(0, true)]] ++ φ'.distinctVars.map fun v => [(0, true), (v, true)]

/-- `connectCNF` is natively polynomial-time computable under `encCNF`. -/
@[fun_prop]
theorem computableInPolyTime_connectCNF :
    ComputableInPolyTime connectCNF encCNF encCNF := by
  have hsucc : ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat :=
    ComputableInPolyTime.binary_add' .id' (.const 1)
  have hrel : ComputableInPolyTime (CNF.relabel (· + 1)) encCNF encCNF :=
    CNF.computableInPolyTime_relabel hsucc
  have hdv : ComputableInPolyTime (fun φ : CNF ℕ => (φ.relabel (· + 1)).distinctVars)
      encCNF (encList encNat) :=
    (CNF.computableInPolyTime_distinctVars encNat).comp hrel
  have hbr : ComputableInPolyTime
      (fun φ : CNF ℕ => (φ.relabel (· + 1)).distinctVars.map fun v => [(0, true), (v, true)])
      encCNF encCNF := by
    have hcl : ComputableInPolyTime (fun v : ℕ => ([(0, true), (v, true)] : Clause ℕ))
        encNat (encList (encPair encNat encBool)) := by fun_prop
    exact (ComputableInPolyTime.map hcl).comp hdv
  have hbody : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        let φ' := φ.relabel (· + 1)
        φ' ++ [[(0, true)]] ++ φ'.distinctVars.map fun v => [(0, true), (v, true)])
      encCNF encCNF :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hrel (.const [[(0, true)]])) hbr
  have hg1 : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool := by fun_prop
  have hg2 : ComputableInPolyTime
      (fun φ : CNF ℕ => !(φ.all fun c => decide (1 ≤ c.length && c.length ≤ 3)))
      encCNF encBool := by fun_prop
  unfold connectCNF
  exact ComputableInPolyTime.ite hg1 (.const [[(0, true)]])
    (ComputableInPolyTime.ite hg2 (.const [[(0, true)], [(0, false)]]) hbody)

/-- `connectCNF φ` belongs to `ThreeSAT` iff `φ` belongs to `ThreeSAT`. -/
theorem mem_ThreeSAT_connectCNF_iff (φ : CNF ℕ) :
    connectCNF φ ∈ ThreeSAT ↔ φ ∈ ThreeSAT := by
  unfold connectCNF
  by_cases hemp : φ.isEmpty = true
  · have hnil : φ = [] := List.isEmpty_iff.mp hemp
    subst hnil
    simp only [hemp, ↓reduceIte, ThreeSAT, Set.mem_ofPred_eq]
    constructor
    · intro _; exact ⟨by simp, fun _ => false, by simp [CNF.eval]⟩
    · intro _; exact ⟨by decide, fun _ => true, by decide⟩
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hok : (φ.all fun c => decide (1 ≤ c.length && c.length ≤ 3)) = true
    · have hnot : (!(φ.all fun c => decide (1 ≤ c.length && c.length ≤ 3))) = false := by
        rw [hok]; rfl
      simp only [hnot, Bool.false_eq_true, ↓reduceIte, ThreeSAT, Set.mem_ofPred_eq]
      have hall : ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3 := by
        intro c hc
        have := List.all_eq_true.mp hok c hc
        simpa only [decide_eq_true_eq, Bool.and_eq_true] using this
      have hw' : ∀ c ∈ φ.relabel (· + 1) ++ [[(0, true)]] ++
          (φ.relabel (· + 1)).distinctVars.map (fun v => [(0, true), (v, true)]),
          c.length ≤ 3 := by
        intro c hc
        simp only [List.mem_append, List.mem_singleton, List.mem_map] at hc
        rcases hc with (hc | rfl) | ⟨v, _, rfl⟩
        · rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
          simpa [Clause.relabel] using (hall d hd).2
        · decide
        · simp
      constructor
      · rintro ⟨_, σ, hσ⟩
        refine ⟨fun c hc => (hall c hc).2, fun n => σ (n + 1), ?_⟩
        simp only [CNF.eval_append, Bool.and_eq_true] at hσ
        simpa [CNF.eval_relabel, Function.comp_def] using hσ.1.1
      · rintro ⟨_, σ, hσ⟩
        refine ⟨hw', fun n => match n with | 0 => true | k + 1 => σ k, ?_⟩
        simp only [CNF.eval_append, Bool.and_eq_true]
        refine ⟨⟨?_, by simp [CNF.eval, Clause.eval, Literal.eval]⟩, ?_⟩
        · rw [CNF.eval_relabel]; exact hσ
        · rw [CNF.eval_eq_true_iff]
          intro c hc
          rcases List.mem_map.mp hc with ⟨v, _, rfl⟩
          simp [Clause.eval, Literal.eval]
    · have hnot : (!(φ.all fun c => decide (1 ≤ c.length && c.length ≤ 3))) = true := by
        rw [Bool.eq_false_iff.mpr hok]; rfl
      simp only [hnot, ↓reduceIte, ThreeSAT, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, σ, hσ⟩
        simp [CNF.eval, Clause.eval, Literal.eval] at hσ
      · rintro ⟨hw, σ, hσ⟩
        exfalso
        apply hok
        rw [List.all_eq_true]
        intro c hc
        simp only [decide_eq_true_eq, Bool.and_eq_true]
        refine ⟨?_, hw c hc⟩
        cases c with
        | nil =>
          have hce := (CNF.eval_eq_true_iff σ φ).mp hσ [] hc
          simp [Clause.eval] at hce
        | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Every clause of `connectCNF φ` has length in `[1..3]`. -/
theorem width_connectCNF (φ : CNF ℕ) :
    ∀ c ∈ connectCNF φ, 1 ≤ c.length ∧ c.length ≤ 3 := by
  unfold connectCNF
  by_cases hemp : φ.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    intro c hc; simp only [List.mem_singleton] at hc; subst hc; decide
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hok : (φ.all fun c => decide (1 ≤ c.length && c.length ≤ 3)) = true
    · have hnot : (!(φ.all fun c => decide (1 ≤ c.length && c.length ≤ 3))) = false := by
        rw [hok]; rfl
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      have hall : ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3 := fun c hc => by
        simpa only [decide_eq_true_eq, Bool.and_eq_true] using List.all_eq_true.mp hok c hc
      intro c hc
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at hc
      rcases hc with (hc | rfl) | ⟨v, _, rfl⟩
      · rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
        simpa [Clause.relabel] using hall d hd
      · decide
      · simp
    · have hnot : (!(φ.all fun c => decide (1 ≤ c.length && c.length ≤ 3))) = true := by
        rw [Bool.eq_false_iff.mpr hok]; rfl
      simp only [hnot, ↓reduceIte]
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide

/-- `connectCNF φ` is always incidence-connected. -/
theorem isConnectedCNF_connectCNF (φ : CNF ℕ) : IsConnectedCNF (connectCNF φ) := by
  unfold connectCNF
  by_cases hemp : φ.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    refine ⟨by decide, fun c hc => ?_, fun u v hu hv => ?_⟩
    · simp only [List.mem_singleton] at hc; subst hc; decide
    · have hu0 : u = 0 := by simpa [CNF.vars] using hu
      have hv0 : v = 0 := by simpa [CNF.vars] using hv
      subst hu0; subst hv0; exact .refl
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hok : (φ.all fun c => decide (1 ≤ c.length && c.length ≤ 3)) = true
    · have hnot : (!(φ.all fun c => decide (1 ≤ c.length && c.length ≤ 3))) = false := by
        rw [hok]; rfl
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      have hall : ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3 := fun c hc => by
        simpa only [decide_eq_true_eq, Bool.and_eq_true] using List.all_eq_true.mp hok c hc
      set ψ := φ.relabel (· + 1) ++ [[(0, true)]] ++
        (φ.relabel (· + 1)).distinctVars.map fun v => [(0, true), (v, true)]
      have h0_to : ∀ u ∈ ψ.vars, Relation.ReflTransGen (cnfVarAdj ψ) 0 u := by
        intro u hu
        have hu_or : u = 0 ∨ u ∈ (φ.relabel (· + 1)).distinctVars := by
          simp only [ψ, CNF.vars, List.flatten_append, List.map_append, List.mem_append] at hu
          rcases hu with (h | h) | h
          · right; exact CNF.mem_distinctVars.mpr h
          · left; simpa using h
          · simp only [List.mem_map, List.mem_flatten] at h
            rcases h with ⟨l, ⟨c, hc, hl⟩, rfl⟩
            rcases hc with ⟨v, hv, rfl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr hv
        rcases hu_or with rfl | hdv
        · exact .refl
        · refine .single ⟨[(0, true), (u, true)], ?_, ⟨true, by simp⟩, ⟨true, by simp⟩⟩
          exact List.mem_append_right _ (List.mem_map.mpr ⟨u, hdv, rfl⟩)
      refine ⟨by simp [ψ], fun c hc => ?_, fun u v hu hv =>
        (rtg_symm (fun _ _ => cnfVarAdj_symm) (h0_to u hu)).trans (h0_to v hv)⟩
      simp only [ψ, List.mem_append, List.mem_singleton, List.mem_map] at hc
      rcases hc with (hc | rfl) | ⟨v, _, rfl⟩
      · rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
        have hpos := (hall d hd).1
        intro hnil
        have hdnil : d = [] := by simpa [Clause.relabel] using hnil
        rw [hdnil] at hpos; simp at hpos
      · decide
      · simp
    · have hnot : (!(φ.all fun c => decide (1 ≤ c.length && c.length ≤ 3))) = true := by
        rw [Bool.eq_false_iff.mpr hok]; rfl
      simp only [hnot, ↓reduceIte]
      refine ⟨by decide, fun c hc => ?_, fun u v hu hv => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> decide
      · have hu0 : u = 0 := by simpa [CNF.vars] using hu
        have hv0 : v = 0 := by simpa [CNF.vars] using hv
        subst hu0; subst hv0; exact .refl

/-! ### Section 3: Connectivity Preservation Through `toThreeSATThree` and `ParsimoniousPlanar` -/

/-- `toThreeOccurrence` preserves `IsConnectedCNF`. -/
theorem isConnectedCNF_toThreeOccurrence {V : Type*} [DecidableEq V] {φ : CNF V}
    (h : IsConnectedCNF φ) : IsConnectedCNF φ.toThreeOccurrence := by
  rcases h with ⟨hne, hcl, hconn⟩
  have hcl_occ : ∀ c ∈ φ.toThreeOccurrence, c ≠ [] := by
    intro c hc
    simp only [CNF.toThreeOccurrence, List.mem_append, List.mem_flatMap] at hc
    rcases hc with hc | ⟨v, _, hc⟩
    · rcases List.mem_map.mp hc with ⟨⟨d, i⟩, hdi, rfl⟩
      have hd := hcl d (mem_of_mem_zipIdx hdi)
      simp [hd]
    · intro hnil; have := length_mem_implicationCycle hc; rw [hnil] at this; simp at this
  have hvars_sub : ∀ x ∈ φ.toThreeOccurrence.vars, x ∈ φ.occurrenceClauses.vars := by
    intro x hx
    simp only [CNF.toThreeOccurrence, CNF.vars, List.flatten_append, List.map_append,
      List.mem_append] at hx
    rcases hx with hx | hx
    · exact hx
    · simp only [List.mem_map, List.mem_flatten, List.mem_flatMap] at hx
      rcases hx with ⟨l, ⟨c, ⟨v, _, hc⟩, hl⟩, rfl⟩
      cases hcp : φ.occurrenceCopies v with
      | nil => rw [hcp] at hc; simp [implicationCycle] at hc
      | cons a t =>
        rw [hcp] at hc
        have hmem_cp : l.1 ∈ φ.occurrenceCopies v := by
          rw [hcp]
          rcases var_mem_implicationPath a a t hc hl with h1 | h2 | h3
          · exact h1 ▸ List.mem_cons_self
          · exact h2 ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ h3
        exact (List.mem_filter.mp hmem_cp).1
  have hsame : ∀ x y, x ∈ φ.occurrenceClauses.vars → y ∈ φ.occurrenceClauses.vars → x.1 = y.1 →
      Relation.ReflTransGen (cnfVarAdj φ.toThreeOccurrence) x y := by
    intro x y hx hy heq
    have hv : x.1 ∈ φ.distinctVars := by
      rw [CNF.mem_distinctVars, ← CNF.map_fst_vars_occurrenceClauses]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    have hx_cp : x ∈ φ.occurrenceCopies x.1 := List.mem_filter.mpr ⟨hx, by simp⟩
    have hy_cp : y ∈ φ.occurrenceCopies x.1 := List.mem_filter.mpr ⟨hy, by simp [heq]⟩
    exact implicationCycle_connected (φ.occurrenceCopies x.1)
      (fun c hc => List.mem_append_right _ (List.mem_flatMap.mpr ⟨x.1, hv, hc⟩))
      x hx_cp y hy_cp
  have hstep : ∀ u v, cnfVarAdj φ u v →
      ∀ x ∈ φ.occurrenceClauses.vars, ∀ y ∈ φ.occurrenceClauses.vars,
      x.1 = u → y.1 = v → Relation.ReflTransGen (cnfVarAdj φ.toThreeOccurrence) x y := by
    rintro u v ⟨c, hc, ⟨b1, h1⟩, ⟨b2, h2⟩⟩ x hx y hy rfl rfl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨j1, hj1, hget1⟩ := List.getElem_of_mem h1
    obtain ⟨j2, hj2, hget2⟩ := List.getElem_of_mem h2
    have hci : (φ[i]'hi, i) ∈ φ.zipIdx := by
      have hg : φ.zipIdx[i]'(by simp [hi]) = (φ[i]'hi, i) := by simp
      rw [← hg]; exact List.getElem_mem (by simp [hi])
    have hcl_mem : (φ[i]'hi).zipIdx.map (fun l => ((l.1.1, i, l.2), l.1.2)) ∈
        φ.occurrenceClauses :=
      List.mem_map.mpr ⟨(φ[i]'hi, i), hci, rfl⟩
    have hl1 : ((x.1, i, j1), b1) ∈ (φ[i]'hi).zipIdx.map (fun l => ((l.1.1, i, l.2), l.1.2)) := by
      have hg : (φ[i]'hi).zipIdx[j1]'(by simp [hj1]) = ((x.1, b1), j1) := by simp [hget1]
      exact List.mem_map.mpr ⟨_, hg ▸ List.getElem_mem (by simp [hj1]), rfl⟩
    have hl2 : ((y.1, i, j2), b2) ∈ (φ[i]'hi).zipIdx.map (fun l => ((l.1.1, i, l.2), l.1.2)) := by
      have hg : (φ[i]'hi).zipIdx[j2]'(by simp [hj2]) = ((y.1, b2), j2) := by simp [hget2]
      exact List.mem_map.mpr ⟨_, hg ▸ List.getElem_mem (by simp [hj2]), rfl⟩
    have hx' : (x.1, i, j1) ∈ φ.occurrenceClauses.vars :=
      List.mem_map.mpr ⟨((x.1, i, j1), b1), List.mem_flatten.mpr ⟨_, hcl_mem, hl1⟩, rfl⟩
    have hy' : (y.1, i, j2) ∈ φ.occurrenceClauses.vars :=
      List.mem_map.mpr ⟨((y.1, i, j2), b2), List.mem_flatten.mpr ⟨_, hcl_mem, hl2⟩, rfl⟩
    have hadj : cnfVarAdj φ.toThreeOccurrence (x.1, i, j1) (y.1, i, j2) :=
      ⟨_, List.mem_append_left _ hcl_mem, ⟨b1, hl1⟩, ⟨b2, hl2⟩⟩
    exact (hsame x (x.1, i, j1) hx hx' rfl).trans
      (.head hadj (hsame (y.1, i, j2) y hy' hy rfl))
  refine ⟨by simp [CNF.toThreeOccurrence, CNF.occurrenceClauses, hne], hcl_occ, fun x y hx hy => ?_⟩
  have hx' := hvars_sub x hx
  have hy' := hvars_sub y hy
  have hu : x.1 ∈ φ.vars := by
    rw [← CNF.map_fst_vars_occurrenceClauses]; exact List.mem_map.mpr ⟨x, hx', rfl⟩
  have hv : y.1 ∈ φ.vars := by
    rw [← CNF.map_fst_vars_occurrenceClauses]; exact List.mem_map.mpr ⟨y, hy', rfl⟩
  have hwalk := hconn x.1 y.1 hu hv
  have hlift : ∀ a b, Relation.ReflTransGen (cnfVarAdj φ) a b →
      ∀ x0 ∈ φ.occurrenceClauses.vars, ∀ y0 ∈ φ.occurrenceClauses.vars,
      x0.1 = a → y0.1 = b → Relation.ReflTransGen (cnfVarAdj φ.toThreeOccurrence) x0 y0 := by
    intro a b hab
    induction hab with
    | refl => intro x0 hx0 y0 hy0 h1 h2; exact hsame x0 y0 hx0 hy0 (h1.trans h2.symm)
    | @tail b' c' _ hbc ih =>
      intro x0 hx0 y0 hy0 h1 h2
      rcases hbc with ⟨cl, hcl', ⟨bb, hbb⟩, ⟨bc, hbc'⟩⟩
      have hb_mem : b' ∈ φ.vars :=
        List.mem_map.mpr ⟨(b', bb), List.mem_flatten.mpr ⟨cl, hcl', hbb⟩, rfl⟩
      rw [← CNF.map_fst_vars_occurrenceClauses] at hb_mem
      rcases List.mem_map.mp hb_mem with ⟨z, hz, hz_eq⟩
      exact (ih x0 hx0 z hz h1 hz_eq).trans
        (hstep b' c' ⟨cl, hcl', ⟨bb, hbb⟩, ⟨bc, hbc'⟩⟩ z hz y0 hy0 hz_eq h2)
  exact hlift x.1 y.1 hwalk x hx' y hy' rfl rfl

/-- `PairedCrossover.formula` has a connected variable co-occurrence graph, proved directly via
its 8 internal 6-rings, 8 inter-ring clauses, and 4 paired-port chains. -/
theorem pairedCrossover_connected (a b : PairedCrossover.Variable) :
    Relation.ReflTransGen (cnfVarAdj PairedCrossover.formula) a b := by
  let F := PairedCrossover.formula
  have hadj_of : ∀ (c : Clause PairedCrossover.Variable) (u v : PairedCrossover.Variable)
      (b1 b2 : Bool), c ∈ F → (u, b1) ∈ c → (v, b2) ∈ c →
      Relation.ReflTransGen (cnfVarAdj F) u v := fun c u v b1 b2 hc h1 h2 =>
    .single ⟨c, hc, ⟨b1, h1⟩, ⟨b2, h2⟩⟩
  have hring_step : ∀ (v : Crossover.Internal) (k : Fin 5),
      [(.copy v ⟨k.1, by omega⟩, false), (.copy v ⟨k.1 + 1, by omega⟩, true)] ∈ F := by
    decide
  have hring_to0 : ∀ (v : Crossover.Internal) (i : Fin 6),
      Relation.ReflTransGen (cnfVarAdj F) (.copy v i) (.copy v 0) := by
    intro v ⟨n, hn⟩
    induction n with
    | zero => exact .refl
    | succ m ih =>
      have hm : m < 5 := by omega
      have hst := hadj_of _ (.copy v ⟨m, by omega⟩) (.copy v ⟨m + 1, hn⟩) false true
        (hring_step v ⟨m, hm⟩) (by simp) (by simp)
      exact (rtg_symm (fun _ _ => cnfVarAdj_symm) hst).trans (ih (by omega))
  have hring_eq : ∀ (v : Crossover.Internal) (i j : Fin 6),
      Relation.ReflTransGen (cnfVarAdj F) (.copy v i) (.copy v j) := fun v i j =>
    (hring_to0 v i).trans (rtg_symm (fun _ _ => cnfVarAdj_symm) (hring_to0 v j))
  have hUL : Relation.ReflTransGen (cnfVarAdj F) (.copy .upperLeft 0) .center :=
    (hring_eq .upperLeft 0 3).trans (hadj_of
      [(.copy .upperLeft 3, false), (.copy .lowerLeft 1, false), (.center, false)]
      _ _ false false (by decide) (by simp) (by simp))
  have hLL : Relation.ReflTransGen (cnfVarAdj F) (.copy .lowerLeft 0) .center :=
    (hring_eq .lowerLeft 0 1).trans (hadj_of
      [(.copy .upperLeft 3, false), (.copy .lowerLeft 1, false), (.center, false)]
      _ _ false false (by decide) (by simp) (by simp))
  have hUR : Relation.ReflTransGen (cnfVarAdj F) (.copy .upperRight 0) .center :=
    (hring_eq .upperRight 0 4).trans (hadj_of
      [(.center, true), (.copy .upperRight 4, false), (.copy .lowerRight 0, false)]
      _ _ false true (by decide) (by simp) (by simp))
  have hLR : Relation.ReflTransGen (cnfVarAdj F) (.copy .lowerRight 0) .center :=
    hadj_of [(.center, true), (.copy .upperRight 4, false), (.copy .lowerRight 0, false)]
      _ _ false true (by decide) (by simp) (by simp)
  have hAL : Relation.ReflTransGen (cnfVarAdj F) (.copy .aInnerLeft 0) .center :=
    (hring_eq .aInnerLeft 0 1).trans
      ((hadj_of [(.copy .aInnerLeft 1, true), (.copy .upperLeft 5, true)]
        _ _ true true (by decide) (by simp) (by simp)).trans
        ((hring_eq .upperLeft 5 0).trans hUL))
  have hBT : Relation.ReflTransGen (cnfVarAdj F) (.copy .bInnerTop 0) .center :=
    (hring_eq .bInnerTop 0 4).trans
      ((hadj_of [(.copy .upperLeft 1, true), (.copy .bInnerTop 4, false)]
        _ _ false true (by decide) (by simp) (by simp)).trans
        ((hring_eq .upperLeft 1 0).trans hUL))
  have hBB : Relation.ReflTransGen (cnfVarAdj F) (.copy .bInnerBottom 0) .center :=
    (hadj_of [(.copy .lowerLeft 3, true), (.copy .bInnerBottom 0, true)]
      _ _ true true (by decide) (by simp) (by simp)).trans
      ((hring_eq .lowerLeft 3 0).trans hLL)
  have hAR : Relation.ReflTransGen (cnfVarAdj F) (.copy .aInnerRight 0) .center :=
    (hadj_of [(.copy .upperRight 2, true), (.copy .aInnerRight 0, false)]
      _ _ false true (by decide) (by simp) (by simp)).trans
      ((hring_eq .upperRight 2 0).trans hUR)
  have hcopy : ∀ (v : Crossover.Internal) (i : Fin 6),
      Relation.ReflTransGen (cnfVarAdj F) (.copy v i) .center := by
    intro v i
    refine (hring_to0 v i).trans ?_
    cases v
    · exact hAL
    · exact hUL
    · exact hLL
    · exact hBT
    · exact hBB
    · exact hUR
    · exact hLR
    · exact hAR
  have hto_center : ∀ x : PairedCrossover.Variable,
      Relation.ReflTransGen (cnfVarAdj F) x .center := by
    intro x
    cases x with
    | center => exact .refl
    | copy v i => exact hcopy v i
    | port s l =>
      fin_cases s <;> fin_cases l
      · exact (hadj_of [(.port 0 0, true), (.copy .aInnerLeft 5, false)]
          (.port 0 0) (.copy .aInnerLeft 5) true false (by decide) (by simp) (by simp)).trans
          (hcopy .aInnerLeft 5)
      · exact (hadj_of [(.port 0 0, false), (.port 0 1, true)]
          (.port 0 1) (.port 0 0) true false (by decide) (by simp) (by simp)).trans
          ((hadj_of [(.port 0 0, true), (.copy .aInnerLeft 5, false)]
            (.port 0 0) (.copy .aInnerLeft 5) true false (by decide) (by simp) (by simp)).trans
            (hcopy .aInnerLeft 5))
      · exact (hadj_of [(.copy .aInnerRight 2, true), (.port 1 0, false)]
          (.port 1 0) (.copy .aInnerRight 2) false true (by decide) (by simp) (by simp)).trans
          (hcopy .aInnerRight 2)
      · exact (hadj_of [(.port 1 1, false), (.port 1 0, true)]
          (.port 1 1) (.port 1 0) false true (by decide) (by simp) (by simp)).trans
          ((hadj_of [(.copy .aInnerRight 2, true), (.port 1 0, false)]
            (.port 1 0) (.copy .aInnerRight 2) false true (by decide) (by simp) (by simp)).trans
            (hcopy .aInnerRight 2))
      · exact (hadj_of [(.port 2 0, false), (.copy .bInnerTop 0, true)]
          (.port 2 0) (.copy .bInnerTop 0) false true (by decide) (by simp) (by simp)).trans
          (hcopy .bInnerTop 0)
      · exact (hadj_of [(.port 2 1, false), (.port 2 0, true)]
          (.port 2 1) (.port 2 0) false true (by decide) (by simp) (by simp)).trans
          ((hadj_of [(.port 2 0, false), (.copy .bInnerTop 0, true)]
            (.port 2 0) (.copy .bInnerTop 0) false true (by decide) (by simp) (by simp)).trans
            (hcopy .bInnerTop 0))
      · exact (hadj_of [(.copy .bInnerBottom 4, false), (.port 3 0, true)]
          (.port 3 0) (.copy .bInnerBottom 4) true false (by decide) (by simp) (by simp)).trans
          (hcopy .bInnerBottom 4)
      · exact (hadj_of [(.port 3 0, false), (.port 3 1, true)]
          (.port 3 1) (.port 3 0) true false (by decide) (by simp) (by simp)).trans
          ((hadj_of [(.copy .bInnerBottom 4, false), (.port 3 0, true)]
            (.port 3 0) (.copy .bInnerBottom 4) true false (by decide) (by simp) (by simp)).trans
            (hcopy .bInnerBottom 4))
  exact (hto_center a).trans (rtg_symm (fun _ _ => cnfVarAdj_symm) (hto_center b))

/-- `OrdinaryRing.formula` has a connected variable co-occurrence graph. -/
theorem ordinaryRing_connected (a b : SAT.OrdinaryRing.Variable) :
    Relation.ReflTransGen (cnfVarAdj SAT.OrdinaryRing.formula) a b :=
  implicationCycle_connected SAT.OrdinaryRing.cyclicOrder (fun _ h => h)
    a (SAT.OrdinaryRing.mem_cyclicOrder a) b (SAT.OrdinaryRing.mem_cyclicOrder b)

/-- `ParsimoniousPlanar.rawFormula` preserves `IsConnectedCNF`. -/
theorem isConnectedCNF_parsimoniousPlanar_rawFormula {φ : CNF ℕ} (h : IsConnectedCNF φ) :
    IsConnectedCNF (SAT.ParsimoniousPlanar.rawFormula φ) := by
  open SAT.ParsimoniousPlanar in
  rcases h with ⟨hne, hcl, hconn⟩
  set sites := crossingSites φ
  set raw := rawFormula φ
  have hcl_mem : ∀ pc ∈ placedClauses φ, pc.1 ∈ raw := fun pc hpc =>
    List.mem_map.mpr ⟨pc, hpc, rfl⟩
  have hraw_ne : raw ≠ [] := by
    intro hnil
    have h0 : (originalClauses φ sites).length = φ.length := by simp [originalClauses]
    have h1 : (originalClauses φ sites).length ≤ raw.length := by
      simp only [raw, rawFormula, placedClauses, sites, List.length_map, List.length_append]
      omega
    rw [hnil, List.length_nil] at h1
    exact hne (List.eq_nil_of_length_eq_zero (by omega))
  have hraw_cl : ∀ c ∈ raw, c ≠ [] := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨pc, hpc, rfl⟩
    rw [mem_placedClauses] at hpc
    rcases hpc with horig | ⟨p, _, hord⟩ | ⟨p, _, hcr⟩ | ⟨_, _, e, _, hlk | hlk⟩
    · rcases List.mem_map.mp horig with ⟨⟨d, i⟩, hdi, rfl⟩
      have hd := hcl d (mem_of_mem_zipIdx hdi)
      simp [hd]
    · rcases List.mem_map.mp hord with ⟨⟨d, i⟩, hdi, rfl⟩
      have hlen := length_mem_implicationCycle (mem_of_mem_zipIdx hdi)
      intro hnil
      have hdnil : d = [] := by simpa [Clause.relabel] using hnil
      rw [hdnil] at hlen; simp at hlen
    · rcases List.mem_map.mp hcr with ⟨⟨d, i⟩, hdi, rfl⟩
      have hne_d : ∀ d0 ∈ PairedCrossover.formula, d0 ≠ [] := by decide
      have hd := hne_d d (mem_of_mem_zipIdx hdi)
      simp [Clause.relabel, hd]
    · rw [hlk]; simp [link]
    · rw [hlk]; simp [link]
  let cellRep (p : Cslib.Orthogonal.Point) : SAT.ParsimoniousPlanar.Variable := port sites p 0 0
  have hord_conn : ∀ p ∈ ordinaryCells φ, ∀ a b : SAT.OrdinaryRing.Variable,
      Relation.ReflTransGen (cnfVarAdj raw) (p, Sum.inl a) (p, Sum.inl b) := by
    intro p hp a b
    refine (ordinaryRing_connected a b).lift
      (fun x : SAT.OrdinaryRing.Variable => (p, (Sum.inl x : _ ⊕ PairedCrossover.Variable))) ?_
    intro u v huv
    rcases huv with ⟨c, hc, ⟨b1, h1⟩, ⟨b2, h2⟩⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hci : (SAT.OrdinaryRing.formula[i]'hi, i) ∈ SAT.OrdinaryRing.formula.zipIdx := by
      have hg : SAT.OrdinaryRing.formula.zipIdx[i]'(by simp [hi]) =
          (SAT.OrdinaryRing.formula[i]'hi, i) := by simp
      rw [← hg]; exact List.getElem_mem (by simp [hi])
    have hpc : ((SAT.OrdinaryRing.formula[i]'hi).relabel (fun x => (p, Sum.inl x)),
        _, _) ∈ ordinaryClauses p := List.mem_map.mpr ⟨_, hci, rfl⟩
    have hraw_c := hcl_mem _ (mem_placedClauses.mpr (Or.inr (Or.inl ⟨p, hp, hpc⟩)))
    exact ⟨_, hraw_c, ⟨b1, List.mem_map.mpr ⟨(u, b1), h1, rfl⟩⟩,
      ⟨b2, List.mem_map.mpr ⟨(v, b2), h2, rfl⟩⟩⟩
  have hcr_conn : ∀ p ∈ sites, ∀ a b : PairedCrossover.Variable,
      Relation.ReflTransGen (cnfVarAdj raw) (p, Sum.inr a) (p, Sum.inr b) := by
    intro p hp a b
    refine (pairedCrossover_connected a b).lift
      (fun x : PairedCrossover.Variable => (p, (Sum.inr x : SAT.OrdinaryRing.Variable ⊕ _))) ?_
    intro u v huv
    rcases huv with ⟨c, hc, ⟨b1, h1⟩, ⟨b2, h2⟩⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    have hci : (PairedCrossover.formula[i]'hi, i) ∈ PairedCrossover.formula.zipIdx := by
      have hg : PairedCrossover.formula.zipIdx[i]'(by simp [hi]) =
          (PairedCrossover.formula[i]'hi, i) := by simp
      rw [← hg]; exact List.getElem_mem (by simp [hi])
    have hpc : ((PairedCrossover.formula[i]'hi).relabel (fun x => (p, Sum.inr x)),
        _, _) ∈ crossingClauses p := List.mem_map.mpr ⟨_, hci, rfl⟩
    have hraw_c := hcl_mem _ (mem_placedClauses.mpr (Or.inr (Or.inr (Or.inl ⟨p, hp, hpc⟩))))
    exact ⟨_, hraw_c, ⟨b1, List.mem_map.mpr ⟨(u, b1), h1, rfl⟩⟩,
      ⟨b2, List.mem_map.mpr ⟨(v, b2), h2, rfl⟩⟩⟩
  have hport_to_rep : ∀ p, (p ∈ ordinaryCells φ ∨ p ∈ sites) → ∀ s l,
      Relation.ReflTransGen (cnfVarAdj raw) (port sites p s l) (cellRep p) := by
    intro p hp s l
    by_cases hcr : p ∈ sites
    · simp only [port, cellRep, hcr, ↓reduceIte]
      exact hcr_conn p hcr _ _
    · rcases hp with hord | hcr'
      · simp only [port, cellRep, hcr, ↓reduceIte]
        exact hord_conn p hord _ _
      · exact absurd hcr' hcr
  have hpath_cell_active : ∀ o ∈ Cslib.Logic.PL.occurrences φ,
      ∀ p ∈ (occurrencePath φ o).dropLast, p ∈ ordinaryCells φ ∨ p ∈ sites := by
    intro o ho p hp
    by_cases hcr : p ∈ sites
    · exact Or.inr hcr
    · exact Or.inl ((mem_ordinaryCells φ p).mpr
        ⟨⟨occurrencePath φ o, SAT.PlanarCompile.occurrencePath_mem_paths ho, hp⟩, hcr⟩)
  have hpath_conn : ∀ o ∈ Cslib.Logic.PL.occurrences φ,
      ∀ p ∈ (occurrencePath φ o).dropLast,
        Relation.ReflTransGen (cnfVarAdj raw)
          (cellRep (Cslib.Orthogonal.Layout.center (φ.distinctVars.idxOf o.lit.1)))
          (cellRep p) := by
    intro o ho
    set r := occurrencePath φ o
    have hrlen : 2 ≤ r.length := SAT.PlanarCompile.occurrencePath_length_ge_two ho
    have hrend := SAT.PlanarCompile.occurrencePath_endpoints ho
    have hdl_len : r.dropLast.length = r.length - 1 := List.length_dropLast
    have hdl_head : r.dropLast[0]'(by omega) =
        Cslib.Orthogonal.Layout.center (φ.distinctVars.idxOf o.lit.1) := by
      have hne' : r ≠ [] := SAT.PlanarCompile.occurrencePath_ne_nil ho
      rw [List.getElem_dropLast]
      have h1 : r.head? = some (r[0]'(by omega)) := by
        rw [List.head?_eq_some_head hne', List.head_eq_getElem hne']
      exact Option.some.inj (h1.symm.trans hrend.1)
    have hidx_conn : ∀ (k : ℕ) (hk : k < r.dropLast.length),
        Relation.ReflTransGen (cnfVarAdj raw) (cellRep (r.dropLast[0]'(by omega)))
          (cellRep (r.dropLast[k]'hk)) := by
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ m ih =>
        intro hm
        have hm' : m < r.dropLast.length := by omega
        set p1 := r.dropLast[m]'hm'
        set p2 := r.dropLast[m + 1]'hm
        have he_mem : (p1, p2) ∈ r.dropLast.consecutivePairs := by
          rw [List.consecutivePairs]
          have hlenz : (r.dropLast.zip r.dropLast.tail).length = r.dropLast.length - 1 := by
            simp
          have hget : (r.dropLast.zip r.dropLast.tail)[m]'(by omega) = (p1, p2) := by
            rw [List.getElem_zip, List.getElem_tail]
          rw [← hget]; exact List.getElem_mem (by omega)
        have hlk := hcl_mem _ (mem_placedClauses.mpr (Or.inr (Or.inr (Or.inr
          ⟨o, ho, (p1, p2), he_mem, Or.inl rfl⟩))))
        have hstep12 : cnfVarAdj raw (signal sites p1 p2 0) (signal sites p2 p1 0) :=
          ⟨_, hlk, ⟨false, by simp [link, sites]⟩, ⟨true, by simp [link, sites]⟩⟩
        have hc1 := hport_to_rep p1 (hpath_cell_active o ho p1 (List.getElem_mem hm'))
          (side p1 p2) 0
        have hc2 := hport_to_rep p2 (hpath_cell_active o ho p2 (List.getElem_mem hm))
          (side p2 p1) 0
        exact (ih hm').trans
          ((rtg_symm (fun _ _ => cnfVarAdj_symm) hc1).trans (.head hstep12 hc2))
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simpa only [hdl_head] using hidx_conn k hk
  have hvar_center_conn : ∀ u v, u ∈ φ.vars → v ∈ φ.vars →
      Relation.ReflTransGen (cnfVarAdj raw)
        (cellRep (Cslib.Orthogonal.Layout.center (φ.distinctVars.idxOf u)))
        (cellRep (Cslib.Orthogonal.Layout.center (φ.distinctVars.idxOf v))) := by
    intro u v hu hv
    have hwalk := hconn u v hu hv
    clear hu hv
    induction hwalk with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      refine ih.trans ?_
      rcases hab with ⟨c, hc, ⟨b1, h1⟩, ⟨b2, h2⟩⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨j1, hj1, hget1⟩ := List.getElem_of_mem h1
      obtain ⟨j2, hj2, hget2⟩ := List.getElem_of_mem h2
      have hci : (φ[i]'hi, i) ∈ φ.zipIdx := by
        have hg : φ.zipIdx[i]'(by simp [hi]) = (φ[i]'hi, i) := by simp
        rw [← hg]; exact List.getElem_mem (by simp [hi])
      have hj1' : ((a, b1), j1) ∈ (φ[i]'hi).zipIdx := by
        have hg : (φ[i]'hi).zipIdx[j1]'(by simp [hj1]) = ((a, b1), j1) := by simp [hget1]
        rw [← hg]; exact List.getElem_mem (by simp [hj1])
      have hj2' : ((b, b2), j2) ∈ (φ[i]'hi).zipIdx := by
        have hg : (φ[i]'hi).zipIdx[j2]'(by simp [hj2]) = ((b, b2), j2) := by simp [hget2]
        rw [← hg]; exact List.getElem_mem (by simp [hj2])
      have ho1 : ⟨i, j1, (a, b1)⟩ ∈ Cslib.Logic.PL.occurrences φ :=
        mk_mem_occurrences_of_mem_zipIdx hci hj1'
      have ho2 : ⟨i, j2, (b, b2)⟩ ∈ Cslib.Logic.PL.occurrences φ :=
        mk_mem_occurrences_of_mem_zipIdx hci hj2'
      set r1 := occurrencePath φ ⟨i, j1, (a, b1)⟩
      set r2 := occurrencePath φ ⟨i, j2, (b, b2)⟩
      have hr1len : 2 ≤ r1.length := SAT.PlanarCompile.occurrencePath_length_ge_two ho1
      have hr2len : 2 ≤ r2.length := SAT.PlanarCompile.occurrencePath_length_ge_two ho2
      have hp1_mem : r1.getD (r1.length - 2) (0, 0) ∈ r1.dropLast := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        have hg : r1.dropLast[r1.length - 2]'(by rw [List.length_dropLast]; omega) =
            r1[r1.length - 2]'(by omega) := List.getElem_dropLast _
        rw [← hg]; exact List.getElem_mem _
      have hp2_mem : r2.getD (r2.length - 2) (0, 0) ∈ r2.dropLast := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        have hg : r2.dropLast[r2.length - 2]'(by rw [List.length_dropLast]; omega) =
            r2[r2.length - 2]'(by omega) := List.getElem_dropLast _
        rw [← hg]; exact List.getElem_mem _
      have hpc : (((φ[i]'hi).zipIdx.map fun (l, j) =>
          lastLiteral sites (occurrencePath φ ⟨i, j, l⟩) l.2).map Prod.fst,
          center (Cslib.Orthogonal.Layout.center (φ.distinctVars.length + i)),
          ((φ[i]'hi).zipIdx.map fun (l, j) =>
          lastLiteral sites (occurrencePath φ ⟨i, j, l⟩) l.2).map Prod.snd) ∈
          originalClauses φ sites := List.mem_map.mpr ⟨(φ[i]'hi, i), hci, rfl⟩
      have hraw_c := hcl_mem _ (mem_placedClauses.mpr (Or.inl hpc))
      have hl1 : (lastLiteral sites r1 b1).1 ∈
          ((φ[i]'hi).zipIdx.map fun (l, j) =>
            lastLiteral sites (occurrencePath φ ⟨i, j, l⟩) l.2).map Prod.fst :=
        List.mem_map.mpr ⟨lastLiteral sites r1 b1,
          List.mem_map.mpr ⟨((a, b1), j1), hj1', rfl⟩, rfl⟩
      have hl2 : (lastLiteral sites r2 b2).1 ∈
          ((φ[i]'hi).zipIdx.map fun (l, j) =>
            lastLiteral sites (occurrencePath φ ⟨i, j, l⟩) l.2).map Prod.fst :=
        List.mem_map.mpr ⟨lastLiteral sites r2 b2,
          List.mem_map.mpr ⟨((b, b2), j2), hj2', rfl⟩, rfl⟩
      have hadj12 : cnfVarAdj raw (lastLiteral sites r1 b1).1.1 (lastLiteral sites r2 b2).1.1 :=
        ⟨_, hraw_c, ⟨b1, hl1⟩, ⟨b2, hl2⟩⟩
      have h1_rep : Relation.ReflTransGen (cnfVarAdj raw)
          (cellRep (Cslib.Orthogonal.Layout.center (φ.distinctVars.idxOf a)))
          (lastLiteral sites r1 b1).1.1 :=
        (hpath_conn _ ho1 _ hp1_mem).trans
          (rtg_symm (fun _ _ => cnfVarAdj_symm)
            (hport_to_rep _ (hpath_cell_active _ ho1 _ hp1_mem) _ _))
      have h2_rep : Relation.ReflTransGen (cnfVarAdj raw)
          (lastLiteral sites r2 b2).1.1
          (cellRep (Cslib.Orthogonal.Layout.center (φ.distinctVars.idxOf b))) :=
        (hport_to_rep _ (hpath_cell_active _ ho2 _ hp2_mem) _ _).trans
          (rtg_symm (fun _ _ => cnfVarAdj_symm) (hpath_conn _ ho2 _ hp2_mem))
      exact h1_rep.trans (.head hadj12 h2_rep)
  have hvar_to_center : ∀ x ∈ raw.vars, ∃ u ∈ φ.vars,
      Relation.ReflTransGen (cnfVarAdj raw) x
        (cellRep (Cslib.Orthogonal.Layout.center (φ.distinctVars.idxOf u))) := by
    intro x hx
    simp only [CNF.vars, List.mem_map, List.mem_flatten] at hx
    rcases hx with ⟨l, ⟨c, hc, hl⟩, rfl⟩
    rcases List.mem_map.mp hc with ⟨pc, hpc, rfl⟩
    rw [mem_placedClauses] at hpc
    rcases hpc with horig | ⟨p, hp, hord⟩ | ⟨p, hp, hcr⟩ | ⟨o, ho, e, he, hlk | hlk⟩
    · rcases (exists_occurrence_of_mem_originalClauses horig).1 l hl with ⟨i, j, y, ho, rfl⟩
      set r := occurrencePath φ ⟨i, j, y⟩
      have hrlen : 2 ≤ r.length := SAT.PlanarCompile.occurrencePath_length_ge_two ho
      have hp_mem : r.getD (r.length - 2) (0, 0) ∈ r.dropLast := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        have hg : r.dropLast[r.length - 2]'(by rw [List.length_dropLast]; omega) =
            r[r.length - 2]'(by omega) := List.getElem_dropLast _
        rw [← hg]; exact List.getElem_mem _
      exact ⟨y.1, variable_mem_of_mem_occurrences ho,
        (hport_to_rep _ (hpath_cell_active _ ho _ hp_mem) _ _).trans
          (rtg_symm (fun _ _ => cnfVarAdj_symm) (hpath_conn _ ho _ hp_mem))⟩
    · rcases List.mem_map.mp hord with ⟨⟨d, _⟩, _, rfl⟩
      rcases List.mem_map.mp hl with ⟨⟨v0, b0⟩, _, rfl⟩
      rcases ((mem_ordinaryCells φ p).mp hp).1 with ⟨r, hr, hp_dl⟩
      change r ∈ SAT.PlanarCompile.paths φ at hr
      rw [← SAT.PlanarCompile.occurrencePaths_eq_paths] at hr
      rcases List.mem_map.mp hr with ⟨o, ho, rfl⟩
      exact ⟨o.lit.1, variable_mem_of_mem_occurrences ho,
        (hord_conn p hp v0 (0, 0)).trans
          (by
            have hnotcr : p ∉ sites := ((mem_ordinaryCells φ p).mp hp).2
            have heq : (p, Sum.inl (0, 0)) = cellRep p := by simp [cellRep, port, hnotcr]
            rw [heq]
            exact rtg_symm (fun _ _ => cnfVarAdj_symm) (hpath_conn o ho p hp_dl))⟩
    · rcases List.mem_map.mp hcr with ⟨⟨d, _⟩, _, rfl⟩
      rcases List.mem_map.mp hl with ⟨⟨v0, b0⟩, _, rfl⟩
      have hmem_cr := (SAT.PlanarCompile.mem_crossingSites φ p).mp hp
      have hpos : 0 < ((SAT.PlanarCompile.paths φ).filter fun r => r.contains p).length := by
        have := hmem_cr.2.2; omega
      obtain ⟨r, hr_f⟩ := List.exists_mem_of_length_pos hpos
      simp only [List.mem_filter, List.contains_iff_mem] at hr_f
      rw [← SAT.PlanarCompile.occurrencePaths_eq_paths] at hr_f
      rcases List.mem_map.mp hr_f.1 with ⟨o, ho, rfl⟩
      have hp_dl : p ∈ (occurrencePath φ o).dropLast := by
        have hne' : occurrencePath φ o ≠ [] := SAT.PlanarCompile.occurrencePath_ne_nil ho
        have hdecomp := List.dropLast_append_getLast hne'
        have hp_in : p ∈ occurrencePath φ o := hr_f.2
        rw [← hdecomp, List.mem_append, List.mem_singleton] at hp_in
        rcases hp_in with h1 | hlast
        · exact h1
        · exfalso
          have hrend := (SAT.PlanarCompile.occurrencePath_endpoints ho).2
          rw [List.getLast?_eq_some_getLast hne'] at hrend
          have hpeq : p = Cslib.Orthogonal.Layout.center (φ.distinctVars.length + o.clause) :=
            hlast.trans (Option.some.inj hrend)
          apply hmem_cr.2.1
          rw [hpeq]
          have hcl_lt : o.clause < φ.length := (Cslib.Logic.PL.mem_occurrences.mp ho).1
          simp only [Graph.orthogonalPositions, SAT.incidenceGraph, List.mem_map, List.mem_range,
            List.length_range]
          exact ⟨φ.distinctVars.length + o.clause, by omega, rfl⟩
      exact ⟨o.lit.1, variable_mem_of_mem_occurrences ho,
        (hcr_conn p hp v0 (PairedCrossover.terminal 0 0)).trans
          (by
            have hp' : p ∈ sites := hp
            have heq : (p, Sum.inr (PairedCrossover.terminal 0 0)) = cellRep p := by
              simp [cellRep, port, hp']
            rw [heq]
            exact rtg_symm (fun _ _ => cnfVarAdj_symm) (hpath_conn o ho p hp_dl))⟩
    · have hp1 : e.1 ∈ (occurrencePath φ o).dropLast := (List.of_mem_zip he).1
      have hp2 : e.2 ∈ (occurrencePath φ o).dropLast :=
        List.mem_of_mem_tail (List.of_mem_zip he).2
      rw [hlk] at hl
      simp only [link, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨o.lit.1, variable_mem_of_mem_occurrences ho,
          (hport_to_rep e.1 (hpath_cell_active o ho e.1 hp1) _ _).trans
            (rtg_symm (fun _ _ => cnfVarAdj_symm) (hpath_conn o ho e.1 hp1))⟩
      · exact ⟨o.lit.1, variable_mem_of_mem_occurrences ho,
          (hport_to_rep e.2 (hpath_cell_active o ho e.2 hp2) _ _).trans
            (rtg_symm (fun _ _ => cnfVarAdj_symm) (hpath_conn o ho e.2 hp2))⟩
    · have hp1 : e.1 ∈ (occurrencePath φ o).dropLast := (List.of_mem_zip he).1
      have hp2 : e.2 ∈ (occurrencePath φ o).dropLast :=
        List.mem_of_mem_tail (List.of_mem_zip he).2
      rw [hlk] at hl
      simp only [link, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨o.lit.1, variable_mem_of_mem_occurrences ho,
          (hport_to_rep e.2 (hpath_cell_active o ho e.2 hp2) _ _).trans
            (rtg_symm (fun _ _ => cnfVarAdj_symm) (hpath_conn o ho e.2 hp2))⟩
      · exact ⟨o.lit.1, variable_mem_of_mem_occurrences ho,
          (hport_to_rep e.1 (hpath_cell_active o ho e.1 hp1) _ _).trans
            (rtg_symm (fun _ _ => cnfVarAdj_symm) (hpath_conn o ho e.1 hp1))⟩
  refine ⟨hraw_ne, hraw_cl, fun x y hx hy => ?_⟩
  obtain ⟨ux, hux, hpx⟩ := hvar_to_center x hx
  obtain ⟨uy, huy, hpy⟩ := hvar_to_center y hy
  exact hpx.trans ((hvar_center_conn ux uy hux huy).trans
    (rtg_symm (fun _ _ => cnfVarAdj_symm) hpy))

/-! ### Section 4: Composed Connected Planar Compiler and Incidence Graph Connectivity -/

/-- Composed compiler mapping any `CNF ℕ` to a connected, width-`[1..3]`, occurrence-`[1..3]`
planar CNF formula with its supplied integer orthogonal incidence drawing. -/
@[expose] def toConnectedPlanarThreeSAT (φ : CNF ℕ) : DrawnPlanarThreeSATThreeInstance :=
  toDrawnPlanarThreeSAT (connectCNF φ)

/-- `toConnectedPlanarThreeSAT` is natively polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_toConnectedPlanarThreeSAT :
    ComputableInPolyTime toConnectedPlanarThreeSAT encCNF encDrawnPlanarThreeSATThree :=
  computableInPolyTime_toDrawnPlanarThreeSAT.comp computableInPolyTime_connectCNF

/-- Undirected adjacency in a `Cslib.Complexity.Graph`. -/
def graphAdj (G : Graph) (u v : ℕ) : Prop :=
  (u, v) ∈ G.edges ∨ (v, u) ∈ G.edges

/-- `IsConnectedCNF ψ` implies `SAT.incidenceGraph ψ` has `≥ 2` vertices and every vertex is
reachable from `0`. -/
theorem incidenceGraph_connected_of_isConnectedCNF {ψ : CNF ℕ} (h : IsConnectedCNF ψ) :
    2 ≤ (SAT.incidenceGraph ψ).vertices.length ∧
    ∀ v ∈ (SAT.incidenceGraph ψ).vertices,
      Relation.ReflTransGen (graphAdj (SAT.incidenceGraph ψ)) 0 v := by
  rcases h with ⟨hne, hcl, hconn⟩
  obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil ψ hne
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil c0 (hcl c0 hc0)
  have hdv_pos : 0 < ψ.distinctVars.length := by
    have hv : l0.1 ∈ ψ.distinctVars :=
      CNF.mem_distinctVars.mpr (List.mem_map.mpr ⟨l0, List.mem_flatten.mpr ⟨c0, hc0, hl0⟩, rfl⟩)
    exact List.length_pos_of_mem hv
  have hlen_pos : 0 < ψ.length := List.length_pos_of_ne_nil hne
  have hge2 : 2 ≤ (SAT.incidenceGraph ψ).vertices.length := by
    simp only [SAT.incidenceGraph, List.length_range]; omega
  have hedge_of : ∀ (i : ℕ) (hi : i < ψ.length) (l : Literal ℕ), l ∈ ψ[i]'hi →
      (ψ.distinctVars.idxOf l.1, ψ.distinctVars.length + i) ∈ (SAT.incidenceGraph ψ).edges := by
    intro i hi l hl
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hl
    have hci : (ψ[i]'hi, i) ∈ ψ.zipIdx := by
      have hg : ψ.zipIdx[i]'(by simp [hi]) = (ψ[i]'hi, i) := by simp
      rw [← hg]; exact List.getElem_mem (by simp [hi])
    have hj' : (l, j) ∈ (ψ[i]'hi).zipIdx := by
      have hg : (ψ[i]'hi).zipIdx[j]'(by simp [hj]) = (l, j) := by simp [hget]
      rw [← hg]; exact List.getElem_mem (by simp [hj])
    have ho : ⟨i, j, l⟩ ∈ Cslib.Logic.PL.occurrences ψ := mk_mem_occurrences_of_mem_zipIdx hci hj'
    exact List.mem_map.mpr ⟨⟨i, j, l⟩, ho, rfl⟩
  have hvars_conn : ∀ (u1 u2 : ℕ), u1 ∈ ψ.vars → u2 ∈ ψ.vars →
      Relation.ReflTransGen (graphAdj (SAT.incidenceGraph ψ))
        (ψ.distinctVars.idxOf u1) (ψ.distinctVars.idxOf u2) := by
    intro u1 u2 hu1 hu2
    have hw := hconn u1 u2 hu1 hu2
    clear hu1 hu2
    induction hw with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      rcases hab with ⟨c, hc, ⟨b1, h1⟩, ⟨b2, h2⟩⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ih.trans (.head (Or.inl (hedge_of i hi (a, b1) h1))
        (.single (Or.inr (hedge_of i hi (b, b2) h2))))
  refine ⟨hge2, fun v hv => ?_⟩
  simp only [SAT.incidenceGraph, List.mem_range] at hv
  have hv0_mem : ψ.distinctVars[0]'hdv_pos ∈ ψ.vars :=
    CNF.mem_distinctVars.mp (List.getElem_mem hdv_pos)
  have hidx0 : ψ.distinctVars.idxOf (ψ.distinctVars[0]'hdv_pos) = 0 :=
    (CNF.nodup_distinctVars ψ).idxOf_getElem 0 hdv_pos
  by_cases hlt : v < ψ.distinctVars.length
  · have hvv : ψ.distinctVars[v]'hlt ∈ ψ.vars :=
      CNF.mem_distinctVars.mp (List.getElem_mem hlt)
    have hidxv : ψ.distinctVars.idxOf (ψ.distinctVars[v]'hlt) = v :=
      (CNF.nodup_distinctVars ψ).idxOf_getElem v hlt
    simpa only [hidx0, hidxv] using hvars_conn _ _ hv0_mem hvv
  · let ci := v - ψ.distinctVars.length
    have hci_lt : ci < ψ.length := by omega
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (hcl (ψ[ci]'hci_lt) (List.getElem_mem hci_lt))
    have hl_var : l.1 ∈ ψ.vars :=
      List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨_, List.getElem_mem hci_lt, hl⟩, rfl⟩
    have h1 := hvars_conn _ l.1 hv0_mem hl_var
    rw [hidx0] at h1
    have h2 : graphAdj (SAT.incidenceGraph ψ) (ψ.distinctVars.idxOf l.1) v := by
      have hveq : ψ.distinctVars.length + ci = v := by omega
      rw [← hveq]
      exact Or.inl (hedge_of ci hci_lt l hl)
    exact h1.trans (.single h2)

/-- Complete bundle of structural properties for `toConnectedPlanarThreeSAT φ`. -/
theorem toConnectedPlanarThreeSAT_props (φ : CNF ℕ) :
    let inst := toConnectedPlanarThreeSAT φ
    let ψ := inst.formula
    (ψ.Satisfiable ↔ φ ∈ ThreeSAT) ∧
    (∀ c ∈ ψ, 1 ≤ c.length ∧ c.length ≤ 3) ∧
    (∀ v, ψ.vars.count v ≤ 3) ∧
    Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph ψ) inst.drawing ∧
    Graph.drawingFits inst.drawing
      (13440 * ((connectCNF φ).length + (connectCNF φ).vars.length + 1))
      (13440 * ((connectCNF φ).length + (connectCNF φ).vars.length + 1)) ∧
    2 ≤ (SAT.incidenceGraph ψ).vertices.length ∧
    (∀ v ∈ (SAT.incidenceGraph ψ).vertices,
      Relation.ReflTransGen (graphAdj (SAT.incidenceGraph ψ)) 0 v) := by
  set φc := connectCNF φ
  have hw_c : ∀ c ∈ φc, 1 ≤ c.length ∧ c.length ≤ 3 := width_connectCNF φ
  have hconn_c : IsConnectedCNF φc := isConnectedCNF_connectCNF φ
  have h3_eq : toThreeSATThree φc = φc.toThreeOccurrence.relabel ThreeSATThree.numberCopy := by
    unfold toThreeSATThree
    have hall : (φc.all fun c => decide (c.length ≤ 3)) = true :=
      List.all_eq_true.mpr fun c hc => decide_eq_true (hw_c c hc).2
    simp [hall]
  have hconn_3 : IsConnectedCNF (toThreeSATThree φc) := by
    rw [h3_eq]
    exact isConnectedCNF_relabel (isConnectedCNF_toThreeOccurrence hconn_c) _
  have hsyn : ThreeSATThree.syntaxCheck (toThreeSATThree (connectCNF φ)) = true :=
    (ThreeSATThree.syntaxCheck_iff _).mpr
      ⟨width_toThreeSATThree φc, count_vars_toThreeSATThree_le φc⟩
  have hform_eq : (toConnectedPlanarThreeSAT φ).formula =
      (SAT.ParsimoniousPlanar.rawFormula (toThreeSATThree φc)).compact := by
    simp only [toConnectedPlanarThreeSAT, toDrawnPlanarThreeSAT, toDrawnPlanarThreeSATThree,
      hsyn, ↓reduceIte, SAT.ParsimoniousPlanar.formula, φc]
  have hconn_p : IsConnectedCNF (toConnectedPlanarThreeSAT φ).formula := by
    rw [hform_eq, CNF.compact]
    exact isConnectedCNF_relabel (isConnectedCNF_parsimoniousPlanar_rawFormula hconn_3) _
  have ⟨hge2, hreach⟩ := incidenceGraph_connected_of_isConnectedCNF hconn_p
  refine ⟨?_, ?_, ?_, ?_, ?_, hge2, hreach⟩
  · exact (satisfiable_toPlanarThreeSAT_iff φc).trans (mem_ThreeSAT_connectCNF_iff φ)
  · intro c hc
    have hne := hconn_p.2.1 c hc
    exact ⟨List.length_pos_of_ne_nil hne,
      width_toPlanarThreeSATThree (toThreeSATThree φc) c hc⟩
  · exact count_vars_toPlanarThreeSATThree (toThreeSATThree φc)
  · exact isPlanarOrthogonalDrawing_toDrawnPlanarThreeSAT φc
  · exact toDrawnPlanarThreeSAT_fits φc

/-! ### Section 5: Deterministic Polytime BFS Spanning Tree -/

/-- One edge-inspection step of the BFS spanning tree fold. -/
@[expose] def bfsEdgeStep (st : List ℕ × List ℕ) (ei : (ℕ × ℕ) × ℕ) : List ℕ × List ℕ :=
  let (vis, tree) := st
  let ((u, v), idx) := ei
  if vis.contains u && !vis.contains v then (v :: vis, idx :: tree)
  else if vis.contains v && !vis.contains u then (u :: vis, idx :: tree)
  else st

/-- Deterministic BFS spanning tree rooted at `0`, returning `(visitedVerts, treeEdgeIdxs)`. -/
@[expose] def bfsSpanningTree (G : Graph) : List ℕ × List ℕ :=
  ((List.range G.vertices.length).flatMap fun _ => G.edges.zipIdx).foldl bfsEdgeStep ([0], [])

private theorem computableInPolyTime_bfsEdgeStep :
    ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) => bfsEdgeStep p.1 p.2)
      (encPair (encPair (encList encNat) (encList encNat))
        (encPair (encPair encNat encNat) encNat))
      (encPair (encList encNat) (encList encNat)) := by
  let encB := encPair (encList encNat) (encList encNat)
  let encA := encPair (encPair encNat encNat) encNat
  let encP := encPair encB encA
  have hvis : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1.1)
      encP (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp
      (ComputableInPolyTime.fst encB encA)
  have htree : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1.2)
      encP (encList encNat) :=
    (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp
      (ComputableInPolyTime.fst encB encA)
  have hu : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1.1)
      encP encNat :=
    (ComputableInPolyTime.fst encNat encNat).comp
      ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp
        (ComputableInPolyTime.snd encB encA))
  have hv : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) => p.2.1.2)
      encP encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp
      ((ComputableInPolyTime.fst (encPair encNat encNat) encNat).comp
        (ComputableInPolyTime.snd encB encA))
  have hidx : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) => p.2.2)
      encP encNat :=
    (ComputableInPolyTime.snd (encPair encNat encNat) encNat).comp
      (ComputableInPolyTime.snd encB encA)
  have hcu : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1.1.contains p.2.1.1) encP encBool :=
    ComputableInPolyTime.contains hvis hu
  have hcv : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1.1.contains p.2.1.2) encP encBool :=
    ComputableInPolyTime.contains hvis hv
  have hc1 : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        p.1.1.contains p.2.1.1 && !p.1.1.contains p.2.1.2) encP encBool :=
    ComputableInPolyTime.bool_and.comp (hcu.prod (ComputableInPolyTime.bool_not.comp hcv))
  have hc2 : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) =>
        p.1.1.contains p.2.1.2 && !p.1.1.contains p.2.1.1) encP encBool :=
    ComputableInPolyTime.bool_and.comp (hcv.prod (ComputableInPolyTime.bool_not.comp hcu))
  have hb1 : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) => (p.2.1.2 :: p.1.1, p.2.2 :: p.1.2))
      encP encB :=
    ComputableInPolyTime.pair (ComputableInPolyTime.cons' hv hvis)
      (ComputableInPolyTime.cons' hidx htree)
  have hb2 : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) => (p.2.1.1 :: p.1.1, p.2.2 :: p.1.2))
      encP encB :=
    ComputableInPolyTime.pair (ComputableInPolyTime.cons' hu hvis)
      (ComputableInPolyTime.cons' hidx htree)
  have hb3 : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) => p.1)
      encP encB := ComputableInPolyTime.fst encB encA
  have hite := ComputableInPolyTime.ite hc1 hb1 (ComputableInPolyTime.ite hc2 hb2 hb3)
  have heq : (fun p : (List ℕ × List ℕ) × ((ℕ × ℕ) × ℕ) => bfsEdgeStep p.1 p.2) =
      fun p => if (p.1.1.contains p.2.1.1 && !p.1.1.contains p.2.1.2) = true
        then (p.2.1.2 :: p.1.1, p.2.2 :: p.1.2)
        else if (p.1.1.contains p.2.1.2 && !p.1.1.contains p.2.1.1) = true
        then (p.2.1.1 :: p.1.1, p.2.2 :: p.1.2) else p.1 := by
    funext ⟨⟨vis, tree⟩, ⟨⟨u, v⟩, idx⟩⟩; rfl
  rw [heq]; exact hite

private theorem computableInPolyTime_bfsWorklist :
    ComputableInPolyTime
      (fun G : Graph => (List.range G.vertices.length).flatMap fun _ => G.edges.zipIdx)
      encGraph (encList (encPair (encPair encNat encNat) encNat)) := by
  let encA := encPair (encPair encNat encNat) encNat
  have hzip : ComputableInPolyTime
      (fun G : Graph => G.edges.zipIdx) encGraph (encList encA) := by
    have h1 : ComputableInPolyTime (fun G : Graph => G.edges.zipIdx)
        encGraph (encList (encPair (encPair encNat encNat) encUnary)) :=
      (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp (encGraph_edges_polyTime .id')
    have h2 : ComputableInPolyTime (fun ei : (ℕ × ℕ) × ℕ => (ei.1, ei.2))
        (encPair (encPair encNat encNat) encUnary) encA :=
      (ComputableInPolyTime.fst _ _).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    have hcomp := (ComputableInPolyTime.map h2).comp h1
    have heq : (fun G : Graph => G.edges.zipIdx) =
        (List.map fun ei : (ℕ × ℕ) × ℕ => (ei.1, ei.2)) ∘ fun G : Graph => G.edges.zipIdx := by
      funext G; simp
    rw [heq]; exact hcomp
  have hlen : ComputableInPolyTime (fun G : Graph => List.range G.vertices.length)
      encGraph (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length (enc := encNat) (encL := encList encNat)).comp
        (encGraph_vertices_polyTime .id'))
  exact ComputableInPolyTime.flatMapWithInput hlen
    (hzip.comp (ComputableInPolyTime.fst encGraph encUnary))

/-- `bfsSpanningTree` is natively polynomial-time computable on `encGraph`. -/
@[fun_prop]
theorem computableInPolyTime_bfsSpanningTree :
    ComputableInPolyTime bfsSpanningTree encGraph (encPair (encList encNat) (encList encNat)) := by
  let encB := encPair (encList encNat) (encList encNat)
  let encA := encPair (encPair encNat encNat) encNat
  have hinit : ComputableInPolyTime (fun _ : Graph => (([0], []) : List ℕ × List ℕ))
      encGraph encB := .const ([0], [])
  have hpoly : PolyBounded (fun G : Graph => (encGraph G).length)
      (fun G => 6 * (encGraph G).length + 32) :=
    ⟨fun n => 6 * n + 32, by fun_prop, fun _ => le_rfl⟩
  have hgrowth : ∀ (G : Graph) (st : List ℕ × List ℕ) (ei : (ℕ × ℕ) × ℕ),
      ei ∈ (List.range G.vertices.length).flatMap (fun _ => G.edges.zipIdx) →
      (encB (bfsEdgeStep st ei)).length ≤ (encB st).length + (6 * (encGraph G).length + 32) := by
    intro G st ei hei
    rcases st with ⟨vis, tree⟩
    rcases ei with ⟨⟨u, v⟩, idx⟩
    simp only [List.mem_flatMap, List.mem_range] at hei
    rcases hei with ⟨_, _, hzi⟩
    have he_mem : (u, v) ∈ G.edges := mem_of_mem_zipIdx hzi
    have hidx_lt : idx < G.edges.length := by
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hzi
      rw [List.getElem_zipIdx] at hget
      have := (Prod.mk.inj hget).2
      rw [List.length_zipIdx] at hj; omega
    have hpair_le : (encPair encNat encNat (u, v)).length ≤
        (encList (encPair encNat encNat) G.edges).length :=
      le_trans
        (List.le_sum_of_mem (List.mem_map.mpr
          ⟨(u, v), he_mem, rfl⟩ : (encPair encNat encNat (u, v)).length ∈ _))
        (sum_length_le_length_encList (enc := encPair encNat encNat) G.edges)
    have hedges_le : (encList (encPair encNat encNat) G.edges).length ≤ (encGraph G).length := by
      change _ ≤ (encPair (encList encNat)
        (encList (encPair encNat encNat)) (G.vertices, G.edges)).length
      rw [length_encPair]; dsimp only; omega
    have hu_le : (encNat u).length ≤ (encGraph G).length := by
      have := length_encPair (enc₁ := encNat) (enc₂ := encNat) (u, v)
      dsimp only at this; omega
    have hv_le : (encNat v).length ≤ (encGraph G).length := by
      have := length_encPair (enc₁ := encNat) (enc₂ := encNat) (u, v)
      dsimp only at this; omega
    have hidx_le : (encNat idx).length ≤ (encGraph G).length + 2 := by
      have hlen_le : G.edges.length ≤ (encList (encPair encNat encNat) G.edges).length :=
        length_le_length_encList _ G.edges
      have hbits : (encNat idx).length ≤ idx := by
        change idx.bits.length ≤ idx
        rw [Nat.size_eq_bits_len]
        exact Nat.size_le.mpr Nat.lt_two_pow_self
      omega
    have hcons : ∀ (w : ℕ) (ws : List ℕ),
        (encList encNat (w :: ws)).length =
          2 * (encNat w).length + 1 + (encList encNat ws).length := by
      intro w ws; simp [length_encList]
    dsimp only [bfsEdgeStep, encB]
    split_ifs
    · rw [length_encPair, length_encPair]; dsimp only
      rw [hcons v vis, hcons idx tree]; omega
    · rw [length_encPair, length_encPair]; dsimp only
      rw [hcons u vis, hcons idx tree]; omega
    · omega
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encBool) (par := fun _ : Graph => false) (step := fun (_ : Bool) => bfsEdgeStep)
    (ComputableInPolyTime.const false) computableInPolyTime_bfsWorklist hinit
    (computableInPolyTime_bfsEdgeStep.comp
      ((ComputableInPolyTime.fst (encPair encBool encB) encA).snd'.prod
        (ComputableInPolyTime.snd (encPair encBool encB) encA)))
    hpoly hgrowth

/-- Incremental-addition induction principle for `bfsSpanningTree G`: any invariant preserved
when adding a fresh vertex `v ∉ vis` via a new edge `idx ∉ tree` connecting `u ∈ vis` to `v`
holds for the final output `bfsSpanningTree G`. -/
theorem bfsSpanningTree_foldl_ind (G : Graph) (P : List ℕ → List ℕ → Prop)
    (hbase : P [0] [])
    (hstep : ∀ vis tree u v idx, P vis tree → (hi : idx < G.edges.length) → idx ∉ tree →
      (G.edges[idx]'hi = (u, v) ∨ G.edges[idx]'hi = (v, u)) →
      u ∈ vis → v ∉ vis → P (v :: vis) (idx :: tree)) :
    P (bfsSpanningTree G).1 (bfsSpanningTree G).2 ∧
    (bfsSpanningTree G).1.Nodup ∧ (bfsSpanningTree G).2.Nodup ∧
    ∀ idx ∈ (bfsSpanningTree G).2, ∃ hi : idx < G.edges.length,
      (G.edges[idx]'hi).1 ∈ (bfsSpanningTree G).1 ∧
      (G.edges[idx]'hi).2 ∈ (bfsSpanningTree G).1 := by
  let Q (st : List ℕ × List ℕ) : Prop :=
    P st.1 st.2 ∧ st.1.Nodup ∧ st.2.Nodup ∧
    ∀ idx ∈ st.2, ∃ hi : idx < G.edges.length,
      (G.edges[idx]'hi).1 ∈ st.1 ∧ (G.edges[idx]'hi).2 ∈ st.1
  have hQ0 : Q ([0], []) := ⟨hbase, by decide, by decide, fun _ h => by simp at h⟩
  have hQstep : ∀ (st : List ℕ × List ℕ) (ei : (ℕ × ℕ) × ℕ),
      Q st → ei ∈ G.edges.zipIdx → Q (bfsEdgeStep st ei) := by
    rintro ⟨vis, tree⟩ ⟨⟨u, v⟩, idx⟩ ⟨hP, hvnd, htnd, hend⟩ hzi
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hzi
    rw [List.length_zipIdx] at hj
    rw [List.getElem_zipIdx] at hget
    obtain ⟨heq_e, hidx_eq⟩ := Prod.mk.inj hget
    simp only [Nat.zero_add] at hidx_eq
    subst hidx_eq
    have hidx_lt : j < G.edges.length := hj
    dsimp only [bfsEdgeStep]
    split_ifs with h1 h2
    · simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at h1
      have hu : u ∈ vis := h1.1
      have hv : v ∉ vis := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at h1; exact Bool.noConfusion h1.2
      have hnot_tree : j ∉ tree := fun hm => by
        obtain ⟨_, _, h2'⟩ := hend j hm
        rw [heq_e] at h2'; exact hv h2'
      refine ⟨hstep vis tree u v j hP hidx_lt hnot_tree (Or.inl heq_e) hu hv,
        List.nodup_cons.mpr ⟨hv, hvnd⟩, List.nodup_cons.mpr ⟨hnot_tree, htnd⟩, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact ⟨hidx_lt, by rw [heq_e]; exact List.mem_cons_of_mem _ hu,
          by rw [heq_e]; exact List.mem_cons_self⟩
      · obtain ⟨hklt, hka, hkb⟩ := hend k hk'
        exact ⟨hklt, List.mem_cons_of_mem _ hka, List.mem_cons_of_mem _ hkb⟩
    · simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at h2
      have hv : v ∈ vis := h2.1
      have hu : u ∉ vis := fun hm => by
        rw [List.contains_iff_mem.mpr hm] at h2; exact Bool.noConfusion h2.2
      have hnot_tree : j ∉ tree := fun hm => by
        obtain ⟨_, h1', _⟩ := hend j hm
        rw [heq_e] at h1'; exact hu h1'
      refine ⟨hstep vis tree v u j hP hidx_lt hnot_tree (Or.inr heq_e) hv hu,
        List.nodup_cons.mpr ⟨hu, hvnd⟩, List.nodup_cons.mpr ⟨hnot_tree, htnd⟩, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact ⟨hidx_lt, by rw [heq_e]; exact List.mem_cons_self,
          by rw [heq_e]; exact List.mem_cons_of_mem _ hv⟩
      · obtain ⟨hklt, hka, hkb⟩ := hend k hk'
        exact ⟨hklt, List.mem_cons_of_mem _ hka, List.mem_cons_of_mem _ hkb⟩
    · exact ⟨hP, hvnd, htnd, hend⟩
  have hfold : ∀ (l : List ((ℕ × ℕ) × ℕ)) (st : List ℕ × List ℕ),
      Q st → (∀ ei ∈ l, ei ∈ G.edges.zipIdx) → Q (l.foldl bfsEdgeStep st) := by
    intro l
    induction l with
    | nil => intro st hst _; exact hst
    | cons ei t ih =>
      intro st hst hl
      exact ih _ (hQstep st ei hst (hl ei List.mem_cons_self))
        (fun x hx => hl x (List.mem_cons_of_mem _ hx))
  exact hfold _ ([0], []) hQ0 (fun ei hei => by
    simp only [List.mem_flatMap, List.mem_range] at hei
    rcases hei with ⟨_, _, hzi⟩; exact hzi)

/-- On any graph where every vertex `v ∈ G.vertices` is reachable from `0`, `bfsSpanningTree G`
visits every vertex `v ∈ G.vertices`. -/
theorem bfsSpanningTree_vis_all (G : Graph)
    (hreach : ∀ v ∈ G.vertices, Relation.ReflTransGen (graphAdj G) 0 v)
    (hend : ∀ e ∈ G.edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) :
    ∀ v ∈ G.vertices, v ∈ (bfsSpanningTree G).1 := by
  have hmono : ∀ (l : List ((ℕ × ℕ) × ℕ)) (st : List ℕ × List ℕ) (x : ℕ),
      x ∈ st.1 → x ∈ (l.foldl bfsEdgeStep st).1 := by
    intro l
    induction l with
    | nil => intro st x hx; exact hx
    | cons ei t ih =>
      intro st x hx
      apply ih
      rcases st with ⟨vis, tree⟩; rcases ei with ⟨⟨u, v⟩, idx⟩
      dsimp only [bfsEdgeStep]; split_ifs <;> simp [hx]
  have hone_pass : ∀ (st : List ℕ × List ℕ) (u v : ℕ),
      u ∈ st.1 → graphAdj G u v → v ∈ (G.edges.zipIdx.foldl bfsEdgeStep st).1 := by
    intro st u v hu huv
    have hex : ∃ ei ∈ G.edges.zipIdx, ei.1 = (u, v) ∨ ei.1 = (v, u) := by
      rcases huv with h | h <;> obtain ⟨i, hi, hget⟩ := List.getElem_of_mem h
      · exact ⟨((u, v), i), by
          have hg : G.edges.zipIdx[i]'(by simp [hi]) = ((u, v), i) := by simp [hget]
          rw [← hg]; exact List.getElem_mem _, Or.inl rfl⟩
      · exact ⟨((v, u), i), by
          have hg : G.edges.zipIdx[i]'(by simp [hi]) = ((v, u), i) := by simp [hget]
          rw [← hg]; exact List.getElem_mem _, Or.inr rfl⟩
    rcases hex with ⟨ei, hei, hpair⟩
    obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hei
    rw [hsplit, List.foldl_append, List.foldl_cons]
    apply hmono suf
    have hu' : u ∈ (pre.foldl bfsEdgeStep st).1 := hmono pre st u hu
    rcases hpre : pre.foldl bfsEdgeStep st with ⟨vis, tree⟩
    rw [hpre] at hu'
    rcases ei with ⟨⟨a, b⟩, idx⟩
    dsimp only [bfsEdgeStep] at hu' ⊢
    rcases hpair with h1 | h2
    · obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj h1
      rw [ha_eq, hb_eq]
      by_cases hv : v ∈ vis
      · split_ifs <;> simp [hv]
      · simp [hu', hv]
    · obtain ⟨ha_eq, hb_eq⟩ := Prod.mk.inj h2
      rw [ha_eq, hb_eq]
      by_cases hv : v ∈ vis
      · split_ifs <;> simp [hv]
      · simp [hu', hv]
  let round (k : ℕ) : List ℕ × List ℕ :=
    ((List.range k).flatMap fun _ => G.edges.zipIdx).foldl bfsEdgeStep ([0], [])
  have hround_succ : ∀ k, round (k + 1) = G.edges.zipIdx.foldl bfsEdgeStep (round k) := by
    intro k
    simp only [round, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.foldl_append]
  have h0_mem : ∀ k, 0 ∈ (round k).1 := by
    intro k
    induction k with
    | zero => simp [round]
    | succ m ih => rw [hround_succ]; exact hmono _ _ 0 ih
  have hround_nd : ∀ k, (round k).1.Nodup ∧ (∀ x ∈ (round k).1, x = 0 ∨ x ∈ G.vertices) := by
    intro k
    have hinv : ∀ (l : List ((ℕ × ℕ) × ℕ)) (st : List ℕ × List ℕ),
        st.1.Nodup → (∀ x ∈ st.1, x = 0 ∨ x ∈ G.vertices) →
        (∀ ei ∈ l, ei.1 ∈ G.edges) →
        (l.foldl bfsEdgeStep st).1.Nodup ∧
          (∀ x ∈ (l.foldl bfsEdgeStep st).1, x = 0 ∨ x ∈ G.vertices) := by
      intro l
      induction l with
      | nil => intro st h1 h2 _; exact ⟨h1, h2⟩
      | cons ei t ih =>
        intro st h1 h2 hl
        apply ih
        · rcases st with ⟨vis, tree⟩; rcases ei with ⟨⟨u, v⟩, idx⟩
          dsimp only [bfsEdgeStep]
          split_ifs with c1 c2
          · simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at c1
            exact List.nodup_cons.mpr ⟨fun hm => by
              rw [List.contains_iff_mem.mpr hm] at c1; exact Bool.noConfusion c1.2, h1⟩
          · simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at c2
            exact List.nodup_cons.mpr ⟨fun hm => by
              rw [List.contains_iff_mem.mpr hm] at c2; exact Bool.noConfusion c2.2, h1⟩
          · exact h1
        · intro x hx
          rcases st with ⟨vis, tree⟩; rcases ei with ⟨⟨u, v⟩, idx⟩
          have he := hend (u, v) (hl _ List.mem_cons_self)
          dsimp only [bfsEdgeStep] at hx
          split_ifs at hx
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inr he.2
            · exact h2 x hx'
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inr he.1
            · exact h2 x hx'
          · exact h2 x hx
        · intro x hx; exact hl x (List.mem_cons_of_mem _ hx)
    exact hinv _ ([0], []) (by decide) (fun x hx => Or.inl (by simpa using hx))
      (fun ei hei => by
        simp only [List.mem_flatMap, List.mem_range] at hei
        rcases hei with ⟨_, _, hzi⟩
        exact mem_of_mem_zipIdx hzi)
  have hgrow : ∀ k, (∃ v ∈ G.vertices, v ∉ (round k).1) →
      (round k).1.length < (round (k + 1)).1.length := by
    intro k ⟨v, hvG, hvnot⟩
    have hstep_out : ∀ w, Relation.ReflTransGen (graphAdj G) 0 w → w ∉ (round k).1 →
        ∃ a b, a ∈ (round k).1 ∧ b ∉ (round k).1 ∧ graphAdj G a b := by
      intro w hw
      induction hw with
      | refl => intro hnot; exact absurd (h0_mem k) hnot
      | @tail a b _ hab ih =>
        intro hbnot
        by_cases ha : a ∈ (round k).1
        · exact ⟨a, b, ha, hbnot, hab⟩
        · exact ih ha
    obtain ⟨a, b, ha, hbnot, hab⟩ := hstep_out v (hreach v hvG) hvnot
    have hb_next : b ∈ (round (k + 1)).1 := by
      rw [hround_succ]; exact hone_pass (round k) a b ha hab
    have hsub : ∀ x ∈ (round k).1, x ∈ (round (k + 1)).1 := fun x hx => by
      rw [hround_succ]; exact hmono _ _ x hx
    have hcard : (round k).1.toFinset ⊂ (round (k + 1)).1.toFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)), fun hEq => ?_⟩
      exact hbnot (List.mem_toFinset.mp (hEq ▸ List.mem_toFinset.mpr hb_next))
    have hlt := Finset.card_lt_card hcard
    rwa [List.toFinset_card_of_nodup (hround_nd k).1,
      List.toFinset_card_of_nodup (hround_nd (k + 1)).1] at hlt
  intro v hvG
  by_contra hnot
  have hmiss : ∀ k ≤ G.vertices.length, ∃ w ∈ G.vertices, w ∉ (round k).1 := by
    intro k hk
    refine ⟨v, hvG, fun hm => hnot ?_⟩
    have hsub : ∀ j, j ≤ G.vertices.length →
        ∀ x ∈ (round j).1, x ∈ (round G.vertices.length).1 := by
      intro j hj
      have hdiff : G.vertices.length = j + (G.vertices.length - j) := by omega
      rw [hdiff]
      generalize G.vertices.length - j = d
      induction d with
      | zero => intro x hx; exact hx
      | succ d ih =>
        intro x hx; rw [← Nat.add_assoc, hround_succ]; exact hmono _ _ x (ih x hx)
    exact hsub k hk v hm
  have hge : ∀ k ≤ G.vertices.length, k + 1 ≤ (round k).1.length := by
    intro k
    induction k with
    | zero => intro _; simp [round]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hgrow m (hmiss m (by omega))
      omega
  have hbound := hge G.vertices.length (le_refl _)
  have h0G : 0 ∈ G.vertices := by
    have h0r := hreach v hvG
    cases h0r using Relation.ReflTransGen.head_induction_on with
    | refl => exact hvG
    | head hab _ =>
      rcases hab with h | h
      · exact (hend _ h).1
      · exact (hend _ h).2
  have hsub2 : (round G.vertices.length).1.toFinset ⊆ G.vertices.toFinset := by
    intro x hx
    rcases (hround_nd G.vertices.length).2 x (List.mem_toFinset.mp hx) with rfl | hxG
    · exact List.mem_toFinset.mpr h0G
    · exact List.mem_toFinset.mpr hxG
  have h1 := Finset.card_le_card hsub2
  rw [List.toFinset_card_of_nodup (hround_nd G.vertices.length).1] at h1
  have h3 : G.vertices.toFinset.card ≤ G.vertices.length := List.toFinset_card_le _
  omega

end Papers.arxiv_2506_21281
