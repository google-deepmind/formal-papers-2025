module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Sara Venturini,
   Francesco Tudisco, Francesco Rinaldi, "An Efficient Network-aware Direct Search Method for
   Influence Maximization", arXiv:2508.12164 (v2), https://arxiv.org/abs/2508.12164. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12164.Formulation
public import Papers.arxiv_2508_12164.GIPModel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# The Network-aware Direct Search (NaDS) Method and Theorem 1

Formalizes Section 4, eq. `\eqref{czetadef}`, Figure 1
(`\label{fig:mesh_comparison}`, `Images/NaDS_example_new.png`), Algorithm 3,
and Theorem 1 of Bergamaschi, Venturini, Tudisco, and Rinaldi (arXiv:2508.12164v2), using
standard Lean axioms.

## Main declarations

* `nadsCandidateSet`, `mem_nadsCandidateSet_iff`, `nadsPoll1_eq_inter`,
  `nadsPoll1_disjUnion_poll2`: candidate set `C(z)` and Phase 1/Phase 2 partition of `N(z, d)`.
* `literalCandidateSet`, `literalCandidateSet_eq_omegaB_of_connected`: literal `\eqref{czetadef}`.
* `fig1Graph`, `fig1Seed`, `fig1Graph_connected`, `fig1_neighborhood_counts`: 15-vertex tree
  (`27` CDS vs. `9` NaDS vs. `105` literal `\eqref{czetadef}`).
* `nadsPickImproving`, `nadsStep`, `nadsTraceFrom`, `nadsTrace`, `nadsOutput`,
  `nads_converges_dLocalMax`, `nads_gip_converges_dLocalMax`: Algorithm 3, Theorem 1, and GIP.
* `nadsLiteralPhase3Run`, `literalAlg3_phase3_fails_dLocalMax`, `nadsExpandedTraceFrom`,
  `nadsExpandedTrace`, `nadsExpandedOutput`, `nads_phase3_converges_dMaxLocalMax`: Phase 3.
* `nads_path3_gip_witness`: joint GIP + NaDS benchmark witness on `path3Graph`.

## Source correspondence & errata

* Source: `main_arxiv.tex` (arXiv:2508.12164v2), lines 284–351.
* Erratum 1 (`\eqref{czetadef}`, line 295): omits `z_j = 1`, collapsing `C(z)` to `\Omega^B`
  (`literalCandidateSet_eq_omegaB_of_connected`); lines 297–301 and Figure 1 clarify `z_j = 1`.
* Erratum 2 (Alg. 3 Phase 3, line 347): increments `d` without re-polling before Step 6
  (`literalAlg3_phase3_fails_dLocalMax`); re-polling restores `d_max`-local convergence.
-/

public section

namespace Papers.arxiv_2508_12164

open Finset

section CandidateSet
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Network-aware candidate set `C(z)` (eq. `\eqref{czetadef}` read with lines 297–301). -/
def nadsCandidateSet (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) (z : Finset V) :
    Finset (Finset V) :=
  (omegaB V B).filter (fun y ↦ ∀ i ∈ y, i ∈ z ∨ ∃ j ∈ z, G.Adj i j)
/-- Unapplied definitional equality for `nadsCandidateSet`. -/
theorem nadsCandidateSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) :
    nadsCandidateSet G B =
      fun z ↦ (omegaB V B).filter (fun y ↦ ∀ i ∈ y, i ∈ z ∨ ∃ j ∈ z, G.Adj i j) := by rfl
/-- Membership characterization for `nadsCandidateSet`. -/
@[simp] theorem mem_nadsCandidateSet_iff {G : SimpleGraph V} [DecidableRel G.Adj] {B : ℕ}
    {z y : Finset V} :
    y ∈ nadsCandidateSet G B z ↔ y ∈ omegaB V B ∧ ∀ i ∈ y, i ∈ z ∨ ∃ j ∈ z, G.Adj i j := by
  rw [nadsCandidateSet_def, Finset.mem_filter]

/-- Every member of `nadsCandidateSet G B z` belongs to `omegaB V B`. -/
theorem nadsCandidateSet_subset_omegaB (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ)
    (z : Finset V) : nadsCandidateSet G B z ⊆ omegaB V B := by
  rw [nadsCandidateSet_def]; exact Finset.filter_subset _ _

/-- Any `z ∈ omegaB V B` belongs to its own candidate set `C(z)`. -/
theorem self_mem_nadsCandidateSet (G : SimpleGraph V) [DecidableRel G.Adj] {B : ℕ} {z : Finset V}
    (hz : z ∈ omegaB V B) : z ∈ nadsCandidateSet G B z :=
  mem_nadsCandidateSet_iff.mpr ⟨hz, fun _ hi ↦ Or.inl hi⟩

/-- Phase 1 of the POLL step is a subset of `l1Neighborhood V B z d`. -/
theorem nadsPoll1_subset_l1Neighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ)
    (z : Finset V) (d : ℕ) :
    l1Neighborhood V B z d ∩ nadsCandidateSet G B z ⊆ l1Neighborhood V B z d :=
  Finset.inter_subset_left

/-- Filtering `l1Neighborhood V B z d` by network adjacency equals Phase 1. -/
theorem nadsPoll1_eq_inter (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) (z : Finset V)
    (d : ℕ) :
    (l1Neighborhood V B z d).filter (fun y ↦ ∀ i ∈ y, i ∈ z ∨ ∃ j ∈ z, G.Adj i j) =
      l1Neighborhood V B z d ∩ nadsCandidateSet G B z := by
  ext y; simp only [mem_filter, mem_inter, mem_l1Neighborhood_iff, mem_nadsCandidateSet_iff]
  tauto

/-- Disjoint partition of `l1Neighborhood V B z d` into Phase 1 and Phase 2. -/
theorem nadsPoll1_disjUnion_poll2 (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) (z : Finset V)
    (d : ℕ) :
    (l1Neighborhood V B z d ∩ nadsCandidateSet G B z).disjUnion
      (l1Neighborhood V B z d \ nadsCandidateSet G B z) (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).2) = l1Neighborhood V B z d := by
  rw [disjUnion_eq_union]; ext y; simp only [mem_union, mem_inter, mem_sdiff]; tauto

/-- Literal eq. `\eqref{czetadef}` (line 295) omitting `j ∈ z`. -/
def literalCandidateSet (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) (z : Finset V) :
    Finset (Finset V) :=
  (omegaB V B).filter (fun y ↦ ∀ i ∈ y, (∃ j : V, G.Adj i j) ∨ i ∈ z)
/-- Unapplied definitional equality for `literalCandidateSet`. -/
theorem literalCandidateSet_def (G : SimpleGraph V) [DecidableRel G.Adj] (B : ℕ) :
    literalCandidateSet G B =
      fun z ↦ (omegaB V B).filter (fun y ↦ ∀ i ∈ y, (∃ j : V, G.Adj i j) ∨ i ∈ z) := by rfl
/-- Membership characterization for `literalCandidateSet`. -/
@[simp] theorem mem_literalCandidateSet_iff {G : SimpleGraph V} [DecidableRel G.Adj] {B : ℕ}
    {z y : Finset V} :
    y ∈ literalCandidateSet G B z ↔ y ∈ omegaB V B ∧ ∀ i ∈ y, (∃ j : V, G.Adj i j) ∨ i ∈ z := by
  rw [literalCandidateSet_def, Finset.mem_filter]

/-- Erratum 1: for connected `G` with `2 ≤ |V|` and any `z`, `literalCandidateSet G B z` equals
`omegaB V B`. -/
theorem literalCandidateSet_eq_omegaB_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (B : ℕ) (z : Finset V) :
    literalCandidateSet G B z = omegaB V B := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  ext y; rw [mem_literalCandidateSet_iff]; refine ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, fun i _ ↦ ?_⟩⟩
  obtain ⟨j, hj⟩ := Finset.card_pos.mp
    (G.card_neighborFinset_eq_degree i ▸ hG.preconnected.degree_pos_of_nontrivial i)
  exact Or.inl ⟨j, (G.mem_neighborFinset i j).mp hj⟩
end CandidateSet

section Figure1
/-- Boolean edge predicate for `fig1Graph`. -/
def fig1EdgeBool (i j : Fin 15) : Bool :=
  let e (a b : Fin 15) : Bool := (i == a && j == b) || (i == b && j == a)
  e 0 1 || e 0 2 || e 0 3 || e 1 4 || e 1 5 || e 2 6 || e 6 7 ||
    e 2 8 || e 8 9 || e 3 10 || e 3 11 || e 11 12 || e 4 13 || e 5 14
private lemma fig1EdgeBool_symm (i j : Fin 15) :
    fig1EdgeBool i j = fig1EdgeBool j i := by revert i j; decide

/-- The 15-vertex tree from Figure 1 (`Images/NaDS_example_new.png`). -/
def fig1Graph : SimpleGraph (Fin 15) where
  Adj i j := fig1EdgeBool i j = true
  symm := ⟨fun _ _ h ↦ by simpa [fig1EdgeBool_symm] using h⟩
  loopless := ⟨fun i h ↦ by revert i; decide⟩
/-- Adjacency characterization for `fig1Graph`. -/
@[simp] theorem fig1Graph_adj_iff (i j : Fin 15) :
    fig1Graph.Adj i j ↔ fig1EdgeBool i j = true := Iff.rfl
/-- Decidable adjacency instance for `fig1Graph`. -/
instance instDecidableRelFig1GraphAdj : DecidableRel fig1Graph.Adj :=
  fun i j ↦ decidable_of_iff (fig1EdgeBool i j = true) (fig1Graph_adj_iff i j).symm

/-- The active blue seed set `{0, 1}` in Figure 1. -/
def fig1Seed : Finset (Fin 15) := {0, 1}
/-- Definitional unfolding of `fig1Seed`. -/
theorem fig1Seed_def : fig1Seed = ({0, 1} : Finset (Fin 15)) := by rfl
/-- Membership characterization for `fig1Seed`. -/
@[simp] theorem mem_fig1Seed_iff {i : Fin 15} : i ∈ fig1Seed ↔ i = 0 ∨ i = 1 := by
  rw [fig1Seed_def, mem_insert, mem_singleton]

/-- `fig1Graph` is connected. -/
theorem fig1Graph_connected : fig1Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h : ∀ a b : Fin 15, fig1EdgeBool a b = true → fig1Graph.Reachable a b :=
    fun _ _ hab ↦ SimpleGraph.Adj.reachable hab
  have r0 : ∀ w : Fin 15, fig1Graph.Reachable 0 w := fun w ↦ by
    have r1 := h 0 1 (by decide); have r2 := h 0 2 (by decide); have r3 := h 0 3 (by decide)
    have r4 := r1.trans (h 1 4 (by decide)); have r5 := r1.trans (h 1 5 (by decide))
    have r6 := r2.trans (h 2 6 (by decide)); have r8 := r2.trans (h 2 8 (by decide))
    have r11 := r3.trans (h 3 11 (by decide))
    fin_cases w <;> first
      | exact .rfl | exact r1 | exact r2 | exact r3 | exact r4 | exact r5 | exact r6
      | exact r6.trans (h 6 7 (by decide)) | exact r8 | exact r8.trans (h 8 9 (by decide))
      | exact r3.trans (h 3 10 (by decide)) | exact r11 | exact r11.trans (h 11 12 (by decide))
      | exact r4.trans (h 4 13 (by decide)) | exact r5.trans (h 5 14 (by decide))
  exact (r0 u).symm.trans (r0 v)

private lemma fig1_adj_seed_iff (i : Fin 15) :
    (i ∈ fig1Seed ∨ ∃ j ∈ fig1Seed, fig1Graph.Adj i j) ↔
      i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 15)) := by rw [fig1Seed_def]; revert i; decide

/-- Figure 1 candidate-set counts: `27` (CDS) vs. `9` (NaDS) vs. `105` (literal `\eqref{czetadef}`
and `omegaB (Fin 15) 2`). -/
theorem fig1_neighborhood_counts :
    (l1Neighborhood (Fin 15) 2 fig1Seed 2).card = 27 ∧
    (l1Neighborhood (Fin 15) 2 fig1Seed 2 ∩ nadsCandidateSet fig1Graph 2 fig1Seed).card = 9 ∧
    (literalCandidateSet fig1Graph 2 fig1Seed).card = 105 ∧ (omegaB (Fin 15) 2).card = 105 := by
  have hzMem : fig1Seed ∈ omegaB (Fin 15) 2 := by rw [mem_omegaB_iff]; decide
  have hNadsEq : l1Neighborhood (Fin 15) 2 fig1Seed 2 ∩ nadsCandidateSet fig1Graph 2 fig1Seed =
      { {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5} } := by
    ext y; simp only [mem_inter, mem_l1Neighborhood_iff, mem_nadsCandidateSet_iff,
      mem_omegaB_iff, fig1_adj_seed_iff]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨⟨hyC, _⟩, _, hsub⟩; by_cases hyz : y = fig1Seed
      · subst hyz; simp [fig1Seed_def]
      · have h2 := two_le_l1Dist_of_ne (mem_omegaB_iff.mpr hyC) hzMem hyz
        obtain ⟨a, ha, b, hb, rfl⟩ :=
          (l1Dist_eq_two_iff_swap hyC (mem_omegaB_iff.mp hzMem)).mp (by omega)
        have hb6 := hsub b (mem_insert_self b _); rw [mem_fig1Seed_iff] at ha hb
        simp only [mem_insert, mem_singleton] at hb6
        rcases ha with rfl | rfl <;> rcases hb6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd (Or.inl rfl) hb | exact absurd (Or.inr rfl) hb | decide
    · simp only [mem_insert, mem_singleton, l1Dist_def, fig1Seed_def] at hy ⊢
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨⟨by decide, by decide⟩, by decide, by decide⟩
  exact ⟨by rw [l1Neighborhood_card_two hzMem]; decide, by rw [hNadsEq]; decide,
    by rw [literalCandidateSet_eq_omegaB_of_connected fig1Graph_connected (by decide) 2 fig1Seed,
      omegaB_card]; decide, by rw [omegaB_card]; decide⟩
end Figure1

section Algorithm3
variable {V : Type*}

private lemma filter_lt_card_lt [Fintype V] {s : Finset V → ℝ} {B : ℕ} {z z' : Finset V}
    (hz' : z' ∈ omegaB V B) (hlt : s z < s z') :
    ((omegaB V B).filter (fun y ↦ @decide (s z' < s y) (Classical.propDecidable _))).card <
      ((omegaB V B).filter (fun y ↦ @decide (s z < s y) (Classical.propDecidable _))).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ by
    simp only [mem_filter, decide_eq_true_eq] at hy ⊢; exact ⟨hy.1, hlt.trans hy.2⟩, fun h ↦ ?_⟩)
  have hm : z' ∈ (omegaB V B).filter
      (fun y ↦ @decide (s z < s y) (Classical.propDecidable _)) :=
    mem_filter.mpr ⟨hz', decide_eq_true hlt⟩
  rw [← h, mem_filter, decide_eq_true_eq] at hm; exact lt_irrefl (s z') hm.2

private lemma isChain_mem_head_or_rel {α : Type*} (R : α → α → Prop)
    (ht : ∀ {a b c}, R a b → R b c → R a c) :
    ∀ {x : α} {xs : List α}, (x :: xs).IsChain R → ∀ p ∈ x :: xs, p = x ∨ R x p
  | _, [], _, _, hp => Or.inl (List.mem_singleton.mp hp)
  | _, _ :: _, h, p, hp => let ⟨hxy, hys⟩ := List.isChain_cons_cons.mp h
    (List.mem_cons.mp hp).elim Or.inl fun hp' ↦
      (isChain_mem_head_or_rel R ht hys p hp').elim (fun e ↦ Or.inr (e ▸ hxy)) fun hr ↦
        Or.inr (ht hxy hr)

private lemma isChain_map_nodup {α β : Type*} (R : α → α → Prop) (f : α → β)
    (htrans : ∀ {a b c}, R a b → R b c → R a c) (hne : ∀ {a b}, R a b → f a ≠ f b) :
    ∀ {l : List α}, l.IsChain R → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | _ :: _ :: _, h => by
      have ⟨hab, htl⟩ := List.isChain_cons_cons.mp h; rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm ↦ ?_, isChain_map_nodup R f htrans hne htl⟩
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
      rcases isChain_mem_head_or_rel R htrans htl p hp with rfl | hr <;>
        exact absurd hpeq.symm (hne (by first | exact hab | exact htrans hab hr))

/-- Trial-point scan in Algorithm 3 (`SEARCH` and `POLL`): returns the first sufficiently
improving point `(1 + ζ) * s z < s y` with `true`, else simply improving `s z < s y` with
`false`, else `none`. -/
noncomputable def nadsPickImproving (s : Finset V → ℝ) (z : Finset V) (ζ : ℝ)
    (pts : List (Finset V)) : Option (Finset V × Bool) :=
  match pts.find? (fun y ↦ @decide ((1 + ζ) * s z < s y) (Classical.propDecidable _)) with
  | some y => some (y, true)
  | none => match pts.find? (fun y ↦ @decide (s z < s y) (Classical.propDecidable _)) with
      | some y => some (y, false)
      | none => none
/-- Unapplied definitional equality for `nadsPickImproving`. -/
theorem nadsPickImproving_def (s : Finset V → ℝ) (z : Finset V) (ζ : ℝ) :
    nadsPickImproving s z ζ = fun pts ↦
      match pts.find? (fun y ↦ @decide ((1 + ζ) * s z < s y) (Classical.propDecidable _)) with
      | some y => some (y, true)
      | none => match pts.find? (fun y ↦ @decide (s z < s y) (Classical.propDecidable _)) with
          | some y => some (y, false)
          | none => none := by rfl
/-- Evaluation of `nadsPickImproving` on the empty list. -/
@[simp] theorem nadsPickImproving_nil (s : Finset V → ℝ) (z : Finset V) (ζ : ℝ) :
    nadsPickImproving s z ζ [] = none := by rw [nadsPickImproving_def]; rfl

/-- Unconditional characterization of `nadsPickImproving s z ζ pts = none`. -/
@[simp] theorem nadsPickImproving_none_iff {s : Finset V → ℝ} {z : Finset V} {ζ : ℝ}
    {pts : List (Finset V)} :
    nadsPickImproving s z ζ pts = none ↔ ∀ y ∈ pts, s y ≤ (1 + ζ) * s z ∧ s y ≤ s z := by
  rw [nadsPickImproving_def]; dsimp only
  rcases h1 : pts.find? (fun y ↦ @decide ((1 + ζ) * s z < s y) (Classical.propDecidable _)) with
    _ | y
  · rcases h2 : pts.find? (fun y ↦ @decide (s z < s y) (Classical.propDecidable _)) with _ | y
    · exact iff_of_true rfl fun y hy ↦
        ⟨by simpa [decide_eq_true_eq, not_lt] using (List.find?_eq_none.mp h1) y hy,
         by simpa [decide_eq_true_eq, not_lt] using (List.find?_eq_none.mp h2) y hy⟩
    · exact iff_of_false (by simp) fun h ↦ not_le_of_gt (by simpa using List.find?_some h2)
        (h y (List.mem_of_find?_eq_some h2)).2
  · exact iff_of_false (by simp) fun h ↦ not_le_of_gt (by simpa using List.find?_some h1)
      (h y (List.mem_of_find?_eq_some h1)).1

/-- Under `0 ≤ ζ`, `0 ≤ s z`, `nadsPickImproving` returns `none` iff no point improves `s z`. -/
theorem nadsPickImproving_none_iff_of_nonneg {s : Finset V → ℝ} {z : Finset V} {ζ : ℝ}
    {pts : List (Finset V)} (hζ : 0 ≤ ζ) (hz : 0 ≤ s z) :
    nadsPickImproving s z ζ pts = none ↔ ∀ y ∈ pts, s y ≤ s z := by
  rw [nadsPickImproving_none_iff]; exact ⟨fun h y hy ↦ (h y hy).2,
    fun h y hy ↦ ⟨(h y hy).trans (le_mul_of_one_le_left hz (by linarith)), h y hy⟩⟩

/-- Specification of `nadsPickImproving` when it returns `some (y, suff)`. -/
theorem nadsPickImproving_spec {s : Finset V → ℝ} {z : Finset V} {ζ : ℝ}
    {pts : List (Finset V)} {y : Finset V} {suff : Bool}
    (h : nadsPickImproving s z ζ pts = some (y, suff)) :
    y ∈ pts ∧
      (if suff then (1 + ζ) * s z < s y else s z < s y ∧ ∀ w ∈ pts, s w ≤ (1 + ζ) * s z) := by
  rw [nadsPickImproving_def] at h; dsimp only at h
  rcases h1 : pts.find? (fun w ↦ @decide ((1 + ζ) * s z < s w) (Classical.propDecidable _)) with
    _ | w <;> rw [h1] at h
  · rcases h2 : pts.find? (fun w ↦ @decide (s z < s w) (Classical.propDecidable _)) with
      _ | w <;> rw [h2] at h
    · simp at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      refine ⟨List.mem_of_find?_eq_some h2, by simpa using List.find?_some h2, fun u hu ↦ ?_⟩
      simpa [decide_eq_true_eq, not_lt] using (List.find?_eq_none.mp h1) u hu
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨List.mem_of_find?_eq_some h1, by simpa using List.find?_some h1⟩

/-- Under `0 ≤ ζ` and `0 ≤ s z`, any point returned by `nadsPickImproving` improves `s z`. -/
theorem nadsPickImproving_lt_of_nonneg {s : Finset V → ℝ} {z : Finset V} {ζ : ℝ}
    {pts : List (Finset V)} {y : Finset V} {suff : Bool}
    (hζ : 0 ≤ ζ) (hz : 0 ≤ s z) (h : nadsPickImproving s z ζ pts = some (y, suff)) :
    s z < s y := by
  obtain ⟨_, hspec⟩ := nadsPickImproving_spec h; cases suff with
  | true => exact (le_mul_of_one_le_left hz (by linarith)).trans_lt hspec | false => exact hspec.1

/-- If `y ∈ P` gives sufficient improvement and every other `w ∈ P` has `s w ≤ s z`, then
`nadsPickImproving` on `P.toList` returns `some (y, true)`. -/
theorem nadsPickImproving_toList_unique {s : Finset V → ℝ} {z : Finset V} {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hz : 0 ≤ s z) {P : Finset (Finset V)} {y : Finset V}
    (hy : y ∈ P) (hgt : (1 + ζ) * s z < s y) (huniq : ∀ w ∈ P, w ≠ y → s w ≤ s z) :
    nadsPickImproving s z ζ P.toList = some (y, true) := by
  cases h : nadsPickImproving s z ζ P.toList with
  | none => exact absurd (nadsPickImproving_none_iff.mp h y (mem_toList.mpr hy)).1 (by linarith)
  | some p =>
    rcases p with ⟨w, suff⟩
    have hwy : w = y := by_contra fun hne ↦ absurd
      (huniq w (mem_toList.mp (nadsPickImproving_spec h).1) hne)
      (not_le_of_gt (nadsPickImproving_lt_of_nonneg hζ hz h))
    rw [← hwy]; cases suff with | true => rfl | false =>
      exact absurd ((nadsPickImproving_spec h).2.2 y (mem_toList.mpr hy)) (by linarith)

section ExplicitStepTrace
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (s : Finset V → ℝ) (B d : ℕ) (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V))

/-- One iteration of Algorithm 3 (`NaDS`): Step 2 (`SEARCH`), Step 3 (`POLL` Phase 1 on
`N(z, d) ∩ C(z)`), and Step 4 (`POLL` Phase 2 on `N(z, d) \ C(z)`). -/
noncomputable def nadsStep (r : ℕ) (z : Finset V) (ζ : ℝ) : Option (Finset V × ℝ) :=
  ((nadsPickImproving s z ζ ((searchPts r z ζ).filter (fun y ↦ decide (y ∈ omegaB V B)))).or
    ((nadsPickImproving s z ζ (l1Neighborhood V B z d ∩ nadsCandidateSet G B z).toList).or
      (nadsPickImproving s z ζ (l1Neighborhood V B z d \ nadsCandidateSet G B z).toList))).map
    fun p ↦ (p.1, if p.2 then ζ else δ * ζ)
/-- Unapplied definitional equality for `nadsStep`. -/
theorem nadsStep_def : nadsStep G s B d δ searchPts = fun r z ζ ↦
    ((nadsPickImproving s z ζ ((searchPts r z ζ).filter (fun y ↦ decide (y ∈ omegaB V B)))).or
      ((nadsPickImproving s z ζ (l1Neighborhood V B z d ∩ nadsCandidateSet G B z).toList).or
        (nadsPickImproving s z ζ (l1Neighborhood V B z d \ nadsCandidateSet G B z).toList))).map
      fun p ↦ (p.1, if p.2 then ζ else δ * ζ) := by rfl
/-- Applied evaluation rule for `nadsStep`. -/
theorem nadsStep_apply (r : ℕ) (z : Finset V) (ζ : ℝ) : nadsStep G s B d δ searchPts r z ζ =
    ((nadsPickImproving s z ζ ((searchPts r z ζ).filter (fun y ↦ decide (y ∈ omegaB V B)))).or
      ((nadsPickImproving s z ζ (l1Neighborhood V B z d ∩ nadsCandidateSet G B z).toList).or
        (nadsPickImproving s z ζ (l1Neighborhood V B z d \ nadsCandidateSet G B z).toList))).map
      fun p ↦ (p.1, if p.2 then ζ else δ * ζ) := by rfl

/-- Full sequence of `(z_k, ζ_k)` iterates produced by Algorithm 3 starting from iteration `r`,
defined by well-founded recursion on `((omegaB V B).filter (fun y ↦ s z < s y)).card`. -/
noncomputable def nadsTraceFrom (r : ℕ) (z : Finset V) (ζ : ℝ) : List (Finset V × ℝ) :=
  match nadsStep G s B d δ searchPts r z ζ with
  | none => [(z, ζ)]
  | some (z', ζ') => if _h : z' ∈ omegaB V B ∧ s z < s z' then
      (z, ζ) :: nadsTraceFrom (r + 1) z' ζ' else [(z, ζ)]
termination_by
  ((omegaB V B).filter (fun y ↦ @decide (s z < s y) (Classical.propDecidable _))).card
decreasing_by exact filter_lt_card_lt _h.1 _h.2
private lemma nadsTraceFrom_eq_cons (r : ℕ) (z : Finset V) (ζ : ℝ) :
    ∃ rest, nadsTraceFrom G s B d δ searchPts r z ζ = (z, ζ) :: rest := by
  rw [nadsTraceFrom]; rcases nadsStep G s B d δ searchPts r z ζ with _ | ⟨_, _⟩ <;>
    [exact ⟨[], rfl⟩; (dsimp only; split_ifs <;> exact ⟨_, rfl⟩)]
/-- `nadsTraceFrom` is always nonempty. -/
theorem nadsTraceFrom_ne_nil (r : ℕ) (z : Finset V) (ζ : ℝ) :
    nadsTraceFrom G s B d δ searchPts r z ζ ≠ [] := by
  obtain ⟨_, h⟩ := nadsTraceFrom_eq_cons G s B d δ searchPts r z ζ; exact h ▸ List.cons_ne_nil _ _

/-- Full trace of `(z_k, ζ_k)` pairs generated by Algorithm 3 from `(z₀, ζ₀)` at `r = 0`. -/
noncomputable def nadsTrace (z₀ : Finset V) (ζ₀ : ℝ) : List (Finset V × ℝ) :=
  nadsTraceFrom G s B d δ searchPts 0 z₀ ζ₀
/-- Unapplied definitional equality for `nadsTrace`. -/
theorem nadsTrace_def :
    nadsTrace G s B d δ searchPts = nadsTraceFrom G s B d δ searchPts 0 := by rfl
/-- Applied evaluation rule for `nadsTrace`. -/
@[simp] theorem nadsTrace_apply (z₀ : Finset V) (ζ₀ : ℝ) :
    nadsTrace G s B d δ searchPts z₀ ζ₀ = nadsTraceFrom G s B d δ searchPts 0 z₀ ζ₀ := by rfl
/-- `nadsTrace` is always nonempty. -/
theorem nadsTrace_ne_nil (z₀ : Finset V) (ζ₀ : ℝ) : nadsTrace G s B d δ searchPts z₀ ζ₀ ≠ [] :=
  nadsTraceFrom_ne_nil G s B d δ searchPts 0 z₀ ζ₀

/-- Final output seed set `z_K` produced by Algorithm 3. -/
noncomputable def nadsOutput (z₀ : Finset V) (ζ₀ : ℝ) : Finset V :=
  ((nadsTrace G s B d δ searchPts z₀ ζ₀).getLast (nadsTrace_ne_nil G s B d δ searchPts z₀ ζ₀)).1
/-- Unapplied definitional equality for `nadsOutput`. -/
theorem nadsOutput_def (z₀ : Finset V) (ζ₀ : ℝ) : nadsOutput G s B d δ searchPts z₀ ζ₀ =
    ((nadsTrace G s B d δ searchPts z₀ ζ₀).getLast
      (nadsTrace_ne_nil G s B d δ searchPts z₀ ζ₀)).1 := by rfl
/-- Applied evaluation rule for `nadsOutput`. -/
@[simp] theorem nadsOutput_apply (z₀ : Finset V) (ζ₀ : ℝ) :
    nadsOutput G s B d δ searchPts z₀ ζ₀ = ((nadsTraceFrom G s B d δ searchPts 0 z₀ ζ₀).getLast
      (nadsTraceFrom_ne_nil G s B d δ searchPts 0 z₀ ζ₀)).1 := by rfl
end ExplicitStepTrace

section ImplicitStep
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {s : Finset V → ℝ} {B d : ℕ} {δ : ℝ} {searchPts : ℕ → Finset V → ℝ → List (Finset V)}

/-- Under `0 ≤ ζ` and `0 ≤ s z`, `nadsStep` returns `none` iff no feasible search point and no
point in `l1Neighborhood V B z d` strictly improves `s z`. -/
theorem nadsStep_none_iff {r : ℕ} {z : Finset V} {ζ : ℝ} (hζ : 0 ≤ ζ) (hz : 0 ≤ s z) :
    nadsStep G s B d δ searchPts r z ζ = none ↔
      (∀ y ∈ searchPts r z ζ, y ∈ omegaB V B → s y ≤ s z) ∧
        ∀ y ∈ l1Neighborhood V B z d, s y ≤ s z := by
  rw [nadsStep_apply]; simp only [Option.map_eq_none_iff, Option.or_eq_none_iff,
    nadsPickImproving_none_iff_of_nonneg hζ hz, List.mem_filter, decide_eq_true_eq, mem_toList]
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨fun y h₁ h₂ ↦ h0 y ⟨h₁, h₂⟩, fun y hy ↦ ?_⟩,
    fun ⟨h0, h12⟩ ↦ ⟨fun y ⟨h₁, h₂⟩ ↦ h0 y h₁ h₂, fun y hy ↦ h12 y
      (nadsPoll1_subset_l1Neighborhood G B z d hy), fun y hy ↦ h12 y (sdiff_subset hy)⟩⟩
  by_cases hyC : y ∈ nadsCandidateSet G B z <;>
    [exact h1 y (mem_inter.mpr ⟨hy, hyC⟩); exact h2 y (mem_sdiff.mpr ⟨hy, hyC⟩)]

/-- Under `0 ≤ ζ`, `z ∈ omegaB V B`, `0 ≤ s z`, `nadsStep = none` gives `IsDLocalMax`. -/
theorem nadsStep_isDLocalMax_of_none {r : ℕ} {z : Finset V} {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hz : z ∈ omegaB V B) (hsz : 0 ≤ s z) (hstep : nadsStep G s B d δ searchPts r z ζ = none) :
    IsDLocalMax s B d z :=
  isDLocalMax_iff.mpr ⟨hz, fun y hy hd ↦
    ((nadsStep_none_iff hζ hsz).mp hstep).2 y (mem_l1Neighborhood_iff.mpr ⟨hy, hd⟩)⟩

/-- Specification of `nadsStep` when it produces a next iterate `(z', ζ')`. -/
theorem nadsStep_spec {r : ℕ} {z : Finset V} {ζ : ℝ} {z' : Finset V} {ζ' : ℝ} (hζ : 0 < ζ)
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : ∀ y ∈ omegaB V B, 0 ≤ s y) (hz : z ∈ omegaB V B)
    (hstep : nadsStep G s B d δ searchPts r z ζ = some (z', ζ')) :
    z' ∈ omegaB V B ∧ s z < s z' ∧ 0 < ζ' ∧ ζ' ≤ ζ := by
  have hsz := hs z hz; rw [nadsStep_apply] at hstep
  rcases Option.map_eq_some_iff.mp hstep with ⟨⟨w, suff⟩, hw, heq⟩
  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
  have hmem : ∀ {o₁ o₂ : Option (Finset V × Bool)},
      o₁.or o₂ = some (w, suff) → o₁ = some (w, suff) ∨ o₂ = some (w, suff) :=
    fun {o₁} _ h ↦ by cases o₁ with | none => exact Or.inr h | some _ => exact Or.inl h
  suffices w ∈ omegaB V B ∧ s z < s w by
    cases suff <;> [exact ⟨this.1, this.2, mul_pos hδ₀ hζ, mul_le_of_le_one_left hζ.le hδ₁⟩;
      exact ⟨this.1, this.2, hζ, le_rfl⟩]
  rcases hmem hw with h0 | h12
  · have hsp := (List.mem_filter.mp (nadsPickImproving_spec h0).1).2
    rw [decide_eq_true_eq] at hsp; exact ⟨hsp, nadsPickImproving_lt_of_nonneg hζ.le hsz h0⟩
  · rcases hmem h12 with h | h <;> refine ⟨l1Neighborhood_subset_omegaB V B z d ?_,
        nadsPickImproving_lt_of_nonneg hζ.le hsz h⟩
    · exact nadsPoll1_subset_l1Neighborhood G B z d (mem_toList.mp (nadsPickImproving_spec h).1)
    · exact sdiff_subset (mem_toList.mp (nadsPickImproving_spec h).1)

/-- Equation lemma for `nadsTraceFrom` when `nadsStep` returns `none`. -/
theorem nadsTraceFrom_step_none {r : ℕ} {z : Finset V} {ζ : ℝ}
    (hstep : nadsStep G s B d δ searchPts r z ζ = none) :
    nadsTraceFrom G s B d δ searchPts r z ζ = [(z, ζ)] := by rw [nadsTraceFrom, hstep]

/-- Equation lemma for `nadsTraceFrom` when `nadsStep` returns `some (z', ζ')`. -/
theorem nadsTraceFrom_step_some {r : ℕ} {z : Finset V} {ζ : ℝ} {z' : Finset V} {ζ' : ℝ}
    (hζ : 0 < ζ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : ∀ y ∈ omegaB V B, 0 ≤ s y)
    (hz : z ∈ omegaB V B) (hstep : nadsStep G s B d δ searchPts r z ζ = some (z', ζ')) :
    nadsTraceFrom G s B d δ searchPts r z ζ =
      (z, ζ) :: nadsTraceFrom G s B d δ searchPts (r + 1) z' ζ' := by
  have hsp := nadsStep_spec hζ hδ₀ hδ₁ hs hz hstep; conv_lhs => rw [nadsTraceFrom, hstep]
  exact dite_eq_left_iff.mpr fun h ↦ absurd ⟨hsp.1, hsp.2.1⟩ h
end ImplicitStep

section ConvergenceProofs
variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (s : Finset V → ℝ) (B d : ℕ) (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V))

private lemma nads_converges_aux (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hs : ∀ y ∈ omegaB V B, 0 ≤ s y) :
    ∀ n r : ℕ, ∀ z : Finset V, ∀ ζ : ℝ,
      ((omegaB V B).filter
        (fun y ↦ @decide (s z < s y) (Classical.propDecidable _))).card = n →
      0 < ζ → z ∈ omegaB V B →
      let tr := nadsTraceFrom G s B d δ searchPts r z ζ
      (∀ p ∈ tr, p.1 ∈ omegaB V B ∧ 0 < p.2 ∧ p.2 ≤ ζ) ∧
        tr.IsChain (fun a b ↦ s a.1 < s b.1) ∧
        IsDLocalMax s B d (tr.getLast (nadsTraceFrom_ne_nil G s B d δ searchPts r z ζ)).1 := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r z ζ hcard hζ hz
    cases hstep : nadsStep G s B d δ searchPts r z ζ with
    | none =>
      have htr := nadsTraceFrom_step_none hstep
      refine ⟨fun p hp ↦ by rw [htr, List.mem_singleton] at hp; rw [hp]; exact ⟨hz, hζ, le_rfl⟩,
        by simp [htr], by simpa [htr] using nadsStep_isDLocalMax_of_none hζ.le hz (hs z hz) hstep⟩
    | some q =>
      rcases q with ⟨z', ζ'⟩; have hsp := nadsStep_spec hζ hδ₀ hδ₁.le hs hz hstep
      obtain ⟨ihM, ihC, ihL⟩ :=
        ih _ (hcard ▸ filter_lt_card_lt hsp.1 hsp.2.1) (r + 1) z' ζ' rfl hsp.2.2.1 hsp.1
      have htr := nadsTraceFrom_step_some hζ hδ₀ hδ₁.le hs hz hstep
      obtain ⟨_, htl⟩ := nadsTraceFrom_eq_cons G s B d δ searchPts (r + 1) z' ζ'
      refine ⟨fun p hp ↦ ?_,
        by rw [htr, htl]; exact List.isChain_cons_cons.mpr ⟨hsp.2.1, htl ▸ ihC⟩,
        by simp only [htr, List.getLast_cons (nadsTraceFrom_ne_nil _ _ _ _ _ _ _ _ _)]; exact ihL⟩
      rcases List.mem_cons.mp (htr ▸ hp) with rfl | hp'
      · exact ⟨hz, hζ, le_rfl⟩
      · obtain ⟨hm, hp0, hpz⟩ := ihM p hp'; exact ⟨hm, hp0, hpz.trans hsp.2.2.2⟩

/-- **Theorem 1** (`\label{sec:NaDS}`, lines 325–327): under `0 < ζ₀`, `0 < δ < 1`, feasible
`z₀ ∈ omegaB V B`, and nonnegative `s` on `omegaB V B`, Algorithm 3 produces a nonempty strictly
improving chain of feasible iterates with no repeated seed sets, of length at most
`(omegaB V B).card = Nat.choose (Fintype.card V) B`, terminating at a `d`-local maximum. -/
theorem nads_converges_dLocalMax (z₀ : Finset V) (ζ₀ : ℝ) (hζ₀ : 0 < ζ₀) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1) (hz₀ : z₀ ∈ omegaB V B) (hs : ∀ y ∈ omegaB V B, 0 ≤ s y) :
    let tr := nadsTrace G s B d δ searchPts z₀ ζ₀
    tr ≠ [] ∧ tr.length ≤ (omegaB V B).card ∧ tr.length ≤ Nat.choose (Fintype.card V) B ∧
    (∀ p ∈ tr, p.1 ∈ omegaB V B ∧ 0 < p.2 ∧ p.2 ≤ ζ₀) ∧
    tr.IsChain (fun a b ↦ s a.1 < s b.1) ∧ (tr.map Prod.fst).Nodup ∧
    IsDLocalMax s B d (nadsOutput G s B d δ searchPts z₀ ζ₀) := by
  dsimp only; obtain ⟨hMem, hChain, hLoc⟩ :=
    nads_converges_aux G s B d δ searchPts hδ₀ hδ₁ hs _ 0 z₀ ζ₀ rfl hζ₀ hz₀
  have hnodup := isChain_map_nodup (fun a b : Finset V × ℝ ↦ s a.1 < s b.1) Prod.fst
    (fun h1 h2 ↦ h1.trans h2) (fun h1 heq ↦ lt_irrefl _ (heq ▸ h1)) hChain
  have hlen : (nadsTrace G s B d δ searchPts z₀ ζ₀).length ≤ (omegaB V B).card := by
    rw [nadsTrace_apply, ← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card fun z hz ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz); exact (hMem p hp).1
  exact ⟨nadsTrace_ne_nil G s B d δ searchPts z₀ ζ₀, hlen,
    by simpa [omegaB_card] using hlen, hMem, hChain, hnodup, hLoc⟩
end ConvergenceProofs

/-- Specialization of Theorem 1 (`nads_converges_dLocalMax`) to `gipSetInfluence`. -/
theorem nads_gip_converges_dLocalMax [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {W : V → V → ℝ} {γ : ℝ} {θl θh l₀ h₀ : V → ℝ} (hW : IsGraphWeight G W)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hθl : ∀ j, 0 ≤ θl j) (hθlh : ∀ j, θl j ≤ θh j)
    (hl₀ : ∀ j, 0 < l₀ j) (hlh₀ : ∀ j, l₀ j ≤ h₀ j) (hconv : ∀ j, θl j * avgEdgeWeight G W < 1)
    (B d : ℕ) (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V)) (z₀ : Finset V)
    (ζ₀ : ℝ) (hζ₀ : 0 < ζ₀) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hz₀ : z₀ ∈ omegaB V B) :
    let l := gipLowerBound (avgEdgeWeight G W) θl l₀
    let h := gipUpperBound (avgEdgeWeight G W) θl θh h₀
    let s := gipSetInfluence W l h γ h₀
    let tr := nadsTrace G s B d δ searchPts z₀ ζ₀
    tr ≠ [] ∧ tr.length ≤ (omegaB V B).card ∧ tr.length ≤ Nat.choose (Fintype.card V) B ∧
    (∀ p ∈ tr, p.1 ∈ omegaB V B ∧ 0 < p.2 ∧ p.2 ≤ ζ₀) ∧
    tr.IsChain (fun a b ↦ s a.1 < s b.1) ∧ (tr.map Prod.fst).Nodup ∧
    IsDLocalMax s B d (nadsOutput G s B d δ searchPts z₀ ζ₀) ∧
    (∀ S : Finset V, ∀ j : V, Summable fun t : ℕ ↦
      (1 - γ) ^ t * gipState W l h (fun i ↦ if i ∈ S then h₀ i else 0) t j) := by
  dsimp only; have hα := avgEdgeWeight_nonneg G (fun i j ↦ hW.nonneg i j)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := nads_converges_dLocalMax G _ B d δ searchPts z₀ ζ₀ hζ₀
    hδ₀ hδ₁ hz₀ fun y _ ↦ gipSetInfluence_nonneg W _ _ h₀ hγ₁
      (fun j ↦ (hl₀ j).le.trans (hlh₀ j))
      (fun j _ _ ↦ gipLowerBound_nonneg hα (hθl j) (hl₀ j).le _)
      (fun j _ _ ↦ gipUpperBound_nonneg hα (hθl j) ((hθl j).trans (hθlh j))
        ((hl₀ j).le.trans (hlh₀ j)) _) y
  exact ⟨h1, h2, h3, h4, h5, h6, h7,
    fun S j ↦ summable_gipState_geom W _ hγ₀ hγ₁ hα hθl hθlh hl₀ hlh₀ hconv j⟩
end Algorithm3

section Phase3Analysis
/-- Connected 4-node path graph `0 — 1 — 2 — 3` on `Fin 4`. -/
def path4Graph : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
    (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun a b h ↦ by revert a b h; decide⟩
  loopless := ⟨fun a h ↦ by revert a h; decide⟩

/-- Adjacency characterization for `path4Graph`. -/
@[simp] theorem path4Graph_adj_iff (i j : Fin 4) :
    path4Graph.Adj i j ↔ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
      (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := Iff.rfl
/-- Decidable adjacency instance for `path4Graph`. -/
instance instDecidableRelPath4GraphAdj : DecidableRel path4Graph.Adj :=
  fun i j ↦ decidable_of_iff _ (path4Graph_adj_iff i j).symm

/-- `path4Graph` is connected. -/
theorem path4Graph_connected : path4Graph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have r0 : ∀ w : Fin 4, path4Graph.Reachable 0 w := fun w ↦ by
    have r1 := SimpleGraph.Adj.reachable (by decide : path4Graph.Adj 0 1)
    have r2 := r1.trans (SimpleGraph.Adj.reachable (by decide : path4Graph.Adj 1 2))
    fin_cases w <;> [exact .rfl; exact r1; exact r2;
      exact r2.trans (SimpleGraph.Adj.reachable (by decide : path4Graph.Adj 2 3))]
  exact (r0 u).symm.trans (r0 v)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Literal execution of Algorithm 3 including Step 5 (`POLL` Phase 3, line 347): when Phase 1
and Phase 2 fail and `d < dMax`, increments `d` without re-polling and returns `(z, d')`. -/
noncomputable def nadsLiteralPhase3Run (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V → ℝ)
    (B d dMax : ℕ) (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V)) (r : ℕ)
    (z : Finset V) (ζ : ℝ) : Finset V × ℕ :=
  match nadsStep G s B d δ searchPts r z ζ with
  | some (z', ζ') => if _h : z' ∈ omegaB V B ∧ s z < s z' then
      nadsLiteralPhase3Run G s B d dMax δ searchPts (r + 1) z' ζ'
      else (z, if d < dMax then min dMax (d + 2) else d)
  | none => (z, if d < dMax then min dMax (d + 2) else d)
termination_by
  ((omegaB V B).filter (fun y ↦ @decide (s z < s y) (Classical.propDecidable _))).card
decreasing_by exact filter_lt_card_lt _h.1 _h.2
/-- Equation lemma for `nadsLiteralPhase3Run` when `nadsStep` returns `none`. -/
theorem nadsLiteralPhase3Run_step_none {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V → ℝ}
    {B d dMax : ℕ} {δ : ℝ} {searchPts : ℕ → Finset V → ℝ → List (Finset V)} {r : ℕ}
    {z : Finset V} {ζ : ℝ} (hstep : nadsStep G s B d δ searchPts r z ζ = none) :
    nadsLiteralPhase3Run G s B d dMax δ searchPts r z ζ =
      (z, if d < dMax then min dMax (d + 2) else d) := by rw [nadsLiteralPhase3Run, hstep]

section ExpandedExplicit
variable (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V → ℝ) (B dMax : ℕ) (δ : ℝ)
  (searchPts : ℕ → Finset V → ℝ → List (Finset V))

/-- Repaired Algorithm 3 with Phase 3 re-polling: when Phase 1 and Phase 2 fail and `d < dMax`,
increment `d` to `min dMax (d + 2)` and re-poll. -/
noncomputable def nadsExpandedTraceFrom (r : ℕ) (z : Finset V) (ζ : ℝ) (d : ℕ) :
    List (Finset V × ℝ × ℕ) :=
  match nadsStep G s B d δ searchPts r z ζ with
  | some (z', ζ') => if _h : z' ∈ omegaB V B ∧ s z < s z' then
      (z, ζ, d) :: nadsExpandedTraceFrom (r + 1) z' ζ' d else [(z, ζ, d)]
  | none => if _hd : d < dMax then
      (z, ζ, d) :: nadsExpandedTraceFrom r z ζ (min dMax (d + 2)) else [(z, ζ, d)]
termination_by
  (((omegaB V B).filter (fun y ↦ @decide (s z < s y) (Classical.propDecidable _))).card, dMax - d)
decreasing_by
  · exact Prod.Lex.left _ _ (filter_lt_card_lt _h.1 _h.2)
  · exact Prod.Lex.right _ (by omega)
private lemma nadsExpandedTraceFrom_eq_cons (r : ℕ) (z : Finset V) (ζ : ℝ) (d : ℕ) :
    ∃ rest, nadsExpandedTraceFrom G s B dMax δ searchPts r z ζ d = (z, ζ, d) :: rest := by
  rw [nadsExpandedTraceFrom]; rcases nadsStep G s B d δ searchPts r z ζ with _ | ⟨_, _⟩ <;>
    (dsimp only; split_ifs <;> exact ⟨_, rfl⟩)
/-- `nadsExpandedTraceFrom` is always nonempty. -/
theorem nadsExpandedTraceFrom_ne_nil (r : ℕ) (z : Finset V) (ζ : ℝ) (d : ℕ) :
    nadsExpandedTraceFrom G s B dMax δ searchPts r z ζ d ≠ [] := by
  obtain ⟨_, h⟩ := nadsExpandedTraceFrom_eq_cons G s B dMax δ searchPts r z ζ d
  exact h ▸ List.cons_ne_nil _ _

/-- Full trace of `(z, ζ, d)` triples for Algorithm 3 with repaired Phase 3 re-polling. -/
noncomputable def nadsExpandedTrace (z₀ : Finset V) (ζ₀ : ℝ) (d₀ : ℕ) :
    List (Finset V × ℝ × ℕ) :=
  nadsExpandedTraceFrom G s B dMax δ searchPts 0 z₀ ζ₀ d₀
/-- Unapplied definitional equality for `nadsExpandedTrace`. -/
theorem nadsExpandedTrace_def : nadsExpandedTrace G s B dMax δ searchPts =
    nadsExpandedTraceFrom G s B dMax δ searchPts 0 := by rfl
/-- Applied evaluation rule for `nadsExpandedTrace`. -/
@[simp] theorem nadsExpandedTrace_apply (z₀ : Finset V) (ζ₀ : ℝ) (d₀ : ℕ) :
    nadsExpandedTrace G s B dMax δ searchPts z₀ ζ₀ d₀ =
      nadsExpandedTraceFrom G s B dMax δ searchPts 0 z₀ ζ₀ d₀ := by rfl
/-- `nadsExpandedTrace` is always nonempty. -/
theorem nadsExpandedTrace_ne_nil (z₀ : Finset V) (ζ₀ : ℝ) (d₀ : ℕ) :
    nadsExpandedTrace G s B dMax δ searchPts z₀ ζ₀ d₀ ≠ [] :=
  nadsExpandedTraceFrom_ne_nil G s B dMax δ searchPts 0 z₀ ζ₀ d₀

/-- Final seed set output by Algorithm 3 with repaired Phase 3 re-polling. -/
noncomputable def nadsExpandedOutput (z₀ : Finset V) (ζ₀ : ℝ) (d₀ : ℕ) : Finset V :=
  ((nadsExpandedTrace G s B dMax δ searchPts z₀ ζ₀ d₀).getLast
    (nadsExpandedTrace_ne_nil G s B dMax δ searchPts z₀ ζ₀ d₀)).1
/-- Unapplied definitional equality for `nadsExpandedOutput`. -/
theorem nadsExpandedOutput_def (z₀ : Finset V) (ζ₀ : ℝ) (d₀ : ℕ) :
    nadsExpandedOutput G s B dMax δ searchPts z₀ ζ₀ d₀ =
      ((nadsExpandedTrace G s B dMax δ searchPts z₀ ζ₀ d₀).getLast
        (nadsExpandedTrace_ne_nil G s B dMax δ searchPts z₀ ζ₀ d₀)).1 := by rfl
/-- Applied evaluation rule for `nadsExpandedOutput`. -/
@[simp] theorem nadsExpandedOutput_apply (z₀ : Finset V) (ζ₀ : ℝ) (d₀ : ℕ) :
    nadsExpandedOutput G s B dMax δ searchPts z₀ ζ₀ d₀ =
      ((nadsExpandedTraceFrom G s B dMax δ searchPts 0 z₀ ζ₀ d₀).getLast
        (nadsExpandedTraceFrom_ne_nil G s B dMax δ searchPts 0 z₀ ζ₀ d₀)).1 := by rfl
end ExpandedExplicit

section ImplicitExpanded
variable {G : SimpleGraph V} [DecidableRel G.Adj] {s : Finset V → ℝ} {B dMax : ℕ} {δ : ℝ}
  {searchPts : ℕ → Finset V → ℝ → List (Finset V)}

/-- Equation lemma for `nadsExpandedTraceFrom` when `nadsStep` succeeds. -/
theorem nadsExpandedTraceFrom_step_some {r : ℕ} {z : Finset V} {ζ : ℝ} {d : ℕ} {z' : Finset V}
    {ζ' : ℝ} (hζ : 0 < ζ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : ∀ y ∈ omegaB V B, 0 ≤ s y)
    (hz : z ∈ omegaB V B) (hstep : nadsStep G s B d δ searchPts r z ζ = some (z', ζ')) :
    nadsExpandedTraceFrom G s B dMax δ searchPts r z ζ d =
      (z, ζ, d) :: nadsExpandedTraceFrom G s B dMax δ searchPts (r + 1) z' ζ' d := by
  have hsp := nadsStep_spec hζ hδ₀ hδ₁ hs hz hstep; conv_lhs => rw [nadsExpandedTraceFrom, hstep]
  exact dite_eq_left_iff.mpr fun h ↦ absurd ⟨hsp.1, hsp.2.1⟩ h
/-- Equation lemma for `nadsExpandedTraceFrom` when `nadsStep` returns `none` and `d < dMax`. -/
theorem nadsExpandedTraceFrom_step_expand {r : ℕ} {z : Finset V} {ζ : ℝ} {d : ℕ}
    (hstep : nadsStep G s B d δ searchPts r z ζ = none) (hd : d < dMax) :
    nadsExpandedTraceFrom G s B dMax δ searchPts r z ζ d =
      (z, ζ, d) :: nadsExpandedTraceFrom G s B dMax δ searchPts r z ζ (min dMax (d + 2)) := by
  conv_lhs => rw [nadsExpandedTraceFrom, hstep]; exact dite_eq_left_iff.mpr fun h ↦ absurd hd h
/-- Equation lemma for `nadsExpandedTraceFrom` when `nadsStep` returns `none` and `dMax ≤ d`. -/
theorem nadsExpandedTraceFrom_step_done {r : ℕ} {z : Finset V} {ζ : ℝ} {d : ℕ}
    (hstep : nadsStep G s B d δ searchPts r z ζ = none) (hd : dMax ≤ d) :
    nadsExpandedTraceFrom G s B dMax δ searchPts r z ζ d = [(z, ζ, d)] := by
  conv_lhs => rw [nadsExpandedTraceFrom, hstep]
  exact dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hd)
end ImplicitExpanded

section Phase3Convergence
variable (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V → ℝ) (B dMax : ℕ) (δ : ℝ)
  (searchPts : ℕ → Finset V → ℝ → List (Finset V))

private lemma nads_phase3_aux (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hs : ∀ y ∈ omegaB V B, 0 ≤ s y) :
    ∀ p : ℕ × ℕ, ∀ r : ℕ, ∀ z : Finset V, ∀ ζ : ℝ, ∀ d : ℕ,
      (((omegaB V B).filter
        (fun y ↦ @decide (s z < s y) (Classical.propDecidable _))).card, dMax - d) = p →
      0 < ζ → z ∈ omegaB V B →
      let tr := nadsExpandedTraceFrom G s B dMax δ searchPts r z ζ d
      (∀ t ∈ tr, t.1 ∈ omegaB V B ∧ 0 < t.2.1 ∧ t.2.1 ≤ ζ ∧ t.2.2 ≤ max d dMax) ∧
        tr.IsChain (fun a b ↦ s a.1 < s b.1 ∨ (a.1 = b.1 ∧ a.2.2 < b.2.2)) ∧
        IsDLocalMax s B dMax
          (tr.getLast (nadsExpandedTraceFrom_ne_nil G s B dMax δ searchPts r z ζ d)).1 := by
  intro p; induction p using WellFounded.induction (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf with
  | _ p ih =>
    intro r z ζ d hp hζ hz
    cases hstep : nadsStep G s B d δ searchPts r z ζ with
    | none =>
      by_cases hd : d < dMax
      · obtain ⟨ihM, ihC, ihL⟩ := ih _ (hp ▸ Prod.Lex.right _
          (by omega : dMax - min dMax (d + 2) < dMax - d)) r z ζ (min dMax (d + 2)) rfl hζ hz
        have htr := nadsExpandedTraceFrom_step_expand hstep hd
        obtain ⟨_, htl⟩ :=
          nadsExpandedTraceFrom_eq_cons G s B dMax δ searchPts r z ζ (min dMax (d + 2))
        refine ⟨fun t ht ↦ ?_,
          by rw [htr, htl]; exact List.isChain_cons_cons.mpr ⟨Or.inr ⟨rfl, by dsimp; omega⟩,
            htl ▸ ihC⟩,
          by simp only [htr, List.getLast_cons (nadsExpandedTraceFrom_ne_nil _ _ _ _ _ _ _ _ _ _)]
             exact ihL⟩
        rcases List.mem_cons.mp (htr ▸ ht) with rfl | ht'
        · exact ⟨hz, hζ, le_rfl, le_max_left d dMax⟩
        · obtain ⟨h1, h2, h3, h4⟩ := ihM t ht'; exact ⟨h1, h2, h3, h4.trans (by omega)⟩
      · have hdle := not_lt.mp hd; have htr := nadsExpandedTraceFrom_step_done hstep hdle
        refine ⟨fun t ht ↦ by rw [htr, List.mem_singleton] at ht; rw [ht]; exact ⟨hz, hζ, le_rfl,
            le_max_left d dMax⟩, by simp [htr], by
          simpa [htr] using isDLocalMax_mono_radius hdle
            (nadsStep_isDLocalMax_of_none hζ.le hz (hs z hz) hstep)⟩
    | some q =>
      rcases q with ⟨z', ζ'⟩; have hsp := nadsStep_spec hζ hδ₀ hδ₁.le hs hz hstep
      obtain ⟨ihM, ihC, ihL⟩ := ih _ (hp ▸ Prod.Lex.left _ _
          (filter_lt_card_lt hsp.1 hsp.2.1)) (r + 1) z' ζ' d rfl hsp.2.2.1 hsp.1
      have htr := nadsExpandedTraceFrom_step_some (dMax := dMax) hζ hδ₀ hδ₁.le hs hz hstep
      obtain ⟨_, htl⟩ := nadsExpandedTraceFrom_eq_cons G s B dMax δ searchPts (r + 1) z' ζ' d
      refine ⟨fun t ht ↦ ?_,
        by rw [htr, htl]; exact List.isChain_cons_cons.mpr ⟨Or.inl hsp.2.1, htl ▸ ihC⟩,
        by simp only [htr, List.getLast_cons (nadsExpandedTraceFrom_ne_nil _ _ _ _ _ _ _ _ _ _)]
           exact ihL⟩
      rcases List.mem_cons.mp (htr ▸ ht) with rfl | ht'
      · exact ⟨hz, hζ, le_rfl, le_max_left d dMax⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ihM t ht'; exact ⟨h1, h2, h3.trans hsp.2.2.2, h4⟩

/-- Repaired Algorithm 3 with Phase 3 re-polling terminates in finitely many steps at a
`dMax`-local maximum. -/
theorem nads_phase3_converges_dMaxLocalMax (z₀ : Finset V) (ζ₀ : ℝ) (d₀ : ℕ) (hζ₀ : 0 < ζ₀)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hz₀ : z₀ ∈ omegaB V B) (hs : ∀ y ∈ omegaB V B, 0 ≤ s y) :
    let tr := nadsExpandedTrace G s B dMax δ searchPts z₀ ζ₀ d₀
    tr ≠ [] ∧ tr.length ≤ (omegaB V B).card * (max d₀ dMax + 1) ∧
    (∀ t ∈ tr, t.1 ∈ omegaB V B ∧ 0 < t.2.1 ∧ t.2.1 ≤ ζ₀ ∧ t.2.2 ≤ max d₀ dMax) ∧
    IsDLocalMax s B dMax (nadsExpandedOutput G s B dMax δ searchPts z₀ ζ₀ d₀) := by
  dsimp only; obtain ⟨hMem, hChain, hLoc⟩ :=
    nads_phase3_aux G s B dMax δ searchPts hδ₀ hδ₁ hs _ 0 z₀ ζ₀ d₀ rfl hζ₀ hz₀
  have hnodup := isChain_map_nodup _ (fun p : Finset V × ℝ × ℕ ↦ (p.1, p.2.2))
    (by rintro _ _ _ (h1 | ⟨e1, d1⟩) (h2 | ⟨e2, d2⟩) <;> [exact Or.inl (h1.trans h2);
        exact Or.inl (e2 ▸ h1); exact Or.inl (e1 ▸ h2); exact Or.inr ⟨e1.trans e2, d1.trans d2⟩])
    (by rintro _ _ (hlt | ⟨_, hdt⟩) heq <;>
        [exact lt_irrefl _ (congrArg Prod.fst heq ▸ hlt);
         exact lt_irrefl _ (congrArg Prod.snd heq ▸ hdt)]) hChain
  have hlen : (nadsExpandedTrace G s B dMax δ searchPts z₀ ζ₀ d₀).length ≤
      (omegaB V B).card * (max d₀ dMax + 1) := by
    rw [nadsExpandedTrace_apply, ← List.length_map (fun p : Finset V × ℝ × ℕ ↦ (p.1, p.2.2)),
      ← List.toFinset_card_of_nodup hnodup]
    simpa [Finset.card_product, Finset.card_range] using Finset.card_le_card
      (t := (omegaB V B) ×ˢ Finset.range (max d₀ dMax + 1)) fun q hq ↦ by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
        exact mem_product.mpr ⟨(hMem t ht).1, mem_range.mpr (Nat.lt_succ_of_le (hMem t ht).2.2.2)⟩
  exact ⟨nadsExpandedTrace_ne_nil G s B dMax δ searchPts z₀ ζ₀ d₀, hlen, hMem, hLoc⟩
end Phase3Convergence

/-- Erratum 2 witness: on `path4Graph` (`Fin 4`, `B = 2`, `d_init = 2`, `d_max = 4`), literal
Phase 3 returns `({0, 1}, 4)` with `¬ IsDLocalMax s 2 4 {0, 1}`, whereas repaired Phase 3
re-polling (`nadsExpandedOutput`) finds `{2, 3}` with `IsDLocalMax s 2 4 {2, 3}`. -/
theorem literalAlg3_phase3_fails_dLocalMax :
    let s : Finset (Fin 4) → ℝ := fun y ↦
      3 * ((if (0 : Fin 4) ∈ y then (1 : ℝ) else 0) * (if (1 : Fin 4) ∈ y then 1 else 0)) +
      4 * ((if (2 : Fin 4) ∈ y then (1 : ℝ) else 0) * (if (3 : Fin 4) ∈ y then 1 else 0))
    let z₀ : Finset (Fin 4) := {0, 1}; let ζ₀ : ℝ := 1 / 4; let δ : ℝ := 1 / 2
    let searchPts : ℕ → Finset (Fin 4) → ℝ → List (Finset (Fin 4)) := fun _ _ _ ↦ []
    path4Graph.Connected ∧ (0 < ζ₀ ∧ ζ₀ < 1) ∧ (0 < δ ∧ δ < 1) ∧
    z₀ ∈ omegaB (Fin 4) 2 ∧ (∀ y ∈ omegaB (Fin 4) 2, 0 ≤ s y) ∧
    nadsLiteralPhase3Run path4Graph s 2 2 4 δ searchPts 0 z₀ ζ₀ = ({0, 1}, 4) ∧
    ¬ IsDLocalMax s 2 4 {0, 1} ∧
    nadsExpandedOutput path4Graph s 2 4 δ searchPts z₀ ζ₀ 2 = {2, 3} ∧
    IsDLocalMax s 2 4 {2, 3} := by
  intro s z₀ ζ₀ δ searchPts
  have hz₀ : z₀ ∈ omegaB (Fin 4) 2 := by rw [mem_omegaB_iff]; decide
  have hs_nn : ∀ y ∈ omegaB (Fin 4) 2, 0 ≤ s y := fun y _ ↦ by dsimp [s]; split_ifs <;> norm_num
  have hs01 : s {0, 1} = 3 := by dsimp [s]; norm_num
  have hs23 : s {2, 3} = 4 := by dsimp [s]; norm_num
  have hs_le : ∀ y ∈ omegaB (Fin 4) 2, y ≠ {2, 3} → s y ≤ s z₀ := fun y hy h23 ↦ by
    have hySub := (show omegaB (Fin 4) 2 = { {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3} }
      from by rw [omegaB_def]; decide) ▸ hy
    rw [hs01]; rcases (by simpa using hySub : y = {0, 1} ∨ y = {0, 2} ∨ y = {0, 3} ∨
      y = {1, 2} ∨ y = {1, 3} ∨ y = {2, 3}) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h23 | (dsimp [s]; norm_num)
  have hstep2 : nadsStep path4Graph s 2 2 δ searchPts 0 z₀ ζ₀ = none :=
    (nadsStep_none_iff (by norm_num [ζ₀]) (by rw [hs01]; norm_num)).mpr
      ⟨fun _ hy ↦ absurd hy List.not_mem_nil, fun y hy ↦ hs_le y
        (l1Neighborhood_subset_omegaB (Fin 4) 2 z₀ 2 hy) fun h ↦
          (by rw [mem_l1Neighborhood_iff, mem_omegaB_iff, l1Dist_def]; decide :
            ({2, 3} : Finset (Fin 4)) ∉ l1Neighborhood (Fin 4) 2 z₀ 2) (h ▸ hy)⟩
  have hNotMax : ¬ IsDLocalMax s 2 4 {0, 1} := fun hm ↦ by
    have hle := (isDLocalMax_iff.mp hm).2 {2, 3} (by rw [mem_omegaB_iff]; decide)
      (by rw [l1Dist_def]; decide); rw [hs23, hs01] at hle; norm_num at hle
  have hstep4 : nadsStep path4Graph s 2 4 δ searchPts 0 z₀ ζ₀ = some ({2, 3}, ζ₀) := by
    have hp1 : nadsPickImproving s z₀ ζ₀ (l1Neighborhood (Fin 4) 2 z₀ 4 ∩
        nadsCandidateSet path4Graph 2 z₀).toList = none :=
      (nadsPickImproving_none_iff_of_nonneg (by norm_num [ζ₀]) (by rw [hs01]; norm_num)).mpr
        fun y hy ↦ let ⟨hyN, hyC⟩ := mem_inter.mp (mem_toList.mp hy)
        hs_le y (l1Neighborhood_subset_omegaB (Fin 4) 2 z₀ 4 hyN) fun h ↦
          (by rw [mem_nadsCandidateSet_iff, mem_omegaB_iff]; decide :
            ({2, 3} : Finset (Fin 4)) ∉ nadsCandidateSet path4Graph 2 z₀) (h ▸ hyC)
    rw [nadsStep_apply, show searchPts 0 z₀ ζ₀ = [] from rfl, List.filter_nil,
      nadsPickImproving_nil, hp1, nadsPickImproving_toList_unique (by norm_num [ζ₀])
        (by rw [hs01]; norm_num) (by rw [mem_sdiff, mem_l1Neighborhood_iff,
          mem_nadsCandidateSet_iff, mem_omegaB_iff, l1Dist_def]; decide)
        (by rw [hs01, hs23]; norm_num [ζ₀]) fun w hw hne ↦
          hs_le w (l1Neighborhood_subset_omegaB (Fin 4) 2 z₀ 4 (sdiff_subset hw)) hne]; rfl
  have hstepDone : nadsStep path4Graph s 2 4 δ searchPts 1 {2, 3} ζ₀ = none :=
    (nadsStep_none_iff (by norm_num [ζ₀]) (by rw [hs23]; norm_num)).mpr
      ⟨fun _ hy ↦ absurd hy List.not_mem_nil, fun y hy ↦ by
        by_cases h23 : y = {2, 3} <;> [rw [h23]; exact (hs_le y (l1Neighborhood_subset_omegaB
          (Fin 4) 2 {2, 3} 4 hy) h23).trans (by rw [hs01, hs23]; norm_num)]⟩
  have hTrace : nadsExpandedTraceFrom path4Graph s 2 4 δ searchPts 0 z₀ ζ₀ 2 =
      [(z₀, ζ₀, 2), (z₀, ζ₀, 4), ({2, 3}, ζ₀, 4)] := by
    rw [nadsExpandedTraceFrom_step_expand hstep2 (by decide), show min 4 (2 + 2) = 4 from rfl,
      nadsExpandedTraceFrom_step_some (dMax := 4) (by norm_num [ζ₀]) (by norm_num [δ])
        (by norm_num [δ]) hs_nn hz₀ hstep4, nadsExpandedTraceFrom_step_done hstepDone le_rfl]
  exact ⟨path4Graph_connected, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hz₀, hs_nn, by rw [nadsLiteralPhase3Run_step_none hstep2]; decide, hNotMax,
    by simp only [nadsExpandedOutput_apply, hTrace]; rfl,
    nadsStep_isDLocalMax_of_none (by norm_num [ζ₀]) (by rw [mem_omegaB_iff]; decide)
      (by rw [hs23]; norm_num) hstepDone⟩
end Phase3Analysis

section BenchmarkWitness
private lemma path3_adj_sum_const (c : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) :
    (∑ i : Fin 3, (if path3Graph.Adj i j then c else 0) * x i) =
      if j = 0 then c * x 1 else if j = 1 then c * x 0 + c * x 2 else c * x 1 := by
  rw [Fin.sum_univ_three]; fin_cases j <;> simp [path3Graph_adj_iff]
private lemma path3_state_zero_ge' {W : Fin 3 → Fin 3 → ℝ} {l h : Fin 3 → ℕ → ℝ} {x₀ : Fin 3 → ℝ}
    (hh : ∀ j t, 1 ≤ t → 0 ≤ h j t) {k : ℕ} (hk : gipState W l h x₀ k = 0) :
    ∀ t, k ≤ t → gipState W l h x₀ t = 0 := fun t ht ↦ by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with | zero => simpa using hk | succ n ih =>
    ext j; rw [Nat.succ_add, gipState_succ_apply, ih (by omega)]
    simp [gipClip_zero (hh j (n + k + 1) (by omega))]
private lemma path3_nodeInfluence_eq_sum' {W : Fin 3 → Fin 3 → ℝ} {l h : Fin 3 → ℕ → ℝ} {γ : ℝ}
    {x₀ : Fin 3 → ℝ} {k : ℕ} (hk : ∀ t, k ≤ t → gipState W l h x₀ t = 0) (j : Fin 3) :
    gipNodeInfluence W l h γ x₀ j = ∑ t ∈ range k, (1 - γ) ^ t * gipState W l h x₀ t j := by
  rw [gipNodeInfluence_apply]; exact tsum_eq_sum fun t ht ↦ by
    rw [hk t (not_lt.mp (mem_range.not.mp ht)), Pi.zero_apply, mul_zero]

/-- Joint GIP + NaDS benchmark witness on `path3Graph` (`Fin 3`, `B = 1`, `d = 2`): starting
from `z₀ = {0}`, Algorithm 3 strictly improves in Phase 1 to `{1}` and terminates at `{1}`
(`IsDLocalMax`). -/
theorem nads_path3_gip_witness :
    let W : Fin 3 → Fin 3 → ℝ := fun i j ↦ if path3Graph.Adj i j then (1 / 4 : ℝ) else 0
    let l₀ : Fin 3 → ℝ := ![1, 2, 1]; let h₀ : Fin 3 → ℝ := ![1, 2, 1]
    let θl : Fin 3 → ℝ := fun _ ↦ 2; let θh : Fin 3 → ℝ := fun _ ↦ 2; let γ : ℝ := 1 / 2
    let l := gipLowerBound (avgEdgeWeight path3Graph W) θl l₀
    let h := gipUpperBound (avgEdgeWeight path3Graph W) θl θh h₀
    let s := gipSetInfluence W l h γ h₀
    let z₀ : Finset (Fin 3) := {0}; let ζ₀ : ℝ := 1 / 2; let δ : ℝ := 1 / 2
    let searchPts : ℕ → Finset (Fin 3) → ℝ → List (Finset (Fin 3)) := fun _ _ _ ↦ []
    IsGraphWeight path3Graph W ∧ path3Graph.Connected ∧
    (∀ j, 0 < l₀ j ∧ l₀ j ≤ h₀ j) ∧ (∀ j, 0 < θl j ∧ θl j ≤ θh j) ∧
    (∀ j, θl j * avgEdgeWeight path3Graph W < 1) ∧ (0 < γ ∧ γ < 1) ∧
    (0 < ζ₀ ∧ ζ₀ < 1) ∧ (0 < δ ∧ δ < 1) ∧ z₀ ∈ omegaB (Fin 3) 1 ∧
    s {0} = 1 ∧ s {1} = 5 / 2 ∧ s {2} = 1 ∧
    nadsTrace path3Graph s 1 2 δ searchPts z₀ ζ₀ = [(z₀, ζ₀), ({1}, ζ₀)] ∧
    nadsOutput path3Graph s 1 2 δ searchPts z₀ ζ₀ = {1} ∧ IsDLocalMax s 1 2 {1} := by
  intro W l₀ h₀ θl θh γ l h s z₀ ζ₀ δ searchPts
  have hα : avgEdgeWeight path3Graph W = 1 / 4 := by
    rw [avgEdgeWeight_apply]
    have hn : ∀ i, path3Graph.neighborFinset i = ![{1}, {0, 2}, {1}] i :=
      fun i ↦ by fin_cases i <;> ext j <;> fin_cases j <;> simp
    simp only [hn, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sum_singleton, card_singleton, sum_pair (by decide : (0 : Fin 3) ≠ 2),
      card_pair (by decide : (0 : Fin 3) ≠ 2), W, path3Graph_adj_iff]; norm_num
  have hW : IsGraphWeight path3Graph W := by
    rw [isGraphWeight_iff]; exact ⟨fun _ _ ↦ by dsimp [W]; split_ifs <;> norm_num,
      fun _ _ ↦ by simp only [W, path3Graph.adj_comm], fun _ _ ↦ by
        dsimp [W]; split_ifs with ha <;> [exact iff_of_true (by norm_num) ha;
          exact iff_of_false (by norm_num) ha]⟩
  have hl_val : ∀ j t, l j t = (1 / 2 : ℝ) ^ t * l₀ j :=
    fun _ _ ↦ by simp only [l, gipLowerBound_apply, hα, θl]; norm_num
  have hh_val : ∀ j t, h j t = 2 * 2 ^ (t - 1) * (1 / 4 : ℝ) ^ t * h₀ j :=
    fun _ _ ↦ by simp only [h, gipUpperBound_apply, hα, θl, θh]
  have hh_nn : ∀ j t, 1 ≤ t → 0 ≤ h j t := fun j _ _ ↦ by
    rw [hh_val]; have : 0 ≤ h₀ j := (by fin_cases j <;> simp [h₀]); positivity
  have hEnd : ∀ u : Fin 3, u = 0 ∨ u = 2 → s {u} = 1 := fun u hu ↦ by
    have hx1 : gipState W l h (fun j ↦ if j ∈ ({u} : Finset (Fin 3)) then h₀ j else 0) 1 = 0 := by
      ext j; rw [gipState_succ_apply, gipState_zero, path3_adj_sum_const (1 / 4) _ j]
      refine gipClip_of_lt ?_; rw [hl_val]
      rcases hu with rfl | rfl <;> fin_cases j <;> simp [l₀, h₀] <;> norm_num
    rw [show s {u} = gipSetInfluence W l h γ h₀ {u} from rfl, gipSetInfluence_apply,
      gipTotalInfluence_apply]; simp only [path3_nodeInfluence_eq_sum' (path3_state_zero_ge'
      hh_nn hx1), range_one, sum_singleton, pow_zero, one_mul, gipState_zero]
    rcases hu with rfl | rfl <;> simp [h₀]
  have hs0 : s {0} = 1 := hEnd 0 (Or.inl rfl); have hs2 : s {2} = 1 := hEnd 2 (Or.inr rfl)
  have hs1 : s {1} = 5 / 2 := by
    have hx1 : gipState W l h (fun j ↦ if j ∈ ({1} : Finset (Fin 3)) then h₀ j else 0) 1 =
        ![1 / 2, 0, 1 / 2] := by
      ext j; rw [gipState_succ_apply, gipState_zero, path3_adj_sum_const (1 / 4) _ j]
      fin_cases j <;> [skip; simp [h₀, hl_val, l₀]; skip] <;>
        rw [gipClip_of_ge (by rw [hl_val]; simp [l₀, h₀]; norm_num)
          (by rw [hh_val]; simp [h₀]; norm_num), hh_val] <;> simp [h₀] <;> norm_num
    have hx2 : gipState W l h (fun j ↦ if j ∈ ({1} : Finset (Fin 3)) then h₀ j else 0) 2 = 0 := by
      ext j; rw [gipState_succ_apply, hx1, path3_adj_sum_const (1 / 4) ![1 / 2, 0, 1 / 2] j]
      refine gipClip_of_lt ?_; rw [hl_val]; fin_cases j <;> simp [l₀]; norm_num
    rw [show s {1} = gipSetInfluence W l h γ h₀ {1} from rfl, gipSetInfluence_apply,
      gipTotalInfluence_apply]; simp only [path3_nodeInfluence_eq_sum' (path3_state_zero_ge'
      hh_nn hx2), sum_range_succ, range_one, sum_singleton, pow_zero, one_mul, pow_one,
      gipState_zero, hx1]; simp [Fin.sum_univ_three, h₀, γ]; norm_num
  have hz₀Mem : z₀ ∈ omegaB (Fin 3) 1 := by rw [mem_omegaB_iff]; decide
  have hs_nn : ∀ y ∈ omegaB (Fin 3) 1, 0 ≤ s y := fun y _ ↦
    gipSetInfluence_nonneg W l h h₀ (by norm_num [γ]) (fun j ↦ by fin_cases j <;> simp [h₀])
      (fun j _ _ ↦ by rw [hl_val]; have : 0 ≤ l₀ j := (by fin_cases j <;> simp [l₀]); positivity)
      hh_nn y
  have hstep0 : nadsStep path3Graph s 1 2 δ searchPts 0 z₀ ζ₀ = some ({1}, ζ₀) := by
    have hP1 : l1Neighborhood (Fin 3) 1 z₀ 2 ∩ nadsCandidateSet path3Graph 1 z₀ =
        { {0}, {1} } := by
      rw [l1Neighborhood_def, nadsCandidateSet_def, omegaB_def]; simp_rw [l1Dist_def]; decide
    rw [nadsStep_apply, show searchPts 0 z₀ ζ₀ = [] from rfl, List.filter_nil,
      nadsPickImproving_nil, nadsPickImproving_toList_unique (by norm_num [ζ₀])
        (by rw [hs0]; norm_num) (by rw [hP1]; decide : ({1} : Finset (Fin 3)) ∈ _)
        (by rw [hs0, hs1]; norm_num [ζ₀]) fun w hw hne ↦ by
          rcases (by simpa [hP1] using hw : w = {0} ∨ w = {1}) with rfl | rfl <;>
            [exact le_rfl; exact absurd rfl hne]]; rfl
  have hstep1 : nadsStep path3Graph s 1 2 δ searchPts 1 {1} ζ₀ = none :=
    (nadsStep_none_iff (by norm_num [ζ₀]) (by rw [hs1]; norm_num)).mpr
      ⟨fun _ hy ↦ absurd hy List.not_mem_nil, fun y hy ↦ by
        have hyO := (show omegaB (Fin 3) 1 = { {0}, {1}, {2} } from by rw [omegaB_def]; decide) ▸
          l1Neighborhood_subset_omegaB (Fin 3) 1 {1} 2 hy
        rcases (by simpa using hyO : y = {0} ∨ y = {1} ∨ y = {2}) with rfl | rfl | rfl <;>
          [rw [hs0, hs1]; exact le_rfl; rw [hs2, hs1]] <;> norm_num⟩
  have hTrace : nadsTraceFrom path3Graph s 1 2 δ searchPts 0 z₀ ζ₀ = [(z₀, ζ₀), ({1}, ζ₀)] := by
    rw [nadsTraceFrom_step_some (by norm_num [ζ₀]) (by norm_num [δ]) (by norm_num [δ])
      hs_nn hz₀Mem hstep0, nadsTraceFrom_step_none hstep1]
  exact ⟨hW, path3Graph_connected, fun j ↦ by fin_cases j <;> simp [l₀, h₀],
    fun j ↦ ⟨by norm_num [θl], le_rfl⟩, fun _ ↦ by rw [hα]; norm_num [θl],
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    hz₀Mem, hs0, hs1, hs2, by simpa [nadsTrace_apply] using hTrace,
    by simp only [nadsOutput_apply, hTrace]; rfl,
    nadsStep_isDLocalMax_of_none (by norm_num [ζ₀]) (by rw [mem_omegaB_iff]; decide)
      (by rw [hs1]; norm_num) hstep1⟩
end BenchmarkWitness

end Papers.arxiv_2508_12164
