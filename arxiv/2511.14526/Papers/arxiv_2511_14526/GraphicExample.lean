module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi and Benedek Nádor, "A note on embracing exchange sequences in oriented matroids",
arXiv:2511.14526v2, https://arxiv.org/abs/2511.14526v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2511_14526.DirectedTrees
public import Papers.arxiv_2511_14526.GraphicEmbracing

import PaperLib.Combinatorics.Matroid.BasisExchange

/-!
# Example 2.1: Obstruction to Short Embracing Exchange Sequences

This module formalizes Example 2.1 (lines 248–252) from Section 2 of Bérczi
and Nádor (*A note on embracing exchange sequences in oriented matroids*, arXiv:2511.14526v2),
both directly on the 5-vertex, 6-arc directed multigraph (`example21Graph`) and on the 7-arc
oriented graphic matroid realization obtained by adjoining the target arc `6 : 0 → 1` (`st`).
In both settings `|A \ B| = 2`, no `st`-embracing (resp. `6`-embracing) exchange sequence of length
`≤ 2` transforms `A` into `B`, and an explicit monotone 3-step sequence achieves distance `3`.

## Main declarations

* `Papers.arxiv_2511_14526.example21Tail`, `Papers.arxiv_2511_14526.example21Head`,
  `Papers.arxiv_2511_14526.example21Graph`, `Papers.arxiv_2511_14526.example21Orientation`,
  `Papers.arxiv_2511_14526.example21A`, `Papers.arxiv_2511_14526.example21B`,
  `Papers.arxiv_2511_14526.example21Seq`,
  `Papers.arxiv_2511_14526.example21_isEmbracingSpanningTree_A`,
  `Papers.arxiv_2511_14526.example21_isEmbracingSpanningTree_B`,
  `Papers.arxiv_2511_14526.example21_ncard_sdiff`,
  `Papers.arxiv_2511_14526.example21_no_length_le_two`,
  `Papers.arxiv_2511_14526.example21_three_step_seq`: 5-vertex, 6-arc spanning-tree witness.
* `Papers.arxiv_2511_14526.example21MatroidTail`,
  `Papers.arxiv_2511_14526.example21MatroidHead`,
  `Papers.arxiv_2511_14526.example21MatroidGraph`,
  `Papers.arxiv_2511_14526.example21MatroidOrientation`,
  `Papers.arxiv_2511_14526.example21MatroidA`, `Papers.arxiv_2511_14526.example21MatroidB`,
  `Papers.arxiv_2511_14526.example21MatroidSeq`,
  `Papers.arxiv_2511_14526.example21Matroid_rank_eq_four`,
  `Papers.arxiv_2511_14526.example21Matroid_isEmbracing_A`,
  `Papers.arxiv_2511_14526.example21Matroid_isEmbracing_B`,
  `Papers.arxiv_2511_14526.example21Matroid_ncard_sdiff`,
  `Papers.arxiv_2511_14526.example21Matroid_no_length_le_two`,
  `Papers.arxiv_2511_14526.example21Matroid_three_step_seq`,
  `Papers.arxiv_2511_14526.example21Matroid_embracingExchangeDist_eq_three`: 7-arc oriented
  graphic matroid realization with `embracingExchangeDist = 3 > 2`.

## Source correspondence

Source file: `simplex.tex`, Section 2 (Example 2.1, lines 248–252).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_14526

open Set Matroid OrientedMatroid Graph
open scoped Graph

/-! ### 1. Directed Spanning-Tree Obstruction (5-Vertex, 6-Arc Example 2.1) -/

section Example21

/-- Tail vertex of each arc `0=su, 1=sv, 2=uw, 3=vw, 4=ut, 5=vt` in `example21Graph`. -/
@[nolint defsWithUnderscore]
abbrev example21Tail : Fin 6 → Fin 5
  | 0 => 0 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 2 | 5 => 3

/-- Head vertex of each arc `0=su, 1=sv, 2=uw, 3=vw, 4=ut, 5=vt` in `example21Graph`. -/
@[nolint defsWithUnderscore]
abbrev example21Head : Fin 6 → Fin 5
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 4 | 4 => 1 | 5 => 1

/-- The 5-vertex, 6-arc underlying multigraph of Example 2.1, with vertices `0 = s`, `1 = t`,
`2 = u`, `3 = v`, `4 = w` and arcs `0 = su`, `1 = sv`, `2 = uw`, `3 = vw`, `4 = ut`, `5 = vt`. -/
@[expose, nolint defsWithUnderscore]
def example21Graph : Graph (Fin 5) (Fin 6) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = example21Tail e ∧ y = example21Head e) ∨
    (x = example21Head e ∧ y = example21Tail e)
  isLink_symm _ _ := ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨example21Tail e, example21Head e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- The orientation of `example21Graph` directing `0 = su`, `1 = sv`, `2 = uw`, `3 = vw`,
`4 = ut`, `5 = vt`. -/
@[expose, nolint defsWithUnderscore]
def example21Orientation : example21Graph.Orientation where
  tail e := ⟨example21Tail e, trivial⟩
  head e := ⟨example21Head e, trivial⟩
  isLink _ := Or.inl ⟨rfl, rfl⟩

/-- The initial `st`-embracing spanning tree `A = {su, uw, vw, ut} = {0, 2, 3, 4}`. -/
@[expose, nolint defsWithUnderscore] def example21A : Set (Fin 6) := {0, 2, 3, 4}

/-- The target `st`-embracing spanning tree `B = {sv, uw, vw, vt} = {1, 2, 3, 5}`. -/
@[expose, nolint defsWithUnderscore] def example21B : Set (Fin 6) := {1, 2, 3, 5}

/-- The 4-step explicit sequence from `example21A` to `example21B`:
`{0, 2, 3, 4} → {0, 2, 1, 4} → {0, 2, 1, 5} → {1, 2, 3, 5}`. -/
@[expose, nolint defsWithUnderscore] def example21Seq : Fin 4 → Set (Fin 6)
  | 0 => example21A | 1 => {0, 2, 1, 4} | 2 => {0, 2, 1, 5} | 3 => example21B

private theorem ex_reach (T : Set (Fin 6)) (e : Fin 6) (he : e ∈ T) :
    (example21Graph.restrict T).Reachable (example21Tail e) (example21Head e) := by
  have h : (example21Graph.restrict T).IsLink e (example21Tail e) (example21Head e) :=
    ⟨he, Or.inl ⟨rfl, rfl⟩⟩
  exact h.reachable

private theorem ex_ncard_eq_card (S : Set (Fin 6)) (s : Finset (Fin 6))
    (h : ∀ g, g ∈ S ↔ g ∈ s) : S.ncard = s.card := by
  have hEq : S = (s : Set (Fin 6)) := Set.ext h; rw [hEq, ncard_coe_finset]

private theorem ex_isSpanningTree_of_four {T : Set (Fin 6)} (hcard : T.ncard = 4)
    (h01 : (example21Graph.restrict T).Reachable 0 1)
    (h02 : (example21Graph.restrict T).Reachable 0 2)
    (h03 : (example21Graph.restrict T).Reachable 0 3)
    (h04 : (example21Graph.restrict T).Reachable 0 4) :
    (example21Graph.restrict T).IsSpanningTree example21Graph := by
  have h0x (x : Fin 5) : (example21Graph.restrict T).Reachable 0 x := by
    fin_cases x
    · exact Reachable.refl trivial
    all_goals assumption
  rw [isSpanningTree_def]
  refine ⟨example21Graph.restrict_isSpanningSubgraph T,
    (isTree_iff_connected_and_ncard_vertexSet_eq).mpr
      ⟨connected_iff_forall_reachable.mpr ⟨⟨0, trivial⟩, fun x y _ _ ↦ (h0x x).symm.trans (h0x y)⟩,
        ?_⟩⟩
  rw [vertexSet_restrict, edgeSet_restrict]
  have hE : (E(example21Graph) ∩ T).ncard = 4 := by
    rw [inter_eq_right.mpr (fun _ _ ↦ trivial), hcard]
  change (Set.univ : Set (Fin 5)).ncard = (E(example21Graph) ∩ T).ncard + 1
  rw [show (Set.univ : Set (Fin 5)).ncard = 5 by simp, hE]

private theorem ex_directedPath_two {T : Set (Fin 6)} (e₁ e₂ : Fin 6)
    (ht₁ : example21Tail e₁ = 0) (hh₁ : example21Head e₁ = example21Tail e₂)
    (hh₂ : example21Head e₂ = 1) (hne₀ : example21Head e₁ ≠ 0) (hne₁ : example21Head e₁ ≠ 1)
    (he₁ : e₁ ∈ T) (he₂ : e₂ ∈ T) :
    ∃ p : example21Graph.Walk 0 1, IsDirectedTreePath example21Orientation T p := by
  let h₁ : example21Graph.IsLink e₁ 0 (example21Head e₁) := ht₁ ▸ Or.inl ⟨rfl, rfl⟩
  let h₂ : example21Graph.IsLink e₂ (example21Head e₁) 1 := hh₁ ▸ hh₂ ▸ Or.inl ⟨rfl, rfl⟩
  refine ⟨.cons e₁ h₁ (.cons e₂ h₂ .nil), ?_, fun g hg ↦ ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, Walk.support_nil]
    simp [hne₀.symm, hne₁, show (0 : Fin 5) ≠ 1 by decide]
  · rw [Walk.edges_cons, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.mem_singleton] at hg
    exact hg.elim (fun h ↦ h ▸ he₁) (fun h ↦ h ▸ he₂)
  · rw [Walk.followsOrientation_cons, Walk.followsOrientation_cons]
    exact ⟨ht₁, rfl, hh₁.symm, hh₂, Walk.followsOrientation_nil _⟩

private theorem ex_isEmbracing_two (T : Set (Fin 6)) (s : Finset (Fin 6)) (hs : s.card = 4)
    (hmem : ∀ g, g ∈ T ↔ g ∈ s) (e₁ e₂ : Fin 6)
    (ht₁ : example21Tail e₁ = 0) (hh₁ : example21Head e₁ = example21Tail e₂)
    (hh₂ : example21Head e₂ = 1) (hne₀ : example21Head e₁ ≠ 0) (hne₁ : example21Head e₁ ≠ 1)
    (he₁ : e₁ ∈ T) (he₂ : e₂ ∈ T)
    (h01 : (example21Graph.restrict T).Reachable 0 1)
    (h02 : (example21Graph.restrict T).Reachable 0 2)
    (h03 : (example21Graph.restrict T).Reachable 0 3)
    (h04 : (example21Graph.restrict T).Reachable 0 4) :
    IsEmbracingSpanningTree example21Orientation 0 1 T :=
  ⟨fun _ _ ↦ trivial,
    ex_isSpanningTree_of_four (by rw [ex_ncard_eq_card T s hmem, hs]) h01 h02 h03 h04,
    trivial, trivial,
    ex_directedPath_two e₁ e₂ ht₁ hh₁ hh₂ hne₀ hne₁ he₁ he₂⟩

/-- `example21A = {0, 2, 3, 4}` is an `st`-embracing spanning tree of
`(example21Graph, example21Orientation)`. -/
theorem example21_isEmbracingSpanningTree_A :
    IsEmbracingSpanningTree example21Orientation 0 1 example21A :=
  ex_isEmbracing_two example21A {0, 2, 3, 4} (by decide) (fun _ ↦ by simp [example21A])
    0 4 rfl rfl rfl (by decide) (by decide) (by simp [example21A]) (by simp [example21A])
    ((ex_reach example21A 0 (by simp [example21A])).trans
      (ex_reach example21A 4 (by simp [example21A])))
    (ex_reach example21A 0 (by simp [example21A]))
    ((ex_reach example21A 0 (by simp [example21A])).trans
      ((ex_reach example21A 2 (by simp [example21A])).trans
        (ex_reach example21A 3 (by simp [example21A])).symm))
    ((ex_reach example21A 0 (by simp [example21A])).trans
      (ex_reach example21A 2 (by simp [example21A])))

/-- `example21B = {1, 2, 3, 5}` is an `st`-embracing spanning tree of
`(example21Graph, example21Orientation)`. -/
theorem example21_isEmbracingSpanningTree_B :
    IsEmbracingSpanningTree example21Orientation 0 1 example21B :=
  ex_isEmbracing_two example21B {1, 2, 3, 5} (by decide) (fun _ ↦ by simp [example21B])
    1 5 rfl rfl rfl (by decide) (by decide) (by simp [example21B]) (by simp [example21B])
    ((ex_reach example21B 1 (by simp [example21B])).trans
      (ex_reach example21B 5 (by simp [example21B])))
    ((ex_reach example21B 1 (by simp [example21B])).trans
      ((ex_reach example21B 3 (by simp [example21B])).trans
        (ex_reach example21B 2 (by simp [example21B])).symm))
    (ex_reach example21B 1 (by simp [example21B]))
    ((ex_reach example21B 1 (by simp [example21B])).trans
      (ex_reach example21B 3 (by simp [example21B])))

/-- The set difference `example21A \ example21B` has cardinality `2`. -/
theorem example21_ncard_sdiff : (example21A \ example21B).ncard = 2 := by
  rw [ex_ncard_eq_card _ {0, 4} (fun g ↦ by fin_cases g <;> simp [example21A, example21B])]; decide

private theorem ex_not_walk_to_one_of_closed {T : Set (Fin 6)} (R : Set (Fin 5))
    (hclosed : ∀ g ∈ T, example21Tail g ∈ R → example21Head g ∈ R) :
    ∀ {u v : Fin 5}, u ∈ R → v ∉ R → ∀ p : example21Graph.Walk u v,
      (∀ g ∈ p.edges, g ∈ T) → p.FollowsOrientation example21Orientation → False := by
  intro u v hu hv p hpT hp_fo
  induction p with
  | nil => exact hv hu
  | @cons u w v g _ p' ih =>
    rw [Walk.followsOrientation_cons] at hp_fo
    have htail : example21Tail g = u := hp_fo.1
    have hhead : example21Head g = w := hp_fo.2.1
    exact ih (hhead ▸ hclosed g (hpT g (by simp)) (htail ▸ hu)) hv
      (fun g' hg' ↦ hpT g' (by simp [hg'])) hp_fo.2.2

/-- No `st`-embracing spanning-tree exchange sequence of length `q ≤ 2` transforms `example21A`
into `example21B` (in particular, none of length `|example21A \ example21B| = 2`). -/
theorem example21_no_length_le_two :
    ¬ ∃ (q : ℕ) (T : Fin (q + 1) → Set (Fin 6)),
      q ≤ 2 ∧ T 0 = example21A ∧ T (Fin.last q) = example21B ∧
      (∀ i : Fin (q + 1), IsEmbracingSpanningTree example21Orientation 0 1 (T i)) ∧
      (∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2) := by
  classical
  rintro ⟨q, T, hq, hT0, hTlast, hTE, hTsymm⟩
  have hAB_symm : symmDiff example21A example21B = {0, 1, 4, 5} := by
    ext g; fin_cases g <;> simp [example21A, example21B, mem_symmDiff]
  have hAB_card : (symmDiff example21A example21B).ncard = 4 := by
    rw [ex_ncard_eq_card _ {0, 1, 4, 5} (fun g ↦ by rw [hAB_symm]; simp)]; decide
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
  · have h0A : (0 : Fin 6) ∈ example21A := by simp [example21A]
    rw [hT0.symm.trans hTlast] at h0A; simp [example21B] at h0A
  · have h1 := hTsymm 0
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hT0,
      show (1 : Fin 2) = Fin.last 1 from rfl, hTlast] at h1; omega
  · let M : Set (Fin 6) := T 1
    have hAM : (symmDiff example21A M).ncard = 2 := by simpa [hT0] using hTsymm 0
    have hMB : (symmDiff M example21B).ncard = 2 := by
      have h1 := hTsymm 1
      rwa [show (1 : Fin 2).castSucc = 1 from rfl,
        show (1 : Fin 2).succ = Fin.last 2 from rfl, hTlast] at h1
    have hsub_union : symmDiff example21A example21B ⊆
        symmDiff example21A M ∪ symmDiff M example21B := fun g hg ↦ by
      simp only [mem_union, mem_symmDiff] at hg ⊢; by_cases hgM : g ∈ M <;> tauto
    have hdisj_symm : Disjoint (symmDiff example21A M) (symmDiff M example21B) := by
      by_contra hnd; rw [not_disjoint_iff] at hnd; obtain ⟨g, hg1, hg2⟩ := hnd
      have hinc := ncard_inter_add_ncard_union (symmDiff example21A M) (symmDiff M example21B)
        (Set.toFinite _) (Set.toFinite _)
      have hinter : 1 ≤ (symmDiff example21A M ∩ symmDiff M example21B).ncard :=
        Nat.succ_le_of_lt ((ncard_pos (Set.toFinite _)).mpr ⟨g, hg1, hg2⟩)
      have hle2 := ncard_le_ncard hsub_union (Set.toFinite _); omega
    have hsub_eq : symmDiff example21A M ∪ symmDiff M example21B = symmDiff example21A example21B :=
      (eq_of_subset_of_ncard_le hsub_union ((ncard_union_le _ _).trans (by omega))
        (Set.toFinite _)).symm
    have hsdiff_sum : (example21A \ M).ncard + (M \ example21A).ncard =
        (symmDiff example21A M).ncard := by
      rw [symmDiff_def, ncard_union_eq _ (Set.toFinite example21A).sdiff (Set.toFinite M).sdiff]
      exact disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
    have hsdiff_eq : (example21A \ M).ncard = (M \ example21A).ncard :=
      Matroid.IsBase.ncard_sdiff_eq example21_isEmbracingSpanningTree_A.isBase (hTE 1).isBase
    obtain ⟨e, heAM⟩ := ncard_eq_one.mp (show (example21A \ M).ncard = 1 by omega)
    obtain ⟨f, hfMA⟩ := ncard_eq_one.mp (show (M \ example21A).ncard = 1 by omega)
    have hM_eq : M = insert f (example21A \ {e}) := by
      ext g; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
      refine ⟨fun hgM ↦ (em (g ∈ example21A)).elim
        (fun hgA ↦ Or.inr ⟨hgA, fun hge ↦ ((heAM ▸ mem_singleton e : e ∈ example21A \ M).2)
          (hge ▸ hgM)⟩)
        (fun hgA ↦ Or.inl (by have hgMA : g ∈ M \ example21A := ⟨hgM, hgA⟩; rwa [hfMA] at hgMA)),
        ?_⟩
      rintro (rfl | ⟨hgA, hge⟩)
      · exact (hfMA ▸ mem_singleton g : g ∈ M \ example21A).1
      · by_contra hgM
        have hgAM : g ∈ example21A \ M := ⟨hgA, hgM⟩; rw [heAM] at hgAM; exact hge hgAM
    have he_in : e = 0 ∨ e = 4 := by
      have heA : e ∈ example21A := (heAM ▸ mem_singleton e : e ∈ example21A \ M).1
      have heAB : e ∈ symmDiff example21A example21B :=
        hsub_eq ▸ mem_union_left _ (Or.inl (heAM ▸ mem_singleton e))
      rw [hAB_symm] at heAB; fin_cases e <;> simp [example21A] at heA heAB ⊢
    have hf_in : f = 1 ∨ f = 5 := by
      have hfA : f ∉ example21A := (hfMA ▸ mem_singleton f : f ∈ M \ example21A).2
      have hfAB : f ∈ symmDiff example21A example21B :=
        hsub_eq ▸ mem_union_left _ (Or.inr (hfMA ▸ mem_singleton f))
      rw [hAB_symm] at hfAB; fin_cases f <;> simp [example21A] at hfA hfAB ⊢
    obtain ⟨p, hp⟩ := (hTE 1).exists_isDirectedTreePath
    have hpM : ∀ g ∈ p.edges, g ∈ insert f (example21A \ {e}) :=
      hM_eq ▸ fun g hg ↦ hp.mem_of_mem_edges hg
    rcases he_in with rfl | rfl <;> rcases hf_in with rfl | rfl
    · exact ex_not_walk_to_one_of_closed {0, 3, 4} (fun g hg hR ↦ by
        fin_cases g <;> simp [example21A, example21Tail, example21Head] at hg hR ⊢)
        (by decide) (by decide) p hpM hp.followsOrientation
    · exact ex_not_walk_to_one_of_closed {0} (fun g hg hR ↦ by
        fin_cases g <;> simp [example21A, example21Tail] at hg hR ⊢)
        (by decide) (by decide) p hpM hp.followsOrientation
    · exact ex_not_walk_to_one_of_closed {0, 2, 3, 4} (fun g hg hR ↦ by
        fin_cases g <;> simp [example21A, example21Tail, example21Head] at hg hR ⊢)
        (by decide) (by decide) p hpM hp.followsOrientation
    · exact ex_not_walk_to_one_of_closed {0, 2, 4} (fun g hg hR ↦ by
        fin_cases g <;> simp [example21A, example21Tail, example21Head] at hg hR ⊢)
        (by decide) (by decide) p hpM hp.followsOrientation

/-- The explicit sequence `example21Seq` (`A → {0, 2, 1, 4} → {0, 2, 1, 5} → B`) is a monotone
`st`-embracing spanning-tree exchange sequence of length `3` transforming `example21A` into
`example21B`. -/
theorem example21_three_step_seq :
    example21Seq 0 = example21A ∧
    example21Seq (Fin.last 3) = example21B ∧
    (∀ i : Fin 4, IsEmbracingSpanningTree example21Orientation 0 1 (example21Seq i)) ∧
    (∀ i : Fin 4, example21Seq i ⊆ example21A ∪ example21B) ∧
    (∀ i : Fin 3, (symmDiff (example21Seq i.castSucc) (example21Seq i.succ)).ncard = 2) ∧
    (∀ i : Fin 3, (example21Seq i.castSucc ∩ example21B).ncard ≤
      (example21Seq i.succ ∩ example21B).ncard) := by
  refine ⟨rfl, rfl, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · match i with
    | 0 => exact example21_isEmbracingSpanningTree_A
    | 1 =>
      exact ex_isEmbracing_two (example21Seq 1) {0, 2, 1, 4} (by decide)
        (fun _ ↦ by simp [example21Seq]) 0 4 rfl rfl rfl (by decide) (by decide)
        (by simp [example21Seq]) (by simp [example21Seq])
        ((ex_reach (example21Seq 1) 0 (by simp [example21Seq])).trans
          (ex_reach (example21Seq 1) 4 (by simp [example21Seq])))
        (ex_reach (example21Seq 1) 0 (by simp [example21Seq]))
        (ex_reach (example21Seq 1) 1 (by simp [example21Seq]))
        ((ex_reach (example21Seq 1) 0 (by simp [example21Seq])).trans
          (ex_reach (example21Seq 1) 2 (by simp [example21Seq])))
    | 2 =>
      exact ex_isEmbracing_two (example21Seq 2) {0, 2, 1, 5} (by decide)
        (fun _ ↦ by simp [example21Seq]) 1 5 rfl rfl rfl (by decide) (by decide)
        (by simp [example21Seq]) (by simp [example21Seq])
        ((ex_reach (example21Seq 2) 1 (by simp [example21Seq])).trans
          (ex_reach (example21Seq 2) 5 (by simp [example21Seq])))
        (ex_reach (example21Seq 2) 0 (by simp [example21Seq]))
        (ex_reach (example21Seq 2) 1 (by simp [example21Seq]))
        ((ex_reach (example21Seq 2) 0 (by simp [example21Seq])).trans
          (ex_reach (example21Seq 2) 2 (by simp [example21Seq])))
    | 3 => exact example21_isEmbracingSpanningTree_B
  · fin_cases i <;> intro g hg <;> fin_cases g <;>
      simp [example21Seq, example21A, example21B] at hg ⊢
  · match i with
    | 0 =>
      rw [ex_ncard_eq_card _ {3, 1}
        (fun g ↦ by fin_cases g <;> simp [example21Seq, example21A, mem_symmDiff])]; decide
    | 1 =>
      rw [ex_ncard_eq_card _ {4, 5}
        (fun g ↦ by fin_cases g <;> simp [example21Seq, mem_symmDiff])]; decide
    | 2 =>
      rw [ex_ncard_eq_card _ {0, 3}
        (fun g ↦ by fin_cases g <;> simp [example21Seq, example21B, mem_symmDiff])]; decide
  · match i with
    | 0 =>
      rw [ex_ncard_eq_card _ {2, 3}
          (fun g ↦ by fin_cases g <;> simp [example21Seq, example21A, example21B]),
        ex_ncard_eq_card _ {2, 1} (fun g ↦ by fin_cases g <;> simp [example21Seq, example21B])]
      decide
    | 1 =>
      rw [ex_ncard_eq_card _ {2, 1} (fun g ↦ by fin_cases g <;> simp [example21Seq, example21B]),
        ex_ncard_eq_card _ {2, 1, 5} (fun g ↦ by fin_cases g <;> simp [example21Seq, example21B])]
      decide
    | 2 =>
      rw [ex_ncard_eq_card _ {2, 1, 5}
          (fun g ↦ by fin_cases g <;> simp [example21Seq, example21B]),
        ex_ncard_eq_card _ {1, 2, 3, 5}
          (fun g ↦ by fin_cases g <;> simp [example21Seq, example21B])]
      decide

end Example21

/-! ### 2. Oriented Graphic Matroid Realization (5-Vertex, 7-Arc Witness) -/

section Example21Matroid

/-- Tail vertex assignment for the 5-vertex, 7-arc matroid realization of the counterexample,
embedding `example21Tail` on `Fin.castSucc` and adjoining arc `6 : 0 → 1` (`st`). -/
@[expose, nolint defsWithUnderscore]
def example21MatroidTail : Fin 7 → Fin 5 := Fin.lastCases 0 example21Tail

/-- Unfolded definition of `example21MatroidTail`. -/
theorem example21MatroidTail_def : example21MatroidTail = Fin.lastCases 0 example21Tail := rfl

@[simp, grind =]
theorem example21MatroidTail_castSucc (i : Fin 6) :
    example21MatroidTail i.castSucc = example21Tail i := by
  simp [example21MatroidTail_def]

@[simp, grind =]
theorem example21MatroidTail_last : example21MatroidTail 6 = 0 := by
  rw [example21MatroidTail_def]; exact Fin.lastCases_last

/-- Head vertex assignment for the 5-vertex, 7-arc matroid realization of the counterexample,
embedding `example21Head` on `Fin.castSucc` and adjoining arc `6 : 0 → 1` (`st`). -/
@[expose, nolint defsWithUnderscore]
def example21MatroidHead : Fin 7 → Fin 5 := Fin.lastCases 1 example21Head

/-- Unfolded definition of `example21MatroidHead`. -/
theorem example21MatroidHead_def : example21MatroidHead = Fin.lastCases 1 example21Head := rfl

@[simp, grind =]
theorem example21MatroidHead_castSucc (i : Fin 6) :
    example21MatroidHead i.castSucc = example21Head i := by
  simp [example21MatroidHead_def]

@[simp, grind =]
theorem example21MatroidHead_last : example21MatroidHead 6 = 1 := by
  rw [example21MatroidHead_def]; exact Fin.lastCases_last

/-- The 5-vertex, 7-arc multigraph extending `example21Graph` by the arc `6` joining `0` (`s`) and
`1` (`t`). -/
@[expose, nolint defsWithUnderscore]
def example21MatroidGraph : Graph (Fin 5) (Fin 7) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = example21MatroidTail e ∧ y = example21MatroidHead e) ∨
    (x = example21MatroidHead e ∧ y = example21MatroidTail e)
  isLink_symm _ _ := ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨example21MatroidTail e, example21MatroidHead e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Unfolded definition of `example21MatroidGraph`. -/
theorem example21MatroidGraph_def :
    example21MatroidGraph =
      { vertexSet := Set.univ
        edgeSet := Set.univ
        IsLink := fun e x y ↦ (x = example21MatroidTail e ∧ y = example21MatroidHead e) ∨
          (x = example21MatroidHead e ∧ y = example21MatroidTail e)
        isLink_symm := fun _ _ ↦ ⟨by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
        eq_or_eq_of_isLink_of_isLink := by
          rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        edge_mem_iff_exists_isLink := fun e ↦
          ⟨fun _ ↦ ⟨example21MatroidTail e, example21MatroidHead e, Or.inl ⟨rfl, rfl⟩⟩,
            fun _ ↦ trivial⟩
        left_mem_of_isLink := fun _ _ _ _ ↦ trivial } := rfl

@[simp, grind =]
theorem vertexSet_example21MatroidGraph : V(example21MatroidGraph) = Set.univ := rfl

@[simp, grind =]
theorem edgeSet_example21MatroidGraph : E(example21MatroidGraph) = Set.univ := rfl

@[simp, grind =]
theorem example21MatroidGraph_isLink (e : Fin 7) (x y : Fin 5) :
    example21MatroidGraph.IsLink e x y ↔
      (x = example21MatroidTail e ∧ y = example21MatroidHead e) ∨
        (x = example21MatroidHead e ∧ y = example21MatroidTail e) := Iff.rfl

/-- Finiteness of `E(example21MatroidGraph)`. -/
theorem example21MatroidGraph_finite_edgeSet : E(example21MatroidGraph).Finite := Set.finite_univ

/-- Canonical orientation of `example21MatroidGraph` extending `example21Orientation` with
`6 : 0 → 1`. -/
@[expose, nolint defsWithUnderscore]
def example21MatroidOrientation : example21MatroidGraph.Orientation where
  tail e := ⟨example21MatroidTail e, trivial⟩
  head e := ⟨example21MatroidHead e, trivial⟩
  isLink _ := Or.inl ⟨rfl, rfl⟩

/-- Unfolded definition of `example21MatroidOrientation`. -/
theorem example21MatroidOrientation_def :
    example21MatroidOrientation =
      { tail := fun e ↦ ⟨example21MatroidTail e, trivial⟩
        head := fun e ↦ ⟨example21MatroidHead e, trivial⟩
        isLink := fun _ ↦ Or.inl ⟨rfl, rfl⟩ } := rfl

@[simp, grind =]
theorem example21MatroidOrientation_tail (e : Fin 7) (he : e ∈ E(example21MatroidGraph)) :
    (example21MatroidOrientation.tail ⟨e, he⟩).1 = example21MatroidTail e := rfl

@[simp, grind =]
theorem example21MatroidOrientation_head (e : Fin 7) (he : e ∈ E(example21MatroidGraph)) :
    (example21MatroidOrientation.head ⟨e, he⟩).1 = example21MatroidHead e := rfl

/-- Lifted initial basis `example21MatroidA = {0, 2, 3, 4}` in `Fin 7`. -/
@[expose, nolint defsWithUnderscore]
def example21MatroidA : Set (Fin 7) := Fin.castSucc '' example21A

/-- Unfolded definition of `example21MatroidA`. -/
theorem example21MatroidA_def : example21MatroidA = Fin.castSucc '' example21A := rfl

/-- Lifted target basis `example21MatroidB = {1, 2, 3, 5}` in `Fin 7`. -/
@[expose, nolint defsWithUnderscore]
def example21MatroidB : Set (Fin 7) := Fin.castSucc '' example21B

/-- Unfolded definition of `example21MatroidB`. -/
theorem example21MatroidB_def : example21MatroidB = Fin.castSucc '' example21B := rfl

/-- Explicit lifted 3-step `6`-embracing sequence from `example21MatroidA` to
`example21MatroidB`. -/
@[expose, nolint defsWithUnderscore]
def example21MatroidSeq : Fin 4 → Set (Fin 7) := fun i ↦ Fin.castSucc '' example21Seq i

/-- Unfolded definition of `example21MatroidSeq`. -/
theorem example21MatroidSeq_def :
    example21MatroidSeq = fun i ↦ Fin.castSucc '' example21Seq i := rfl

@[simp, grind =]
theorem example21MatroidSeq_apply (i : Fin 4) :
    example21MatroidSeq i = Fin.castSucc '' example21Seq i := rfl

private lemma example21Graph_vertexSet_eq : V(example21Graph) = Set.univ := rfl

private lemma example21Graph_edgeSet_eq : E(example21Graph) = Set.univ := rfl

private lemma example21Graph_isLink_iff (e : Fin 6) (x y : Fin 5) :
    example21Graph.IsLink e x y ↔
      (x = example21Tail e ∧ y = example21Head e) ∨
        (x = example21Head e ∧ y = example21Tail e) := Iff.rfl

private lemma example21Orientation_tail_eq (e : Fin 6) (he : e ∈ E(example21Graph)) :
    (example21Orientation.tail ⟨e, he⟩).1 = example21Tail e := rfl

private lemma example21Orientation_head_eq (e : Fin 6) (he : e ∈ E(example21Graph)) :
    (example21Orientation.head ⟨e, he⟩).1 = example21Head e := rfl

private lemma example21MatroidGraph_isLink_castSucc (e : Fin 6) (x y : Fin 5) :
    example21MatroidGraph.IsLink e.castSucc x y ↔ example21Graph.IsLink e x y := by
  rw [example21MatroidGraph_isLink, example21MatroidTail_castSucc,
    example21MatroidHead_castSucc, example21Graph_isLink_iff]

private lemma image_symmDiff_castSucc (s t : Set (Fin 6)) :
    symmDiff (Fin.castSucc '' s) (Fin.castSucc '' t) = Fin.castSucc '' symmDiff s t := by
  have hinj := Fin.castSucc_injective 6
  rw [symmDiff_def, symmDiff_def, image_union, image_sdiff hinj, image_sdiff hinj]

private lemma castSucc_eq_six_false (e : Fin 6) : e.castSucc ≠ (6 : Fin 7) :=
  Fin.castSucc_ne_last e

private lemma exists_castSucc_of_ne_six {e : Fin 7} (he : e ≠ 6) :
    ∃ g : Fin 6, g.castSucc = e := by
  have h1 : e.val < 7 := e.isLt
  have h2 : e.val ≠ 6 := fun h ↦ he (Fin.ext h)
  exact ⟨⟨e.val, by omega⟩, Fin.ext (by simp)⟩

private def liftWalkEx21 : {x y : Fin 5} →
    example21Graph.Walk x y → example21MatroidGraph.Walk x y
  | _, _, .nil => .nil
  | _, _, .cons e he p =>
    .cons e.castSucc ((example21MatroidGraph_isLink_castSucc e _ _).mpr he) (liftWalkEx21 p)

private lemma example21MatroidGraph_connected : example21MatroidGraph.Connected := by
  rw [connected_iff_forall_reachable]
  refine ⟨⟨0, trivial⟩, fun x y _ _ ↦ ?_⟩
  have hr := example21_isEmbracingSpanningTree_A.connected.reachable
    (by rw [example21Graph_vertexSet_eq]; exact mem_univ x)
    (by rw [example21Graph_vertexSet_eq]; exact mem_univ y)
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
  exact (liftWalkEx21 p).reachable trivial

private lemma liftWalkEx21_support {x y : Fin 5} (p : example21Graph.Walk x y) :
    (liftWalkEx21 p).support = p.support := by
  induction p with
  | nil => simp [liftWalkEx21]
  | cons _ _ _ ih => simp [liftWalkEx21, ih]

private lemma liftWalkEx21_edges {x y : Fin 5} (p : example21Graph.Walk x y) :
    (liftWalkEx21 p).edges = p.edges.map Fin.castSucc := by
  induction p with
  | nil => simp [liftWalkEx21]
  | cons _ _ _ ih => simp [liftWalkEx21, ih]

private lemma liftWalkEx21_isPath {x y : Fin 5} (p : example21Graph.Walk x y) :
    (liftWalkEx21 p).IsPath ↔ p.IsPath := by
  rw [Walk.isPath_def, Walk.isPath_def, liftWalkEx21_support]

private lemma liftWalkEx21_followsOrientation {x y : Fin 5} (p : example21Graph.Walk x y) :
    (liftWalkEx21 p).FollowsOrientation example21MatroidOrientation ↔
      p.FollowsOrientation example21Orientation := by
  induction p with
  | nil => simp [liftWalkEx21]
  | cons e he p ih =>
    simp only [liftWalkEx21, Walk.followsOrientation_cons, example21MatroidOrientation_tail,
      example21MatroidOrientation_head, example21MatroidTail_castSucc,
      example21MatroidHead_castSucc, example21Orientation_tail_eq, example21Orientation_head_eq,
      ih]

private lemma pullWalkEx21 {x y : Fin 5} {T : Set (Fin 6)}
    (q : example21MatroidGraph.Walk x y) (hqT : ∀ g ∈ q.edges, g ∈ Fin.castSucc '' T) :
    ∃ p : example21Graph.Walk x y, liftWalkEx21 p = q ∧ ∀ g ∈ p.edges, g ∈ T := by
  induction q with
  | nil => exact ⟨.nil, rfl, fun _ h ↦ by simp at h⟩
  | @cons a b c e' he' q' ih =>
    obtain ⟨e, heT, rfl⟩ := hqT e' (by simp)
    obtain ⟨p', hp'_eq, hp'T⟩ := ih fun g hg ↦ hqT g (by simp [hg])
    have he : example21Graph.IsLink e a b :=
      (example21MatroidGraph_isLink_castSucc e a b).mp he'
    refine ⟨.cons e he p', ?_, fun g hg ↦ ?_⟩
    · simp [liftWalkEx21, hp'_eq]
    · rw [Walk.edges_cons, List.mem_cons] at hg
      exact hg.elim (fun hge ↦ hge ▸ heT) (hp'T g)

private lemma example21Matroid_isSpanningTree_iff (T : Set (Fin 6)) :
    (example21MatroidGraph.restrict (Fin.castSucc '' T)).IsSpanningTree example21MatroidGraph ↔
      (example21Graph.restrict T).IsSpanningTree example21Graph := by
  have hreach : ∀ x y : Fin 5,
      (example21MatroidGraph.restrict (Fin.castSucc '' T)).Reachable x y ↔
        (example21Graph.restrict T).Reachable x y := by
    intro x y
    constructor
    · intro hr
      obtain ⟨-, ⟨q⟩⟩ := reachable_def.mp hr
      clear hr
      induction q with
      | nil => exact Reachable.refl trivial
      | @cons a b _ e' he' q' ih =>
        obtain ⟨e, heT, rfl⟩ := he'.1
        have he_link : (example21Graph.restrict T).IsLink e a b :=
          ⟨heT, (example21MatroidGraph_isLink_castSucc e a b).mp he'.2⟩
        exact he_link.reachable.trans ih
    · intro hr
      obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr
      clear hr
      induction p with
      | nil => exact Reachable.refl trivial
      | @cons a b _ e he p' ih =>
        have he_link : (example21MatroidGraph.restrict (Fin.castSucc '' T)).IsLink
            e.castSucc a b :=
          ⟨⟨e, he.1, rfl⟩, (example21MatroidGraph_isLink_castSucc e a b).mpr he.2⟩
        exact he_link.reachable.trans ih
  have hconn : (example21MatroidGraph.restrict (Fin.castSucc '' T)).Connected ↔
      (example21Graph.restrict T).Connected := by
    rw [connected_iff_forall_reachable, connected_iff_forall_reachable]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨⟨0, trivial⟩, fun x y _ _ ↦ (hreach x y).mp (h trivial trivial)⟩,
      fun ⟨_, h⟩ ↦ ⟨⟨0, trivial⟩, fun x y _ _ ↦ (hreach x y).mpr (h trivial trivial)⟩⟩
  have hcardE : E(example21MatroidGraph.restrict (Fin.castSucc '' T)).ncard =
      E(example21Graph.restrict T).ncard := by
    rw [edgeSet_restrict, edgeSet_restrict, edgeSet_example21MatroidGraph,
      example21Graph_edgeSet_eq, univ_inter, univ_inter,
      ncard_image_of_injective T (Fin.castSucc_injective 6)]
  have hcardV : V(example21MatroidGraph.restrict (Fin.castSucc '' T)).ncard =
      V(example21Graph.restrict T).ncard := by
    rw [vertexSet_restrict, vertexSet_restrict, vertexSet_example21MatroidGraph,
      example21Graph_vertexSet_eq]
  rw [isSpanningTree_def, isSpanningTree_def]
  have hVfin1 : Finite V(example21MatroidGraph.restrict (Fin.castSucc '' T)) := by
    rw [vertexSet_restrict]; infer_instance
  have hEfin1 : Finite E(example21MatroidGraph.restrict (Fin.castSucc '' T)) := by
    rw [edgeSet_restrict]; infer_instance
  have hVfin2 : Finite V(example21Graph.restrict T) := by rw [vertexSet_restrict]; infer_instance
  have hEfin2 : Finite E(example21Graph.restrict T) := by rw [edgeSet_restrict]; infer_instance
  rw [@isTree_iff_connected_and_ncard_vertexSet_eq _ _ _ hVfin1 hEfin1,
    @isTree_iff_connected_and_ncard_vertexSet_eq _ _ _ hVfin2 hEfin2]
  simp only [restrict_isSpanningSubgraph, true_and, hconn, hcardV, hcardE]

private lemma example21Matroid_isEmbracing_castSucc_iff (T : Set (Fin 6)) :
    IsEmbracing (example21MatroidOrientation.graphicSignedMatroid
        example21MatroidGraph_finite_edgeSet) 6 (Fin.castSucc '' T) ↔
      IsEmbracingSpanningTree example21Orientation 0 1 T := by
  have he6 : (6 : Fin 7) ∈ E(example21MatroidGraph) := trivial
  rw [graphicSignedMatroid_isEmbracing_iff_isEmbracingSpanningTree example21MatroidOrientation
      example21MatroidGraph_finite_edgeSet example21MatroidGraph_connected he6,
    example21MatroidOrientation_tail, example21MatroidOrientation_head,
    example21MatroidTail_last, example21MatroidHead_last]
  have he6_not : (6 : Fin 7) ∉ Fin.castSucc '' T :=
    fun ⟨e, _, heq⟩ ↦ castSucc_eq_six_false e heq
  rw [isEmbracingSpanningTree_iff, isEmbracingSpanningTree_iff]
  refine ⟨fun ⟨_, _, hST, _, _, q, hq⟩ ↦ ?_, fun ⟨_, hST, _, _, p, hp⟩ ↦ ?_⟩
  · rw [example21Matroid_isSpanningTree_iff] at hST; rw [isDirectedTreePath_iff] at hq
    obtain ⟨p, rfl, hpT⟩ := pullWalkEx21 q hq.2.1
    refine ⟨fun _ _ ↦ trivial, hST, trivial, trivial, p,
      (isDirectedTreePath_iff example21Orientation T p).mpr
        ⟨(liftWalkEx21_isPath p).mp hq.1, hpT, (liftWalkEx21_followsOrientation p).mp hq.2.2⟩⟩
  · rw [isDirectedTreePath_iff] at hp
    refine ⟨he6_not, fun _ _ ↦ trivial, (example21Matroid_isSpanningTree_iff T).mpr hST,
      trivial, trivial, liftWalkEx21 p,
      (isDirectedTreePath_iff example21MatroidOrientation _ _).mpr
        ⟨(liftWalkEx21_isPath p).mpr hp.1, fun g hg ↦ ?_,
          (liftWalkEx21_followsOrientation p).mpr hp.2.2⟩⟩
    rw [liftWalkEx21_edges, List.mem_map] at hg
    obtain ⟨e, he, rfl⟩ := hg; exact ⟨e, hp.2.1 e he, rfl⟩

/-- The graphic oriented matroid of `example21MatroidGraph` has rank `4`. -/
theorem example21Matroid_rank_eq_four :
    (example21MatroidOrientation.graphicSignedMatroid
        example21MatroidGraph_finite_edgeSet).toMatroid.rank = 4 := by
  rw [example21MatroidOrientation.graphicSignedMatroid_toMatroid_eq]
  have hVfin : Finite V(example21MatroidGraph) := by
    rw [vertexSet_example21MatroidGraph]; infer_instance
  rw [example21MatroidGraph.cycleMatroid_rank_eq,
    componentCount_eq_one_iff.mpr example21MatroidGraph_connected,
    vertexSet_example21MatroidGraph, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `example21MatroidA` is `6`-embracing in `example21MatroidOrientation.graphicSignedMatroid`. -/
theorem example21Matroid_isEmbracing_A :
    IsEmbracing (example21MatroidOrientation.graphicSignedMatroid
        example21MatroidGraph_finite_edgeSet) 6 example21MatroidA := by
  rw [example21MatroidA_def, example21Matroid_isEmbracing_castSucc_iff]
  exact example21_isEmbracingSpanningTree_A

/-- `example21MatroidB` is `6`-embracing in `example21MatroidOrientation.graphicSignedMatroid`. -/
theorem example21Matroid_isEmbracing_B :
    IsEmbracing (example21MatroidOrientation.graphicSignedMatroid
        example21MatroidGraph_finite_edgeSet) 6 example21MatroidB := by
  rw [example21MatroidB_def, example21Matroid_isEmbracing_castSucc_iff]
  exact example21_isEmbracingSpanningTree_B

/-- The difference `example21MatroidA \ example21MatroidB` has cardinality `2`. -/
theorem example21Matroid_ncard_sdiff :
    (example21MatroidA \ example21MatroidB).ncard = 2 := by
  rw [example21MatroidA_def, example21MatroidB_def, ← image_sdiff (Fin.castSucc_injective 6),
    ncard_image_of_injective _ (Fin.castSucc_injective 6)]
  exact example21_ncard_sdiff

/-- No `6`-embracing exchange sequence of length `q ≤ 2` transforms `example21MatroidA` into
`example21MatroidB` in `example21MatroidOrientation.graphicSignedMatroid`, even when arbitrary
bases of the graphic oriented matroid avoiding `6` are permitted. -/
theorem example21Matroid_no_length_le_two :
    ¬ ∃ (q : ℕ) (T : Fin (q + 1) → Set (Fin 7)),
      q ≤ 2 ∧
      IsEmbracingExchangeSeq (example21MatroidOrientation.graphicSignedMatroid
          example21MatroidGraph_finite_edgeSet)
        6 example21MatroidA example21MatroidB T := by
  rintro ⟨q, T, hq, hT⟩
  rw [isEmbracingExchangeSeq_def] at hT
  obtain ⟨hT0, hTlast, hTemb, hTdiff⟩ := hT
  let S : Fin (q + 1) → Set (Fin 6) := fun i ↦ Fin.castSucc ⁻¹' T i
  have himg : ∀ i : Fin (q + 1), Fin.castSucc '' S i = T i := fun i ↦ by
    have h6 : (6 : Fin 7) ∉ T i := (hTemb i).mem_ground_sdiff.2
    ext e
    simp only [S, mem_image, mem_preimage]
    refine ⟨fun ⟨g, hg, hge⟩ ↦ hge ▸ hg, fun he ↦ ?_⟩
    have hne : e ≠ 6 := fun h ↦ h6 (h ▸ he)
    obtain ⟨g, rfl⟩ := exists_castSucc_of_ne_six hne
    exact ⟨g, he, rfl⟩
  refine example21_no_length_le_two ⟨q, S, hq, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · change Fin.castSucc ⁻¹' T 0 = example21A
    rw [hT0, example21MatroidA_def, preimage_image_eq _ (Fin.castSucc_injective 6)]
  · change Fin.castSucc ⁻¹' T (Fin.last q) = example21B
    rw [hTlast, example21MatroidB_def, preimage_image_eq _ (Fin.castSucc_injective 6)]
  · have hi := hTemb i
    rw [← himg i] at hi
    exact (example21Matroid_isEmbracing_castSucc_iff (S i)).mp hi
  · have hi := hTdiff i
    rw [← himg i.castSucc, ← himg i.succ, image_symmDiff_castSucc,
      ncard_image_of_injective _ (Fin.castSucc_injective 6)] at hi
    exact hi

/-- The explicit 3-step sequence `example21MatroidSeq` is a monotone `6`-embracing exchange
sequence from `example21MatroidA` to `example21MatroidB` in
`example21MatroidOrientation.graphicSignedMatroid`. -/
theorem example21Matroid_three_step_seq :
    IsMonotoneEmbracingSeq (example21MatroidOrientation.graphicSignedMatroid
        example21MatroidGraph_finite_edgeSet)
      6 example21MatroidA example21MatroidB example21MatroidSeq := by
  obtain ⟨h0, hlast, hST, _, hsymm, hmono⟩ := example21_three_step_seq
  rw [isMonotoneEmbracingSeq_def, isEmbracingExchangeSeq_def]
  refine ⟨⟨?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [example21MatroidSeq_apply, h0, example21MatroidA_def]
  · rw [example21MatroidSeq_apply, hlast, example21MatroidB_def]
  · rw [example21MatroidSeq_apply, example21Matroid_isEmbracing_castSucc_iff]; exact hST i
  · rw [example21MatroidSeq_apply, example21MatroidSeq_apply, image_symmDiff_castSucc,
      ncard_image_of_injective _ (Fin.castSucc_injective 6)]; exact hsymm i
  · rw [example21MatroidSeq_apply, example21MatroidSeq_apply, example21MatroidB_def,
      ← image_inter (Fin.castSucc_injective 6), ← image_inter (Fin.castSucc_injective 6),
      ncard_image_of_injective _ (Fin.castSucc_injective 6),
      ncard_image_of_injective _ (Fin.castSucc_injective 6)]; exact hmono i

/-- The `6`-embracing exchange distance between `example21MatroidA` and `example21MatroidB` in
`example21MatroidOrientation.graphicSignedMatroid` equals `3` (strictly exceeding
`|(example21MatroidA \ example21MatroidB)| = 2`). -/
theorem example21Matroid_embracingExchangeDist_eq_three :
    embracingExchangeDist (example21MatroidOrientation.graphicSignedMatroid
        example21MatroidGraph_finite_edgeSet)
      6 example21MatroidA example21MatroidB = 3 := by
  refine le_antisymm ?_ ?_
  · exact embracingExchangeDist_le_of_isEmbracingExchangeSeq
      (isMonotoneEmbracingSeq_iff.mp example21Matroid_three_step_seq).1
  · by_contra hlt
    have hlt' : embracingExchangeDist (example21MatroidOrientation.graphicSignedMatroid
        example21MatroidGraph_finite_edgeSet)
        6 example21MatroidA example21MatroidB < (2 + 1 : ℕ) := by
      simpa using lt_of_not_ge hlt
    obtain ⟨q, T, hq, hT⟩ :=
      (embracingExchangeDist_le_iff_exists (M := example21MatroidOrientation.graphicSignedMatroid
        example21MatroidGraph_finite_edgeSet) 2).mp
        (Order.le_of_lt_add_one hlt')
    exact example21Matroid_no_length_le_two ⟨q, T, hq, hT⟩

end Example21Matroid

end Papers.arxiv_2511_14526
