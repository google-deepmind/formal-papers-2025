module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Torres, Ramavarapu Sreenivas, Richard
   Sowers, "Path Enumeration by Position-Visit Counts in Recombining Trinomial Trees",
   arXiv:2510.02727 (v2), https://arxiv.org/abs/2510.02727v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02727.Tree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Recursive DFS Raw-Path Baselines, Table Buffering, and Step Counts

Formalizes the recursive raw-path baselines, cost bounds, and step-count parity identities of
`arXiv:2510.02727v2` (`main_elsarticle.tex`):

- Recursive DFS path enumeration: `genCombDFS`, `dfsVisitCount`,
  `dfsOutputCost`, deduplication (`genCombDFS_nodup`), exact membership (`mem_genCombDFS_iff`),
  strict ascending lexicographic order (`genCombDFS_sorted`), call-count formulas
  (`dfsVisitCount_eq`, `two_mul_dfsVisitCount_add_one`), and explicit-output runtime upper bound
  (`dfsOutputCost_le`).
- Position-value table baseline:
  `PosBufEntry`, `genCombHashing`, `hashingVisitCount`, exact path-list equivalence
  (`genCombHashing_fst_eq`), buffer-value consistency (`genCombHashing_snd_eq`), and exact
  traversal call count (`hashingVisitCount_eq_dfsVisitCount`).
- Step-count algebra and parity: `upSteps`, `downSteps`, `staySteps`, algebraic relations, upper
  bounds,
  and constructive converse (`exists_walk_with_staySteps`).

## Main declarations

- `genCombDFS`, `mem_genCombDFS_iff`, `genCombDFS_nodup`, `genCombDFS_sorted`
- `dfsVisitCount`, `dfsVisitCount_eq`, `two_mul_dfsVisitCount_add_one`
- `dfsOutputCost`, `dfsOutputCost_le`, `dfsOutputCost_le_four_mul`
- `PosBufEntry`, `genCombHashing`, `genCombHashing_fst_eq`, `genCombHashing_snd_eq`
- `hashingVisitCount`, `hashingVisitCount_eq_dfsVisitCount`
- `upSteps`, `downSteps`, `staySteps`, `upSteps_add_downSteps_add_staySteps`,
  `upSteps_sub_downSteps_eq_endPos`, `parity_staySteps`, `two_mul_upSteps`, `two_mul_downSteps`,
  `staySteps_le`, `upSteps_le`, `downSteps_le`, `exists_walk_with_staySteps`

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2510_02727

/-! ### Recursive DFS Raw-Path Enumeration and Cost Bounds -/

/-- Advance a tree vertex `v` at depth `d` (`d + 1 ≤ D`) by one trinomial step `s`. -/
def dfsNextVertex {D d : ℕ} (hd : d + 1 ≤ D) (v : TreeVertex D)
    (hvd : v.depth = d) (s : TriStep) : TreeVertex D :=
  ⟨(v.pos + s.1, d + 1), hd, by
    have hv := abs_le.mp v.abs_pos_le_depth
    rw [hvd] at hv
    have hs := abs_le.mp s.abs_le_one
    rw [abs_le]
    omega⟩

/-- Position coordinate of `dfsNextVertex hd v hvd s`. -/
theorem dfsNextVertex_pos {D d : ℕ} (hd : d + 1 ≤ D) (v : TreeVertex D)
    (hvd : v.depth = d) (s : TriStep) :
    (dfsNextVertex hd v hvd s).pos = v.pos + s.1 := rfl

/-- Depth coordinate of `dfsNextVertex hd v hvd s`. -/
theorem dfsNextVertex_depth {D d : ℕ} (hd : d + 1 ≤ D) (v : TreeVertex D)
    (hvd : v.depth = d) (s : TriStep) :
    (dfsNextVertex hd v hvd s).depth = d + 1 := rfl

/-- Directed edge from `v` to `dfsNextVertex hd v hvd s` in `trinomialDigraph D`. -/
theorem dfsNextVertex_adj {D d : ℕ} (hd : d + 1 ≤ D) (v : TreeVertex D)
    (hvd : v.depth = d) (s : TriStep) :
    (trinomialDigraph D).Adj v (dfsNextVertex hd v hvd s) := by
  rw [trinomialDigraph_adj]
  refine ⟨?_, ?_⟩
  · change d + 1 = v.depth + 1; omega
  · change |v.pos + s.1 - v.pos| ≤ 1; simpa [add_sub_cancel_left] using s.abs_le_one

private theorem length_vertices_arrowWalk_trinomial {D : ℕ} {u v : TreeVertex D}
    (w : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom u v) :
    (TauCeti.ArrowWalk.vertices w).length + u.depth = v.depth + 1 := by
  induction w with
  | nil => rw [TauCeti.ArrowWalk.vertices_nil, List.length_singleton]; omega
  | @cons y z w e ih =>
    have hstep : z.depth = y.depth + 1 := ((trinomialDigraph_adj y z).mp e.down).1
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.length_append,
      List.length_singleton]
    omega

private theorem vertices_mk_cast {D : ℕ} {endPos : ℤ} {habs : |endPos| ≤ D}
    {v : TreeVertex D} (hv : v = ⟨(endPos, D), le_rfl, habs⟩)
    (w : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom (TreeVertex.root D) v) :
    (⟨endPos, habs, hv ▸ w⟩ : TrinomialWalk D).vertices =
      TauCeti.ArrowWalk.vertices w := by
  cases hv; rfl

private theorem getElem_vertices_pos {D : ℕ} (p : TrinomialWalk D) (i : ℕ)
    (hi : i < p.vertices.length) :
    (p.vertices[i]'hi).pos = p.posProj ⟨i, by rwa [← p.length_vertices]⟩ := rfl

private theorem root_prefix_of_walk {D : ℕ} (p : TrinomialWalk D) :
    TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.nil (TreeVertex.root D) :
      TauCeti.ArrowWalk (trinomialDigraph D).AdjHom (TreeVertex.root D) (TreeVertex.root D)) <+:
      p.vertices := by
  rw [TauCeti.ArrowWalk.vertices_nil]
  cases hp : p.vertices with
  | nil => have hlen := p.length_vertices; rw [hp, List.length_nil] at hlen; omega
  | cons u t =>
    refine ⟨t, ?_⟩
    have hu : u = TreeVertex.root D := by
      have h0 : p.vertices[0]'(by rw [hp]; simp) = u := by simp [hp]
      apply TreeVertex.ext
      · rw [← h0, getElem_vertices_pos]; exact p.posProj_zero
      · rw [← h0]; exact (p.depth_vertices_getElem 0).trans (TreeVertex.root_depth D).symm
    simp [hu]

private theorem isPrefix_vertices_getElem {D : ℕ} {v : TreeVertex D}
    {w : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom (TreeVertex.root D) v}
    {p : TrinomialWalk D} (hpref : TauCeti.ArrowWalk.vertices w <+: p.vertices)
    {i : ℕ} (hiw : i < (TauCeti.ArrowWalk.vertices w).length) :
    p.posProj ⟨i, by
      have hp : p.vertices.length = D + 1 := p.length_vertices
      exact hp ▸ lt_of_lt_of_le hiw hpref.length_le⟩ =
      ((TauCeti.ArrowWalk.vertices w)[i]'hiw).pos :=
  (congrArg TreeVertex.pos (hpref.getElem hiw)).symm

private theorem pos_eq_of_isPrefix_end {D d : ℕ} {v : TreeVertex D} (hvd : v.depth = d)
    {w : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom (TreeVertex.root D) v}
    {p : TrinomialWalk D} (hpref : TauCeti.ArrowWalk.vertices w <+: p.vertices)
    (hd : d < D + 1) :
    p.posProj ⟨d, hd⟩ = v.pos := by
  have hwlen : (TauCeti.ArrowWalk.vertices w).length = d + 1 := by
    have h := length_vertices_arrowWalk_trinomial w
    rw [TreeVertex.root_depth, hvd] at h
    omega
  have hlast := TauCeti.ArrowWalk.vertices_getLast? w
  rw [List.getLast?_eq_getElem?, hwlen, Nat.add_sub_cancel,
    List.getElem?_eq_getElem (by rw [hwlen]; exact Nat.lt_succ_self d)] at hlast
  have hvtx : (TauCeti.ArrowWalk.vertices w)[d]'(by rw [hwlen]; exact Nat.lt_succ_self d) = v :=
    Option.some.inj hlast
  have heq := isPrefix_vertices_getElem hpref (by rw [hwlen]; exact Nat.lt_succ_self d)
  rwa [hvtx] at heq

private theorem step_prefix_of_cons {D d : ℕ} (hd : d + 1 ≤ D) {v : TreeVertex D}
    (hvd : v.depth = d)
    (w : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom (TreeVertex.root D) v)
    {p : TrinomialWalk D} (hpref : TauCeti.ArrowWalk.vertices w <+: p.vertices)
    (s : TriStep) (hs : p.stepInc ⟨d, hd⟩ = s) :
    TauCeti.ArrowWalk.vertices
      (TauCeti.ArrowWalk.cons w ⟨dfsNextVertex_adj hd v hvd s⟩) <+: p.vertices := by
  have hwlen : (TauCeti.ArrowWalk.vertices w).length = d + 1 := by
    have h := length_vertices_arrowWalk_trinomial w
    rw [TreeVertex.root_depth, hvd] at h
    omega
  have hplen : d + 1 < p.vertices.length := by rw [p.length_vertices]; omega
  have hposd : p.posProj ⟨d, by omega⟩ = v.pos := pos_eq_of_isPrefix_end hvd hpref (by omega)
  have hpos_next : p.posProj ⟨d + 1, by omega⟩ = v.pos + s.1 := by
    have hinc := congrArg TriStep.val hs
    rw [p.stepInc_val] at hinc
    change p.posProj ⟨d + 1, by omega⟩ - p.posProj ⟨d, by omega⟩ = s.1 at hinc
    omega
  have hvnext : p.vertices[d + 1]'hplen = dfsNextVertex hd v hvd s := by
    apply TreeVertex.ext
    · rw [getElem_vertices_pos, dfsNextVertex_pos]; exact hpos_next
    · exact p.depth_vertices_getElem ⟨d + 1, by omega⟩
  rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
  rcases hpref with ⟨t, ht⟩
  rcases t with _ | ⟨u, t'⟩
  · have hlen := congrArg List.length ht
    rw [List.append_nil, hwlen, p.length_vertices] at hlen; omega
  · have hu : u = dfsNextVertex hd v hvd s := by
      have hget := congrArg (fun l : List (TreeVertex D) ↦ l[d + 1]?) ht
      rw [List.getElem?_eq_getElem hplen, List.getElem?_append_right (by omega),
        hwlen, Nat.sub_self, List.getElem?_cons_zero] at hget
      exact (Option.some.inj hget).trans hvnext
    refine ⟨t', ?_⟩
    rwa [List.append_assoc, List.singleton_append, ← hu]

/-- Recursive DFS helper exploring all trinomial branches `[-1, 0, 1]` from a valid depth-`d`
prefix walk `w` with `rem = D - d` steps remaining, filtering at depth `D` by `k = kStar`. -/
def dfsAux (D : ℕ) (kStar : ℤ) :
    (rem d : ℕ) → d + rem = D → (v : TreeVertex D) → v.depth = d →
      TauCeti.ArrowWalk (trinomialDigraph D).AdjHom (TreeVertex.root D) v →
      List (TrinomialWalk D)
  | 0, d, hd, v, hvd, w =>
    if v.pos = kStar then
      have hv : v = ⟨(v.pos, D), le_rfl, v.abs_pos_le⟩ :=
        TreeVertex.ext rfl (by rw [hvd, TreeVertex.depth_coe]; omega)
      [⟨v.pos, v.abs_pos_le, hv ▸ w⟩]
    else []
  | rem + 1, d, hd, v, hvd, w =>
    let branch (s : TriStep) : List (TrinomialWalk D) :=
      have hnext : d + 1 ≤ D := by omega
      dfsAux D kStar rem (d + 1) (by omega)
        (dfsNextVertex hnext v hvd s) rfl
        (TauCeti.ArrowWalk.cons w ⟨dfsNextVertex_adj hnext v hvd s⟩)
    branch TriStep.down ++ branch TriStep.stay ++ branch TriStep.up

/-- Exhaustive recursive DFS raw-path generator for depth `D` and target terminal position
`kStar`, exploring child increments in order `(-1, 0, 1)`. -/
def genCombDFS (D : ℕ) (kStar : ℤ) : List (TrinomialWalk D) :=
  dfsAux D kStar D 0 (Nat.zero_add D) (TreeVertex.root D) (TreeVertex.root_depth D)
    (TauCeti.ArrowWalk.nil (TreeVertex.root D))

private theorem mem_dfsAux_iff {D : ℕ} {kStar : ℤ} :
    ∀ (rem d : ℕ) (hd : d + rem = D) (v : TreeVertex D) (hvd : v.depth = d)
      (w : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom (TreeVertex.root D) v)
      (p : TrinomialWalk D),
      p ∈ dfsAux D kStar rem d hd v hvd w ↔
        p.endPos = kStar ∧ TauCeti.ArrowWalk.vertices w <+: p.vertices
  | 0, d, hd, v, hvd, w, p => by
    dsimp only [dfsAux]
    split_ifs with hk
    · have hv : v = ⟨(v.pos, D), le_rfl, v.abs_pos_le⟩ :=
        TreeVertex.ext rfl (by rw [hvd, TreeVertex.depth_coe]; omega)
      have hwlen : (TauCeti.ArrowWalk.vertices w).length = D + 1 := by
        have h := length_vertices_arrowWalk_trinomial w
        rw [TreeVertex.root_depth, hvd] at h; omega
      constructor
      · intro hp
        rw [List.mem_singleton] at hp; subst hp
        refine ⟨hk, ?_⟩
        rw [vertices_mk_cast hv w]
      · rintro ⟨_, hpref⟩
        rw [List.mem_singleton]
        apply TrinomialWalk.ext_vertices
        rw [vertices_mk_cast hv w]
        exact (hpref.eq_of_length (hwlen.trans p.length_vertices.symm)).symm
    · constructor
      · intro hp; simp at hp
      · rintro ⟨hend, hpref⟩
        exfalso; apply hk
        have hlast := pos_eq_of_isPrefix_end hvd hpref (by omega)
        have hdD : (⟨d, by omega⟩ : Fin (D + 1)) = Fin.last D := by
          ext; simp only [Fin.val_last]; omega
        rw [hdD, p.posProj_last, hend] at hlast
        exact hlast.symm
  | rem + 1, d, hd, v, hvd, w, p => by
    dsimp only [dfsAux]
    have hnext : d + 1 ≤ D := by omega
    rw [List.mem_append, List.mem_append,
      mem_dfsAux_iff rem (d + 1) (by omega) _ rfl _ p,
      mem_dfsAux_iff rem (d + 1) (by omega) _ rfl _ p,
      mem_dfsAux_iff rem (d + 1) (by omega) _ rfl _ p]
    constructor
    · rintro ((⟨hend, hpref⟩ | ⟨hend, hpref⟩) | ⟨hend, hpref⟩) <;>
        refine ⟨hend, List.IsPrefix.trans ?_ hpref⟩ <;>
        exact (TauCeti.ArrowWalk.vertices_cons _ _).symm ▸
          List.concat_eq_append.symm ▸ List.prefix_append _ _
    · rintro ⟨hend, hpref⟩
      rcases (p.stepInc ⟨d, hnext⟩).2 with hstep | hstep | hstep
      · left; left
        exact ⟨hend, step_prefix_of_cons hnext hvd w hpref TriStep.down (TriStep.ext hstep)⟩
      · left; right
        exact ⟨hend, step_prefix_of_cons hnext hvd w hpref TriStep.stay (TriStep.ext hstep)⟩
      · right
        exact ⟨hend, step_prefix_of_cons hnext hvd w hpref TriStep.up (TriStep.ext hstep)⟩

/-- `genCombDFS D kStar` contains exactly the walks in `WalksAt D kStar`. -/
theorem mem_genCombDFS_iff {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D} :
    p ∈ genCombDFS D kStar ↔ p ∈ WalksAt D kStar := by
  dsimp only [genCombDFS]
  rw [mem_dfsAux_iff, mem_WalksAt]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, root_prefix_of_walk p⟩⟩

private theorem pathPrec_of_dfsAux_branches {D d : ℕ} {kStar : ℤ}
    {rem : ℕ} (hd : d + (rem + 1) = D) {v : TreeVertex D} (hvd : v.depth = d)
    (w : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom (TreeVertex.root D) v)
    {s₁ s₂ : TriStep} (hs : s₁.1 < s₂.1) {p q : TrinomialWalk D}
    (hp : p ∈ dfsAux D kStar rem (d + 1) (by omega)
      (dfsNextVertex (by omega) v hvd s₁) rfl
      (TauCeti.ArrowWalk.cons w ⟨dfsNextVertex_adj (by omega) v hvd s₁⟩))
    (hq : q ∈ dfsAux D kStar rem (d + 1) (by omega)
      (dfsNextVertex (by omega) v hvd s₂) rfl
      (TauCeti.ArrowWalk.cons w ⟨dfsNextVertex_adj (by omega) v hvd s₂⟩)) :
    pathPrec p q := by
  have hnext : d + 1 ≤ D := by omega
  have hprefP := ((mem_dfsAux_iff rem (d + 1) (by omega) _ rfl _ p).mp hp).2
  have hprefQ := ((mem_dfsAux_iff rem (d + 1) (by omega) _ rfl _ q).mp hq).2
  have hconsPref (s : TriStep) : TauCeti.ArrowWalk.vertices w <+:
      TauCeti.ArrowWalk.vertices
        (TauCeti.ArrowWalk.cons w ⟨dfsNextVertex_adj hnext v hvd s⟩) := by
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    exact List.prefix_append _ _
  have hwP := (hconsPref s₁).trans hprefP
  have hwQ := (hconsPref s₂).trans hprefQ
  have hwlen : (TauCeti.ArrowWalk.vertices w).length = d + 1 := by
    have h := length_vertices_arrowWalk_trinomial w
    rw [TreeVertex.root_depth, hvd] at h; omega
  rw [pathPrec_iff]
  refine ⟨⟨d + 1, by omega⟩, fun i hi ↦ ?_, ?_⟩
  · have hiw : i.1 < (TauCeti.ArrowWalk.vertices w).length := by
      change i.1 < d + 1 at hi; omega
    exact (isPrefix_vertices_getElem hwP hiw).trans (isPrefix_vertices_getElem hwQ hiw).symm
  · have hposP := pos_eq_of_isPrefix_end (dfsNextVertex_depth hnext v hvd s₁) hprefP (by omega)
    have hposQ := pos_eq_of_isPrefix_end (dfsNextVertex_depth hnext v hvd s₂) hprefQ (by omega)
    rw [hposP, hposQ, dfsNextVertex_pos, dfsNextVertex_pos]
    omega

private theorem dfsAux_pairwise (D : ℕ) (kStar : ℤ) :
    ∀ (rem d : ℕ) (hd : d + rem = D) (v : TreeVertex D) (hvd : v.depth = d)
      (w : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom (TreeVertex.root D) v),
      (dfsAux D kStar rem d hd v hvd w).Pairwise pathPrec
  | 0, d, hd, v, hvd, w => by
    dsimp only [dfsAux]; split_ifs <;> simp
  | rem + 1, d, hd, v, hvd, w => by
    dsimp only [dfsAux]
    have hbr (s : TriStep) := dfsAux_pairwise D kStar rem (d + 1) (by omega)
      (dfsNextVertex (by omega) v hvd s) rfl
      (TauCeti.ArrowWalk.cons w ⟨dfsNextVertex_adj (by omega) v hvd s⟩)
    refine List.pairwise_append.mpr
      ⟨List.pairwise_append.mpr ⟨hbr TriStep.down, hbr TriStep.stay, ?_⟩, hbr TriStep.up, ?_⟩
    · exact fun p hp q hq ↦ pathPrec_of_dfsAux_branches hd hvd w (by simp) hp hq
    · intro p hp q hq
      rcases List.mem_append.mp hp with hp | hp
      · exact pathPrec_of_dfsAux_branches hd hvd w (by simp) hp hq
      · exact pathPrec_of_dfsAux_branches hd hvd w (by simp) hp hq

/-- `genCombDFS D kStar` lists walks in strictly ascending lexicographic path order `pathPrec`. -/
theorem genCombDFS_sorted (D : ℕ) (kStar : ℤ) :
    (genCombDFS D kStar).Pairwise pathPrec :=
  dfsAux_pairwise D kStar D 0 (Nat.zero_add D) (TreeVertex.root D) (TreeVertex.root_depth D)
    (TauCeti.ArrowWalk.nil (TreeVertex.root D))

/-- `genCombDFS D kStar` emits each admissible walk at most once (no duplicates). -/
theorem genCombDFS_nodup (D : ℕ) (kStar : ℤ) :
    (genCombDFS D kStar).Nodup :=
  (genCombDFS_sorted D kStar).imp fun {a b} (h : pathPrec a b) (heq : a = b) ↦
    pathPrec_irrefl a (heq ▸ h)

/-- Total number of recursive `DFS` calls made by `genCombDFS D kStar` across all depth levels
`0, ..., D`. -/
def dfsVisitCount : ℕ → ℕ
  | 0 => 1
  | rem + 1 => 1 + 3 * dfsVisitCount rem

/-- Base case `dfsVisitCount 0 = 1`. -/
@[simp] theorem dfsVisitCount_zero : dfsVisitCount 0 = 1 := rfl

/-- Recurrence `dfsVisitCount (D + 1) = 1 + 3 * dfsVisitCount D`. -/
@[simp] theorem dfsVisitCount_succ (D : ℕ) : dfsVisitCount (D + 1) = 1 + 3 * dfsVisitCount D := rfl

/-- Exact geometric-sum formula `∑ d ∈ Finset.range (D + 1), 3 ^ d` for `dfsVisitCount D`. -/
theorem dfsVisitCount_eq (D : ℕ) :
    dfsVisitCount D = ∑ d ∈ Finset.range (D + 1), 3 ^ d := by
  induction D with
  | zero => simp
  | succ d ih =>
    calc
      dfsVisitCount (d + 1) = 1 + 3 * ∑ x ∈ Finset.range (d + 1), 3 ^ x := by
        rw [dfsVisitCount_succ, ih]
      _ = 1 + ∑ x ∈ Finset.range (d + 1), 3 ^ (x + 1) := by
        rw [Finset.mul_sum]; refine congrArg (1 + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = ∑ x ∈ Finset.range (d + 2), 3 ^ x := by
        rw [Finset.sum_range_succ' (fun x ↦ 3 ^ x) (d + 1), pow_zero, add_comm]

/-- Closed-form identity `2 * dfsVisitCount D + 1 = 3 ^ (D + 1)`. -/
theorem two_mul_dfsVisitCount_add_one (D : ℕ) :
    2 * dfsVisitCount D + 1 = 3 ^ (D + 1) := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [dfsVisitCount_succ]
    calc
      2 * (1 + 3 * dfsVisitCount d) + 1 = 3 * (2 * dfsVisitCount d + 1) := by ring
      _ = 3 ^ (d + 2) := by rw [ih]; ring

/-- Explicit-output DFS cost `dfsVisitCount D + (D + 1) * (WalksAt D kStar).card`. -/
noncomputable def dfsOutputCost (D : ℕ) (kStar : ℤ) : ℕ :=
  dfsVisitCount D + (D + 1) * (WalksAt D kStar).card

/-- Definitional expansion of `dfsOutputCost D kStar`. -/
theorem dfsOutputCost_def (D : ℕ) (kStar : ℤ) :
    dfsOutputCost D kStar = dfsVisitCount D + (D + 1) * (WalksAt D kStar).card := rfl

/-- Uniform upper bound `dfsOutputCost D kStar ≤ (D + 3) * 3 ^ D`. -/
theorem dfsOutputCost_le (D : ℕ) (kStar : ℤ) :
    dfsOutputCost D kStar ≤ (D + 3) * 3 ^ D := by
  have hvisit : dfsVisitCount D ≤ 2 * 3 ^ D := by
    have h := two_mul_dfsVisitCount_add_one D; rw [pow_succ'] at h; omega
  have hcard : (WalksAt D kStar).card ≤ 3 ^ D :=
    (Finset.card_le_univ _).trans_eq (TrinomialWalk.card_eq_three_pow D)
  calc
    dfsOutputCost D kStar ≤ 2 * 3 ^ D + (D + 1) * 3 ^ D :=
      Nat.add_le_add hvisit (Nat.mul_le_mul_left (D + 1) hcard)
    _ = (D + 3) * 3 ^ D := by ring

/-- Uniform `O(D * 3 ^ D)` upper bound for `D ≥ 1`: `dfsOutputCost D kStar ≤ 4 * (D * 3 ^ D)`. -/
theorem dfsOutputCost_le_four_mul {D : ℕ} (hD : 1 ≤ D) (kStar : ℤ) :
    dfsOutputCost D kStar ≤ 4 * (D * 3 ^ D) := by
  calc
    dfsOutputCost D kStar ≤ (D + 3) * 3 ^ D := dfsOutputCost_le D kStar
    _ ≤ (4 * D) * 3 ^ D := Nat.mul_le_mul_right _ (by omega)
    _ = 4 * (D * 3 ^ D) := by ring

/-! ### Position-Value Table Path Buffer Baseline -/

/-- Path buffer entry `(key, value)` recording a tree position `key : ℤ` and its looked-up
position value `value : α`. -/
@[ext]
structure PosBufEntry (α : Type*) where
  /-- Position coordinate `k`. -/
  key : ℤ
  /-- Precomputed position value at `k`. -/
  value : α
  deriving DecidableEq

/-- Precompute position values `v` over `[-D, D]` in an indexed lookup table of length
`2 * D + 1`. -/
def precomputePosTable {α : Type*} (D : ℕ) (v : ℤ → α) : List α :=
  List.ofFn fun i : Fin (2 * D + 1) ↦ v ((i.1 : ℤ) - D)

/-- Look up position `k` in a precomputed `[-D, D]` value table. -/
def lookupPosTable {α : Type*} (D : ℕ) (table : List α) (k : ℤ) : Option α :=
  if -(D : ℤ) ≤ k ∧ k ≤ D then table[(k + D).toNat]? else none

private theorem lookupPosTable_precomputePosTable {α : Type*} (D : ℕ) (v : ℤ → α)
    {k : ℤ} (hk : -(D : ℤ) ≤ k ∧ k ≤ D) :
    lookupPosTable D (precomputePosTable D v) k = some (v k) := by
  simp only [lookupPosTable, hk, and_self, ↓reduceIte, precomputePosTable]
  have hlt : (k + D).toNat < (List.ofFn fun i : Fin (2 * D + 1) ↦ v ((i.1 : ℤ) - D)).length := by
    rw [List.length_ofFn]; omega
  rw [List.getElem?_eq_getElem hlt, List.getElem_ofFn]
  have hidx : ((⟨(k + D).toNat, by rw [List.length_ofFn] at hlt; exact hlt⟩ :
      Fin (2 * D + 1)).1 : ℤ) - D = k := by simp; omega
  exact congrArg (fun z ↦ some (v z)) hidx

/-- Table-backed recursive traversal returning pairs `(walk, values)` together with the total
number of `fillBufferAux` calls executed. -/
def fillBufferAux {α : Type*} (D : ℕ) (kStar : ℤ) (table : List α) :
    (rem d : ℕ) → d + rem = D → (vtx : TreeVertex D) → vtx.depth = d →
      TauCeti.ArrowWalk (trinomialDigraph D).AdjHom (TreeVertex.root D) vtx →
      List (PosBufEntry α) →
      List (TrinomialWalk D × List α) × ℕ
  | 0, d, hd, vtx, hvd, w, revBuf =>
    if vtx.pos = kStar then
      have hv : vtx = ⟨(vtx.pos, D), le_rfl, vtx.abs_pos_le⟩ :=
        TreeVertex.ext rfl (by rw [hvd, TreeVertex.depth_coe]; omega)
      ([(⟨vtx.pos, vtx.abs_pos_le, hv ▸ w⟩, revBuf.reverse.map PosBufEntry.value)], 1)
    else ([], 1)
  | rem + 1, d, hd, vtx, hvd, w, revBuf =>
    let branch (s : TriStep) : List (TrinomialWalk D × List α) × ℕ :=
      have hnext : d + 1 ≤ D := by omega
      let nextKey := vtx.pos + s.1
      match lookupPosTable D table nextKey with
      | none => ([], 0)
      | some val =>
        fillBufferAux D kStar table rem (d + 1) (by omega)
          (dfsNextVertex hnext vtx hvd s) rfl
          (TauCeti.ArrowWalk.cons w ⟨dfsNextVertex_adj hnext vtx hvd s⟩)
          (⟨nextKey, val⟩ :: revBuf)
    let rDown := branch TriStep.down
    let rStay := branch TriStep.stay
    let rUp := branch TriStep.up
    (rDown.1 ++ rStay.1 ++ rUp.1, 1 + rDown.2 + rStay.2 + rUp.2)

/-- Table-backed raw-path enumerator using precomputed values `v` on `[-D, D]` and a reusable
path-buffer representation, returning `(walk, value_sequence)` pairs. -/
def genCombHashing {α : Type*} (D : ℕ) (kStar : ℤ) (v : ℤ → α) :
    List (TrinomialWalk D × List α) :=
  let table := precomputePosTable D v
  match lookupPosTable D table 0 with
  | none => []
  | some val0 =>
    (fillBufferAux D kStar table D 0 (Nat.zero_add D) (TreeVertex.root D)
      (TreeVertex.root_depth D) (TauCeti.ArrowWalk.nil (TreeVertex.root D)) [⟨0, val0⟩]).1

/-- Total number of recursive `fillBufferAux` calls made by `genCombHashing D kStar v`. -/
def hashingVisitCount {α : Type*} (D : ℕ) (kStar : ℤ) (v : ℤ → α) : ℕ :=
  let table := precomputePosTable D v
  match lookupPosTable D table 0 with
  | none => 1
  | some val0 =>
    (fillBufferAux D kStar table D 0 (Nat.zero_add D) (TreeVertex.root D)
      (TreeVertex.root_depth D) (TauCeti.ArrowWalk.nil (TreeVertex.root D)) [⟨0, val0⟩]).2

private theorem fillBufferAux_spec {α : Type*} (D : ℕ) (kStar : ℤ) (v : ℤ → α) :
    ∀ (rem d : ℕ) (hd : d + rem = D) (vtx : TreeVertex D) (hvd : vtx.depth = d)
      (w : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom (TreeVertex.root D) vtx)
      (revBuf : List (PosBufEntry α)),
      revBuf.reverse.map PosBufEntry.value = (TauCeti.ArrowWalk.vertices w).map (fun u ↦ v u.pos) →
      let res := fillBufferAux D kStar (precomputePosTable D v) rem d hd vtx hvd w revBuf
      res.1.map Prod.fst = dfsAux D kStar rem d hd vtx hvd w ∧
        (∀ x ∈ res.1, x.2 = List.ofFn fun i : Fin (D + 1) ↦ v (x.1.posProj i)) ∧
        res.2 = dfsVisitCount rem
  | 0, d, hd, vtx, hvd, w, revBuf, hbuf => by
    dsimp only [fillBufferAux, dfsAux, dfsVisitCount]
    split_ifs with hk
    · have hv : vtx = ⟨(vtx.pos, D), le_rfl, vtx.abs_pos_le⟩ :=
        TreeVertex.ext rfl (by rw [hvd, TreeVertex.depth_coe]; omega)
      let p : TrinomialWalk D := ⟨vtx.pos, vtx.abs_pos_le, hv ▸ w⟩
      refine ⟨rfl, ?_, rfl⟩
      intro x hx
      rw [List.mem_singleton] at hx; subst hx; dsimp only
      rw [hbuf, (vertices_mk_cast hv w).symm]
      exact List.ext_getElem (by rw [List.length_map, List.length_ofFn, p.length_vertices])
        fun i hi1 hi2 ↦ by rw [List.getElem_map, List.getElem_ofFn, getElem_vertices_pos]
    · exact ⟨rfl, fun x hx ↦ by simp at hx, rfl⟩
  | rem + 1, d, hd, vtx, hvd, w, revBuf, hbuf => by
    dsimp only [fillBufferAux, dfsAux, dfsVisitCount]
    have hstep (s : TriStep) :
        lookupPosTable D (precomputePosTable D v) (vtx.pos + s.1) = some (v (vtx.pos + s.1)) := by
      apply lookupPosTable_precomputePosTable
      have hv := abs_le.mp vtx.abs_pos_le_depth
      rw [hvd] at hv
      have hs := abs_le.mp s.abs_le_one
      omega
    have hbufNext (s : TriStep) :
        ((⟨vtx.pos + s.1, v (vtx.pos + s.1)⟩ :: revBuf).reverse.map PosBufEntry.value) =
          (TauCeti.ArrowWalk.vertices
            (TauCeti.ArrowWalk.cons w ⟨dfsNextVertex_adj (by omega) vtx hvd s⟩)).map
              (fun u ↦ v u.pos) := by
      rw [List.reverse_cons, List.map_append, List.map_singleton, hbuf,
        TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.map_append,
        List.map_singleton, dfsNextVertex_pos]
    have ih (s : TriStep) := fillBufferAux_spec D kStar v rem (d + 1) (by omega)
      (dfsNextVertex (by omega) vtx hvd s) rfl
      (TauCeti.ArrowWalk.cons w ⟨dfsNextVertex_adj (by omega) vtx hvd s⟩)
      (⟨vtx.pos + s.1, v (vtx.pos + s.1)⟩ :: revBuf) (hbufNext s)
    rcases ih TriStep.down with ⟨hD1, hD2, hD3⟩
    rcases ih TriStep.stay with ⟨hS1, hS2, hS3⟩
    rcases ih TriStep.up with ⟨hU1, hU2, hU3⟩
    rw [hstep TriStep.down, hstep TriStep.stay, hstep TriStep.up]
    dsimp only
    refine ⟨by simp only [List.map_append, hD1, hS1, hU1], ?_, by omega⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hD2 x hx
      · exact hS2 x hx
    · exact hU2 x hx

private theorem fillBufferAux_root_spec {α : Type*} (D : ℕ) (kStar : ℤ) (v : ℤ → α) :
    let table := precomputePosTable D v
    let res := fillBufferAux D kStar table D 0 (Nat.zero_add D) (TreeVertex.root D)
      (TreeVertex.root_depth D) (TauCeti.ArrowWalk.nil (TreeVertex.root D)) [⟨0, v 0⟩]
    lookupPosTable D table 0 = some (v 0) ∧
      res.1.map Prod.fst = genCombDFS D kStar ∧
      (∀ x ∈ res.1, x.2 = List.ofFn fun i : Fin (D + 1) ↦ v (x.1.posProj i)) ∧
      res.2 = dfsVisitCount D :=
  ⟨lookupPosTable_precomputePosTable D v (by omega),
    fillBufferAux_spec D kStar v D 0 (Nat.zero_add D) (TreeVertex.root D)
      (TreeVertex.root_depth D) (TauCeti.ArrowWalk.nil (TreeVertex.root D)) [⟨0, v 0⟩]
      (by simp [TreeVertex.root_pos])⟩

/-- `genCombHashing D kStar v` emits the exact same `TrinomialWalk D` sequence in the exact same
order as `genCombDFS D kStar`. -/
theorem genCombHashing_fst_eq {α : Type*} (D : ℕ) (kStar : ℤ) (v : ℤ → α) :
    (genCombHashing D kStar v).map Prod.fst = genCombDFS D kStar := by
  obtain ⟨h0, h1, _⟩ := fillBufferAux_root_spec D kStar v
  rw [genCombHashing, h0]; exact h1

/-- Every output entry `(p, vals)` of `genCombHashing D kStar v` has buffer values equal to
`List.ofFn fun d ↦ v (p.posProj d)`. -/
theorem genCombHashing_snd_eq {α : Type*} {D : ℕ} {kStar : ℤ} {v : ℤ → α}
    {x : TrinomialWalk D × List α} (hx : x ∈ genCombHashing D kStar v) :
    x.2 = List.ofFn fun d ↦ v (x.1.posProj d) := by
  obtain ⟨h0, _, h2, _⟩ := fillBufferAux_root_spec D kStar v
  rw [genCombHashing, h0] at hx; exact h2 x hx

/-- The table-backed traversal executes the exact same number of recursive calls as
`genCombDFS D kStar`: `hashingVisitCount D kStar v = dfsVisitCount D`. -/
theorem hashingVisitCount_eq_dfsVisitCount {α : Type*} (D : ℕ) (kStar : ℤ) (v : ℤ → α) :
    hashingVisitCount D kStar v = dfsVisitCount D := by
  obtain ⟨h0, _, _, h3⟩ := fillBufferAux_root_spec D kStar v
  rw [hashingVisitCount, h0]; exact h3

/-! ### Step-Count Algebra and Parity -/

/-- Number $j_+$ of upward increments ($+1$) along a depth-`D` trinomial walk `p`. -/
def upSteps {D : ℕ} (p : TrinomialWalk D) : ℕ :=
  (Finset.univ.filter fun d : Fin D ↦ p.stepInc d = TriStep.up).card

/-- Number $j_-$ of downward increments ($-1$) along a depth-`D` trinomial walk `p`. -/
def downSteps {D : ℕ} (p : TrinomialWalk D) : ℕ :=
  (Finset.univ.filter fun d : Fin D ↦ p.stepInc d = TriStep.down).card

/-- Number $j_0$ of horizontal stay increments ($0$) along a depth-`D` trinomial walk `p`. -/
def staySteps {D : ℕ} (p : TrinomialWalk D) : ℕ :=
  (Finset.univ.filter fun d : Fin D ↦ p.stepInc d = TriStep.stay).card

/-- Definitional expansion of `upSteps p`. -/
theorem upSteps_def {D : ℕ} (p : TrinomialWalk D) :
    upSteps p = (Finset.univ.filter fun d : Fin D ↦ p.stepInc d = TriStep.up).card := rfl

/-- Definitional expansion of `downSteps p`. -/
theorem downSteps_def {D : ℕ} (p : TrinomialWalk D) :
    downSteps p = (Finset.univ.filter fun d : Fin D ↦ p.stepInc d = TriStep.down).card := rfl

/-- Definitional expansion of `staySteps p`. -/
theorem staySteps_def {D : ℕ} (p : TrinomialWalk D) :
    staySteps p = (Finset.univ.filter fun d : Fin D ↦ p.stepInc d = TriStep.stay).card := rfl

/-- Characterization of `staySteps p` directly in terms of consecutive equal positions. -/
theorem staySteps_eq_card_posProj {D : ℕ} (p : TrinomialWalk D) :
    staySteps p =
      (Finset.univ.filter fun d : Fin D ↦ p.posProj d.succ = p.posProj d.castSucc).card := by
  rw [staySteps_def]; congr 1; ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, TriStep.ext_iff,
    TrinomialWalk.stepInc_val, TriStep.stay_val]
  omega

private theorem stepInc_ofSteps {D : ℕ} (s : Fin D → TriStep) (d : Fin D) :
    (TrinomialWalk.ofSteps s).stepInc d = s d :=
  congrFun ((TrinomialWalk.walkEquivSteps D).right_inv s) d

/-- Upward step count of `TrinomialWalk.ofSteps s`. -/
@[simp] theorem upSteps_ofSteps {D : ℕ} (s : Fin D → TriStep) :
    upSteps (TrinomialWalk.ofSteps s) =
      (Finset.univ.filter fun d : Fin D ↦ s d = TriStep.up).card := by
  simp [upSteps_def, stepInc_ofSteps]

/-- Downward step count of `TrinomialWalk.ofSteps s`. -/
@[simp] theorem downSteps_ofSteps {D : ℕ} (s : Fin D → TriStep) :
    downSteps (TrinomialWalk.ofSteps s) =
      (Finset.univ.filter fun d : Fin D ↦ s d = TriStep.down).card := by
  simp [downSteps_def, stepInc_ofSteps]

/-- Horizontal stay step count of `TrinomialWalk.ofSteps s`. -/
@[simp] theorem staySteps_ofSteps {D : ℕ} (s : Fin D → TriStep) :
    staySteps (TrinomialWalk.ofSteps s) =
      (Finset.univ.filter fun d : Fin D ↦ s d = TriStep.stay).card := by
  simp [staySteps_def, stepInc_ofSteps]

private theorem triStep_ne_down_up : TriStep.down ≠ TriStep.up := by decide
private theorem triStep_ne_down_stay : TriStep.down ≠ TriStep.stay := by decide
private theorem triStep_ne_stay_up : TriStep.stay ≠ TriStep.up := by decide

/-- Total step count balance: $j_+ + j_- + j_0 = D$. -/
theorem upSteps_add_downSteps_add_staySteps {D : ℕ} (p : TrinomialWalk D) :
    upSteps p + downSteps p + staySteps p = D := by
  have hsum : ∑ d : Fin D, (1 : ℕ) =
      ∑ d : Fin D, ((if p.stepInc d = TriStep.up then 1 else 0) +
        (if p.stepInc d = TriStep.down then 1 else 0) +
        (if p.stepInc d = TriStep.stay then 1 else 0)) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rcases (p.stepInc d).2 with h | h | h
    · simp [show p.stepInc d = TriStep.down from TriStep.ext h,
        triStep_ne_down_up, triStep_ne_down_stay]
    · simp [show p.stepInc d = TriStep.stay from TriStep.ext h,
        triStep_ne_stay_up, triStep_ne_down_stay.symm]
    · simp [show p.stepInc d = TriStep.up from TriStep.ext h,
        triStep_ne_down_up.symm, triStep_ne_stay_up.symm]
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
  simpa [upSteps_def, downSteps_def, staySteps_def] using hsum.symm

/-- Net displacement balance: $j_+ - j_- = k^*$. -/
theorem upSteps_sub_downSteps_eq_endPos {D : ℕ} (p : TrinomialWalk D) :
    (upSteps p : ℤ) - (downSteps p : ℤ) = p.endPos := by
  have hwalk : p = TrinomialWalk.ofSteps p.stepInc :=
    ((TrinomialWalk.walkEquivSteps D).left_inv p).symm
  have hend : p.endPos = ∑ d : Fin D, (p.stepInc d).1 := by
    conv_lhs => rw [hwalk]
    exact TrinomialWalk.endPos_ofSteps p.stepInc
  have hsum : ∑ d : Fin D, (p.stepInc d).1 =
      ∑ d : Fin D, ((if p.stepInc d = TriStep.up then (1 : ℤ) else 0) -
        (if p.stepInc d = TriStep.down then 1 else 0)) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rcases (p.stepInc d).2 with h | h | h
    · rw [show p.stepInc d = TriStep.down from TriStep.ext h]; simp [triStep_ne_down_up]
    · rw [show p.stepInc d = TriStep.stay from TriStep.ext h]
      simp [triStep_ne_stay_up, triStep_ne_down_stay.symm]
    · rw [show p.stepInc d = TriStep.up from TriStep.ext h]; simp [triStep_ne_down_up.symm]
  rw [hend, hsum, Finset.sum_sub_distrib]
  simp [upSteps_def, downSteps_def]

/-- Parity compatibility of stay counts: $(D + k^* - j_0) \equiv 0 \pmod 2$. -/
theorem parity_staySteps {D : ℕ} (p : TrinomialWalk D) :
    ((D : ℤ) + p.endPos - (staySteps p : ℤ)) % 2 = 0 := by
  have htot := upSteps_add_downSteps_add_staySteps p
  have hdiff := upSteps_sub_downSteps_eq_endPos p
  have heq : (D : ℤ) + p.endPos - (staySteps p : ℤ) = 2 * (upSteps p : ℤ) := by omega
  rw [heq]; omega

/-- Explicit formula $2 j_+ = D + k^* - j_0$. -/
theorem two_mul_upSteps {D : ℕ} (p : TrinomialWalk D) :
    2 * (upSteps p : ℤ) = (D : ℤ) + p.endPos - (staySteps p : ℤ) := by
  have htot := upSteps_add_downSteps_add_staySteps p
  have hdiff := upSteps_sub_downSteps_eq_endPos p; omega

/-- Explicit formula $2 j_- = D - k^* - j_0$. -/
theorem two_mul_downSteps {D : ℕ} (p : TrinomialWalk D) :
    2 * (downSteps p : ℤ) = (D : ℤ) - p.endPos - (staySteps p : ℤ) := by
  have htot := upSteps_add_downSteps_add_staySteps p
  have hdiff := upSteps_sub_downSteps_eq_endPos p; omega

/-- Upper bound $j_0 \le D - |k^*|$ on the number of horizontal stay steps. -/
theorem staySteps_le {D : ℕ} (p : TrinomialWalk D) :
    staySteps p ≤ D - p.endPos.natAbs := by
  have htot := upSteps_add_downSteps_add_staySteps p
  have hdiff := upSteps_sub_downSteps_eq_endPos p
  have habs : (p.endPos.natAbs : ℤ) = |p.endPos| := Int.natCast_natAbs p.endPos; omega

/-- Upper bound $j_+ \le \lfloor (D + k^*) / 2 \rfloor$ on upward steps. -/
theorem upSteps_le {D : ℕ} (p : TrinomialWalk D) :
    upSteps p ≤ ((D : ℤ) + p.endPos).toNat / 2 := by
  have h2 := two_mul_upSteps p; have habs := abs_le.mp p.abs_endPos_le; omega

/-- Upper bound $j_- \le \lfloor (D - k^*) / 2 \rfloor$ on downward steps. -/
theorem downSteps_le {D : ℕ} (p : TrinomialWalk D) :
    downSteps p ≤ ((D : ℤ) - p.endPos).toNat / 2 := by
  have h2 := two_mul_downSteps p; have habs := abs_le.mp p.abs_endPos_le; omega

private theorem card_fin_Ico {D a b : ℕ} (hb : b ≤ D) :
    (Finset.univ.filter fun d : Fin D ↦ a ≤ d.1 ∧ d.1 < b).card = b - a := by
  have hcard : (Finset.univ.filter fun d : Fin D ↦ a ≤ d.1 ∧ d.1 < b) =
      Finset.attachFin (Finset.Ico a b) (fun x hx ↦ by
        rw [Finset.mem_Ico] at hx; omega) := by ext d; simp
  rw [hcard, Finset.card_attachFin, Nat.card_Ico]

/-- Converse realizability of admissible stay counts: any `j0 ≤ D - |kStar|` matching the parity of
`D + kStar` is achieved as `staySteps p` by some walk `p ∈ WalksAt D kStar`. -/
theorem exists_walk_with_staySteps {D : ℕ} {kStar : ℤ} {j0 : ℕ}
    (habs : |kStar| ≤ (D : ℤ)) (hj0 : j0 ≤ D - kStar.natAbs)
    (hpar : ((D : ℤ) + kStar - (j0 : ℤ)) % 2 = 0) :
    ∃ p ∈ WalksAt D kStar, staySteps p = j0 := by
  have hk_abs : (kStar.natAbs : ℤ) = |kStar| := Int.natCast_natAbs kStar
  have habs' := abs_le.mp habs
  let jPlus : ℕ := ((D : ℤ) + kStar - (j0 : ℤ)).toNat / 2
  let jMinus : ℕ := ((D : ℤ) - kStar - (j0 : ℤ)).toNat / 2
  have hsum : jPlus + jMinus + j0 = D := by omega
  have hdiff : (jPlus : ℤ) - (jMinus : ℤ) = kStar := by omega
  let s : Fin D → TriStep := fun d ↦
    if d.1 < jPlus then TriStep.up
    else if d.1 < jPlus + jMinus then TriStep.down else TriStep.stay
  have hup : upSteps (TrinomialWalk.ofSteps s) = jPlus := by
    rw [upSteps_ofSteps, show (Finset.univ.filter fun d : Fin D ↦ s d = TriStep.up) =
      Finset.univ.filter fun d : Fin D ↦ 0 ≤ d.1 ∧ d.1 < jPlus by
        ext d; simp only [mem_filter, mem_univ, true_and, Nat.zero_le, s]
        split_ifs <;> simp [triStep_ne_down_up, triStep_ne_stay_up] <;> omega,
      card_fin_Ico (by omega), Nat.sub_zero]
  have hdown : downSteps (TrinomialWalk.ofSteps s) = jMinus := by
    rw [downSteps_ofSteps, show (Finset.univ.filter fun d : Fin D ↦ s d = TriStep.down) =
      Finset.univ.filter fun d : Fin D ↦ jPlus ≤ d.1 ∧ d.1 < jPlus + jMinus by
        ext d; simp only [mem_filter, mem_univ, true_and, s]
        split_ifs <;> simp [triStep_ne_down_up.symm, triStep_ne_down_stay.symm] <;> omega,
      card_fin_Ico (by omega), Nat.add_sub_cancel_left]
  have hstay : staySteps (TrinomialWalk.ofSteps s) = j0 := by
    rw [staySteps_ofSteps, show (Finset.univ.filter fun d : Fin D ↦ s d = TriStep.stay) =
      Finset.univ.filter fun d : Fin D ↦ jPlus + jMinus ≤ d.1 ∧ d.1 < D by
        ext d; simp only [mem_filter, mem_univ, true_and, Fin.isLt, and_true, s]
        split_ifs <;> simp [triStep_ne_stay_up.symm, triStep_ne_down_stay] <;> omega,
      card_fin_Ico le_rfl]
    omega
  refine ⟨TrinomialWalk.ofSteps s, ?_, hstay⟩
  rw [mem_WalksAt, ← upSteps_sub_downSteps_eq_endPos, hup, hdown, hdiff]

end Papers.arxiv_2510_02727

end
