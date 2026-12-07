module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Embedding Higman-Thompson
   groups of unfolding trees into the Leavitt path algebras", arXiv:2504.01363,
   https://arxiv.org/abs/2504.01363. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01363.OutSplitting
public import Papers.arxiv_2504_01363.VanishingVertex

/-!
# Intended-domain witnesses: 2-loop rose `R_2` and Figure 1 (`\label{fig:placeholder}`)

This module provides unconditional joint intended-domain non-vacuity witnesses on concrete
sinkless rooted graphs from Roman Gorazd, *Embedding Higman-Thompson groups of unfolding trees
into the Leavitt path algebras* (`arXiv:2504.01363v3`):

1. **2-loop rose `R_2`** (`Rose2Vertex`): sinkless 1-vertex 2-loop graph (`HT(T(R_2, base))`
   is Thompson's group `V`), exhibiting a non-trivial swap `rose2SwapRep` whose unitary image
   does not lie in `DU(L_ℤ(R_2, base))`, two non-commuting swaps `rose2Swap12Rep`,
   `rose2Swap23Rep` proving `HT(T(R_2, base))` is non-abelian, and instantiating Theorem 1
   (`rose2Theorem1Witness`).
2. **Figure 1 (`\label{fig:placeholder}`, `main.tex` lines 679–725)** (`Fig1Vertex`): the
   4-vertex, 7-edge graph `(v0, vxx, vxy, vyy)` and vanished 3-vertex, 6-edge graph upon
   vanishing `vxy` (`fig1VanishStarAlgEquiv`, `fig1VanishHTMulEquiv`), instantiating Lemma 11
   (`ch4-lem11`) and Theorem 2.
-/

public section

namespace Papers.arxiv_2504_01363

universe w

open Quiver.RowFiniteLeavittPathAlgebra

section Examples

/-- The single vertex of the 2-loop rose `R_2`. -/
inductive Rose2Vertex : Type
  | base
  deriving DecidableEq

instance instFintypeRose2Vertex : Fintype Rose2Vertex where
  elems := {Rose2Vertex.base}
  complete | .base => Finset.mem_singleton_self _

instance instSubsingletonRose2Vertex : Subsingleton Rose2Vertex where
  allEq | .base, .base => rfl

/-- The 2-loop rose quiver `R_2` with two loops `Bool` (`true = e₁`, `false = e₂`). -/
instance instQuiverRose2Vertex : Quiver.{0} Rose2Vertex where
  Hom _ _ := Bool

instance instFintypeRose2Star (u : Rose2Vertex) : Fintype (Σ w : Rose2Vertex, u ⟶ w) :=
  inferInstanceAs (Fintype (Σ _ : Rose2Vertex, Bool))

instance instFiniteRose2Star (u : Rose2Vertex) : Finite (Σ w : Rose2Vertex, u ⟶ w) :=
  Finite.of_fintype _

instance instNonemptyRose2Star (u : Rose2Vertex) : Nonempty (Σ w : Rose2Vertex, u ⟶ w) :=
  ⟨⟨.base, true⟩⟩

/-- Loop `e₁` (`true`) or `e₂` (`false`) on `R_2`. -/
abbrev rose2Edge (b : Bool) : Rose2Vertex.base ⟶ Rose2Vertex.base := b

/-- Word encoding of a path in `R_2` as a list of `Bool` edges. -/
def rose2PathToList : {w : Rose2Vertex} → Quiver.Path Rose2Vertex.base w → List Bool
  | _, .nil => []
  | _, .cons p b => rose2PathToList p ++ [b]

private theorem rose2PathToList_inj_aux {w₁ : Rose2Vertex}
    (p₁ : Quiver.Path Rose2Vertex.base w₁) :
    ∀ {w₂ : Rose2Vertex} (p₂ : Quiver.Path Rose2Vertex.base w₂),
      rose2PathToList p₁ = rose2PathToList p₂ →
        (⟨w₁, p₁⟩ : RootedPath Rose2Vertex .base) = ⟨w₂, p₂⟩ := by
  induction p₁ with
  | nil =>
    intro w₂ p₂ h
    cases p₂ with
    | nil => rfl
    | cons p₂' b₂ =>
      have hne := congrArg List.length h
      simp [rose2PathToList] at hne
  | @cons u₁ w₁' p₁' b₁ ih =>
    intro w₂ p₂ h
    cases p₂ with
    | nil =>
      have hne := congrArg List.length h
      simp [rose2PathToList] at hne
    | @cons u₂ _ p₂' b₂ =>
      have hw : w₁' = u₂ := Subsingleton.elim _ _
      have hrev := congrArg List.reverse h
      simp only [rose2PathToList, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.cons.injEq] at hrev
      have hsub := ih p₂' (List.reverse_injective hrev.2)
      obtain ⟨rfl, hp⟩ := Sigma.mk.inj hsub
      obtain rfl := eq_of_heq hp
      subst hw
      obtain rfl : b₁ = b₂ := hrev.1
      rfl

theorem rose2PathToList_inj :
    Function.Injective (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) :=
  fun ⟨_, p₁⟩ ⟨_, p₂⟩ h => rose2PathToList_inj_aux p₁ p₂ h

instance instDecidableEqRose2Path : DecidableEq (RootedPath Rose2Vertex .base) :=
  fun p q => decidable_of_iff (rose2PathToList p.2 = rose2PathToList q.2)
    rose2PathToList_inj.eq_iff

private def appendListToRose2Path : {w : Rose2Vertex} →
    Quiver.Path Rose2Vertex.base w → List Bool → Quiver.Path Rose2Vertex.base Rose2Vertex.base
  | w, p, [] => Subsingleton.elim w Rose2Vertex.base ▸ p
  | _, p, b :: bs => appendListToRose2Path (p.cons (rose2Edge b)) bs

private theorem rose2PathToList_comp {w₁ w₂ : Rose2Vertex}
    (p : Quiver.Path Rose2Vertex.base w₁) (s : Quiver.Path w₁ w₂) :
    rose2PathToList (p.comp s) =
      rose2PathToList p ++ rose2PathToList (Subsingleton.elim w₁ _ ▸ s) := by
  induction s with
  | nil =>
    obtain rfl : w₁ = Rose2Vertex.base := Subsingleton.elim _ _
    simp [rose2PathToList]
  | @cons u v s' e ih =>
    rw [Quiver.Path.comp_cons, rose2PathToList, ih]
    obtain rfl : w₁ = Rose2Vertex.base := Subsingleton.elim _ _
    simp [rose2PathToList, List.append_assoc]

private theorem appendListToRose2Path_comp {w : Rose2Vertex}
    (p : Quiver.Path Rose2Vertex.base w) (l : List Bool) :
    appendListToRose2Path p l =
      p.comp (Subsingleton.elim Rose2Vertex.base w ▸ appendListToRose2Path .nil l) := by
  induction l generalizing w p with
  | nil =>
    obtain rfl : w = Rose2Vertex.base := Subsingleton.elim _ _
    rfl
  | cons b bs ih =>
    rw [appendListToRose2Path, ih (p.cons (rose2Edge b))]
    have hstep : appendListToRose2Path Quiver.Path.nil (b :: bs) =
        (Quiver.Path.nil.cons (rose2Edge b)).comp (appendListToRose2Path Quiver.Path.nil bs) :=
      ih (Quiver.Path.nil.cons (rose2Edge b))
    obtain rfl : w = Rose2Vertex.base := Subsingleton.elim _ _
    rw [hstep]
    dsimp only
    exact RootedPath.path_comp_assoc p (Quiver.Path.nil.cons (rose2Edge b))
      (appendListToRose2Path Quiver.Path.nil bs)

private theorem rose2PathToList_appendList {w : Rose2Vertex}
    (p : Quiver.Path Rose2Vertex.base w) (l : List Bool) :
    rose2PathToList (appendListToRose2Path p l) = rose2PathToList p ++ l := by
  induction l generalizing w p with
  | nil =>
    obtain rfl : w = Rose2Vertex.base := Subsingleton.elim _ _
    simp [appendListToRose2Path]
  | cons b bs ih =>
    rw [appendListToRose2Path, ih, rose2PathToList, List.append_assoc, List.singleton_append]

/-- Boolean prefix check on `Bool` lists. -/
def boolPrefix : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && boolPrefix as bs

private theorem boolPrefix_eq_true (l₁ l₂ : List Bool) :
    boolPrefix l₁ l₂ = true ↔ ∃ l : List Bool, l₁ ++ l = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact ⟨fun _ => ⟨l₂, rfl⟩, fun _ => rfl⟩
  | cons a as ih =>
    cases l₂ with
    | nil =>
      constructor
      · intro h; simp [boolPrefix] at h
      · rintro ⟨l, hl⟩; simp at hl
    | cons b bs =>
      simp only [boolPrefix, Bool.and_eq_true, beq_iff_eq, List.cons_append, List.cons.injEq]
      constructor
      · rintro ⟨rfl, h⟩
        obtain ⟨l, rfl⟩ := (ih bs).1 h
        exact ⟨l, rfl, rfl⟩
      · rintro ⟨l, rfl, hl⟩
        exact ⟨rfl, (ih bs).2 ⟨l, hl⟩⟩

theorem isPrefix_rose2_iff (p q : RootedPath Rose2Vertex .base) :
    boolPrefix (rose2PathToList p.2) (rose2PathToList q.2) = true ↔ p ≼ₚ q := by
  rw [boolPrefix_eq_true]
  rcases p with ⟨wp, pp⟩
  rcases q with ⟨wq, pq⟩
  obtain rfl : wp = Rose2Vertex.base := Subsingleton.elim _ _
  obtain rfl : wq = Rose2Vertex.base := Subsingleton.elim _ _
  constructor
  · rintro ⟨l, hl⟩
    refine (IsPrefix.mk_iff pp pq).2 ⟨appendListToRose2Path Quiver.Path.nil l, ?_⟩
    have hinj := @rose2PathToList_inj ⟨.base, pq⟩
      ⟨.base, pp.comp (appendListToRose2Path Quiver.Path.nil l)⟩
      (by
        dsimp only
        rw [← appendListToRose2Path_comp, rose2PathToList_appendList]
        exact hl.symm)
    exact eq_of_heq (Sigma.mk.inj hinj).2
  · intro h
    obtain ⟨s, hs⟩ := (IsPrefix.mk_iff pp pq).1 h
    refine ⟨rose2PathToList s, ?_⟩
    rw [hs]
    exact (rose2PathToList_comp pp s).symm

instance instDecidableRose2IsPrefix (p q : RootedPath Rose2Vertex .base) :
    Decidable (p ≼ₚ q) :=
  decidable_of_iff (boolPrefix (rose2PathToList p.2) (rose2PathToList q.2) = true)
    (isPrefix_rose2_iff p q)

/-- Rooted empty path `ε` on `R_2`. -/
@[expose] def rose2P0 : RootedPath Rose2Vertex .base :=
  RootedPath.nil Rose2Vertex.base

/-- Length-1 loop `e₁` on `R_2`. -/
@[expose] def rose2P1 : RootedPath Rose2Vertex .base :=
  ⟨.base, Quiver.Path.nil.cons (rose2Edge true)⟩

/-- Length-1 loop `e₂` on `R_2`. -/
@[expose] def rose2P2 : RootedPath Rose2Vertex .base :=
  ⟨.base, Quiver.Path.nil.cons (rose2Edge false)⟩

/-- Length-2 path `e₁²` on `R_2`. -/
@[expose] def rose2P11 : RootedPath Rose2Vertex .base :=
  ⟨.base, (Quiver.Path.nil.cons (rose2Edge true)).cons (rose2Edge true)⟩

/-- Length-2 path `e₁ e₂` on `R_2`. -/
@[expose] def rose2P12 : RootedPath Rose2Vertex .base :=
  ⟨.base, (Quiver.Path.nil.cons (rose2Edge true)).cons (rose2Edge false)⟩

/-- Length-2 path `e₂ e₁` on `R_2`. -/
@[expose] def rose2P21 : RootedPath Rose2Vertex .base :=
  ⟨.base, (Quiver.Path.nil.cons (rose2Edge false)).cons (rose2Edge true)⟩

/-- Length-2 path `e₂²` on `R_2`. -/
@[expose] def rose2P22 : RootedPath Rose2Vertex .base :=
  ⟨.base, (Quiver.Path.nil.cons (rose2Edge false)).cons (rose2Edge false)⟩

theorem rose2P1_def :
    rose2P1 = ⟨.base, Quiver.Path.nil.cons (rose2Edge true)⟩ := rfl

theorem rose2P2_def :
    rose2P2 = ⟨.base, Quiver.Path.nil.cons (rose2Edge false)⟩ := rfl

theorem rose2P11_def :
    rose2P11 = ⟨.base, (Quiver.Path.nil.cons (rose2Edge true)).cons (rose2Edge true)⟩ := rfl

theorem rose2P12_def :
    rose2P12 = ⟨.base, (Quiver.Path.nil.cons (rose2Edge true)).cons (rose2Edge false)⟩ := rfl

theorem rose2P21_def :
    rose2P21 = ⟨.base, (Quiver.Path.nil.cons (rose2Edge false)).cons (rose2Edge true)⟩ := rfl

theorem rose2P22_def :
    rose2P22 = ⟨.base, (Quiver.Path.nil.cons (rose2Edge false)).cons (rose2Edge false)⟩ := rfl

private theorem rose2_edge_path_ne {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    (Quiver.Path.nil.cons (rose2Edge b₁) : Quiver.Path Rose2Vertex.base .base) ≠
      Quiver.Path.nil.cons (rose2Edge b₂) := by
  intro heq
  have h1 := congrArg rose2PathToList heq
  simp only [rose2PathToList, List.nil_append, List.cons.injEq, and_true] at h1
  exact h h1

theorem rose2P1_ne_rose2P2 : rose2P1 ≠ rose2P2 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P1, rose2P2, rose2PathToList] at h'

theorem rose2P11_ne_rose2P12 : rose2P11 ≠ rose2P12 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P11, rose2P12, rose2PathToList] at h'

theorem rose2P21_ne_rose2P22 : rose2P21 ≠ rose2P22 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P21, rose2P22, rose2PathToList] at h'

theorem rose2P1_ne_rose2P11 : rose2P1 ≠ rose2P11 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P1, rose2P11, rose2PathToList] at h'

theorem rose2P1_ne_rose2P12 : rose2P1 ≠ rose2P12 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P1, rose2P12, rose2PathToList] at h'

theorem rose2P2_ne_rose2P11 : rose2P2 ≠ rose2P11 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P2, rose2P11, rose2PathToList] at h'

theorem rose2P2_ne_rose2P12 : rose2P2 ≠ rose2P12 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P2, rose2P12, rose2PathToList] at h'

theorem rose2P1_ne_rose2P21 : rose2P1 ≠ rose2P21 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P1, rose2P21, rose2PathToList] at h'

theorem rose2P1_ne_rose2P22 : rose2P1 ≠ rose2P22 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P1, rose2P22, rose2PathToList] at h'

theorem rose2P11_ne_rose2P21 : rose2P11 ≠ rose2P21 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P11, rose2P21, rose2PathToList] at h'

theorem rose2P11_ne_rose2P22 : rose2P11 ≠ rose2P22 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P11, rose2P22, rose2PathToList] at h'

theorem rose2P12_ne_rose2P21 : rose2P12 ≠ rose2P21 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P12, rose2P21, rose2PathToList] at h'

theorem rose2P12_ne_rose2P22 : rose2P12 ≠ rose2P22 := by
  intro h
  have h' := congrArg (fun p : RootedPath Rose2Vertex .base => rose2PathToList p.2) h
  simp [rose2P12, rose2P22, rose2PathToList] at h'

/-- Depth-1 maximal basis `{e₁, e₂}` of the 2-loop rose `R_2`. -/
noncomputable def rose2Basis : MaximalBasis Rose2Vertex .base :=
  (MaximalBasis.root Rose2Vertex.base).simpleExpand rose2P0
    (by rw [MaximalBasis.paths_root]; exact Finset.mem_singleton_self _) ⟨⟨.base, true⟩⟩

theorem rose2Basis_paths : rose2Basis.paths = {rose2P1, rose2P2} := by
  classical
  dsimp only [rose2Basis]
  rw [MaximalBasis.paths_simpleExpand, MaximalBasis.paths_root]
  change (({RootedPath.nil Rose2Vertex.base} : Finset _).erase
        (RootedPath.nil Rose2Vertex.base)) ∪
      Finset.univ.image (fun e : Σ w : Rose2Vertex,
          (RootedPath.nil Rose2Vertex.base).terminus ⟶ w =>
        (RootedPath.nil Rose2Vertex.base).appendEdge e.2) =
    {rose2P1, rose2P2}
  rw [Finset.erase_singleton, Finset.empty_union]
  ext q
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨⟩, b⟩, rfl⟩
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨.base, rose2Edge true⟩, rfl⟩
    · exact ⟨⟨.base, rose2Edge false⟩, rfl⟩

theorem rose2Basis_card : rose2Basis.paths.card = 2 := by
  rw [rose2Basis_paths, Finset.card_pair rose2P1_ne_rose2P2]

/-- Three-leaf maximal basis `{e₁, e₂ e₁, e₂²}` obtained by expanding `rose2Basis` at `e₂`. -/
noncomputable def rose2Basis3 : MaximalBasis Rose2Vertex .base :=
  rose2Basis.simpleExpand rose2P2 (by rw [rose2Basis_paths]; simp) ⟨⟨.base, true⟩⟩

theorem rose2Basis3_paths : rose2Basis3.paths = {rose2P1, rose2P21, rose2P22} := by
  classical
  dsimp only [rose2Basis3]
  rw [MaximalBasis.paths_simpleExpand, rose2Basis_paths]
  have h1 : (({rose2P1, rose2P2} : Finset (RootedPath Rose2Vertex .base)).erase rose2P2) =
      {rose2P1} := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, hq⟩ => hq.resolve_right hne, fun hq => ⟨hq ▸ rose2P1_ne_rose2P2, Or.inl hq⟩⟩
  have h2 : Finset.univ.image (fun e : Σ w : Rose2Vertex, rose2P2.terminus ⟶ w =>
      rose2P2.appendEdge e.2) = {rose2P21, rose2P22} := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨⟩, b⟩, rfl⟩
      cases b
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨.base, rose2Edge true⟩, rfl⟩
      · exact ⟨⟨.base, rose2Edge false⟩, rfl⟩
  rw [h1, h2]
  ext q
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]

/-- Three-leaf maximal basis `{e₂, e₁², e₁ e₂}` obtained by expanding `rose2Basis` at `e₁`. -/
noncomputable def rose2Basis3' : MaximalBasis Rose2Vertex .base :=
  rose2Basis.simpleExpand rose2P1 (by rw [rose2Basis_paths]; simp) ⟨⟨.base, true⟩⟩

theorem rose2Basis3'_paths : rose2Basis3'.paths = {rose2P2, rose2P11, rose2P12} := by
  classical
  dsimp only [rose2Basis3']
  rw [MaximalBasis.paths_simpleExpand, rose2Basis_paths]
  have h1 : (({rose2P1, rose2P2} : Finset (RootedPath Rose2Vertex .base)).erase rose2P1) =
      {rose2P2} := by
    ext q
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, hq⟩ => hq.resolve_left hne,
      fun hq => ⟨hq ▸ rose2P1_ne_rose2P2.symm, Or.inr hq⟩⟩
  have h2 : Finset.univ.image (fun e : Σ w : Rose2Vertex, rose2P1.terminus ⟶ w =>
      rose2P1.appendEdge e.2) = {rose2P11, rose2P12} := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨⟩, b⟩, rfl⟩
      cases b
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨.base, rose2Edge true⟩, rfl⟩
      · exact ⟨⟨.base, rose2Edge false⟩, rfl⟩
  rw [h1, h2]
  ext q
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]

theorem mem_rose2Basis_p1 : rose2P1 ∈ rose2Basis.paths := by
  rw [rose2Basis_paths]; simp

theorem mem_rose2Basis_p2 : rose2P2 ∈ rose2Basis.paths := by
  rw [rose2Basis_paths]; simp

theorem mem_rose2Basis3_p1 : rose2P1 ∈ rose2Basis3.paths := by
  rw [rose2Basis3_paths]; simp

theorem mem_rose2Basis3_p21 : rose2P21 ∈ rose2Basis3.paths := by
  rw [rose2Basis3_paths]; simp

theorem mem_rose2Basis3_p22 : rose2P22 ∈ rose2Basis3.paths := by
  rw [rose2Basis3_paths]; simp

theorem mem_rose2Basis3'_p2 : rose2P2 ∈ rose2Basis3'.paths := by
  rw [rose2Basis3'_paths]; simp

theorem mem_rose2Basis3'_p11 : rose2P11 ∈ rose2Basis3'.paths := by
  rw [rose2Basis3'_paths]; simp

theorem mem_rose2Basis3'_p12 : rose2P12 ∈ rose2Basis3'.paths := by
  rw [rose2Basis3'_paths]; simp

/-- Non-trivial involution representative on `R_2` swapping the two loops `e₁ ↔ e₂`. -/
noncomputable def rose2SwapRep : HigmanThompsonRep Rose2Vertex .base where
  domBasis := rose2Basis
  codBasis := rose2Basis
  bij :=
    { toFun := fun b =>
        if b.1 = rose2P1 then ⟨rose2P2, mem_rose2Basis_p2⟩ else ⟨rose2P1, mem_rose2Basis_p1⟩
      invFun := fun b =>
        if b.1 = rose2P1 then ⟨rose2P2, mem_rose2Basis_p2⟩ else ⟨rose2P1, mem_rose2Basis_p1⟩
      left_inv := fun ⟨b, hb⟩ => by
        have hb' := hb
        rw [rose2Basis_paths, Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with rfl | rfl <;> simp [rose2P1_ne_rose2P2.symm]
      right_inv := fun ⟨b, hb⟩ => by
        have hb' := hb
        rw [rose2Basis_paths, Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with rfl | rfl <;> simp [rose2P1_ne_rose2P2.symm] }
  terminus_eq _ := Subsingleton.elim _ _

private theorem ghostPath_mul_realPath_of_basis_ne
    (B : MaximalBasis Rose2Vertex .base) {b₁ b₂ : RootedPath Rose2Vertex .base}
    (hb₁ : b₁ ∈ B.paths) (hb₂ : b₂ ∈ B.paths) (hne : b₁ ≠ b₂) :
    ghostPath (k := ℤ) b₁.2 * realPath b₂.2 = 0 := by
  rcases b₁ with ⟨w₁, p₁⟩
  rcases b₂ with ⟨w₂, p₂⟩
  rcases ghostPath_mul_realPath_trichotomy (k := ℤ) p₁ p₂ with ⟨t, ht⟩ | ⟨t, ht⟩ | h0
  · exact False.elim (hne (B.independent.eq_of_le hb₁ hb₂ ((IsPrefix.mk_iff p₁ p₂).2 ⟨t, ht⟩)))
  · exact False.elim
      (hne (B.independent.eq_of_le hb₂ hb₁ ((IsPrefix.mk_iff p₂ p₁).2 ⟨t, ht⟩)).symm)
  · exact h0

private theorem rose2_rootedPathPair_congr_right {p₁ p₂ : RootedPath Rose2Vertex .base}
    (hp : p₁ = p₂) {q₁ q₂ : RootedPath Rose2Vertex .base} (hq : q₁ = q₂)
    (h₁ : p₁.terminus = q₁.terminus) (h₂ : p₂.terminus = q₂.terminus) :
    rootedPathPair (R := ℤ) p₁ (rootedPathOfTerminus h₁) =
      rootedPathPair (R := ℤ) p₂ (rootedPathOfTerminus h₂) := by
  subst hp
  subst hq
  rfl

theorem rose2Swap_ne_one : rose2SwapRep.toGroup ≠ 1 := by
  intro h1
  have hu : ((embedHT ℤ rose2SwapRep.toGroup :
      unitary (RootedLeavittPathAlgebra ℤ Rose2Vertex .base)) :
      RootedLeavittPathAlgebra ℤ Rose2Vertex .base) = 1 := by
    rw [h1, map_one, OneMemClass.coe_one]
  rw [embedHT_toGroup, repToUnitary_coe, repToAlgebra_def] at hu
  have hsum : (∑ b : rose2Basis.paths,
      rootedPathPair (R := ℤ) (rose2SwapRep.applyBasis b)
        (rootedPathOfTerminus (rose2SwapRep.terminus_applyBasis b))) =
      rootedPathPair (R := ℤ) rose2P2 rose2P1.2 +
        rootedPathPair (R := ℤ) rose2P1 rose2P2.2 := by
    have huniv : (Finset.univ : Finset rose2Basis.paths) =
        {⟨rose2P1, mem_rose2Basis_p1⟩, ⟨rose2P2, mem_rose2Basis_p2⟩} := by
      ext ⟨b, hb⟩
      have hb' := hb
      rw [rose2Basis_paths, Finset.mem_insert, Finset.mem_singleton] at hb'
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      exact hb'
    rw [huniv, Finset.sum_pair (fun h => rose2P1_ne_rose2P2 (congrArg Subtype.val h))]
    have happ1 : rose2SwapRep.applyBasis ⟨rose2P1, mem_rose2Basis_p1⟩ = rose2P2 := by
      simp [rose2SwapRep, HigmanThompsonRep.applyBasis_def]
    have happ2 : rose2SwapRep.applyBasis ⟨rose2P2, mem_rose2Basis_p2⟩ = rose2P1 := by
      simp [rose2SwapRep, HigmanThompsonRep.applyBasis_def, rose2P1_ne_rose2P2.symm]
    exact congrArg₂ (· + ·) (rose2_rootedPathPair_congr_right happ1 rfl _ (Subsingleton.elim _ _))
      (rose2_rootedPathPair_congr_right happ2 rfl _ (Subsingleton.elim _ _))
  replace hu := hsum.symm.trans hu
  have hmul := congrArg (fun a : RootedLeavittPathAlgebra ℤ Rose2Vertex .base =>
    a.1 * realPath (k := ℤ) rose2P1.2) hu
  rw [RootedLeavittPathAlgebra.val_one, vertex_mul_realPath,
    RootedLeavittPathAlgebra.val_add, add_mul,
    val_rootedPathPair, val_rootedPathPair, mul_assoc (realPath rose2P2.2),
    ghostPath_mul_realPath_self, realPath_mul_vertex, mul_assoc (realPath rose2P1.2),
    ghostPath_mul_realPath_of_basis_ne rose2Basis mem_rose2Basis_p2 mem_rose2Basis_p1
      rose2P1_ne_rose2P2.symm,
    mul_zero, add_zero] at hmul
  have heq : arrow (k := ℤ) (rose2Edge true) = arrow (k := ℤ) (rose2Edge false) := by
    simpa [rose2P1, rose2P2, realPath_cons, realPath_nil, vertex_mul_arrow] using hmul.symm
  have hlin := Fintype.linearIndependent_iff.1
    ((linearIndependent_pathBasisVal ℤ Rose2Vertex).comp
      (fun b : Bool => (.inr (.inl ⟨Rose2Vertex.base, Rose2Vertex.base,
        Quiver.Path.nil.cons (rose2Edge b), ⟨by simp [Quiver.Path.length]⟩⟩) :
          PathBasisElement Rose2Vertex))
      (fun a b hab => by
        cases a <;> cases b
        · rfl
        · have hne := congrArg (fun x : PathBasisElement Rose2Vertex => match x with
            | .inr (.inl ⟨_, _, p, _⟩) => rose2PathToList p
            | _ => []) hab
          simp [rose2PathToList] at hne
        · have hne := congrArg (fun x : PathBasisElement Rose2Vertex => match x with
            | .inr (.inl ⟨_, _, p, _⟩) => rose2PathToList p
            | _ => []) hab
          simp [rose2PathToList] at hne
        · rfl))
  have hsum0 : (∑ b : Bool, (if b then (1 : ℤ) else -1) •
      pathBasisVal ℤ (.inr (.inl ⟨Rose2Vertex.base, Rose2Vertex.base,
        Quiver.Path.nil.cons (rose2Edge b), ⟨by simp [Quiver.Path.length]⟩⟩))) = 0 := by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_true, ite_false, one_smul, neg_one_smul,
      pathBasisVal_inr_inl, realPath_cons, realPath_nil, vertex_mul_arrow, heq, add_neg_cancel]
  have hcontra := hlin (fun b => if b then (1 : ℤ) else -1) hsum0 true
  simp at hcontra

theorem rose2Swap_notMem_diagonal :
    embedHT ℤ rose2SwapRep.toGroup ∉ diagonalUnitarySubgroup Rose2Vertex .base := by
  rw [embedHT_mem_diagonalUnitarySubgroup_iff]
  exact rose2Swap_ne_one

theorem rose2_nontrivial_HT : Nontrivial (HigmanThompsonGroup Rose2Vertex .base) :=
  ⟨⟨rose2SwapRep.toGroup, 1, rose2Swap_ne_one⟩⟩

/-- Swap representative `(e₁ ↔ e₂ e₁)` fixing `e₂²` on the 3-leaf basis `rose2Basis3`. -/
noncomputable def rose2Swap12Rep : HigmanThompsonRep Rose2Vertex .base where
  domBasis := rose2Basis3
  codBasis := rose2Basis3
  bij :=
    { toFun := fun b =>
        if b.1 = rose2P1 then ⟨rose2P21, mem_rose2Basis3_p21⟩
        else if b.1 = rose2P21 then ⟨rose2P1, mem_rose2Basis3_p1⟩
        else ⟨rose2P22, mem_rose2Basis3_p22⟩
      invFun := fun b =>
        if b.1 = rose2P1 then ⟨rose2P21, mem_rose2Basis3_p21⟩
        else if b.1 = rose2P21 then ⟨rose2P1, mem_rose2Basis3_p1⟩
        else ⟨rose2P22, mem_rose2Basis3_p22⟩
      left_inv := fun ⟨b, hb⟩ => by
        have hb' := hb
        rw [rose2Basis3_paths, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with rfl | rfl | rfl <;>
          simp [rose2P1_ne_rose2P21.symm, rose2P1_ne_rose2P22.symm, rose2P21_ne_rose2P22.symm]
      right_inv := fun ⟨b, hb⟩ => by
        have hb' := hb
        rw [rose2Basis3_paths, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with rfl | rfl | rfl <;>
          simp [rose2P1_ne_rose2P21.symm, rose2P1_ne_rose2P22.symm, rose2P21_ne_rose2P22.symm] }
  terminus_eq _ := Subsingleton.elim _ _

/-- Swap representative `(e₂ e₁ ↔ e₂²)` fixing `e₁` on the 3-leaf basis `rose2Basis3`. -/
noncomputable def rose2Swap23Rep : HigmanThompsonRep Rose2Vertex .base where
  domBasis := rose2Basis3
  codBasis := rose2Basis3
  bij :=
    { toFun := fun b =>
        if b.1 = rose2P21 then ⟨rose2P22, mem_rose2Basis3_p22⟩
        else if b.1 = rose2P22 then ⟨rose2P21, mem_rose2Basis3_p21⟩
        else ⟨rose2P1, mem_rose2Basis3_p1⟩
      invFun := fun b =>
        if b.1 = rose2P21 then ⟨rose2P22, mem_rose2Basis3_p22⟩
        else if b.1 = rose2P22 then ⟨rose2P21, mem_rose2Basis3_p21⟩
        else ⟨rose2P1, mem_rose2Basis3_p1⟩
      left_inv := fun ⟨b, hb⟩ => by
        have hb' := hb
        rw [rose2Basis3_paths, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with rfl | rfl | rfl <;>
          simp [rose2P21_ne_rose2P22.symm, rose2P1_ne_rose2P21, rose2P1_ne_rose2P22]
      right_inv := fun ⟨b, hb⟩ => by
        have hb' := hb
        rw [rose2Basis3_paths, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hb'
        rcases hb' with rfl | rfl | rfl <;>
          simp [rose2P21_ne_rose2P22.symm, rose2P1_ne_rose2P21, rose2P1_ne_rose2P22] }
  terminus_eq _ := Subsingleton.elim _ _

private theorem repToAlgebra_basis3_apply {φ : HigmanThompsonRep Rose2Vertex .base}
    (hdom : φ.domBasis = rose2Basis3)
    {b₀ : RootedPath Rose2Vertex .base} (hb₀ : b₀ ∈ rose2Basis3.paths) :
    (repToAlgebra ℤ φ).1 * realPath (k := ℤ) b₀.2 =
      realPath (k := ℤ) (φ.applyBasis ⟨b₀, hdom ▸ hb₀⟩).2 := by
  have aux : ∀ (m n : RootedPath Rose2Vertex .base) (h : m.terminus = n.terminus),
      ghostPath (k := ℤ) (rootedPathOfTerminus h) = ghostPath n.2 := by
    intro ⟨wm, pm⟩ ⟨wn, pn⟩ h
    obtain rfl : wm = wn := Subsingleton.elim _ _
    rw [rootedPathOfTerminus_mk]
  rw [repToAlgebra_def, RootedLeavittPathAlgebra.val_sum, Finset.sum_mul]
  let b' : φ.domBasis.paths := ⟨b₀, hdom ▸ hb₀⟩
  rw [Finset.sum_eq_single b']
  · rw [val_rootedPathPair, mul_assoc,
      aux (φ.applyBasis b') b'.1 (φ.terminus_applyBasis b'),
      ghostPath_mul_realPath_self, realPath_mul_vertex]
  · intro c _ hne
    rw [val_rootedPathPair, mul_assoc]
    have hc_mem : c.1 ∈ rose2Basis3.paths := hdom ▸ c.2
    have hne' : c.1 ≠ b₀ := fun h => hne (Subtype.ext h)
    have hne_val : ghostPath (k := ℤ) c.1.2 * realPath b₀.2 = 0 :=
      ghostPath_mul_realPath_of_basis_ne rose2Basis3 hc_mem hb₀ hne'
    rw [aux (φ.applyBasis c) c.1 (φ.terminus_applyBasis c), hne_val, mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ b'))

theorem rose2_HT_not_comm :
    rose2Swap12Rep.toGroup * rose2Swap23Rep.toGroup ≠
      rose2Swap23Rep.toGroup * rose2Swap12Rep.toGroup := by
  intro hcomm
  have hemb := congrArg (fun g : HigmanThompsonGroup Rose2Vertex .base =>
    ((embedHT ℤ g : unitary _).1 : RootedLeavittPathAlgebra ℤ Rose2Vertex .base).1 *
      realPath (k := ℤ) rose2P1.2) hcomm
  simp only [map_mul, embedHT_toGroup, Submonoid.coe_mul, repToUnitary_coe,
    RootedLeavittPathAlgebra.val_mul] at hemb
  rw [mul_assoc, mul_assoc] at hemb
  have hs23_1 : (repToAlgebra ℤ rose2Swap23Rep).1 * realPath (k := ℤ) rose2P1.2 =
      realPath rose2P1.2 := by
    have h := repToAlgebra_basis3_apply (φ := rose2Swap23Rep) rfl mem_rose2Basis3_p1
    have happ : rose2Swap23Rep.applyBasis ⟨rose2P1, mem_rose2Basis3_p1⟩ = rose2P1 := by
      simp [rose2Swap23Rep, HigmanThompsonRep.applyBasis_def,
        rose2P1_ne_rose2P21, rose2P1_ne_rose2P22]
    rwa [happ] at h
  have hs12_1 : (repToAlgebra ℤ rose2Swap12Rep).1 * realPath (k := ℤ) rose2P1.2 =
      realPath rose2P21.2 := by
    have h := repToAlgebra_basis3_apply (φ := rose2Swap12Rep) rfl mem_rose2Basis3_p1
    have happ : rose2Swap12Rep.applyBasis ⟨rose2P1, mem_rose2Basis3_p1⟩ = rose2P21 := by
      simp [rose2Swap12Rep, HigmanThompsonRep.applyBasis_def]
    rwa [happ] at h
  have hs23_21 : (repToAlgebra ℤ rose2Swap23Rep).1 * realPath (k := ℤ) rose2P21.2 =
      realPath rose2P22.2 := by
    have h := repToAlgebra_basis3_apply (φ := rose2Swap23Rep) rfl mem_rose2Basis3_p21
    have happ : rose2Swap23Rep.applyBasis ⟨rose2P21, mem_rose2Basis3_p21⟩ = rose2P22 := by
      simp [rose2Swap23Rep, HigmanThompsonRep.applyBasis_def]
    rwa [happ] at h
  have hemb' : (repToAlgebra ℤ rose2Swap12Rep).1 *
      ((repToAlgebra ℤ rose2Swap23Rep).1 * realPath (k := ℤ) rose2P1.2) =
      (repToAlgebra ℤ rose2Swap23Rep).1 *
      ((repToAlgebra ℤ rose2Swap12Rep).1 * realPath (k := ℤ) rose2P1.2) := hemb
  rw [hs23_1, hs12_1, hs23_21] at hemb'
  have hlin := Fintype.linearIndependent_iff.1
    ((linearIndependent_pathBasisVal ℤ Rose2Vertex).comp
      (fun b : Bool => (.inr (.inl ⟨Rose2Vertex.base, Rose2Vertex.base,
        (Quiver.Path.nil.cons (rose2Edge false)).cons (rose2Edge b),
        ⟨by simp [Quiver.Path.length]⟩⟩) :
          PathBasisElement Rose2Vertex))
      (fun a b hab => by
        cases a <;> cases b
        · rfl
        · have hne := congrArg (fun x : PathBasisElement Rose2Vertex => match x with
            | .inr (.inl ⟨_, _, p, _⟩) => rose2PathToList p
            | _ => []) hab
          simp [rose2PathToList] at hne
        · have hne := congrArg (fun x : PathBasisElement Rose2Vertex => match x with
            | .inr (.inl ⟨_, _, p, _⟩) => rose2PathToList p
            | _ => []) hab
          simp [rose2PathToList] at hne
        · rfl))
  have hsum0 : (∑ b : Bool, (if b then (1 : ℤ) else -1) •
      pathBasisVal ℤ (.inr (.inl ⟨Rose2Vertex.base, Rose2Vertex.base,
        (Quiver.Path.nil.cons (rose2Edge false)).cons (rose2Edge b),
        ⟨by simp [Quiver.Path.length]⟩⟩))) = 0 := by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_true, ite_false, one_smul, neg_one_smul,
      pathBasisVal_inr_inl]
    change realPath (k := ℤ) rose2P21.2 + (-realPath (k := ℤ) rose2P22.2) = 0
    rw [hemb', add_neg_cancel]
  have hcontra := hlin (fun b => if b then (1 : ℤ) else -1) hsum0 true
  simp at hcontra

/-- Theorem 1 (`ch4-thm2`) instantiated on the 2-loop rose `R_2`. -/
noncomputable def rose2Theorem1Witness :
    HigmanThompsonGroup Rose2Vertex .base ≃* HigmanThompsonGroup Rose2Vertex .base :=
  htMulEquivOfStarAlgEquiv
    (StarAlgEquiv.refl (R := ℤ) (A := RootedLeavittPathAlgebra ℤ Rose2Vertex .base))

/-- Vertex set of Figure 1 (`\label{fig:placeholder}`, `main.tex` lines 679–725):
`v0` (red root), `vxx` (green), `vxy` (blue), `vyy` (yellow). -/
inductive Fig1Vertex : Type
  | v0
  | vxx
  | vxy
  | vyy
  deriving DecidableEq

instance instFintypeFig1Vertex : Fintype Fig1Vertex where
  elems := {.v0, .vxx, .vxy, .vyy}
  complete | .v0 | .vxx | .vxy | .vyy => by simp

/-- Boolean adjacency table of Figure 1 (`\label{fig:placeholder}`). -/
def fig1EdgeBool : Fig1Vertex → Fig1Vertex → Bool
  | .vxx, .vxx | .vxx, .vxy | .vxy, .vyy | .vyy, .vxx
  | .vyy, .vxy | .v0, .vxx | .v0, .vxy => true
  | _, _ => false

/-- Directed edge relation of Figure 1 (`\label{fig:placeholder}`, left subfigure):
`(vxx, vxx)`, `(vxx, vxy)`, `(vxy, vyy)`, `(vyy, vxx)`, `(vyy, vxy)`, `(v0, vxx)`, `(v0, vxy)`. -/
def fig1Edge (a b : Fig1Vertex) : Prop :=
  fig1EdgeBool a b = true

instance instDecidableFig1Edge (a b : Fig1Vertex) : Decidable (fig1Edge a b) :=
  inferInstanceAs (Decidable (fig1EdgeBool a b = true))

/-- Quiver structure on `Fig1Vertex` for Figure 1 (`\label{fig:placeholder}`). -/
instance instQuiverFig1Vertex : Quiver.{0} Fig1Vertex where
  Hom a b := PLift (fig1Edge a b)

instance instFintypeFig1Hom (a b : Fig1Vertex) : Fintype (a ⟶ b) :=
  if h : fig1Edge a b then ⟨{⟨h⟩}, fun ⟨_⟩ => Finset.mem_singleton_self _⟩
  else ⟨∅, fun ⟨h'⟩ => False.elim (h h')⟩

instance instFiniteFig1Star (a : Fig1Vertex) : Finite (Σ b : Fig1Vertex, a ⟶ b) :=
  Finite.of_injective (fun x => x.1) (by
    rintro ⟨b₁, ⟨h₁⟩⟩ ⟨b₂, ⟨h₂⟩⟩ rfl
    rfl)

instance instNonemptyFig1Star (a : Fig1Vertex) : Nonempty (Σ b : Fig1Vertex, a ⟶ b) := by
  cases a
  · exact ⟨⟨.vxx, ⟨rfl⟩⟩⟩
  · exact ⟨⟨.vxx, ⟨rfl⟩⟩⟩
  · exact ⟨⟨.vyy, ⟨rfl⟩⟩⟩
  · exact ⟨⟨.vxx, ⟨rfl⟩⟩⟩

theorem fig1_no_loop_at_blue : IsEmpty (Fig1Vertex.vxy ⟶ Fig1Vertex.vxy) :=
  ⟨fun ⟨h⟩ => Bool.noConfusion h⟩

theorem fig1_edge_card :
    Fintype.card (Σ a b : Fig1Vertex, a ⟶ b) = 7 := by
  have h1 : ∀ a b : Fig1Vertex,
      Fintype.card (a ⟶ b) = if fig1EdgeBool a b = true then 1 else 0 := by
    intro a b
    by_cases h : fig1EdgeBool a b = true
    · rw [ite_eq_left h]
      exact Fintype.card_eq_one_iff.2 ⟨⟨h⟩, fun ⟨_⟩ => rfl⟩
    · rw [ite_eq_right h]
      exact Fintype.card_eq_zero_iff.2 ⟨fun ⟨h'⟩ => h h'⟩
  simp only [Fintype.card_sigma, h1]
  decide

theorem fig1_vanish_edge_card :
    Nat.card (Σ a b : VanishedVertex Fig1Vertex Fig1Vertex.vxy,
      VanishedArrow Fig1Vertex.vxy a b) = 6 := by
  let e : (Σ a b : VanishedVertex Fig1Vertex Fig1Vertex.vxy,
      VanishedArrow Fig1Vertex.vxy a b) ≃ Fin 6 :=
    { toFun := fun
        | ⟨⟨.v0, _⟩, ⟨.vxx, _⟩, .direct _⟩ => 0
        | ⟨⟨.v0, _⟩, ⟨.vyy, _⟩, .via _ _⟩ => 1
        | ⟨⟨.vxx, _⟩, ⟨.vxx, _⟩, .direct _⟩ => 2
        | ⟨⟨.vxx, _⟩, ⟨.vyy, _⟩, .via _ _⟩ => 3
        | ⟨⟨.vyy, _⟩, ⟨.vxx, _⟩, .direct _⟩ => 4
        | ⟨⟨.vyy, _⟩, ⟨.vyy, _⟩, .via _ _⟩ => 5
        | ⟨⟨.v0, _⟩, ⟨.v0, _⟩, .direct h⟩ => False.elim (Bool.noConfusion h.down)
        | ⟨⟨.v0, _⟩, ⟨.v0, _⟩, .via _ h⟩ => False.elim (Bool.noConfusion h.down)
        | ⟨⟨.v0, _⟩, ⟨.vxx, _⟩, .via _ h⟩ => False.elim (Bool.noConfusion h.down)
        | ⟨⟨.v0, _⟩, ⟨.vyy, _⟩, .direct h⟩ => False.elim (Bool.noConfusion h.down)
        | ⟨⟨.v0, _⟩, ⟨.vxy, hv⟩, _⟩ => False.elim (hv rfl)
        | ⟨⟨.vxx, _⟩, ⟨.v0, _⟩, .direct h⟩ => False.elim (Bool.noConfusion h.down)
        | ⟨⟨.vxx, _⟩, ⟨.v0, _⟩, .via _ h⟩ => False.elim (Bool.noConfusion h.down)
        | ⟨⟨.vxx, _⟩, ⟨.vxx, _⟩, .via _ h⟩ => False.elim (Bool.noConfusion h.down)
        | ⟨⟨.vxx, _⟩, ⟨.vyy, _⟩, .direct h⟩ => False.elim (Bool.noConfusion h.down)
        | ⟨⟨.vxx, _⟩, ⟨.vxy, hv⟩, _⟩ => False.elim (hv rfl)
        | ⟨⟨.vyy, _⟩, ⟨.v0, _⟩, .direct h⟩ => False.elim (Bool.noConfusion h.down)
        | ⟨⟨.vyy, _⟩, ⟨.v0, _⟩, .via _ h⟩ => False.elim (Bool.noConfusion h.down)
        | ⟨⟨.vyy, _⟩, ⟨.vxx, _⟩, .via _ h⟩ => False.elim (Bool.noConfusion h.down)
        | ⟨⟨.vyy, _⟩, ⟨.vyy, _⟩, .direct h⟩ => False.elim (Bool.noConfusion h.down)
        | ⟨⟨.vyy, _⟩, ⟨.vxy, hv⟩, _⟩ => False.elim (hv rfl)
        | ⟨⟨.vxy, hv⟩, _, _⟩ => False.elim (hv rfl)
      invFun := fun
        | 0 => ⟨⟨.v0, by decide⟩, ⟨.vxx, by decide⟩, .direct ⟨rfl⟩⟩
        | 1 => ⟨⟨.v0, by decide⟩, ⟨.vyy, by decide⟩, .via ⟨rfl⟩ ⟨rfl⟩⟩
        | 2 => ⟨⟨.vxx, by decide⟩, ⟨.vxx, by decide⟩, .direct ⟨rfl⟩⟩
        | 3 => ⟨⟨.vxx, by decide⟩, ⟨.vyy, by decide⟩, .via ⟨rfl⟩ ⟨rfl⟩⟩
        | 4 => ⟨⟨.vyy, by decide⟩, ⟨.vxx, by decide⟩, .direct ⟨rfl⟩⟩
        | 5 => ⟨⟨.vyy, by decide⟩, ⟨.vyy, by decide⟩, .via ⟨rfl⟩ ⟨rfl⟩⟩
      left_inv := fun
        | ⟨⟨a, ha⟩, ⟨b, hb⟩, .direct ⟨h⟩⟩ => by
          cases a <;> cases b <;>
            (first | exact False.elim (ha rfl) | exact False.elim (hb rfl) |
              exact False.elim (Bool.noConfusion h) | rfl)
        | ⟨⟨a, ha⟩, ⟨b, hb⟩, .via _ ⟨h₂⟩⟩ => by
          cases a <;> cases b <;>
            (first | exact False.elim (ha rfl) | exact False.elim (hb rfl) |
              exact False.elim (Bool.noConfusion h₂) | rfl)
      right_inv := fun i => by fin_cases i <;> rfl }
  exact (Nat.card_congr e).trans (Nat.card_fin 6)

/-- Lemma 11 (`ch4-lem11`) instantiated on Figure 1 (`\label{fig:placeholder}`), vanishing the
blue vertex `vxy`. -/
noncomputable def fig1VanishStarAlgEquiv (R : Type w) [CommRing R] :
    RootedLeavittPathAlgebra R Fig1Vertex .v0 ≃⋆ₐ[R]
      @RootedLeavittPathAlgebra R _ (VanishedVertex Fig1Vertex Fig1Vertex.vxy)
        (vanishVertexQuiver Fig1Vertex.vxy) ⟨.v0, by decide⟩ :=
  vanishVertexStarAlgEquiv R Fig1Vertex.v0 (v := Fig1Vertex.vxy)
    (by decide) fig1_no_loop_at_blue ⟨⟨.vyy, ⟨rfl⟩⟩⟩

/-- Theorem 2 instantiated on Figure 1 (`\label{fig:placeholder}`), proving
`HT(T(G, v0)) ≃* HT(T(G_{vxy}, v0))`. -/
noncomputable def fig1VanishHTMulEquiv :
    HigmanThompsonGroup Fig1Vertex .v0 ≃*
      @HigmanThompsonGroup (VanishedVertex Fig1Vertex Fig1Vertex.vxy)
        (vanishVertexQuiver Fig1Vertex.vxy) ⟨.v0, by decide⟩
        (finite_vanishVertexStar Fig1Vertex.vxy) :=
  vanishVertexHTMulEquiv Fig1Vertex.v0 (v := Fig1Vertex.vxy) (by decide) fig1_no_loop_at_blue

end Examples

end Papers.arxiv_2504_01363
