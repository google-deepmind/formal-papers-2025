module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giordano Colli, "Monitoring graph edges via
   shortest paths: computational complexity and approximation algorithms", arXiv:2506.12021,
   https://arxiv.org/abs/2506.12021. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12021.Defs
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Graph Gadgets for Vertex Cover to MEG-Set Reductions (`arXiv:2506.12021`)

Formalizes the universal-vertex diameter-`2` augmentation $H_s$ (`main.tex:178, 323-332`), the
Section 4.1 graph construction (`\label{construction}`, `main.tex:179-239`), the Section 5
replicated graph construction (`\label{replication construction}`, `main.tex:335-405`), and the four
key correspondence lemmas:
* Lemma 4.3 (`\label{vertexCoverToMeg}`, `main.tex:241-257`),
* Lemma 4.4 (`\label{megToVertexCover}`, `main.tex:260-272`),
* Lemma 5.1 (`\label{VertexCovertToMegReplicated}`, `main.tex:409-417`),
* Lemma 5.2 (`\label{MegToVertexCoverReplicated}`, `main.tex:419-425`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2506_12021.addUniversal`: adding a universal vertex `none` to a simple graph.
* `Papers.arxiv_2506_12021.MegVertex`: vertex type for the `c`-replicated MEG gadget.
* `Papers.arxiv_2506_12021.replicatedMegGadget`: the `c`-replicated MEG gadget (`main.tex:345`).
* `Papers.arxiv_2506_12021.megGadget`: the `c = 1` MEG gadget (`main.tex:189`).

## Main results

* `Papers.arxiv_2506_12021.connected_addUniversal`,
  `Papers.arxiv_2506_12021.edist_addUniversal_le_two`,
  `Papers.arxiv_2506_12021.vertexCoverNum_addUniversal`: properties of $H_s$.
* `Papers.arxiv_2506_12021.vertexCoverToMegReplicated`,
  `Papers.arxiv_2506_12021.megToVertexCoverReplicated`: Lemmas 5.1 and 5.2.
* `Papers.arxiv_2506_12021.vertexCoverToMeg`,
  `Papers.arxiv_2506_12021.megToVertexCover`: Lemmas 4.3 and 4.4.
-/

public section

namespace Papers.arxiv_2506_12021

open PaperLib

universe u

/-! ### Adding a Universal Vertex (`H_s`, `main.tex:178, 323-332`) -/

/-- Adding a universal vertex `none` adjacent to every vertex `some v` of `H`. -/
def addUniversal {V : Type u} (H : _root_.SimpleGraph V) : _root_.SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => H.Adj u v
  symm := ⟨by
    rintro (⟨⟩ | u) (⟨⟩ | v) h
    · exact h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (⟨⟩ | u)
    · exact id
    · exact H.loopless.irrefl u⟩

@[simp]
theorem addUniversal_adj_none_some {V : Type u} (H : _root_.SimpleGraph V) (v : V) :
    (addUniversal H).Adj none (some v) := by
  trivial

@[simp]
theorem addUniversal_adj_some_none {V : Type u} (H : _root_.SimpleGraph V) (v : V) :
    (addUniversal H).Adj (some v) none := by
  trivial

@[simp]
theorem addUniversal_adj_some_some {V : Type u} (H : _root_.SimpleGraph V) (u v : V) :
    (addUniversal H).Adj (some u) (some v) ↔ H.Adj u v := by
  rfl

/-- `addUniversal H` is always connected. -/
theorem connected_addUniversal {V : Type u} (H : _root_.SimpleGraph V) :
    (addUniversal H).Connected := by
  have : Nonempty (Option V) := ⟨none⟩
  refine ⟨fun x y => ?_⟩
  have hnone : ∀ z : Option V, (addUniversal H).Reachable none z := by
    rintro (⟨⟩ | v)
    · exact _root_.SimpleGraph.Reachable.refl none
    · exact (addUniversal_adj_none_some H v).reachable
  exact (hnone x).symm.trans (hnone y)

/-- Every pair of vertices in `addUniversal H` is at extended distance at most `2`. -/
theorem edist_addUniversal_le_two {V : Type u} (H : _root_.SimpleGraph V) (x y : Option V) :
    (addUniversal H).edist x y ≤ 2 := by
  cases x with
  | none =>
    cases y with
    | none => simp
    | some v =>
      exact (_root_.SimpleGraph.edist_le
        (.cons (addUniversal_adj_none_some H v) .nil)).trans (by norm_num)
  | some u =>
    cases y with
    | none =>
      exact (_root_.SimpleGraph.edist_le
        (.cons (addUniversal_adj_some_none H u) .nil)).trans (by norm_num)
    | some v =>
      exact _root_.SimpleGraph.edist_le
        (.cons (addUniversal_adj_some_none H u) (.cons (addUniversal_adj_none_some H v) .nil))

/-- Adding `none` to `some '' VC` turns a vertex cover of `H` into a vertex cover of
`addUniversal H`. -/
theorem isVertexCover_addUniversal_insert {V : Type u} {H : _root_.SimpleGraph V} {VC : Set V}
    (hVC : H.IsVertexCover VC) :
    (addUniversal H).IsVertexCover (insert none (some '' VC)) := by
  intro x y hxy
  cases x with
  | none => exact Or.inl (Set.mem_insert none _)
  | some u =>
    cases y with
    | none => exact Or.inr (Set.mem_insert none _)
    | some v =>
      have huv : H.Adj u v := (addUniversal_adj_some_some H u v).1 hxy
      rcases hVC huv with hu | hv
      · exact Or.inl (Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩)
      · exact Or.inr (Set.mem_insert_of_mem _ ⟨v, hv, rfl⟩)

/-- Restricting a vertex cover of `addUniversal H` to `V` yields a vertex cover of `H`. -/
theorem isVertexCover_preimage_of_addUniversal {V : Type u} {H : _root_.SimpleGraph V}
    {C : Set (Option V)} (hC : (addUniversal H).IsVertexCover C) :
    H.IsVertexCover (some ⁻¹' C) := by
  intro u v huv
  exact hC ((addUniversal_adj_some_some H u v).2 huv)

/-- On any nonempty finite graph `H`, adding a universal vertex increases the vertex cover number
by exactly `1` (`main.tex:178, 468`). -/
theorem vertexCoverNum_addUniversal {V : Type u} [Finite V] [Nonempty V]
    (H : _root_.SimpleGraph V) :
    (addUniversal H).vertexCoverNum = H.vertexCoverNum + 1 := by
  classical
  have := Fintype.ofFinite V
  apply le_antisymm
  · obtain ⟨VC, hVC_card, hVC⟩ := H.vertexCoverNum_exists
    have hcov := isVertexCover_addUniversal_insert hVC
    calc
      (addUniversal H).vertexCoverNum ≤ (insert none (some '' VC)).encard :=
        hcov.vertexCoverNum_le
      _ = (some '' VC).encard + 1 := by
        rw [Set.encard_insert_of_notMem]
        simp
      _ = VC.encard + 1 := by rw [(Option.some_injective V).encard_image VC]
      _ = H.vertexCoverNum + 1 := by rw [hVC_card]
  · obtain ⟨C, hC_card, hC⟩ := (addUniversal H).vertexCoverNum_exists
    rw [← hC_card]
    by_cases hnone : none ∈ C
    · have hcov : H.IsVertexCover (some ⁻¹' C) := isVertexCover_preimage_of_addUniversal hC
      have hdecomp : C = insert none (some '' (some ⁻¹' C)) := by
        ext x
        cases x with
        | none => simp [hnone]
        | some v => simp
      calc
        H.vertexCoverNum + 1 ≤ (some ⁻¹' C).encard + 1 := add_le_add_left hcov.vertexCoverNum_le 1
        _ = (some '' (some ⁻¹' C)).encard + 1 := by
          rw [(Option.some_injective V).encard_image]
        _ = (insert none (some '' (some ⁻¹' C))).encard := by
          rw [Set.encard_insert_of_notMem]
          simp
        _ = C.encard := by rw [← hdecomp]
    · have hall : ∀ v : V, some v ∈ C := fun v =>
        (hC (addUniversal_adj_none_some H v)).resolve_left hnone
      have hsub : some '' (Set.univ : Set V) ⊆ C := by
        rintro _ ⟨v, -, rfl⟩
        exact hall v
      have hlt : H.vertexCoverNum < ENat.card V := H.vertexCoverNum_lt_card
      have hle : H.vertexCoverNum + 1 ≤ ENat.card V := Order.add_one_le_of_lt hlt
      calc
        H.vertexCoverNum + 1 ≤ ENat.card V := hle
        _ = (Set.univ : Set V).encard := (Set.encard_univ V).symm
        _ = (some '' (Set.univ : Set V)).encard :=
          ((Option.some_injective V).encard_image _).symm
        _ ≤ C.encard := Set.encard_le_encard hsub

/-! ### Replicated MEG Gadget (`main.tex:189-196, 335-352`) -/

/-- Vertex type for the `c`-replicated MEG gadget constructed from a graph on `V`:
`c` copies `copy i v`, two pendant layers `prime v` ($L'$) and `dprime v` ($L''$), and the
shortcut vertices `star` ($v_*$) and `starPrime` ($v_*'$). -/
inductive MegVertex (V : Type u) (c : ℕ) : Type u
  | copy (i : Fin c) (v : V)
  | prime (v : V)
  | dprime (v : V)
  | star
  | starPrime
  deriving DecidableEq

/-- Equivalence between `MegVertex V c` and a standard sum/product type. -/
def megVertexEquiv (V : Type u) (c : ℕ) :
    MegVertex V c ≃ (Fin c × V) ⊕ V ⊕ V ⊕ Bool where
  toFun
    | .copy i v => Sum.inl (i, v)
    | .prime v => Sum.inr (Sum.inl v)
    | .dprime v => Sum.inr (Sum.inr (Sum.inl v))
    | .star => Sum.inr (Sum.inr (Sum.inr false))
    | .starPrime => Sum.inr (Sum.inr (Sum.inr true))
  invFun
    | Sum.inl (i, v) => .copy i v
    | Sum.inr (Sum.inl v) => .prime v
    | Sum.inr (Sum.inr (Sum.inl v)) => .dprime v
    | Sum.inr (Sum.inr (Sum.inr false)) => .star
    | Sum.inr (Sum.inr (Sum.inr true)) => .starPrime
  left_inv := by rintro (⟨i, v⟩ | v | v | ⟨⟩ | ⟨⟩) <;> rfl
  right_inv := by rintro (⟨i, v⟩ | v | v | ⟨⟩ | ⟨⟩) <;> rfl

instance instFintypeMegVertex {V : Type u} [Fintype V] {c : ℕ} : Fintype (MegVertex V c) :=
  Fintype.ofEquiv _ (megVertexEquiv V c).symm

/-- Cardinality of `MegVertex V c` is `(c + 2) * |V| + 2`. -/
theorem card_megVertex {V : Type u} [Fintype V] (c : ℕ) :
    Fintype.card (MegVertex V c) = (c + 2) * Fintype.card V + 2 := by
  rw [Fintype.card_congr (megVertexEquiv V c)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- The `c`-replicated MEG gadget (`main.tex:345-352`): `c` disjoint copies of `F`, with every
`copy i v` adjacent to `prime v`, every `prime v` adjacent to `dprime v` and `star`, and `star`
adjacent to `starPrime`. -/
def replicatedMegGadget {V : Type u} (F : _root_.SimpleGraph V) (c : ℕ) :
    _root_.SimpleGraph (MegVertex V c) where
  Adj
    | .copy i u, .copy j v => i = j ∧ F.Adj u v
    | .copy _ v, .prime w => v = w
    | .prime w, .copy _ v => w = v
    | .prime v, .dprime w => v = w
    | .dprime w, .prime v => w = v
    | .star, .prime _ => True
    | .prime _, .star => True
    | .star, .starPrime => True
    | .starPrime, .star => True
    | _, _ => False
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> first | exact False.elim h | trivial | exact h.symm |
      exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro a h
    cases a with
    | copy i v => exact F.loopless.irrefl v h.2
    | prime v => exact h
    | dprime v => exact h
    | star => exact h
    | starPrime => exact h⟩

/-- The Section 4.1 MEG gadget (`main.tex:189-196`), obtained as the `c = 1` instance of
`replicatedMegGadget`. -/
abbrev megGadget {V : Type u} (H : _root_.SimpleGraph V) : _root_.SimpleGraph (MegVertex V 1) :=
  replicatedMegGadget H 1

/-- Adjacency characterization of `replicatedMegGadget`. -/
theorem replicatedMegGadget_adj_copy_copy {V : Type u} {F : _root_.SimpleGraph V} {c : ℕ}
    {i j : Fin c} {u v : V} :
    (replicatedMegGadget F c).Adj (.copy i u) (.copy j v) ↔ i = j ∧ F.Adj u v := by
  rfl

@[simp]
theorem replicatedMegGadget_adj_copy_prime {V : Type u} {F : _root_.SimpleGraph V} {c : ℕ}
    (i : Fin c) (v w : V) :
    (replicatedMegGadget F c).Adj (.copy i v) (.prime w) ↔ v = w := by
  rfl

@[simp]
theorem replicatedMegGadget_adj_prime_dprime {V : Type u} {F : _root_.SimpleGraph V} {c : ℕ}
    (v w : V) :
    (replicatedMegGadget F c).Adj (.prime v) (.dprime w) ↔ v = w := by
  rfl

@[simp]
theorem replicatedMegGadget_adj_star_prime {V : Type u} {F : _root_.SimpleGraph V} {c : ℕ}
    (v : V) :
    (replicatedMegGadget F c).Adj .star (.prime v) := by
  trivial

@[simp]
theorem replicatedMegGadget_adj_star_starPrime {V : Type u} {F : _root_.SimpleGraph V} {c : ℕ} :
    (replicatedMegGadget F c).Adj .star .starPrime := by
  trivial

/-- Full adjacency characterization of `replicatedMegGadget`. -/
theorem replicatedMegGadget_adj_iff {V : Type u} {F : _root_.SimpleGraph V} {c : ℕ}
    {a b : MegVertex V c} :
    (replicatedMegGadget F c).Adj a b ↔
      (∃ i u v, F.Adj u v ∧ a = .copy i u ∧ b = .copy i v) ∨
      (∃ i v, (a = .copy i v ∧ b = .prime v) ∨ (a = .prime v ∧ b = .copy i v)) ∨
      (∃ v, (a = .prime v ∧ b = .dprime v) ∨ (a = .dprime v ∧ b = .prime v)) ∨
      (∃ v, (a = .star ∧ b = .prime v) ∨ (a = .prime v ∧ b = .star)) ∨
      ((a = .star ∧ b = .starPrime) ∨ (a = .starPrime ∧ b = .star)) := by
  constructor
  · intro h
    cases a <;> cases b <;> try exact False.elim h
    · rcases h with ⟨rfl, huv⟩; exact Or.inl ⟨_, _, _, huv, rfl, rfl⟩
    · subst h; exact Or.inr (Or.inl ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩)
    · subst h; exact Or.inr (Or.inl ⟨_, _, Or.inr ⟨rfl, rfl⟩⟩)
    · subst h; exact Or.inr (Or.inr (Or.inl ⟨_, Or.inl ⟨rfl, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, Or.inr ⟨rfl, rfl⟩⟩)))
    · subst h; exact Or.inr (Or.inr (Or.inl ⟨_, Or.inr ⟨rfl, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, Or.inl ⟨rfl, rfl⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  · rintro (⟨i, u, v, huv, rfl, rfl⟩ | ⟨i, v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, huv⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · trivial
    · trivial
    · trivial
    · trivial

/-- `replicatedMegGadget F c` is always connected (every vertex reaches `.star` in at most `2`
steps). -/
theorem connected_replicatedMegGadget {V : Type u} (F : _root_.SimpleGraph V) (c : ℕ) :
    (replicatedMegGadget F c).Connected := by
  have : Nonempty (MegVertex V c) := ⟨.star⟩
  refine ⟨fun a b => ?_⟩
  have hstar : ∀ x : MegVertex V c, (replicatedMegGadget F c).Reachable x .star := by
    intro x
    cases x with
    | copy i v =>
      have h1 : (replicatedMegGadget F c).Adj (.copy i v) (.prime v) := rfl
      have h2 : (replicatedMegGadget F c).Adj (.prime v) .star := trivial
      exact h1.reachable.trans h2.reachable
    | prime v =>
      have h1 : (replicatedMegGadget F c).Adj (.prime v) .star := trivial
      exact h1.reachable
    | dprime v =>
      have h1 : (replicatedMegGadget F c).Adj (.dprime v) (.prime v) := rfl
      have h2 : (replicatedMegGadget F c).Adj (.prime v) .star := trivial
      exact h1.reachable.trans h2.reachable
    | star => exact _root_.SimpleGraph.Reachable.refl (MegVertex.star : MegVertex V c)
    | starPrime =>
      have h1 : (replicatedMegGadget F c).Adj .starPrime .star := trivial
      exact h1.reachable
  exact (hstar a).trans (hstar b).symm

/-- Every `dprime v` is a leaf (degree `1`, sole neighbor `prime v`). -/
theorem degree_dprime_eq_one {V : Type u} (F : _root_.SimpleGraph V) (c : ℕ) (v : V)
    [Fintype ((replicatedMegGadget F c).neighborSet (.dprime v))] :
    (replicatedMegGadget F c).degree (.dprime v) = 1 := by
  rw [_root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨.prime v, rfl, fun w hw => ?_⟩
  cases w with
  | prime w => exact congrArg MegVertex.prime hw.symm
  | copy _ _ => cases hw
  | dprime _ => cases hw
  | star => cases hw
  | starPrime => cases hw

/-- `starPrime` is a leaf (degree `1`, sole neighbor `star`). -/
theorem degree_starPrime_eq_one {V : Type u} (F : _root_.SimpleGraph V) (c : ℕ)
    [Fintype ((replicatedMegGadget F c).neighborSet .starPrime)] :
    (replicatedMegGadget F c).degree .starPrime = 1 := by
  rw [_root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨.star, trivial, fun w hw => ?_⟩
  cases w with
  | star => rfl
  | copy _ _ => cases hw
  | prime _ => cases hw
  | dprime _ => cases hw
  | starPrime => cases hw

/-- Every `prime v` is not a leaf (has neighbors `dprime v` and `star`). -/
theorem degree_prime_ne_one {V : Type u} (F : _root_.SimpleGraph V) (c : ℕ) (v : V)
    [Fintype ((replicatedMegGadget F c).neighborSet (.prime v))] :
    (replicatedMegGadget F c).degree (.prime v) ≠ 1 := by
  intro h1
  obtain ⟨w, _, huniq⟩ := _root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 h1
  have hdp : MegVertex.dprime v = w := huniq (.dprime v) rfl
  have hst : (MegVertex.star : MegVertex V c) = w := huniq .star trivial
  have hEq : (MegVertex.dprime v : MegVertex V c) = .star := hdp.trans hst.symm
  cases hEq

/-- When `V` is nonempty, `star` is not a leaf (has neighbors `starPrime` and `prime v₀`). -/
theorem degree_star_ne_one {V : Type u} [Nonempty V] (F : _root_.SimpleGraph V)
    (c : ℕ) [Fintype ((replicatedMegGadget F c).neighborSet .star)] :
    (replicatedMegGadget F c).degree .star ≠ 1 := by
  intro h1
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w, _, huniq⟩ := _root_.SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 h1
  have hsp : (MegVertex.starPrime : MegVertex V c) = w := huniq .starPrime trivial
  have hp : (MegVertex.prime v₀ : MegVertex V c) = w := huniq (.prime v₀) trivial
  have hEq : (MegVertex.starPrime : MegVertex V c) = .prime v₀ := hsp.trans hp.symm
  cases hEq

/-! ### Unique Shortest-Path Monitoring Helpers for Lemmas 5.1 & 4.3 -/

private theorem monitors_starPrime_dprime {V : Type u} (F : _root_.SimpleGraph V) (c : ℕ) (u : V) :
    MonitorsEdge (replicatedMegGadget F c) .starPrime (.dprime u) s(.starPrime, .star) ∧
    MonitorsEdge (replicatedMegGadget F c) .starPrime (.dprime u) s(.star, .prime u) ∧
    MonitorsEdge (replicatedMegGadget F c) .starPrime (.dprime u) s(.prime u, .dprime u) := by
  set G := replicatedMegGadget F c
  have h1 : G.Adj .starPrime .star := trivial
  have h2 : G.Adj .star (.prime u) := trivial
  have h3 : G.Adj (.prime u) (.dprime u) := rfl
  let hwalk : G.Walk .starPrime (.dprime u) := .cons h1 (.cons h2 (.cons h3 .nil))
  have hdist : G.edist .starPrime (.dprime u) = 3 := by
    apply le_antisymm
    · exact _root_.SimpleGraph.edist_le hwalk
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨q, hq⟩ := _root_.SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
      rw [← hq] at hlt
      have hql : q.length < 3 := Nat.cast_lt.1 hlt
      cases q with
      | @cons _ a _ hsa r =>
        have ha : a = .star := by
          cases a with
          | star => rfl
          | copy _ _ => cases hsa
          | prime _ => cases hsa
          | dprime _ => cases hsa
          | starPrime => cases hsa
        subst ha
        cases r with
        | @cons _ b _ hsb t =>
          cases t with
          | nil => cases hsb
          | @cons _ _ _ _ _ =>
            simp only [_root_.SimpleGraph.Walk.length_cons] at hql
            omega
  have hall : ∀ p : G.Walk .starPrime (.dprime u),
      (p.length : ℕ∞) = G.edist .starPrime (.dprime u) →
      p.edges = [s(.starPrime, .star), s(.star, .prime u), s(.prime u, .dprime u)] := by
    intro p hp
    rw [hdist] at hp
    have hlen : p.length = 3 := Nat.cast_injective hp
    cases p with
    | @cons _ a _ hsa r =>
      have ha : a = .star := by
        cases a with
        | star => rfl
        | copy _ _ => cases hsa
        | prime _ => cases hsa
        | dprime _ => cases hsa
        | starPrime => cases hsa
      subst ha
      cases r with
      | @cons _ b _ hsb t =>
        cases t with
        | nil => simp at hlen
        | @cons _ d _ hbd s =>
          cases s with
          | nil =>
            have hb : b = .prime u := by
              cases b with
              | prime w => exact congrArg MegVertex.prime hbd
              | copy _ _ => cases hbd
              | dprime _ => cases hbd
              | star => cases hbd
              | starPrime => cases hbd
            subst hb
            rfl
          | cons _ _ => simp only [_root_.SimpleGraph.Walk.length_cons] at hlen; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [monitorsEdge_iff]
    exact ⟨h1, ⟨hwalk⟩, fun p hp => by rw [hall p hp]; simp⟩
  · rw [monitorsEdge_iff]
    exact ⟨h2, ⟨hwalk⟩, fun p hp => by rw [hall p hp]; simp⟩
  · rw [monitorsEdge_iff]
    exact ⟨h3, ⟨hwalk⟩, fun p hp => by rw [hall p hp]; simp⟩

private theorem monitors_dprime_copy_same {V : Type u} (F : _root_.SimpleGraph V) (c : ℕ)
    (i : Fin c) (u : V) :
    MonitorsEdge (replicatedMegGadget F c) (.dprime u) (.copy i u) s(.prime u, .copy i u) := by
  set G := replicatedMegGadget F c
  have h1 : G.Adj (.dprime u) (.prime u) := rfl
  have h2 : G.Adj (.prime u) (.copy i u) := rfl
  let hwalk : G.Walk (.dprime u) (.copy i u) := .cons h1 (.cons h2 .nil)
  have hdist : G.edist (.dprime u) (.copy i u) = 2 := by
    apply le_antisymm
    · exact _root_.SimpleGraph.edist_le hwalk
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨q, hq⟩ := _root_.SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
      rw [← hq] at hlt
      have hql : q.length < 2 := Nat.cast_lt.1 hlt
      cases q with
      | @cons _ a _ hda r =>
        cases r with
        | nil => cases hda
        | cons _ _ => simp only [_root_.SimpleGraph.Walk.length_cons] at hql; omega
  rw [monitorsEdge_iff]
  refine ⟨h2, ⟨hwalk⟩, fun p hp => ?_⟩
  rw [hdist] at hp
  have hlen : p.length = 2 := Nat.cast_injective hp
  cases p with
  | @cons _ a _ hda r =>
    have ha : a = .prime u := by
      cases a with
      | prime w => exact congrArg MegVertex.prime hda.symm
      | copy _ _ => cases hda
      | dprime _ => cases hda
      | star => cases hda
      | starPrime => cases hda
    subst ha
    cases r with
    | @cons _ _ _ hpc t =>
      cases t with
      | nil => simp
      | cons _ _ => simp only [_root_.SimpleGraph.Walk.length_cons] at hlen; omega

private theorem monitors_dprime_copy_adj {V : Type u} {F : _root_.SimpleGraph V} {c : ℕ}
    (i : Fin c) {u v : V} (huv : F.Adj u v) :
    MonitorsEdge (replicatedMegGadget F c) (.dprime v) (.copy i u) s(.copy i v, .copy i u) ∧
    MonitorsEdge (replicatedMegGadget F c) (.dprime v) (.copy i u) s(.prime v, .copy i v) := by
  set G := replicatedMegGadget F c
  have h1 : G.Adj (.dprime v) (.prime v) := rfl
  have h2 : G.Adj (.prime v) (.copy i v) := rfl
  have h3 : G.Adj (.copy i v) (.copy i u) := ⟨rfl, huv.symm⟩
  let hwalk : G.Walk (.dprime v) (.copy i u) := .cons h1 (.cons h2 (.cons h3 .nil))
  have hdist : G.edist (.dprime v) (.copy i u) = 3 := by
    apply le_antisymm
    · exact _root_.SimpleGraph.edist_le hwalk
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨q, hq⟩ := _root_.SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
      rw [← hq] at hlt
      have hql : q.length < 3 := Nat.cast_lt.1 hlt
      cases q with
      | @cons _ a _ hda r =>
        have ha : a = .prime v := by
          cases a with
          | prime w => exact congrArg MegVertex.prime hda.symm
          | copy _ _ => cases hda
          | dprime _ => cases hda
          | star => cases hda
          | starPrime => cases hda
        subst ha
        cases r with
        | @cons _ b _ hpb t =>
          cases t with
          | nil =>
            exact huv.ne hpb.symm
          | cons _ _ => simp only [_root_.SimpleGraph.Walk.length_cons] at hql; omega
  have hall : ∀ p : G.Walk (.dprime v) (.copy i u),
      (p.length : ℕ∞) = G.edist (.dprime v) (.copy i u) →
      p.edges = [s(.dprime v, .prime v), s(.prime v, .copy i v), s(.copy i v, .copy i u)] := by
    intro p hp
    rw [hdist] at hp
    have hlen : p.length = 3 := Nat.cast_injective hp
    cases p with
    | @cons _ a _ hda r =>
      have ha : a = .prime v := by
        cases a with
        | prime w => exact congrArg MegVertex.prime hda.symm
        | copy _ _ => cases hda
        | dprime _ => cases hda
        | star => cases hda
        | starPrime => cases hda
      subst ha
      cases r with
      | @cons _ b _ hpb t =>
        cases t with
        | nil => simp at hlen
        | @cons _ d _ hbd s =>
          cases s with
          | nil =>
            have hb : b = .copy i v := by
              cases b with
              | copy j w =>
                simp only [G, replicatedMegGadget] at hpb hbd
                subst hpb
                cases hbd.1
                rfl
              | prime _ => cases hpb
              | dprime _ => cases hbd
              | star => cases hbd
              | starPrime => cases hpb
            subst hb
            rfl
          | cons _ _ => simp only [_root_.SimpleGraph.Walk.length_cons] at hlen; omega
  refine ⟨?_, ?_⟩
  · rw [monitorsEdge_iff]
    exact ⟨h3, ⟨hwalk⟩, fun p hp => by rw [hall p hp]; simp⟩
  · rw [monitorsEdge_iff]
    exact ⟨h2, ⟨hwalk⟩, fun p hp => by rw [hall p hp]; simp⟩

/-! ### Lemmas 5.1 & 4.3 (`VertexCovertToMegReplicated`, `vertexCoverToMeg`) -/

/-- The MEG-set of `replicatedMegGadget F c` constructed from a vertex cover `VC` of `F`:
`M = (⋃ i, copy i '' VC) ∪ L'' ∪ {starPrime}`. -/
def megSetOfVertexCover {V : Type u} (c : ℕ) (VC : Set V) : Set (MegVertex V c) :=
  {x | (∃ i v, x = .copy i v ∧ v ∈ VC) ∨ (∃ v, x = .dprime v) ∨ x = .starPrime}

/-- **Lemma 5.1 (`\label{VertexCovertToMegReplicated}`, `main.tex:409-417`)**, set-level form:
if `F` is connected with at least `2` vertices (so every vertex has a neighbor) and `VC` is a
vertex cover of `F`, then `megSetOfVertexCover c VC` is a MEG-set of `replicatedMegGadget F c`. -/
theorem isMEGSet_megSetOfVertexCover {V : Type u} [Fintype V] {F : _root_.SimpleGraph V} {c : ℕ}
    (hconn : F.Connected) (hcard : 2 ≤ Fintype.card V) {VC : Set V}
    (hVC : F.IsVertexCover VC) :
    IsMEGSet (replicatedMegGadget F c) (megSetOfVertexCover c VC) := by
  rw [isMEGSet_iff]
  have hdeg_pos : ∀ u : V, ∃ v : V, F.Adj u v := fun u => by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨w, hwu⟩ := exists_ne u
    obtain ⟨p⟩ := hconn u w
    cases p with
    | nil => exact absurd rfl hwu
    | @cons _ v _ huv _ => exact ⟨v, huv⟩
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have hadj : (replicatedMegGadget F c).Adj a b := he
    cases a <;> cases b
    · -- Case 1: edge in copy `i` of `F`
      rename_i i u j v
      have hij : i = j := hadj.1
      have huv : F.Adj u v := hadj.2
      subst hij
      rcases hVC huv with hu | hv
      · refine ⟨.dprime v, Or.inr (Or.inl ⟨v, rfl⟩), .copy i u,
          Or.inl ⟨i, u, rfl, hu⟩, ?_⟩
        rw [Sym2.eq_swap]
        exact (monitors_dprime_copy_adj i huv).1
      · exact ⟨.dprime u, Or.inr (Or.inl ⟨u, rfl⟩), .copy i v,
          Or.inl ⟨i, v, rfl, hv⟩, (monitors_dprime_copy_adj i huv.symm).1⟩
    · -- Case 3: edge `{copy i u, prime w}` with `u = w`
      rename_i i u w
      have huw : u = w := hadj
      subst huw
      by_cases hu : u ∈ VC
      · refine ⟨.dprime u, Or.inr (Or.inl ⟨u, rfl⟩), .copy i u,
          Or.inl ⟨i, u, rfl, hu⟩, ?_⟩
        rw [Sym2.eq_swap]
        exact monitors_dprime_copy_same F c i u
      · obtain ⟨v, huv⟩ := hdeg_pos u
        have hv : v ∈ VC := (hVC huv).resolve_left hu
        refine ⟨.dprime u, Or.inr (Or.inl ⟨u, rfl⟩), .copy i v,
          Or.inl ⟨i, v, rfl, hv⟩, ?_⟩
        rw [Sym2.eq_swap]
        exact (monitors_dprime_copy_adj i huv.symm).2
    · cases hadj
    · cases hadj
    · cases hadj
    · -- Case 3 symmetric: `{prime w, copy i u}`
      rename_i w i u
      have hwu : w = u := hadj
      subst w
      by_cases hu : u ∈ VC
      · exact ⟨.dprime u, Or.inr (Or.inl ⟨u, rfl⟩), .copy i u,
          Or.inl ⟨i, u, rfl, hu⟩, monitors_dprime_copy_same F c i u⟩
      · obtain ⟨v, huv⟩ := hdeg_pos u
        have hv : v ∈ VC := (hVC huv).resolve_left hu
        exact ⟨.dprime u, Or.inr (Or.inl ⟨u, rfl⟩), .copy i v,
          Or.inl ⟨i, v, rfl, hv⟩, (monitors_dprime_copy_adj i huv.symm).2⟩
    · cases hadj
    · -- Case 2: `{prime v, dprime w}`
      rename_i v w
      have hvw : v = w := hadj
      subst w
      exact ⟨.starPrime, Or.inr (Or.inr rfl), .dprime v, Or.inr (Or.inl ⟨v, rfl⟩),
        (monitors_starPrime_dprime F c v).2.2⟩
    · -- Case 2: `{prime v, star}`
      rename_i v
      refine ⟨.starPrime, Or.inr (Or.inr rfl), .dprime v, Or.inr (Or.inl ⟨v, rfl⟩), ?_⟩
      rw [Sym2.eq_swap]
      exact (monitors_starPrime_dprime F c v).2.1
    · cases hadj
    · cases hadj
    · -- Case 2 symmetric: `{dprime w, prime v}`
      rename_i w v
      have hvw : w = v := hadj
      subst w
      refine ⟨.starPrime, Or.inr (Or.inr rfl), .dprime v, Or.inr (Or.inl ⟨v, rfl⟩), ?_⟩
      rw [Sym2.eq_swap]
      exact (monitors_starPrime_dprime F c v).2.2
    · cases hadj
    · cases hadj
    · cases hadj
    · cases hadj
    · -- Case 2 symmetric: `{star, prime v}`
      rename_i v
      exact ⟨.starPrime, Or.inr (Or.inr rfl), .dprime v, Or.inr (Or.inl ⟨v, rfl⟩),
        (monitors_starPrime_dprime F c v).2.1⟩
    · cases hadj
    · cases hadj
    · -- Case 4: `{star, starPrime}`
      have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨v₀⟩ := hne
      refine ⟨.starPrime, Or.inr (Or.inr rfl), .dprime v₀, Or.inr (Or.inl ⟨v₀, rfl⟩), ?_⟩
      rw [Sym2.eq_swap]
      exact (monitors_starPrime_dprime F c v₀).1
    · cases hadj
    · cases hadj
    · cases hadj
    · -- Case 4 symmetric: `{starPrime, star}`
      have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨v₀⟩ := hne
      exact ⟨.starPrime, Or.inr (Or.inr rfl), .dprime v₀, Or.inr (Or.inl ⟨v₀, rfl⟩),
        (monitors_starPrime_dprime F c v₀).1⟩
    · cases hadj

/-- **Lemma 5.1 (`\label{VertexCovertToMegReplicated}`, `main.tex:409-417`)**: a vertex cover `VC`
of `F` with `|VC| ≤ k` yields a MEG-set `M` of `replicatedMegGadget F c` with
`|M| = c * |VC| + |V(F)| + 1 ≤ c * k + |V(F)| + 1`. -/
theorem vertexCoverToMegReplicated {V : Type u} [Fintype V] {F : _root_.SimpleGraph V} {c k : ℕ}
    (hconn : F.Connected) (hcard : 2 ≤ Fintype.card V) {VC : Finset V}
    (hVC : F.IsVertexCover (VC : Set V)) (hk : VC.card ≤ k) :
    ∃ M : Finset (MegVertex V c),
      IsMEGSet (replicatedMegGadget F c) (M : Set _) ∧
        M.card = c * VC.card + Fintype.card V + 1 ∧
        M.card ≤ c * k + Fintype.card V + 1 := by
  classical
  let M₁ : Finset (MegVertex V c) :=
    (Finset.univ ×ˢ VC).image fun p : Fin c × V => MegVertex.copy p.1 p.2
  let M₂ : Finset (MegVertex V c) := Finset.univ.image MegVertex.dprime
  let M₃ : Finset (MegVertex V c) := {.starPrime}
  let M : Finset (MegVertex V c) := M₁ ∪ M₂ ∪ M₃
  have hcoe : (M : Set (MegVertex V c)) = megSetOfVertexCover c (VC : Set V) := by
    ext x
    simp only [M, M₁, M₂, M₃, Finset.coe_union, Finset.coe_image, Finset.coe_product,
      Finset.coe_univ, Finset.coe_singleton, Set.mem_union, Set.mem_image, Set.mem_prod,
      Set.mem_univ, true_and, Finset.mem_coe, Set.mem_singleton_iff, Prod.exists,
      megSetOfVertexCover, Set.mem_ofPred_eq]
    constructor
    · rintro ((⟨i, v, hv, rfl⟩ | ⟨v, rfl⟩) | rfl)
      · exact Or.inl ⟨i, v, rfl, hv⟩
      · exact Or.inr (Or.inl ⟨v, rfl⟩)
      · exact Or.inr (Or.inr rfl)
    · rintro (⟨i, v, rfl, hv⟩ | ⟨v, rfl⟩ | rfl)
      · exact Or.inl (Or.inl ⟨i, v, hv, rfl⟩)
      · exact Or.inl (Or.inr ⟨v, rfl⟩)
      · exact Or.inr rfl
  have hdisj12 : Disjoint M₁ M₂ := Finset.disjoint_left.2 fun x hx₁ hx₂ => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx₁
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.1 hx₂
    cases hEq
  have hdisj12_3 : Disjoint (M₁ ∪ M₂) M₃ := Finset.disjoint_right.2 fun x hx₃ hx₁₂ => by
    rw [Finset.mem_singleton] at hx₃
    subst hx₃
    rcases Finset.mem_union.1 hx₁₂ with hx₁ | hx₂
    · obtain ⟨_, _, hEq⟩ := Finset.mem_image.1 hx₁; cases hEq
    · obtain ⟨_, _, hEq⟩ := Finset.mem_image.1 hx₂; cases hEq
  have hMcard : M.card = c * VC.card + Fintype.card V + 1 := by
    rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12]
    have hc1 : M₁.card = c * VC.card := by
      rw [Finset.card_image_of_injective _ (fun ⟨i₁, v₁⟩ ⟨i₂, v₂⟩ h => by
          cases h; rfl),
        Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hc2 : M₂.card = Fintype.card V := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl), Finset.card_univ]
    rw [hc1, hc2, Finset.card_singleton]
  refine ⟨M, ?_, hMcard, ?_⟩
  · rw [hcoe]
    exact isMEGSet_megSetOfVertexCover hconn hcard hVC
  · rw [hMcard]
    have := Nat.mul_le_mul_left c hk
    omega

/-- **Lemma 4.3 (`\label{vertexCoverToMeg}`, `main.tex:241-257`)**: specialization of Lemma 5.1 to
`c = 1` (`megGadget H`). -/
theorem vertexCoverToMeg {V : Type u} [Fintype V] {H : _root_.SimpleGraph V}
    (hconn : H.Connected) (hcard : 2 ≤ Fintype.card V) {VC : Finset V}
    (hVC : H.IsVertexCover (VC : Set V)) :
    ∃ M : Finset (MegVertex V 1),
      IsMEGSet (megGadget H) (M : Set _) ∧ M.card = VC.card + Fintype.card V + 1 := by
  obtain ⟨M, hM, hMcard, _⟩ := vertexCoverToMegReplicated (c := 1) hconn hcard hVC le_rfl
  exact ⟨M, hM, by simpa using hMcard⟩

/-! ### Lemmas 5.2 & 4.4 (`MegToVertexCoverReplicated`, `megToVertexCover`) -/

/-- Every vertex of `replicatedMegGadget F c` reaches `.star` in at most `2` edges without using
any edge inside a copy of `F`. -/
private theorem edist_deleteEdges_copy_to_star_le_two {V : Type u} (F : _root_.SimpleGraph V)
    (c : ℕ) (i : Fin c) (u v : V) (x : MegVertex V c) :
    ((replicatedMegGadget F c).deleteEdges {s(.copy i u, .copy i v)}).edist x .star ≤ 2 := by
  set e : Sym2 (MegVertex V c) := s(.copy i u, .copy i v)
  set G' := (replicatedMegGadget F c).deleteEdges {e}
  have hps (w : V) : G'.Adj (.prime w) .star := by
    rw [_root_.SimpleGraph.deleteEdges_adj]
    refine ⟨trivial, ?_⟩
    simp [e]
  cases x with
  | copy j w =>
    have hcp : G'.Adj (.copy j w) (.prime w) := by
      rw [_root_.SimpleGraph.deleteEdges_adj]
      refine ⟨rfl, ?_⟩
      simp [e]
    exact _root_.SimpleGraph.edist_le (.cons hcp (.cons (hps w) .nil))
  | prime w =>
    exact (_root_.SimpleGraph.edist_le (.cons (hps w) .nil)).trans (by norm_num)
  | dprime w =>
    have hdp : G'.Adj (.dprime w) (.prime w) := by
      rw [_root_.SimpleGraph.deleteEdges_adj]
      refine ⟨rfl, ?_⟩
      simp [e]
    exact _root_.SimpleGraph.edist_le (.cons hdp (.cons (hps w) .nil))
  | star => simp
  | starPrime =>
    have hsp : G'.Adj .starPrime .star := by
      rw [_root_.SimpleGraph.deleteEdges_adj]
      refine ⟨trivial, ?_⟩
      simp [e]
    exact (_root_.SimpleGraph.edist_le (.cons hsp .nil)).trans (by norm_num)

/-- Lifting a walk in `F` to copy `i` inside `replicatedMegGadget F c`. -/
private def liftCopyWalk {V : Type u} {F : _root_.SimpleGraph V} {c : ℕ} (i : Fin c) :
    ∀ {u v : V}, F.Walk u v → (replicatedMegGadget F c).Walk (.copy i u) (.copy i v)
  | _, _, .nil => .nil
  | u, _, .cons hadj q =>
    .cons (show (replicatedMegGadget F c).Adj (.copy i u) (.copy i _) from ⟨rfl, hadj⟩)
      (liftCopyWalk i q)

private theorem length_liftCopyWalk {V : Type u} {F : _root_.SimpleGraph V} {c : ℕ} (i : Fin c)
    {u v : V} (p : F.Walk u v) : (liftCopyWalk i p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftCopyWalk, ih]

/-- Every copy-slice `{v | copy i v ∈ M}` of any MEG-set `M` of `replicatedMegGadget F c` is a
vertex cover of `F`, provided `F` has diameter at most `2` and at least one vertex. -/
theorem isVertexCover_copySlice_of_isMEGSet {V : Type u} [Finite V] [Nonempty V]
    {F : _root_.SimpleGraph V} {c : ℕ} (hdiam : ∀ a b : V, F.edist a b ≤ 2)
    {M : Set (MegVertex V c)} (hM : IsMEGSet (replicatedMegGadget F c) M) (i : Fin c) :
    F.IsVertexCover {v : V | MegVertex.copy i v ∈ M} := by
  classical
  have := Fintype.ofFinite V
  set G := replicatedMegGadget F c
  -- Step 1: Remove `L' ∪ {star}` via iterated Superior Leaf Lemma.
  let S : Finset (MegVertex V c) := insert .star (Finset.univ.image MegVertex.prime)
  have hS : ∀ a ∈ S, G.degree a ≠ 1 ∧ ∃ b, G.Adj a b ∧ G.degree b = 1 := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | hmem
    · exact ⟨degree_star_ne_one F c, .starPrime, trivial, degree_starPrime_eq_one F c⟩
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hmem
      exact ⟨degree_prime_ne_one F c w, .dprime w, rfl, degree_dprime_eq_one F c w⟩
  have hM' : IsMEGSet G (M \ (S : Set (MegVertex V c))) :=
    PaperLib.SimpleGraph.IsMonitoringEdgeGeodeticSet.diff_finset_of_forall_adj_leaf hS hM
  -- Step 2: Suppose for contradiction an edge `{u, v}` of `F` is uncovered in copy `i`.
  intro u v huv
  by_contra hnot
  push Not at hnot
  obtain ⟨hu, hv⟩ := hnot
  have hu' : MegVertex.copy i u ∉ M \ (S : Set (MegVertex V c)) := fun h => hu h.1
  have hv' : MegVertex.copy i v ∉ M \ (S : Set (MegVertex V c)) := fun h => hv h.1
  set e : Sym2 (MegVertex V c) := s(.copy i u, .copy i v)
  have he : e ∈ G.edgeSet := ⟨rfl, huv⟩
  rw [isMEGSet_iff] at hM'
  obtain ⟨x, hx, y, hy, hmon⟩ := hM' e he
  -- Step 3: Distance in `G \ {e}` is at most `4`, so `G.edist x y ≤ 3`.
  have hdel_le : (G.deleteEdges {e}).edist x y ≤ 4 := by
    calc
      (G.deleteEdges {e}).edist x y
          ≤ (G.deleteEdges {e}).edist x .star + (G.deleteEdges {e}).edist .star y :=
        _root_.SimpleGraph.edist_triangle
      _ = (G.deleteEdges {e}).edist x .star + (G.deleteEdges {e}).edist y .star := by
        rw [_root_.SimpleGraph.edist_comm (u := .star) (v := y)]
      _ ≤ 2 + 2 :=
        add_le_add (edist_deleteEdges_copy_to_star_le_two F c i u v x)
          (edist_deleteEdges_copy_to_star_le_two F c i u v y)
      _ = 4 := by norm_num
  have hlt4 : G.edist x y < 4 :=
    (PaperLib.SimpleGraph.monitorsEdge_iff_edist_lt_deleteEdges.1 hmon).trans_le hdel_le
  -- Step 4: Inspect a shortest walk `p : G.Walk x y` of length ≤ 3 containing `e`.
  obtain ⟨p, hp⟩ := _root_.SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt hlt4)
  have hplen_lt : p.length < 4 := Nat.cast_lt.1 (hp ▸ hlt4)
  have he_mem : e ∈ p.edges := (PaperLib.SimpleGraph.monitorsEdge_iff.1 hmon).2.2 p hp
  have hxne_u : x ≠ .copy i u := fun h => hu' (h ▸ hx)
  have hxne_v : x ≠ .copy i v := fun h => hv' (h ▸ hx)
  have hyne_u : y ≠ .copy i u := fun h => hu' (h ▸ hy)
  have hyne_v : y ≠ .copy i v := fun h => hv' (h ▸ hy)
  have hneighbor_copy : ∀ {a w : MegVertex V c} (z : V),
      a ∈ M \ (S : Set (MegVertex V c)) → G.Adj a (.copy i z) → ∃ a₀ : V, a = .copy i a₀ := by
    intro a _ z ha hadj
    cases a with
    | copy j a₀ =>
      have hji : j = i := hadj.1
      subst hji
      exact ⟨a₀, rfl⟩
    | prime w =>
      exfalso
      apply ha.2
      exact Finset.mem_coe.2
        (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨w, Finset.mem_univ _, rfl⟩))
    | dprime _ => cases hadj
    | star => cases hadj
    | starPrime => cases hadj
  cases p with
  | nil => simp at he_mem
  | @cons _ a _ hxa q =>
    cases q with
    | nil =>
      simp only [_root_.SimpleGraph.Walk.edges_cons, _root_.SimpleGraph.Walk.edges_nil,
        List.mem_singleton, e, Sym2.eq_iff] at he_mem
      rcases he_mem with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxne_u h1.symm
      · exact hxne_v h2.symm
    | @cons _ b _ hab r =>
      cases r with
      | nil =>
        simp only [_root_.SimpleGraph.Walk.edges_cons, _root_.SimpleGraph.Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, e, Sym2.eq_iff] at he_mem
        rcases he_mem with (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨_, h2⟩ | ⟨h1, _⟩)
        · exact hxne_u h1.symm
        · exact hxne_v h2.symm
        · exact hyne_v h2.symm
        · exact hyne_u h1.symm
      | @cons _ _ _ hby s =>
        cases s with
        | nil =>
          simp only [_root_.SimpleGraph.Walk.edges_cons, _root_.SimpleGraph.Walk.edges_nil,
            List.mem_cons, List.not_mem_nil, or_false, e, Sym2.eq_iff] at he_mem
          have hmid : (a = .copy i u ∧ b = .copy i v) ∨ (a = .copy i v ∧ b = .copy i u) := by
            rcases he_mem with (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨_, h2⟩ | ⟨h1, _⟩)
            · exact absurd h1.symm hxne_u
            · exact absurd h2.symm hxne_v
            · exact Or.inl ⟨h1.symm, h2.symm⟩
            · exact Or.inr ⟨h2.symm, h1.symm⟩
            · exact absurd h2.symm hyne_v
            · exact absurd h1.symm hyne_u
          have hx_copy : ∃ x₀ : V, x = .copy i x₀ := by
            rcases hmid with ⟨ha, _⟩ | ⟨ha, _⟩
            · exact hneighbor_copy u hx (ha ▸ hxa) (w := a)
            · exact hneighbor_copy v hx (ha ▸ hxa) (w := a)
          have hy_copy : ∃ y₀ : V, y = .copy i y₀ := by
            rcases hmid with ⟨_, hb⟩ | ⟨_, hb⟩
            · exact hneighbor_copy v hy (hb ▸ hby.symm) (w := b)
            · exact hneighbor_copy u hy (hb ▸ hby.symm) (w := b)
          obtain ⟨x₀, rfl⟩ := hx_copy
          obtain ⟨y₀, rfl⟩ := hy_copy
          -- Step 5: `F.edist x₀ y₀ ≤ 2` gives `G.edist (.copy i x₀) (.copy i y₀) ≤ 2`,
          -- contradicting `G.edist = 3`.
          have hfinF : F.edist x₀ y₀ ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hdiam x₀ y₀)
          obtain ⟨qF, hqF⟩ := _root_.SimpleGraph.exists_walk_of_edist_ne_top hfinF
          have hle2 : G.edist (.copy i x₀) (.copy i y₀) ≤ 2 := by
            calc
              G.edist (.copy i x₀) (.copy i y₀) ≤ ((liftCopyWalk i qF).length : ℕ∞) :=
                _root_.SimpleGraph.edist_le (liftCopyWalk i qF)
              _ = (qF.length : ℕ∞) := by rw [length_liftCopyWalk]
              _ = F.edist x₀ y₀ := hqF
              _ ≤ 2 := hdiam x₀ y₀
          have heq3 : G.edist (.copy i x₀) (.copy i y₀) = 3 := hp.symm
          rw [heq3] at hle2
          exact absurd hle2 (by decide)
        | cons _ _ =>
          simp only [_root_.SimpleGraph.Walk.length_cons] at hplen_lt
          omega

/-- Sum of cardinalities of copy-slices inside any MEG-set `M` of `replicatedMegGadget F c`
satisfies `(∑ i : Fin c, card (slice i)) + |V| + 1 ≤ M.card`. -/
theorem sum_card_copySlice_add_le_card {V : Type u} [Fintype V] [DecidableEq V]
    {F : _root_.SimpleGraph V} {c : ℕ} {M : Finset (MegVertex V c)}
    (hM : IsMEGSet (replicatedMegGadget F c) (M : Set _)) :
    (∑ i : Fin c, (Finset.univ.filter fun v : V => MegVertex.copy i v ∈ M).card) +
        Fintype.card V + 1 ≤ M.card := by
  classical
  let M₁ : Finset (MegVertex V c) :=
    Finset.univ.biUnion fun i : Fin c =>
      (Finset.univ.filter fun v : V => MegVertex.copy i v ∈ M).image (MegVertex.copy i)
  let M₂ : Finset (MegVertex V c) := Finset.univ.image MegVertex.dprime
  let M₃ : Finset (MegVertex V c) := {.starPrime}
  have hsub1 : M₁ ⊆ M := by
    intro x hx
    obtain ⟨i, -, hx'⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx'
    exact (Finset.mem_filter.1 hv).2
  have hsub2 : M₂ ⊆ M := by
    intro x hx
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
    exact PaperLib.SimpleGraph.IsMonitoringEdgeGeodeticSet.mem_of_degree_eq_one
      (degree_dprime_eq_one F c v) hM
  have hsub3 : M₃ ⊆ M := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact PaperLib.SimpleGraph.IsMonitoringEdgeGeodeticSet.mem_of_degree_eq_one
      (degree_starPrime_eq_one F c) hM
  have hdisj12 : Disjoint M₁ M₂ := Finset.disjoint_left.2 fun x hx₁ hx₂ => by
    obtain ⟨i, -, hx'⟩ := Finset.mem_biUnion.1 hx₁
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.1 hx₂
    cases hEq
  have hdisj12_3 : Disjoint (M₁ ∪ M₂) M₃ := Finset.disjoint_right.2 fun x hx₃ hx₁₂ => by
    rw [Finset.mem_singleton] at hx₃
    subst hx₃
    rcases Finset.mem_union.1 hx₁₂ with hx₁ | hx₂
    · obtain ⟨_, -, hx'⟩ := Finset.mem_biUnion.1 hx₁
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.1 hx'; cases hEq
    · obtain ⟨_, _, hEq⟩ := Finset.mem_image.1 hx₂; cases hEq
  have hcard1 : M₁.card =
      ∑ i : Fin c, (Finset.univ.filter fun v : V => MegVertex.copy i v ∈ M).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.card_image_of_injective _ fun _ _ h => by cases h; rfl
    · intro i _ j _ hij
      refine Finset.disjoint_left.2 fun x hxi hxj => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hxi
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.1 hxj
      cases hEq
      exact hij rfl
  have hcard2 : M₂.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ fun _ _ h => by cases h; rfl, Finset.card_univ]
  have hsub : M₁ ∪ M₂ ∪ M₃ ⊆ M :=
    Finset.union_subset (Finset.union_subset hsub1 hsub2) hsub3
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12,
    hcard1, hcard2, Finset.card_singleton] at hle
  exact hle

/-- **Lemma 5.2 (`\label{MegToVertexCoverReplicated}`, `main.tex:419-425`)**: if `F` has diameter
at most `2`, `c ≥ 1`, and `M` is a MEG-set of `replicatedMegGadget F c` with
`|M| ≤ c * k + |V(F)| + 1`, then some copy slice `M_h` is a vertex cover of `F` of size at most
`k`. -/
theorem megToVertexCoverReplicated {V : Type u} [Fintype V] [Nonempty V]
    {F : _root_.SimpleGraph V} {c k : ℕ} (hc : 0 < c) (hdiam : ∀ a b : V, F.edist a b ≤ 2)
    {M : Finset (MegVertex V c)} (hM : IsMEGSet (replicatedMegGadget F c) (M : Set _))
    (hcard : M.card ≤ c * k + Fintype.card V + 1) :
    ∃ VC : Finset V, F.IsVertexCover (VC : Set V) ∧ VC.card ≤ k := by
  classical
  have hsum : (∑ i : Fin c, (Finset.univ.filter fun v : V => MegVertex.copy i v ∈ M).card) ≤
      c * k := by
    have := sum_card_copySlice_add_le_card hM
    omega
  have hex : ∃ i : Fin c, (Finset.univ.filter fun v : V => MegVertex.copy i v ∈ M).card ≤ k := by
    by_contra hall
    push Not at hall
    have hgt : ∑ i : Fin c, (k + 1) ≤
        ∑ i : Fin c, (Finset.univ.filter fun v : V => MegVertex.copy i v ∈ M).card :=
      Finset.sum_le_sum fun i _ => hall i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hgt
    have : c * (k + 1) = c * k + c := by ring
    omega
  obtain ⟨i, hi⟩ := hex
  let VC : Finset V := Finset.univ.filter fun v : V => MegVertex.copy i v ∈ M
  refine ⟨VC, ?_, hi⟩
  have hcoe : (VC : Set V) = {v : V | MegVertex.copy i v ∈ (M : Set (MegVertex V c))} := by
    ext v; simp [VC]
  rw [hcoe]
  exact isVertexCover_copySlice_of_isMEGSet hdiam hM i

/-- **Lemma 4.4 (`\label{megToVertexCover}`, `main.tex:260-272`)**: if `H` has diameter at most
`2` and `M` is a MEG-set of `megGadget H` of size at most `k + |V(H)| + 1`, then
`M ∩ V(H)` is a vertex cover of `H` of size at most `k`. -/
theorem megToVertexCover {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    {H : _root_.SimpleGraph V} {k : ℕ}
    (hdiam : ∀ a b : V, H.edist a b ≤ 2) {M : Finset (MegVertex V 1)}
    (hM : IsMEGSet (megGadget H) (M : Set _))
    (hcard : M.card ≤ k + Fintype.card V + 1) :
    let VC : Finset V := Finset.univ.filter fun v : V => MegVertex.copy 0 v ∈ M
    H.IsVertexCover (VC : Set V) ∧ VC.card ≤ k := by
  dsimp only
  refine ⟨?_, ?_⟩
  · have hcoe : ((Finset.univ.filter fun v : V => MegVertex.copy 0 v ∈ M : Finset V) : Set V) =
        {v : V | MegVertex.copy 0 v ∈ (M : Set (MegVertex V 1))} := by
      ext v; simp
    rw [hcoe]
    exact isVertexCover_copySlice_of_isMEGSet hdiam hM 0
  · have hsum := sum_card_copySlice_add_le_card hM
    simp only [Fin.sum_univ_one] at hsum
    omega

end Papers.arxiv_2506_12021
