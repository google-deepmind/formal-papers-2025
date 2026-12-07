module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Čertík, Andreas Emil Feldmann,
   Jaroslav Nešetřil, Paweł Rzążewski, "On Computational Aspects of Ordered Matching Problems",
   arXiv:2511.23093, https://arxiv.org/abs/2511.23093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Order.Hom.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-!
# Ordered Graphs, Ordered Matchings, Ordered Cores, and Encoded Complexity Problems

Core mathematical definitions and encoded computational complexity problem definitions for
Michal Čertík, Andreas Emil Feldmann, Jaroslav Nešetřil, and Paweł Rzążewski,
*On Computational Aspects of Ordered Matching Problems* (`arXiv:2511.23093`).

## Main definitions

* `OrderedHom`, `HasOrderedHom`: ordered homomorphisms of linearly ordered simple graphs.
* `OrderedSubgraphEmb`, `OrderedInducedEmb`, `OrderedIso`: ordered subgraph embeddings, induced
  ordered subgraph embeddings, and ordered graph isomorphisms.
* `IsOrderedMatching`, `IsSeparated`, `IsOrderedCore`, `IsOrderedCoreOf`, `IsOrderedFactor`:
  ordered matchings, separated ordered graphs, ordered cores, and ordered `H₀`-factors.
* `OrderedGraph`, `ColoredOrderedGraph`, `PermPatternInstance`: encoded computational instances
  and their binary/unary multi-tape encodings (`encOrderedGraph`, `encColoredOrderedGraph`,
  `encPermPatternInstance`).
* `PermutationPatternMatching`, `SeparatedMatchingSubgraph`, `MatchingSubgraph`,
  `OrderedGraphSubgraph`, `MatchingHom`, `OrderedGraphHom`, `OrderedGraphToMatchingHom`,
  `ColoredOrderedGraphHom`, `ColoredOrderedGraphToMatchingHom`, `FactorHom`,
  `OrderedCoreProblem`, `ColoredOrderedCoreProblem`: formal decision problem sets.

## Main results

* `orderedHom_eq_id_of_surjective`: every surjective ordered endomorphism on a finite linearly
  ordered graph is the identity.
* `orderedCore_unique`, `exists_orderedCore`: uniqueness and existence of the ordered core of a
  finite ordered graph.
* `orderedSubgraphEmb_iff_orderedInducedEmb_of_isOrderedMatching`: every ordered subgraph
  embedding between ordered matchings is automatically an induced subgraph embedding.
-/

public section

namespace Papers.arxiv_2511_23093

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Two strictly increasing lists that are permutations of each other are equal. -/
theorem list_eq_of_perm_of_pairwise_lt {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (hp : l₁.Perm l₂) (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact (hp.symm.nil_eq).symm
    | cons b t₂ =>
      have ha : a ∈ b :: t₂ := hp.subset List.mem_cons_self
      have hb : b ∈ a :: t₁ := hp.symm.subset List.mem_cons_self
      have hab : a = b := by
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact absurd (List.rel_of_pairwise_cons h₁ hb')
              (not_lt_of_gt (List.rel_of_pairwise_cons h₂ ha'))
      subst hab
      exact congrArg (a :: ·) (ih hp.cons_inv h₁.of_cons h₂.of_cons)

/-- Filtering by a weaker Boolean predicate cannot decrease list length. -/
theorem list_filter_length_le_of_imp {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases hp : p a
    · cases hq : q a <;> simp [hp, hq] <;> omega
    · have hq := h a List.mem_cons_self hp; simp [hp, hq]; omega

/-! ### Pure ordered graph definitions -/

section PureOrderedGraphs

variable {V W U : Type*} [LinearOrder V] [LinearOrder W] [LinearOrder U]

/-- An ordered homomorphism between linearly ordered simple graphs `G` and `H`: a graph
homomorphism that is weakly order-preserving (`u ≤ v → f u ≤ f v`). -/
@[ext]
structure OrderedHom (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- The underlying vertex map. -/
  toFun : V → W
  /-- Adjacency preservation. -/
  map_rel' : ∀ {u v : V}, G.Adj u v → H.Adj (toFun u) (toFun v)
  /-- Weak monotonicity with respect to the vertex linear orders. -/
  monotone' : Monotone toFun

instance {G : SimpleGraph V} {H : SimpleGraph W} : DFunLike (OrderedHom G H) V (fun _ => W) where
  coe := OrderedHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The underlying graph homomorphism of an ordered homomorphism. -/
@[expose]
def OrderedHom.toGraphHom {G : SimpleGraph V} {H : SimpleGraph W} (f : OrderedHom G H) :
    G →g H :=
  ⟨f.toFun, f.map_rel'⟩

/-- The identity ordered homomorphism. -/
@[expose, simps]
def OrderedHom.id (G : SimpleGraph V) : OrderedHom G G where
  toFun := _root_.id
  map_rel' h := h
  monotone' := monotone_id

/-- Composition of ordered homomorphisms. -/
@[expose, simps]
def OrderedHom.comp {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (g : OrderedHom H K) (f : OrderedHom G H) : OrderedHom G K where
  toFun := g.toFun ∘ f.toFun
  map_rel' h := g.map_rel' (f.map_rel' h)
  monotone' := g.monotone'.comp f.monotone'

/-- Existence of an ordered homomorphism `G → H`. -/
@[expose]
def HasOrderedHom (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (OrderedHom G H)

/-- An ordered subgraph embedding `G ↪ₒ H`: a strictly order-preserving injection preserving
edges. -/
@[ext]
structure OrderedSubgraphEmb (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- The underlying vertex map. -/
  toFun : V → W
  /-- Strict monotonicity (in particular injectivity). -/
  strictMono' : StrictMono toFun
  /-- Forward adjacency preservation. -/
  map_rel' : ∀ {u v : V}, G.Adj u v → H.Adj (toFun u) (toFun v)

instance {G : SimpleGraph V} {H : SimpleGraph W} :
    DFunLike (OrderedSubgraphEmb G H) V (fun _ => W) where
  coe := OrderedSubgraphEmb.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- View an ordered subgraph embedding as an ordered homomorphism. -/
@[expose]
def OrderedSubgraphEmb.toOrderedHom {G : SimpleGraph V} {H : SimpleGraph W}
    (f : OrderedSubgraphEmb G H) : OrderedHom G H where
  toFun := f.toFun
  map_rel' := f.map_rel'
  monotone' := f.strictMono'.monotone

/-- Existence of an ordered subgraph embedding of `G` into `H`. -/
@[expose]
def HasOrderedSubgraph (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (OrderedSubgraphEmb G H)

/-- An induced ordered subgraph embedding `G ↪ᵢₒ H`: a strictly order-preserving injection
preserving both edges and non-edges. -/
@[ext]
structure OrderedInducedEmb (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- The underlying vertex map. -/
  toFun : V → W
  /-- Strict monotonicity. -/
  strictMono' : StrictMono toFun
  /-- Exact adjacency preservation. -/
  map_rel_iff' : ∀ {u v : V}, H.Adj (toFun u) (toFun v) ↔ G.Adj u v

instance {G : SimpleGraph V} {H : SimpleGraph W} :
    DFunLike (OrderedInducedEmb G H) V (fun _ => W) where
  coe := OrderedInducedEmb.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- View an induced ordered subgraph embedding as an ordered subgraph embedding. -/
@[expose]
def OrderedInducedEmb.toSubgraphEmb {G : SimpleGraph V} {H : SimpleGraph W}
    (f : OrderedInducedEmb G H) : OrderedSubgraphEmb G H where
  toFun := f.toFun
  strictMono' := f.strictMono'
  map_rel' h := f.map_rel_iff'.mpr h

/-- Existence of an induced ordered subgraph embedding of `G` into `H`. -/
@[expose]
def HasOrderedInducedSubgraph (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (OrderedInducedEmb G H)

/-- An ordered graph isomorphism `G ≃ₒ H`: an order isomorphism that is also a graph
isomorphism. -/
structure OrderedIso (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- The underlying order isomorphism. -/
  toOrderIso : V ≃o W
  /-- Exact adjacency preservation. -/
  map_rel_iff' : ∀ {u v : V}, H.Adj (toOrderIso u) (toOrderIso v) ↔ G.Adj u v

/-- The inverse of an ordered graph isomorphism. -/
@[expose]
def OrderedIso.symm {G : SimpleGraph V} {H : SimpleGraph W} (e : OrderedIso G H) :
    OrderedIso H G where
  toOrderIso := e.toOrderIso.symm
  map_rel_iff' := by
    intro u v
    have := e.map_rel_iff' (u := e.toOrderIso.symm u) (v := e.toOrderIso.symm v)
    simpa using this.symm

/-- Composition of ordered graph isomorphisms. -/
@[expose]
def OrderedIso.trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (e₁ : OrderedIso G H) (e₂ : OrderedIso H K) : OrderedIso G K where
  toOrderIso := e₁.toOrderIso.trans e₂.toOrderIso
  map_rel_iff' := by
    intro u v
    exact (e₂.map_rel_iff' (u := e₁.toOrderIso u) (v := e₁.toOrderIso v)).trans e₁.map_rel_iff'

/-- View an ordered isomorphism as an ordered homomorphism. -/
@[expose]
def OrderedIso.toOrderedHom {G : SimpleGraph V} {H : SimpleGraph W} (e : OrderedIso G H) :
    OrderedHom G H where
  toFun := e.toOrderIso
  map_rel' h := e.map_rel_iff'.mpr h
  monotone' := e.toOrderIso.monotone

/-- Existence of an ordered graph isomorphism between `G` and `H`. -/
@[expose]
def HasOrderedIso (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  Nonempty (OrderedIso G H)

/-- An ordered graph `G` is an **ordered matching** when every vertex is incident to precisely
one edge. -/
@[expose]
def IsOrderedMatching (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃! w : V, G.Adj v w

/-- An ordered graph `G` is **separated** when there exists a cut `(S, T)` with `S = {v | v ≤ s}`
and nonempty `T = {v | s < v}` such that every edge has one endpoint in `S` and one in `T`. -/
@[expose]
def IsSeparated (G : SimpleGraph V) : Prop :=
  ∃ s : V, (∃ t : V, s < t) ∧ ∀ u v : V, G.Adj u v → (u ≤ s ∧ s < v) ∨ (v ≤ s ∧ s < u)

/-- An ordered graph `G` is an **ordered core** when every ordered endomorphism `G → G` is
surjective. -/
@[expose]
def IsOrderedCore (G : SimpleGraph V) : Prop :=
  ∀ f : OrderedHom G G, Function.Surjective f

/-- `M` is the **ordered core of** `G` when `M` is an ordered core and `G` and `M` are ordered
homomorphically equivalent. -/
@[expose]
def IsOrderedCoreOf (M : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  IsOrderedCore M ∧ HasOrderedHom G M ∧ HasOrderedHom M G

/-- An ordered graph `H` is an **ordered `H₀`-factor** (disjoint union of copies of `H₀`) when
there is a bijection `V ≃ Fin k × Fin h₀` partitioning `V` into `k` connected copies whose
induced linear order and adjacency match `H₀`, with no edges between distinct copies. -/
@[expose]
def IsOrderedFactor {h₀ : ℕ} (H₀ : SimpleGraph (Fin h₀)) (H : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (e : V ≃ Fin k × Fin h₀),
    (∀ u v : V, H.Adj u v ↔ (e u).1 = (e v).1 ∧ H₀.Adj (e u).2 (e v).2) ∧
    (∀ c : Fin k, ∀ a b : Fin h₀, a < b → e.symm (c, a) < e.symm (c, b))

/-- Every surjective monotone map on a finite linearly ordered type is the identity. -/
theorem monotone_eq_id_of_surjective [Finite V] {f : V → V}
    (hf : Monotone f) (hsurj : Function.Surjective f) : f = _root_.id := by
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hstrict : StrictMono f := hf.strictMono_of_injective hbij.1
  let e : V ≃o V := OrderIso.ofBijective f hbij fun _ _ => hstrict.le_iff_le
  classical
  have : Fintype V := Fintype.ofFinite V
  have hlt_card : ∀ {a b : V}, a < b →
      (Finset.univ.filter fun w => w < a).card < (Finset.univ.filter fun w => w < b).card := by
    intro a b hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact lt_trans hw hab,
      fun heq => by
        have ha : a ∈ Finset.univ.filter fun w => w < b := by simp [hab]
        rw [← heq] at ha; simp at ha⟩
  have hcard : ∀ (k : ℕ) (v : V), (Finset.univ.filter fun w => w < v).card = k → e v = v := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro v hv
      rcases lt_trichotomy (e v) v with hlt | heq | hgt
      · have := ih _ (hv ▸ hlt_card hlt) (e v) rfl
        exact absurd (e.injective this) (ne_of_lt hlt)
      · exact heq
      · have hsymm : e.symm v < v := by
          have := e.symm.lt_iff_lt.mpr hgt
          simpa using this
        have := ih _ (hv ▸ hlt_card hsymm) (e.symm v) rfl
        have h2 : e (e.symm v) = v := e.apply_symm_apply v
        rw [this] at h2
        exact absurd h2 (ne_of_lt hsymm)
  funext v
  exact hcard _ v rfl

/-- Every surjective ordered endomorphism on a finite linearly ordered graph is the identity. -/
theorem orderedHom_eq_id_of_surjective [Finite V] {G : SimpleGraph V}
    (f : OrderedHom G G) (hsurj : Function.Surjective f) : f = OrderedHom.id G := by
  ext v
  exact congrFun (monotone_eq_id_of_surjective f.monotone' hsurj) v

/-- Two ordered cores that are homomorphically equivalent are order-isomorphic. -/
theorem orderedCore_unique [Finite V] [Finite W] {C₁ : SimpleGraph V} {C₂ : SimpleGraph W}
    (h₁ : IsOrderedCore C₁) (h₂ : IsOrderedCore C₂)
    (h₁₂ : HasOrderedHom C₁ C₂) (h₂₁ : HasOrderedHom C₂ C₁) : HasOrderedIso C₁ C₂ := by
  obtain ⟨f⟩ := h₁₂
  obtain ⟨g⟩ := h₂₁
  have hgf : g.comp f = OrderedHom.id C₁ :=
    orderedHom_eq_id_of_surjective (g.comp f) (h₁ (g.comp f))
  have hfg : f.comp g = OrderedHom.id C₂ :=
    orderedHom_eq_id_of_surjective (f.comp g) (h₂ (f.comp g))
  have hgf_pt : ∀ v, g (f v) = v := fun v => congrArg (fun h : OrderedHom C₁ C₁ => h v) hgf
  have hfg_pt : ∀ w, f (g w) = w := fun w => congrArg (fun h : OrderedHom C₂ C₂ => h w) hfg
  refine ⟨⟨⟨⟨f, g, hgf_pt, hfg_pt⟩, ?_⟩, ?_⟩⟩
  · intro u v
    exact ⟨fun h => by have h' : g (f u) ≤ g (f v) := g.monotone' h; simpa [hgf_pt] using h',
      fun h => f.monotone' h⟩
  · intro u v
    exact ⟨fun h => by
        have h' : C₁.Adj (g (f u)) (g (f v)) := g.map_rel' h
        simpa [hgf_pt] using h',
      fun h => f.map_rel' h⟩

/-- Every ordered subgraph embedding between two ordered matchings is automatically an induced
subgraph embedding. -/
theorem orderedSubgraphEmb_isInduced_of_isOrderedMatching {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsOrderedMatching G) (hH : IsOrderedMatching H) (f : OrderedSubgraphEmb G H) :
    ∀ u v : V, H.Adj (f u) (f v) ↔ G.Adj u v := by
  intro u v
  refine ⟨fun hadj => ?_, f.map_rel'⟩
  obtain ⟨u', hu', _⟩ := hG u
  have hadj' : H.Adj (f u) (f u') := f.map_rel' hu'
  obtain ⟨_, _, huniq⟩ := hH (f u)
  have heq : f v = f u' := (huniq (f v) hadj).trans (huniq (f u') hadj').symm
  have hvu' : v = u' := f.strictMono'.injective heq
  exact hvu' ▸ hu'

/-- For ordered matchings, existence of an ordered subgraph embedding is equivalent to existence
of an induced ordered subgraph embedding. -/
theorem hasOrderedSubgraph_iff_hasOrderedInducedSubgraph_of_isOrderedMatching
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsOrderedMatching G) (hH : IsOrderedMatching H) :
    HasOrderedSubgraph G H ↔ HasOrderedInducedSubgraph G H :=
  ⟨fun ⟨f⟩ => ⟨⟨f.toFun, f.strictMono',
      fun {u v} => orderedSubgraphEmb_isInduced_of_isOrderedMatching hG hH f u v⟩⟩,
    fun ⟨f⟩ => ⟨f.toSubgraphEmb⟩⟩

/-- Existence of an ordered core (in fact an order-retract) for every finite ordered graph on
`Fin n`: take a minimal-cardinality image of an ordered endomorphism. -/
theorem exists_orderedCore_fin {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (C : SimpleGraph (Fin m)), IsOrderedCoreOf C G ∧
      ∃ (r : OrderedHom G C) (i : OrderedSubgraphEmb C G), ∀ x, r (i x) = x := by
  classical
  let S : Set ℕ := {k | ∃ f : OrderedHom G G, (Finset.univ.image f).card = k}
  have hS : S.Nonempty := ⟨(Finset.univ.image (OrderedHom.id G)).card, OrderedHom.id G, rfl⟩
  let m := Nat.find hS
  obtain ⟨f, hf_card⟩ := Nat.find_spec hS
  let imgFinset : Finset (Fin n) := Finset.univ.image f
  have hcard_eq : imgFinset.card = m := hf_card
  let e : Fin m ≃o imgFinset := imgFinset.orderIsoOfFin hcard_eq
  let embVal : Fin m → Fin n := fun x => (e x).val
  have hemb_strict : StrictMono embVal := fun a b hab => by
    change (e a).val < (e b).val
    exact e.lt_iff_lt.mpr hab
  let C : SimpleGraph (Fin m) := G.comap embVal
  have hf_mem : ∀ v : Fin n, f v ∈ imgFinset :=
    fun v => Finset.mem_image_of_mem f (Finset.mem_univ v)
  let rFun : Fin n → Fin m := fun v => e.symm ⟨f v, hf_mem v⟩
  have hr_mono : Monotone rFun := fun u v huv => by
    change e.symm ⟨f u, _⟩ ≤ e.symm ⟨f v, _⟩
    exact e.symm.monotone (Subtype.mk_le_mk.mpr (f.monotone' huv))
  have hr_adj : ∀ {u v : Fin n}, G.Adj u v → C.Adj (rFun u) (rFun v) := by
    intro u v huv
    change G.Adj (embVal (rFun u)) (embVal (rFun v))
    have hu : embVal (rFun u) = f u := by simp [embVal, rFun]
    have hv : embVal (rFun v) = f v := by simp [embVal, rFun]
    rw [hu, hv]
    exact f.map_rel' huv
  let r : OrderedHom G C := ⟨rFun, hr_adj, hr_mono⟩
  let i : OrderedSubgraphEmb C G := ⟨embVal, hemb_strict, fun h => h⟩
  have hC_core : IsOrderedCore C := by
    intro g
    by_contra hnsurj
    have hlt_card : (Finset.univ.image (i.toOrderedHom.comp (g.comp r))).card < m := by
      have hss : Finset.univ.image (i.toOrderedHom.comp (g.comp r)) ⊂
          Finset.univ.image i.toOrderedHom := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image_of_mem _ (Finset.mem_univ (g (r v)))
        · intro heq
          apply hnsurj
          intro y
          have hy : i y ∈ Finset.univ.image (i.toOrderedHom.comp (g.comp r)) := by
            rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hy
          exact ⟨r v, i.strictMono'.injective hv⟩
      have hri : (Finset.univ.image i.toOrderedHom).card = m := by
        have hinj : Function.Injective i.toOrderedHom := i.strictMono'.injective
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      exact (Finset.card_lt_card hss).trans_eq hri
    have hmem : (Finset.univ.image (i.toOrderedHom.comp (g.comp r))).card ∈ S :=
      ⟨i.toOrderedHom.comp (g.comp r), rfl⟩
    exact Nat.find_min hS hlt_card hmem
  have hri : ∀ x, r (i x) = x := by
    have hsurj := hC_core (r.comp i.toOrderedHom)
    have hid := orderedHom_eq_id_of_surjective (r.comp i.toOrderedHom) hsurj
    intro x
    exact congrArg (fun h : OrderedHom C C => h x) hid
  exact ⟨m, C, ⟨hC_core, ⟨r⟩, ⟨i.toOrderedHom⟩⟩, r, i, hri⟩

end PureOrderedGraphs

/-! ### Encoded ordered graphs, colored ordered graphs, and permutations -/

/-- A finite ordered graph on vertices `0 < 1 < ... < numVertices - 1`, represented by its vertex
count and edge list. -/
@[ext]
structure OrderedGraph where
  /-- The number of vertices (encoded in unary). -/
  numVertices : ℕ
  /-- Declared edges as pairs of vertex indices. -/
  edges : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `OrderedGraph` with unary vertex count and binary edge pairs. -/
enc_structure encOrderedGraph : OrderedGraph where
  numVertices : encUnary,
  edges : (encList (encPair encNat encNat))

/-- The Mathlib `SimpleGraph (Fin G.numVertices)` represented by an `OrderedGraph`. -/
@[expose]
def OrderedGraph.toSimpleGraph (G : OrderedGraph) : SimpleGraph (Fin G.numVertices) :=
  SimpleGraph.fromRel fun u v : Fin G.numVertices => (u.val, v.val) ∈ G.edges

/-- Adjacency characterization for `OrderedGraph.toSimpleGraph`. -/
theorem OrderedGraph.toSimpleGraph_adj {G : OrderedGraph} {u v : Fin G.numVertices} :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ G.edges ∨ (v.val, u.val) ∈ G.edges) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Executable adjacency test on an `OrderedGraph` for arbitrary `u, v : ℕ`. -/
@[expose]
def OrderedGraph.adjBool (G : OrderedGraph) (u v : ℕ) : Bool :=
  decide (u < G.numVertices) && decide (v < G.numVertices) && decide (u ≠ v) &&
    (G.edges.any (fun e => decide (e = (u, v))) || G.edges.any (fun e => decide (e = (v, u))))

/-- `G.adjBool u v = true` iff `G.toSimpleGraph.Adj u v`. -/
theorem OrderedGraph.adjBool_eq_true_iff (G : OrderedGraph) (u v : Fin G.numVertices) :
    G.adjBool u.val v.val = true ↔ G.toSimpleGraph.Adj u v := by
  have hu : u.val < G.numVertices := u.isLt
  have hv : v.val < G.numVertices := v.isLt
  simp [adjBool, toSimpleGraph_adj, hu, hv, Fin.ext_iff]

/-- Natural-number adjacency characterization of `OrderedGraph.adjBool`. -/
theorem OrderedGraph.adjBool_eq_true_iff_nat (G : OrderedGraph) (u v : ℕ) :
    G.adjBool u v = true ↔
      ∃ (hu : u < G.numVertices) (hv : v < G.numVertices),
        G.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  constructor
  · intro h
    simp only [adjBool, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      List.any_eq_true] at h
    obtain ⟨⟨⟨hu, hv⟩, hne⟩, he⟩ := h
    refine ⟨hu, hv, OrderedGraph.toSimpleGraph_adj.mpr ⟨by simp [Fin.ext_iff, hne], ?_⟩⟩
    rcases he with ⟨e, hmem, rfl⟩ | ⟨e, hmem, rfl⟩
    · exact Or.inl hmem
    · exact Or.inr hmem
  · rintro ⟨hu, hv, hadj⟩
    exact (G.adjBool_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr hadj

instance OrderedGraph.instDecidableRelAdj (G : OrderedGraph) : DecidableRel G.toSimpleGraph.Adj :=
  fun u v => decidable_of_iff (G.adjBool u.val v.val = true) (G.adjBool_eq_true_iff u v)

/-- `OrderedGraph.numVertices` is bounded by the encoding length. -/
theorem OrderedGraph.numVertices_le_enc (G : OrderedGraph) :
    G.numVertices ≤ (encOrderedGraph G).length := by
  have h := encOrderedGraph_numVertices_length_le G
  simpa [encUnary_apply] using h

/-- Polynomial-time adjacency testing on `OrderedGraph` (binary vertex indices). -/
@[fun_prop]
theorem OrderedGraph.computableInPolyTime_adjBool :
    ComputableInPolyTime (fun p : (OrderedGraph × ℕ) × ℕ => p.1.1.adjBool p.1.2 p.2)
      (encPair (encPair encOrderedGraph encNat) encNat) encBool := by
  unfold adjBool
  have h1 : ComputableInPolyTime
      (fun p : (OrderedGraph × ℕ) × ℕ => decide (p.1.2 < p.1.1.numVertices))
      (encPair (encPair encOrderedGraph encNat) encNat) encBool :=
    binary_lt' ((snd _ _).comp (fst _ _))
      (unary_to_binary.comp (encOrderedGraph_numVertices_polyTime
        ((fst _ _).comp (fst _ _))))
  have h2 : ComputableInPolyTime
      (fun p : (OrderedGraph × ℕ) × ℕ => decide (p.2 < p.1.1.numVertices))
      (encPair (encPair encOrderedGraph encNat) encNat) encBool :=
    binary_lt' (snd _ _)
      (unary_to_binary.comp (encOrderedGraph_numVertices_polyTime
        ((fst _ _).comp (fst _ _))))
  have h3 : ComputableInPolyTime
      (fun p : (OrderedGraph × ℕ) × ℕ => decide (p.1.2 ≠ p.2))
      (encPair (encPair encOrderedGraph encNat) encNat) encBool := by
    fun_prop
  have h4 : ComputableInPolyTime
      (fun p : (OrderedGraph × ℕ) × ℕ =>
        p.1.1.edges.any (fun e => decide (e = (p.1.2, p.2))) ||
        p.1.1.edges.any (fun e => decide (e = (p.2, p.1.2))))
      (encPair (encPair encOrderedGraph encNat) encNat) encBool := by
    fun_prop
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

/-- Compositional form of `OrderedGraph.computableInPolyTime_adjBool` for `fun_prop`. -/
@[fun_prop]
theorem OrderedGraph.computableInPolyTime_adjBool_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → OrderedGraph} {u v : γ → ℕ}
    (hG : ComputableInPolyTime G enc encOrderedGraph)
    (hu : ComputableInPolyTime u enc encNat) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => (G x).adjBool (u x) (v x)) enc encBool :=
  computableInPolyTime_adjBool.comp ((hG.prod hu).prod hv)

/-- Unary-indexed compositional form of `OrderedGraph.computableInPolyTime_adjBool`. -/
@[fun_prop]
theorem OrderedGraph.computableInPolyTime_adjBool_unary {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → OrderedGraph} {u v : γ → ℕ}
    (hG : ComputableInPolyTime G enc encOrderedGraph)
    (hu : ComputableInPolyTime u enc encUnary) (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x => (G x).adjBool (u x) (v x)) enc encBool :=
  computableInPolyTime_adjBool_comp hG (unary_to_binary.comp hu) (unary_to_binary.comp hv)

/-- Executable test for whether an `OrderedGraph` is an ordered matching. -/
@[expose]
def OrderedGraph.isMatchingBool (G : OrderedGraph) : Bool :=
  (List.range G.numVertices).all fun u =>
    decide (((List.range G.numVertices).countP fun v => G.adjBool u v) = 1)

/-- `G.isMatchingBool = true` iff `G.toSimpleGraph` is an ordered matching. -/
theorem OrderedGraph.isMatchingBool_eq_true_iff (G : OrderedGraph) :
    G.isMatchingBool = true ↔ IsOrderedMatching G.toSimpleGraph := by
  simp only [isMatchingBool, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    IsOrderedMatching]
  constructor
  · intro h v
    have hv := h v.val v.isLt
    have hne : ((List.range G.numVertices).filter (fun w => G.adjBool v.val w)).length = 1 := by
      rwa [List.countP_eq_length_filter] at hv
    obtain ⟨w, hw_eq⟩ := List.length_eq_one_iff.mp hne
    have hw_mem : w ∈ (List.range G.numVertices).filter (fun w => G.adjBool v.val w) := by
      rw [hw_eq]; simp
    simp only [List.mem_filter, List.mem_range] at hw_mem
    refine ⟨⟨w, hw_mem.1⟩, (G.adjBool_eq_true_iff v ⟨w, hw_mem.1⟩).mp hw_mem.2, ?_⟩
    intro y hy
    have hy_mem : y.val ∈ (List.range G.numVertices).filter (fun w => G.adjBool v.val w) := by
      simp [List.mem_filter, List.mem_range, y.isLt, (G.adjBool_eq_true_iff v y).mpr hy]
    rw [hw_eq, List.mem_singleton] at hy_mem
    exact Fin.ext hy_mem
  · intro h u hu
    obtain ⟨w, hw, huniq⟩ := h ⟨u, hu⟩
    rw [List.countP_eq_length_filter]
    have hfilt : (List.range G.numVertices).filter (fun v => G.adjBool u v) = [w.val] := by
      apply list_eq_of_perm_of_pairwise_lt
      · rw [List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) (List.nodup_singleton _)]
        intro x
        simp only [List.mem_filter, List.mem_range, List.mem_singleton]
        constructor
        · rintro ⟨hx, hadj⟩
          have hxw : (⟨x, hx⟩ : Fin G.numVertices) = w :=
            huniq ⟨x, hx⟩ ((G.adjBool_eq_true_iff ⟨u, hu⟩ ⟨x, hx⟩).mp hadj)
          exact congrArg Fin.val hxw
        · rintro rfl
          exact ⟨w.isLt, (G.adjBool_eq_true_iff ⟨u, hu⟩ w).mpr hw⟩
      · exact List.pairwise_lt_range.filter _
      · exact List.pairwise_singleton _ _
    rw [hfilt]; rfl

/-- `OrderedGraph.isMatchingBool` is computable in polynomial time. -/
@[fun_prop]
theorem OrderedGraph.computableInPolyTime_isMatchingBool :
    ComputableInPolyTime OrderedGraph.isMatchingBool encOrderedGraph encBool := by
  unfold isMatchingBool
  have hcount : ComputableInPolyTime
      (fun p : OrderedGraph × ℕ => (List.range p.1.numVertices).countP (fun v => p.1.adjBool p.2 v))
      (encPair encOrderedGraph encUnary) encUnary := by
    fun_prop
  have htest : ComputableInPolyTime
      (fun p : OrderedGraph × ℕ =>
        decide (((List.range p.1.numVertices).countP fun v => p.1.adjBool p.2 v) = 1))
      (encPair encOrderedGraph encUnary) encBool :=
    (unary_beq hcount (const 1)).of_enc_eq fun _ => by simp [beq_eq_decide]
  exact allWithInput (range.comp (encOrderedGraph_numVertices_polyTime id')) htest

/-- Executable test for whether an `OrderedGraph` is separated. -/
@[expose]
def OrderedGraph.isSeparatedBool (G : OrderedGraph) : Bool :=
  (List.range G.numVertices).any fun s =>
    decide (s + 1 < G.numVertices) &&
    (List.range G.numVertices).all fun u =>
      (List.range G.numVertices).all fun v =>
        !G.adjBool u v ||
          (decide (u ≤ s) && decide (s < v)) || (decide (v ≤ s) && decide (s < u))

/-- `G.isSeparatedBool = true` iff `G.toSimpleGraph` is separated. -/
theorem OrderedGraph.isSeparatedBool_eq_true_iff (G : OrderedGraph) :
    G.isSeparatedBool = true ↔ IsSeparated G.toSimpleGraph := by
  simp only [isSeparatedBool, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', IsSeparated]
  constructor
  · rintro ⟨s, hs, hlt, hall⟩
    refine ⟨⟨s, hs⟩, ⟨⟨s + 1, hlt⟩, by simp [Fin.lt_def]⟩, ?_⟩
    intro u v huv
    have h := hall u.val u.isLt v.val v.isLt
    have hadj : G.adjBool u.val v.val = true := (G.adjBool_eq_true_iff u v).mpr huv
    simp only [hadj, Bool.true_eq_false, false_or] at h
    simpa [Fin.le_iff_val_le_val, Fin.lt_def] using h
  · rintro ⟨s, ⟨t, hst⟩, hall⟩
    refine ⟨s.val, s.isLt, by omega, fun u hu v hv => ?_⟩
    by_cases hadj : G.adjBool u v = true
    · have h := hall ⟨u, hu⟩ ⟨v, hv⟩ ((G.adjBool_eq_true_iff ⟨u, hu⟩ ⟨v, hv⟩).mp hadj)
      simp only [Fin.le_iff_val_le_val, Fin.lt_def] at h
      rcases h with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hadj))

/-- `OrderedGraph.isSeparatedBool` is computable in polynomial time. -/
@[fun_prop]
theorem OrderedGraph.computableInPolyTime_isSeparatedBool :
    ComputableInPolyTime OrderedGraph.isSeparatedBool encOrderedGraph encBool := by
  unfold isSeparatedBool
  have hlt : ComputableInPolyTime
      (fun p : OrderedGraph × ℕ => decide (p.2 + 1 < p.1.numVertices))
      (encPair encOrderedGraph encUnary) encBool :=
    binary_lt' (unary_to_binary.comp (unary_add' (snd _ _) (const 1)))
      (unary_to_binary.comp (encOrderedGraph_numVertices_polyTime (fst _ _)))
  have hinner : ComputableInPolyTime
      (fun q : ((OrderedGraph × ℕ) × ℕ) × ℕ =>
        !q.1.1.1.adjBool q.1.2 q.2 ||
          (decide (q.1.2 ≤ q.1.1.2) && decide (q.1.1.2 < q.2)) ||
          (decide (q.2 ≤ q.1.1.2) && decide (q.1.1.2 < q.1.2)))
      (encPair (encPair (encPair encOrderedGraph encUnary) encUnary) encUnary) encBool := by
    have h1 : ComputableInPolyTime
        (fun q : ((OrderedGraph × ℕ) × ℕ) × ℕ => decide (q.1.2 ≤ q.1.1.2))
        (encPair (encPair (encPair encOrderedGraph encUnary) encUnary) encUnary) encBool :=
      binary_le' (unary_to_binary.comp ((snd _ _).comp (fst _ _)))
        (unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
    have h2 : ComputableInPolyTime
        (fun q : ((OrderedGraph × ℕ) × ℕ) × ℕ => decide (q.1.1.2 < q.2))
        (encPair (encPair (encPair encOrderedGraph encUnary) encUnary) encUnary) encBool :=
      binary_lt' (unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
        (unary_to_binary.comp (snd _ _))
    have h3 : ComputableInPolyTime
        (fun q : ((OrderedGraph × ℕ) × ℕ) × ℕ => decide (q.2 ≤ q.1.1.2))
        (encPair (encPair (encPair encOrderedGraph encUnary) encUnary) encUnary) encBool :=
      binary_le' (unary_to_binary.comp (snd _ _))
        (unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
    have h4 : ComputableInPolyTime
        (fun q : ((OrderedGraph × ℕ) × ℕ) × ℕ => decide (q.1.1.2 < q.1.2))
        (encPair (encPair (encPair encOrderedGraph encUnary) encUnary) encUnary) encBool :=
      binary_lt' (unary_to_binary.comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
        (unary_to_binary.comp ((snd _ _).comp (fst _ _)))
    have ha : ComputableInPolyTime
        (fun q : ((OrderedGraph × ℕ) × ℕ) × ℕ => !q.1.1.1.adjBool q.1.2 q.2)
        (encPair (encPair (encPair encOrderedGraph encUnary) encUnary) encUnary) encBool :=
      bool_not.comp (by fun_prop)
    exact bool_or' (bool_or' ha (bool_and' h1 h2)) (bool_and' h3 h4)
  have hallv : ComputableInPolyTime
      (fun q : (OrderedGraph × ℕ) × ℕ =>
        (List.range q.1.1.numVertices).all fun v =>
          !q.1.1.adjBool q.2 v ||
            (decide (q.2 ≤ q.1.2) && decide (q.1.2 < v)) ||
            (decide (v ≤ q.1.2) && decide (q.1.2 < q.2)))
      (encPair (encPair encOrderedGraph encUnary) encUnary) encBool :=
    allWithInput (range.comp (encOrderedGraph_numVertices_polyTime
      ((fst _ _).comp (fst _ _)))) hinner
  have hallu : ComputableInPolyTime
      (fun p : OrderedGraph × ℕ =>
        (List.range p.1.numVertices).all fun u =>
          (List.range p.1.numVertices).all fun v =>
            !p.1.adjBool u v ||
              (decide (u ≤ p.2) && decide (p.2 < v)) ||
              (decide (v ≤ p.2) && decide (p.2 < u)))
      (encPair encOrderedGraph encUnary) encBool :=
    allWithInput (range.comp (encOrderedGraph_numVertices_polyTime (fst _ _))) hallv
  exact anyWithInput (range.comp (encOrderedGraph_numVertices_polyTime id')) (bool_and' hlt hallu)

/-- An edge-colored finite ordered graph on vertices `0 < 1 < ... < numVertices - 1`. Each entry
`((u, v), c)` assigns color `c : ℕ` to the undirected edge `{u, v}`; if an unordered pair appears
multiple times, the first occurrence fixes its color. -/
@[ext]
structure ColoredOrderedGraph where
  /-- The number of vertices (encoded in unary). -/
  numVertices : ℕ
  /-- Colored edges `((u, v), c)`. -/
  edges : List ((ℕ × ℕ) × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `ColoredOrderedGraph` with unary vertex count and binary colored edges. -/
enc_structure encColoredOrderedGraph : ColoredOrderedGraph where
  numVertices : encUnary,
  edges : (encList (encPair (encPair encNat encNat) encNat))

/-- Executable edge-color lookup on a `ColoredOrderedGraph`, returning `some c` when `{u, v}` is
an edge of color `c` and `none` otherwise. -/
@[expose]
def ColoredOrderedGraph.colorOpt (G : ColoredOrderedGraph) (u v : ℕ) : Option ℕ :=
  if decide (u < G.numVertices) && decide (v < G.numVertices) && decide (u ≠ v) then
    (G.edges.find? fun e => decide (e.1 = (u, v)) || decide (e.1 = (v, u))).map Prod.snd
  else none

/-- The underlying uncolored `OrderedGraph` of a `ColoredOrderedGraph`. -/
@[expose]
def ColoredOrderedGraph.toOrderedGraph (G : ColoredOrderedGraph) : OrderedGraph :=
  ⟨G.numVertices, G.edges.map Prod.fst⟩

/-- Vertex count of `G.toOrderedGraph`. -/
@[simp]
theorem ColoredOrderedGraph.toOrderedGraph_numVertices (G : ColoredOrderedGraph) :
    G.toOrderedGraph.numVertices = G.numVertices := rfl

/-- Edge list of `G.toOrderedGraph`. -/
@[simp]
theorem ColoredOrderedGraph.toOrderedGraph_edges (G : ColoredOrderedGraph) :
    G.toOrderedGraph.edges = G.edges.map Prod.fst := rfl

/-- The underlying Mathlib `SimpleGraph` of a `ColoredOrderedGraph`. -/
@[expose]
def ColoredOrderedGraph.toSimpleGraph (G : ColoredOrderedGraph) : SimpleGraph (Fin G.numVertices) :=
  G.toOrderedGraph.toSimpleGraph

/-- Adjacency in `G.toSimpleGraph` agrees with adjacency in `G.toOrderedGraph.toSimpleGraph`. -/
theorem ColoredOrderedGraph.toSimpleGraph_adj_iff (G : ColoredOrderedGraph)
    (u v : Fin G.numVertices) :
    G.toSimpleGraph.Adj u v ↔ G.toOrderedGraph.toSimpleGraph.Adj u v := by rfl

/-- `G.colorOpt u u = none` for every vertex index `u`. -/
@[simp]
theorem ColoredOrderedGraph.colorOpt_self (G : ColoredOrderedGraph) (u : ℕ) :
    G.colorOpt u u = none := by
  cases G; simp [colorOpt]

/-- Characterization of `G.colorOpt u v` on distinct in-bounds vertices `u ≠ v`. -/
theorem ColoredOrderedGraph.colorOpt_of_lt {G : ColoredOrderedGraph} {u v : ℕ}
    (hu : u < G.numVertices) (hv : v < G.numVertices) (hne : u ≠ v) :
    G.colorOpt u v =
      (G.edges.find? fun e => decide (e.1 = (u, v)) || decide (e.1 = (v, u))).map Prod.snd := by
  simp [colorOpt, hu, hv, hne]

/-- `ColoredOrderedGraph.colorOpt` is symmetric in its vertex arguments. -/
theorem ColoredOrderedGraph.colorOpt_symm (G : ColoredOrderedGraph) (u v : ℕ) :
    G.colorOpt u v = G.colorOpt v u := by
  unfold colorOpt
  by_cases h : u < G.numVertices ∧ v < G.numVertices ∧ u ≠ v
  · rcases h with ⟨hu, hv, hne⟩
    have hne' : v ≠ u := Ne.symm hne
    have hc1 : (decide (u < G.numVertices) && decide (v < G.numVertices) &&
        decide (u ≠ v)) = true := by simp [hu, hv, hne]
    have hc2 : (decide (v < G.numVertices) && decide (u < G.numVertices) &&
        decide (v ≠ u)) = true := by simp [hu, hv, hne']
    simp only [hc1, hc2, ↓reduceIte]
    congr 1
    induction G.edges with
    | nil => rfl
    | cons e es ih =>
      simp only [List.find?_cons, Bool.or_comm (decide (e.1 = (u, v))), ih]
  · have h' : ¬(v < G.numVertices ∧ u < G.numVertices ∧ v ≠ u) := by
      intro ⟨hv, hu, hne⟩; exact h ⟨hu, hv, Ne.symm hne⟩
    have hc1 : (decide (u < G.numVertices) && decide (v < G.numVertices) &&
        decide (u ≠ v)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    have hc2 : (decide (v < G.numVertices) && decide (u < G.numVertices) &&
        decide (v ≠ u)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    rw [hc1, hc2]; rfl

/-- `(G.colorOpt u v).isSome` iff `G.toSimpleGraph.Adj u v`. -/
theorem ColoredOrderedGraph.colorOpt_isSome_iff (G : ColoredOrderedGraph)
    (u v : Fin G.numVertices) :
    (G.colorOpt u.val v.val).isSome ↔ G.toSimpleGraph.Adj u v := by
  simp only [colorOpt, u.isLt, v.isLt, decide_true, Bool.true_and,
    toSimpleGraph, toOrderedGraph, OrderedGraph.toSimpleGraph_adj]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : (decide (u.val ≠ v.val)) = true := decide_eq_true (Fin.val_ne_of_ne huv)
    rw [hne]
    simp only [↓reduceIte, Option.isSome_map, List.find?_isSome, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, hmem, hEq⟩
      refine ⟨huv, ?_⟩
      rcases hEq with h1 | h1 <;> [left; right] <;> exact ⟨((a, b), c), hmem, h1⟩
    · rintro ⟨_, ⟨⟨⟨a, b⟩, c⟩, hmem, h1⟩ | ⟨⟨⟨a, b⟩, c⟩, hmem, h1⟩⟩
      · exact ⟨((a, b), c), hmem, Or.inl h1⟩
      · exact ⟨((a, b), c), hmem, Or.inr h1⟩

/-- A colored ordered homomorphism between edge-colored ordered graphs `G` and `H`: an ordered
homomorphism preserving edge colors. -/
@[ext]
structure ColoredOrderedHom (G H : ColoredOrderedGraph) where
  /-- The underlying vertex map. -/
  toFun : Fin G.numVertices → Fin H.numVertices
  /-- Weak monotonicity. -/
  monotone' : Monotone toFun
  /-- Color-preserving edge mapping. -/
  map_color' : ∀ {u v : Fin G.numVertices} {c : ℕ},
    G.colorOpt u.val v.val = some c → H.colorOpt (toFun u).val (toFun v).val = some c

instance {G H : ColoredOrderedGraph} :
    DFunLike (ColoredOrderedHom G H) (Fin G.numVertices) (fun _ => Fin H.numVertices) where
  coe := ColoredOrderedHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Underlying uncolored ordered homomorphism of a colored ordered homomorphism. -/
@[expose]
def ColoredOrderedHom.toOrderedHom {G H : ColoredOrderedGraph} (f : ColoredOrderedHom G H) :
    OrderedHom G.toSimpleGraph H.toSimpleGraph where
  toFun := f.toFun
  monotone' := f.monotone'
  map_rel' := by
    intro u v huv
    have hsome := (G.colorOpt_isSome_iff u v).mpr huv
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    exact (H.colorOpt_isSome_iff (f u) (f v)).mp (Option.isSome_iff_exists.mpr ⟨c, f.map_color' hc⟩)

/-- Existence of a colored ordered homomorphism `G → H`. -/
@[expose]
def HasColoredOrderedHom (G H : ColoredOrderedGraph) : Prop :=
  Nonempty (ColoredOrderedHom G H)

/-- A colored ordered graph isomorphism between `G` and `H`. -/
structure ColoredOrderedIso (G H : ColoredOrderedGraph) where
  /-- Underlying order isomorphism. -/
  toOrderIso : Fin G.numVertices ≃o Fin H.numVertices
  /-- Exact edge-color preservation. -/
  map_color_eq' : ∀ u v : Fin G.numVertices,
    H.colorOpt (toOrderIso u).val (toOrderIso v).val = G.colorOpt u.val v.val

/-- Existence of a colored ordered graph isomorphism between `G` and `H`. -/
@[expose]
def HasColoredOrderedIso (G H : ColoredOrderedGraph) : Prop :=
  Nonempty (ColoredOrderedIso G H)

/-- `G` is a **colored ordered core** when every colored ordered endomorphism `G → G` is
surjective. -/
@[expose]
def IsColoredOrderedCore (G : ColoredOrderedGraph) : Prop :=
  ∀ f : ColoredOrderedHom G G, Function.Surjective f

/-- `M` is the **colored ordered core of** `G` when `M` is a colored ordered core and `G` and `M`
are colored-ordered homomorphically equivalent. -/
@[expose]
def IsColoredOrderedCoreOf (M G : ColoredOrderedGraph) : Prop :=
  IsColoredOrderedCore M ∧ HasColoredOrderedHom G M ∧ HasColoredOrderedHom M G

/-- `ColoredOrderedGraph.toOrderedGraph` is computable in polynomial time. -/
@[fun_prop]
theorem ColoredOrderedGraph.computableInPolyTime_toOrderedGraph :
    ComputableInPolyTime ColoredOrderedGraph.toOrderedGraph
      encColoredOrderedGraph encOrderedGraph := by
  unfold toOrderedGraph
  fun_prop

/-- `ColoredOrderedGraph.colorOpt` is computable in polynomial time. -/
@[fun_prop]
theorem ColoredOrderedGraph.computableInPolyTime_colorOpt :
    ComputableInPolyTime (fun p : (ColoredOrderedGraph × ℕ) × ℕ => p.1.1.colorOpt p.1.2 p.2)
      (encPair (encPair encColoredOrderedGraph encNat) encNat) (encOption encNat) := by
  unfold colorOpt
  have hcond : ComputableInPolyTime
      (fun p : (ColoredOrderedGraph × ℕ) × ℕ =>
        decide (p.1.2 < p.1.1.numVertices) &&
          decide (p.2 < p.1.1.numVertices) && decide (p.1.2 ≠ p.2))
      (encPair (encPair encColoredOrderedGraph encNat) encNat) encBool := by
    have h1 : ComputableInPolyTime
        (fun p : (ColoredOrderedGraph × ℕ) × ℕ => decide (p.1.2 < p.1.1.numVertices))
        (encPair (encPair encColoredOrderedGraph encNat) encNat) encBool :=
      binary_lt' ((snd _ _).comp (fst _ _))
        (unary_to_binary.comp (encColoredOrderedGraph_numVertices_polyTime
          ((fst _ _).comp (fst _ _))))
    have h2 : ComputableInPolyTime
        (fun p : (ColoredOrderedGraph × ℕ) × ℕ => decide (p.2 < p.1.1.numVertices))
        (encPair (encPair encColoredOrderedGraph encNat) encNat) encBool :=
      binary_lt' (snd _ _)
        (unary_to_binary.comp (encColoredOrderedGraph_numVertices_polyTime
          ((fst _ _).comp (fst _ _))))
    have h3 : ComputableInPolyTime
        (fun p : (ColoredOrderedGraph × ℕ) × ℕ => decide (p.1.2 ≠ p.2))
        (encPair (encPair encColoredOrderedGraph encNat) encNat) encBool := by fun_prop
    exact bool_and' (bool_and' h1 h2) h3
  have hfind : ComputableInPolyTime
      (fun p : (ColoredOrderedGraph × ℕ) × ℕ =>
        (p.1.1.edges.find? fun e =>
          decide (e.1 = (p.1.2, p.2)) || decide (e.1 = (p.2, p.1.2))).map Prod.snd)
      (encPair (encPair encColoredOrderedGraph encNat) encNat) (encOption encNat) := by
    have hf : ComputableInPolyTime
        (fun p : (ColoredOrderedGraph × ℕ) × ℕ =>
          p.1.1.edges.find? fun e =>
            decide (e.1 = (p.1.2, p.2)) || decide (e.1 = (p.2, p.1.2)))
        (encPair (encPair encColoredOrderedGraph encNat) encNat)
        (encOption (encPair (encPair encNat encNat) encNat)) := by fun_prop
    exact optionMapWithInput hf (by fun_prop)
  exact hcond.ite hfind (const none)

/-! ### Permutation Pattern Matching instances -/

/-- An instance `(pattern, text)` of the **Permutation Pattern Matching** problem. -/
@[ext]
structure PermPatternInstance where
  /-- The pattern permutation `π`. -/
  pattern : List ℕ
  /-- The text permutation `Π`. -/
  text : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `PermPatternInstance` as a pair of binary natural-number lists. -/
enc_structure encPermPatternInstance : PermPatternInstance where
  pattern : (encList encNat),
  text : (encList encNat)

/-- A list `π : List ℕ` represents a permutation of `0, ..., π.length - 1`. -/
@[expose]
def IsPermList (π : List ℕ) : Prop :=
  π.Perm (List.range π.length)

/-- Characterization of `IsPermList`. -/
theorem isPermList_iff (π : List ℕ) : IsPermList π ↔ π.Perm (List.range π.length) := Iff.rfl

/-- `τ` contains `π` as a sub-permutation (order-isomorphic subsequence). -/
@[expose]
def PermContains (π τ : List ℕ) : Prop :=
  ∃ f : Fin π.length → Fin τ.length, StrictMono f ∧
    ∀ i j : Fin π.length, π[i] < π[j] ↔ τ[f i] < τ[f j]

/-- The **Permutation Pattern Matching** decision problem [Bose–Buss–Lubiw 1993]. -/
@[expose]
def PermutationPatternMatching : Set PermPatternInstance :=
  {x | IsPermList x.pattern ∧ IsPermList x.text ∧ PermContains x.pattern x.text}

/-- Membership characterization of `PermutationPatternMatching`. -/
theorem mem_permutationPatternMatching_iff (x : PermPatternInstance) :
    x ∈ PermutationPatternMatching ↔
      IsPermList x.pattern ∧ IsPermList x.text ∧ PermContains x.pattern x.text := by rfl

/-! ### Formal computational problem definitions from `arXiv:2511.23093` -/

/-- Theorem 1 (`thm:matsub`, subgraph variant): separated ordered matchings `(N, M)` where `N`
is an ordered subgraph of `M`. -/
@[expose]
def SeparatedMatchingSubgraph : Set (OrderedGraph × OrderedGraph) :=
  {p | IsSeparated p.1.toSimpleGraph ∧ IsOrderedMatching p.1.toSimpleGraph ∧
       IsSeparated p.2.toSimpleGraph ∧ IsOrderedMatching p.2.toSimpleGraph ∧
       HasOrderedSubgraph p.1.toSimpleGraph p.2.toSimpleGraph}

/-- Membership characterization of `SeparatedMatchingSubgraph`. -/
theorem mem_separatedMatchingSubgraph_iff (p : OrderedGraph × OrderedGraph) :
    p ∈ SeparatedMatchingSubgraph ↔
      IsSeparated p.1.toSimpleGraph ∧ IsOrderedMatching p.1.toSimpleGraph ∧
      IsSeparated p.2.toSimpleGraph ∧ IsOrderedMatching p.2.toSimpleGraph ∧
      HasOrderedSubgraph p.1.toSimpleGraph p.2.toSimpleGraph := by rfl

/-- Theorem 1 (`thm:matsub`, induced subgraph variant): separated ordered matchings `(N, M)`
where `N` is an induced ordered subgraph of `M`. -/
@[expose]
def SeparatedMatchingInducedSubgraph : Set (OrderedGraph × OrderedGraph) :=
  {p | IsSeparated p.1.toSimpleGraph ∧ IsOrderedMatching p.1.toSimpleGraph ∧
       IsSeparated p.2.toSimpleGraph ∧ IsOrderedMatching p.2.toSimpleGraph ∧
       HasOrderedInducedSubgraph p.1.toSimpleGraph p.2.toSimpleGraph}

/-- Membership characterization of `SeparatedMatchingInducedSubgraph`. -/
theorem mem_separatedMatchingInducedSubgraph_iff (p : OrderedGraph × OrderedGraph) :
    p ∈ SeparatedMatchingInducedSubgraph ↔
      IsSeparated p.1.toSimpleGraph ∧ IsOrderedMatching p.1.toSimpleGraph ∧
      IsSeparated p.2.toSimpleGraph ∧ IsOrderedMatching p.2.toSimpleGraph ∧
      HasOrderedInducedSubgraph p.1.toSimpleGraph p.2.toSimpleGraph := by rfl

/-- Problem `SUB_<^M` (subgraph variant): ordered matchings `(G, H)` where `G` is an ordered
subgraph of `H`. -/
@[expose]
def MatchingSubgraph : Set (OrderedGraph × OrderedGraph) :=
  {p | IsOrderedMatching p.1.toSimpleGraph ∧ IsOrderedMatching p.2.toSimpleGraph ∧
       HasOrderedSubgraph p.1.toSimpleGraph p.2.toSimpleGraph}

/-- Membership characterization of `MatchingSubgraph`. -/
theorem mem_matchingSubgraph_iff (p : OrderedGraph × OrderedGraph) :
    p ∈ MatchingSubgraph ↔
      IsOrderedMatching p.1.toSimpleGraph ∧ IsOrderedMatching p.2.toSimpleGraph ∧
      HasOrderedSubgraph p.1.toSimpleGraph p.2.toSimpleGraph := by rfl

/-- Problem `SUB_<^M` (induced subgraph variant): ordered matchings `(G, H)` where `G` is an
induced ordered subgraph of `H`. -/
@[expose]
def MatchingInducedSubgraph : Set (OrderedGraph × OrderedGraph) :=
  {p | IsOrderedMatching p.1.toSimpleGraph ∧ IsOrderedMatching p.2.toSimpleGraph ∧
       HasOrderedInducedSubgraph p.1.toSimpleGraph p.2.toSimpleGraph}

/-- Membership characterization of `MatchingInducedSubgraph`. -/
theorem mem_matchingInducedSubgraph_iff (p : OrderedGraph × OrderedGraph) :
    p ∈ MatchingInducedSubgraph ↔
      IsOrderedMatching p.1.toSimpleGraph ∧ IsOrderedMatching p.2.toSimpleGraph ∧
      HasOrderedInducedSubgraph p.1.toSimpleGraph p.2.toSimpleGraph := by rfl

/-- Problem `SUB_<` (subgraph variant): ordered graphs `(G, H)` where `G` is an ordered
subgraph of `H`. -/
@[expose]
def OrderedGraphSubgraph : Set (OrderedGraph × OrderedGraph) :=
  {p | HasOrderedSubgraph p.1.toSimpleGraph p.2.toSimpleGraph}

/-- Membership characterization of `OrderedGraphSubgraph`. -/
theorem mem_orderedGraphSubgraph_iff (p : OrderedGraph × OrderedGraph) :
    p ∈ OrderedGraphSubgraph ↔ HasOrderedSubgraph p.1.toSimpleGraph p.2.toSimpleGraph := by rfl

/-- Problem `SUB_<` (induced subgraph variant): ordered graphs `(G, H)` where `G` is an induced
ordered subgraph of `H`. -/
@[expose]
def OrderedGraphInducedSubgraph : Set (OrderedGraph × OrderedGraph) :=
  {p | HasOrderedInducedSubgraph p.1.toSimpleGraph p.2.toSimpleGraph}

/-- Membership characterization of `OrderedGraphInducedSubgraph`. -/
theorem mem_orderedGraphInducedSubgraph_iff (p : OrderedGraph × OrderedGraph) :
    p ∈ OrderedGraphInducedSubgraph ↔
      HasOrderedInducedSubgraph p.1.toSimpleGraph p.2.toSimpleGraph := by rfl

/-- Problem `Hom_<^M`: ordered matchings `(G, H)` admitting an ordered homomorphism `G → H`. -/
@[expose]
def MatchingHom : Set (OrderedGraph × OrderedGraph) :=
  {p | IsOrderedMatching p.1.toSimpleGraph ∧ IsOrderedMatching p.2.toSimpleGraph ∧
       HasOrderedHom p.1.toSimpleGraph p.2.toSimpleGraph}

/-- Membership characterization of `MatchingHom`. -/
theorem mem_matchingHom_iff (p : OrderedGraph × OrderedGraph) :
    p ∈ MatchingHom ↔
      IsOrderedMatching p.1.toSimpleGraph ∧ IsOrderedMatching p.2.toSimpleGraph ∧
      HasOrderedHom p.1.toSimpleGraph p.2.toSimpleGraph := by rfl

/-- Problem `Hom_<`: ordered graphs `(G, H)` admitting an ordered homomorphism `G → H`. -/
@[expose]
def OrderedGraphHom : Set (OrderedGraph × OrderedGraph) :=
  {p | HasOrderedHom p.1.toSimpleGraph p.2.toSimpleGraph}

/-- Membership characterization of `OrderedGraphHom`. -/
theorem mem_orderedGraphHom_iff (p : OrderedGraph × OrderedGraph) :
    p ∈ OrderedGraphHom ↔ HasOrderedHom p.1.toSimpleGraph p.2.toSimpleGraph := by rfl

/-- Section 5 (Theorem 3, `thm:matchfpt`): pairs `(G, M)` where `G` is an ordered graph, `M` is
an ordered matching, and `G → M`. -/
@[expose]
def OrderedGraphToMatchingHom : Set (OrderedGraph × OrderedGraph) :=
  {p | IsOrderedMatching p.2.toSimpleGraph ∧ HasOrderedHom p.1.toSimpleGraph p.2.toSimpleGraph}

/-- Membership characterization of `OrderedGraphToMatchingHom`. -/
theorem mem_orderedGraphToMatchingHom_iff (p : OrderedGraph × OrderedGraph) :
    p ∈ OrderedGraphToMatchingHom ↔
      IsOrderedMatching p.2.toSimpleGraph ∧ HasOrderedHom p.1.toSimpleGraph p.2.toSimpleGraph :=
  by rfl

/-- Problem `ColHom_<`: colored ordered graphs `(G, H)` admitting a colored ordered homomorphism
`G → H`. -/
@[expose]
def ColoredOrderedGraphHom : Set (ColoredOrderedGraph × ColoredOrderedGraph) :=
  {p | HasColoredOrderedHom p.1 p.2}

/-- Section 5 (Corollary 3, `cor:colhomommFPT`): pairs `(G, H)` where `G` is a colored ordered
graph, `H` is a colored ordered matching, and `G → H` as colored ordered graphs. -/
@[expose]
def ColoredOrderedGraphToMatchingHom : Set (ColoredOrderedGraph × ColoredOrderedGraph) :=
  {p | IsOrderedMatching p.2.toSimpleGraph ∧ HasColoredOrderedHom p.1 p.2}

/-- Membership characterization of `ColoredOrderedGraphToMatchingHom`. -/
theorem mem_coloredOrderedGraphToMatchingHom_iff (p : ColoredOrderedGraph × ColoredOrderedGraph) :
    p ∈ ColoredOrderedGraphToMatchingHom ↔
      IsOrderedMatching p.2.toSimpleGraph ∧ HasColoredOrderedHom p.1 p.2 := by rfl

/-- Section 5 (Theorem 4, `thm:H0FPT`): for a fixed ordered graph `H₀`, pairs `(G, H)` of
ordered `H₀`-factors with `G → H`. -/
@[expose]
def FactorHom (H₀ : OrderedGraph) : Set (OrderedGraph × OrderedGraph) :=
  {p | IsOrderedFactor H₀.toSimpleGraph p.1.toSimpleGraph ∧
       IsOrderedFactor H₀.toSimpleGraph p.2.toSimpleGraph ∧
       HasOrderedHom p.1.toSimpleGraph p.2.toSimpleGraph}

/-- Membership characterization of `FactorHom`. -/
theorem mem_factorHom_iff (H₀ : OrderedGraph) (p : OrderedGraph × OrderedGraph) :
    p ∈ FactorHom H₀ ↔
      IsOrderedFactor H₀.toSimpleGraph p.1.toSimpleGraph ∧
      IsOrderedFactor H₀.toSimpleGraph p.2.toSimpleGraph ∧
      HasOrderedHom p.1.toSimpleGraph p.2.toSimpleGraph := by rfl

/-- Problem `CORE_<`: ordered graphs `G` admitting a non-surjective ordered endomorphism
`G → G` (equivalently, `G` is not an ordered core). -/
@[expose]
def OrderedCoreProblem : Set OrderedGraph :=
  {G | ∃ f : OrderedHom G.toSimpleGraph G.toSimpleGraph, ¬Function.Surjective f}

/-- Problem `ColCORE_<`: colored ordered graphs `G` admitting a non-surjective colored ordered
endomorphism `G → G`. -/
@[expose]
def ColoredOrderedCoreProblem : Set ColoredOrderedGraph :=
  {G | ∃ f : ColoredOrderedHom G G, ¬Function.Surjective f}

end Papers.arxiv_2511_23093
