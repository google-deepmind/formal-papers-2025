module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehul Bafna, Shaghik Amirian, "Computation
   of Graph Polynomials via Tree Decomposition: Theory, Algorithms, and Python Implementation",
   arXiv:2509.16816 (v2), https://arxiv.org/abs/2509.16816. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Shared Definitions for Graph Polynomials via Composition Order

Core data structures and specifications for `Papers.arxiv_2509_16816`:

* `graphOfEdges`: explicit finite simple graph constructor from an edge list on `Fin n`.
* `SignedVertex`, `IsNicePathDecomposition`, `signedBagList`, `IsNicePathOrder`: nice path
  decompositions in bag-sequence and signed-sequence forms (Definition 6).
* `CompToken`, `IsCompositionOrder`: composition orders of finite simple graphs (Definition 7).
* `CompTrace`, `stepCompTrace`, `ValidPrefix`: left-to-right composition-order prefix trace.
* `CompDPSystem`, `mergePairs`, `stepDPTable`, `runCompDP`: finitely supported dynamic-programming
  state-transformation engine over `ι →₀ R` (Section 4).
-/

public section

namespace Papers.arxiv_2509_16816

open SimpleGraph

/-- Auxiliary symmetric simple graph builder from an explicit list of pairs on `Fin n`. -/
@[expose] def graphOfEdges (n : ℕ) (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem graphOfEdges_adj (n : ℕ) (edges : List (Fin n × Fin n)) (u v : Fin n) :
    (graphOfEdges n edges).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges) :=
  Iff.rfl

instance decidableAdjGraphOfEdges (n : ℕ) (edges : List (Fin n × Fin n)) :
    DecidableRel (graphOfEdges n edges).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

/-- Signed vertex token `+v` (introduce) or `-v` (forget) in a nice path decomposition. -/
inductive SignedVertex (V : Type*) where
  | intro (v : V)
  | forget (v : V)
  deriving DecidableEq, Repr

/-- **Definition 6 (Bag-sequence form, `main.tex:442–460`)**: a path decomposition
`X : Fin k → Finset V` is a *nice path decomposition* of `G` if `0 < k`, the first and last bags
are empty, and consecutive bags differ by a single vertex
(`#(X i \ X (i+1)) + #(X (i+1) \ X i) = 1`), matching the signed-sequence specification at
`main.tex:456–460` rather than the literal asymmetric formula at `main.tex:448`. -/
def IsNicePathDecomposition {V : Type*} [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (X : Fin k → Finset V) : Prop :=
  G.IsPathDecomposition (fun i ↦ (X i : Set V)) ∧
    ∃ hk : 0 < k,
      X ⟨0, hk⟩ = ∅ ∧
      X ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = ∅ ∧
      ∀ (i : ℕ) (hi : i + 1 < k),
        (X ⟨i, Nat.lt_of_succ_lt hi⟩ \ X ⟨i + 1, hi⟩).card +
          (X ⟨i + 1, hi⟩ \ X ⟨i, Nat.lt_of_succ_lt hi⟩).card = 1

theorem isNicePathDecomposition_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (X : Fin k → Finset V) :
    IsNicePathDecomposition G X ↔
      G.IsPathDecomposition (fun i ↦ (X i : Set V)) ∧
        ∃ hk : 0 < k,
          X ⟨0, hk⟩ = ∅ ∧
          X ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = ∅ ∧
          ∀ (i : ℕ) (hi : i + 1 < k),
            (X ⟨i, Nat.lt_of_succ_lt hi⟩ \ X ⟨i + 1, hi⟩).card +
              (X ⟨i + 1, hi⟩ \ X ⟨i, Nat.lt_of_succ_lt hi⟩).card = 1 :=
  Iff.rfl

/-- **Definition 6 (`main.tex:448` literal formula refutation)**: when `2 ≤ k` and the initial bag
`X ⟨0, _⟩ = ∅`, the literal asymmetric condition `∀ i j, |j - i| = 1 → #(X j \ X i) = 1`
cannot hold since `#(X 0 \ X 1) = 0 ≠ 1`. -/
theorem not_literal_diff_nicePathDecomposition {V : Type*} [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (X : Fin k → Finset V) (h0 : X ⟨0, by omega⟩ = ∅) :
    ¬ (∀ (i j : Fin k), (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) → (X j \ X i).card = 1) := by
  intro h
  have h01 := h ⟨1, by omega⟩ ⟨0, by omega⟩ (Or.inr rfl)
  simp [h0] at h01

/-- Successive bags obtained by executing a reversed signed vertex sequence from `∅`. -/
@[expose] def signedBagList {V : Type*} [DecidableEq V] : List (SignedVertex V) → List (Finset V)
  | [] => [∅]
  | .intro v :: rest =>
      let prev := signedBagList rest
      (insert v (prev.headD ∅)) :: prev
  | .forget v :: rest =>
      let prev := signedBagList rest
      ((prev.headD ∅).erase v) :: prev

@[simp]
theorem signedBagList_nil {V : Type*} [DecidableEq V] :
    signedBagList ([] : List (SignedVertex V)) = [∅] :=
  rfl

@[simp]
theorem signedBagList_cons_intro {V : Type*} [DecidableEq V] (v : V)
    (rest : List (SignedVertex V)) :
    signedBagList (.intro v :: rest) =
      (insert v ((signedBagList rest).headD ∅)) :: signedBagList rest :=
  rfl

@[simp]
theorem signedBagList_cons_forget {V : Type*} [DecidableEq V] (v : V)
    (rest : List (SignedVertex V)) :
    signedBagList (.forget v :: rest) =
      (((signedBagList rest).headD ∅).erase v) :: signedBagList rest :=
  rfl

/-- **Definition 6 (Signed-sequence form)**: `seq` is a valid signed nice path sequence for a
finite graph `G` if every vertex `v : V` is introduced once (`+v`) and forgotten once (`-v`) in
that order, and every edge of `G` has both endpoints simultaneously active at some step. -/
def IsNicePathOrder {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (seq : List (SignedVertex V)) : Prop :=
  (∀ v : V, seq.count (.intro v) = 1 ∧ seq.count (.forget v) = 1) ∧
    (∀ (i j : ℕ) (v : V),
      seq[i]? = some (.intro v) → seq[j]? = some (.forget v) → i < j) ∧
    (∀ ⦃u v : V⦄, G.Adj u v → ∃ B ∈ signedBagList seq.reverse, u ∈ B ∧ v ∈ B)

theorem isNicePathOrder_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (seq : List (SignedVertex V)) :
    IsNicePathOrder G seq ↔
      (∀ v : V, seq.count (.intro v) = 1 ∧ seq.count (.forget v) = 1) ∧
        (∀ (i j : ℕ) (v : V),
          seq[i]? = some (.intro v) → seq[j]? = some (.forget v) → i < j) ∧
        (∀ ⦃u v : V⦄, G.Adj u v → ∃ B ∈ signedBagList seq.reverse, u ∈ B ∧ v ∈ B) :=
  Iff.rfl

/-- Composition-order operation token: vertex addition `+v`, vertex deletion `-v`, or edge
insertion `e`. -/
inductive CompToken (V : Type*) where
  | addVertex (v : V)
  | delVertex (v : V)
  | addEdge (e : Sym2 V)
  deriving DecidableEq

/-- Extract the signed vertex from a `CompToken`, if any. -/
@[expose] def CompToken.toSignedVertex? {V : Type*} : CompToken V → Option (SignedVertex V)
  | .addVertex v => some (.intro v)
  | .delVertex v => some (.forget v)
  | .addEdge _ => none

@[simp]
theorem CompToken.toSignedVertex?_addVertex {V : Type*} (v : V) :
    (CompToken.addVertex v).toSignedVertex? = some (.intro v) :=
  rfl

@[simp]
theorem CompToken.toSignedVertex?_delVertex {V : Type*} (v : V) :
    (CompToken.delVertex v).toSignedVertex? = some (.forget v) :=
  rfl

@[simp]
theorem CompToken.toSignedVertex?_addEdge {V : Type*} (e : Sym2 V) :
    (CompToken.addEdge e).toSignedVertex? = none :=
  rfl

/-- Extract the edge from a `CompToken`, if any. -/
@[expose] def CompToken.toEdge? {V : Type*} : CompToken V → Option (Sym2 V)
  | .addVertex _ => none
  | .delVertex _ => none
  | .addEdge e => some e

@[simp]
theorem CompToken.toEdge?_addVertex {V : Type*} (v : V) :
    (CompToken.addVertex v).toEdge? = none :=
  rfl

@[simp]
theorem CompToken.toEdge?_delVertex {V : Type*} (v : V) :
    (CompToken.delVertex v).toEdge? = none :=
  rfl

@[simp]
theorem CompToken.toEdge?_addEdge {V : Type*} (e : Sym2 V) :
    (CompToken.addEdge e).toEdge? = some e :=
  rfl

/-- **Definition 7 (Composition order)**: `ord` is a valid *composition order* of a finite graph
`G` if:
1. every edge of `G` appears once in `ord` (and no non-edge appears),
2. removing all edge tokens leaves a signed nice path decomposition of `G`, and
3. every edge token `y_i = {f, g}` appears strictly after `+f, +g` and strictly before `-f, -g`.
-/
def IsCompositionOrder {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype ↑G.edgeSet] (ord : List (CompToken V)) : Prop :=
  (ord.filterMap CompToken.toEdge?).Perm G.edgeFinset.toList ∧
    (∀ v : V, ord.count (.addVertex v) = 1 ∧ ord.count (.delVertex v) = 1) ∧
    (∀ (i : ℕ) (e : Sym2 V), ord[i]? = some (.addEdge e) →
      ∀ u ∈ e,
        (∃ a < i, ord[a]? = some (.addVertex u)) ∧
        (∃ c > i, ord[c]? = some (.delVertex u))) ∧
    (∀ (a c : ℕ) (v : V),
      ord[a]? = some (.addVertex v) → ord[c]? = some (.delVertex v) → a < c)

theorem isCompositionOrder_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype ↑G.edgeSet] (ord : List (CompToken V)) :
    IsCompositionOrder G ord ↔
      (ord.filterMap CompToken.toEdge?).Perm G.edgeFinset.toList ∧
        (∀ v : V, ord.count (.addVertex v) = 1 ∧ ord.count (.delVertex v) = 1) ∧
        (∀ (i : ℕ) (e : Sym2 V), ord[i]? = some (.addEdge e) →
          ∀ u ∈ e,
            (∃ a < i, ord[a]? = some (.addVertex u)) ∧
            (∃ c > i, ord[c]? = some (.delVertex u))) ∧
        (∀ (a c : ℕ) (v : V),
          ord[a]? = some (.addVertex v) → ord[c]? = some (.delVertex v) → a < c) :=
  Iff.rfl

/-- Tracker state recording seen vertices, active bag, and seen edges while scanning a
composition order from left to right. -/
structure CompTrace (V : Type*) where
  /-- Vertices introduced so far (`+v`). -/
  seenVerts : Finset V
  /-- Currently active bag vertices (introduced and not yet deleted with `-v`). -/
  activeBag : Finset V
  /-- Edges inserted so far (`e`). -/
  seenEdges : Finset (Sym2 V)

/-- Single-step update of `CompTrace` on a `CompToken`. -/
@[expose] def stepCompTrace {V : Type*} [DecidableEq V] (st : CompTrace V) :
    CompToken V → CompTrace V
  | .addVertex v => ⟨insert v st.seenVerts, insert v st.activeBag, st.seenEdges⟩
  | .delVertex v => ⟨st.seenVerts, st.activeBag.erase v, st.seenEdges⟩
  | .addEdge e => ⟨st.seenVerts, st.activeBag, insert e st.seenEdges⟩

@[simp]
theorem stepCompTrace_addVertex {V : Type*} [DecidableEq V] (st : CompTrace V) (v : V) :
    stepCompTrace st (.addVertex v) =
      ⟨insert v st.seenVerts, insert v st.activeBag, st.seenEdges⟩ :=
  rfl

@[simp]
theorem stepCompTrace_delVertex {V : Type*} [DecidableEq V] (st : CompTrace V) (v : V) :
    stepCompTrace st (.delVertex v) = ⟨st.seenVerts, st.activeBag.erase v, st.seenEdges⟩ :=
  rfl

@[simp]
theorem stepCompTrace_addEdge {V : Type*} [DecidableEq V] (st : CompTrace V) (e : Sym2 V) :
    stepCompTrace st (.addEdge e) = ⟨st.seenVerts, st.activeBag, insert e st.seenEdges⟩ :=
  rfl

/-- Prefix validity predicate for a list of composition tokens scanned up to a given point. -/
structure ValidPrefix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype ↑G.edgeSet] (st : CompTrace V) (rem : List (CompToken V)) : Prop where
  active_sub_seen : st.activeBag ⊆ st.seenVerts
  edges_sub_graph : st.seenEdges ⊆ G.edgeFinset
  edges_sub_seen : ∀ e ∈ st.seenEdges, ∀ u ∈ e, u ∈ st.seenVerts
  edges_perm : (rem.filterMap CompToken.toEdge?).Perm (G.edgeFinset \ st.seenEdges).toList
  add_vert_spec : ∀ v : V,
    rem.count (.addVertex v) = (if v ∈ st.seenVerts then 0 else 1)
  del_vert_spec : ∀ v : V,
    rem.count (.delVertex v) = (if v ∈ st.seenVerts \ st.activeBag then 0 else 1)
  edge_endpoints_active : ∀ (i : ℕ) (e : Sym2 V), rem[i]? = some (.addEdge e) →
    ∀ u ∈ e,
      (u ∈ st.activeBag ∨ ∃ a < i, rem[a]? = some (.addVertex u)) ∧
      (∃ c > i, rem[c]? = some (.delVertex u))
  add_before_del : ∀ (a c : ℕ) (v : V),
    rem[a]? = some (.addVertex v) → rem[c]? = some (.delVertex v) → a < c

/-- General composition-order state-transformation system (Section 4):
* `init` (`Z₀`): initial state map `ι →₀ R`,
* `addVertex` (`δ_v`): single-state transition producing weighted index-polynomial pairs on `+v`,
* `delVertex` (`η_v`): single-state transition on `-v`,
* `addEdge` (`β_e`): single-state transition on edge insertion `e`.
Identical indices produced across states are aggregated by addition
`(y, f₁) + (y, f₂) ↦ (y, f₁ + f₂)`. -/
structure CompDPSystem (V ι R : Type*) [DecidableEq ι] [AddCommMonoid R] where
  /-- Initial DP state table at the empty bag `∅`. -/
  init : ι →₀ R
  /-- Vertex-addition transition `δ_v` on `+v`. -/
  addVertex : V → ι → R → List (ι × R)
  /-- Vertex-deletion transition `η_v` on `-v`. -/
  delVertex : V → ι → R → List (ι × R)
  /-- Edge-insertion transition `β_e` on `e`. -/
  addEdge : Sym2 V → ι → R → List (ι × R)

/-- Aggregate a list of `(index, polynomial)` pairs into a finitely supported map `ι →₀ R` by
summing polynomials sharing the same index. -/
@[expose] noncomputable def mergePairs {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] :
    List (ι × R) → (ι →₀ R)
  | [] => 0
  | (y, f) :: rest => Finsupp.single y f + mergePairs rest

@[simp]
theorem mergePairs_nil {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] :
    mergePairs ([] : List (ι × R)) = 0 :=
  rfl

@[simp]
theorem mergePairs_cons {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] (y : ι) (f : R)
    (rest : List (ι × R)) :
    mergePairs ((y, f) :: rest) = Finsupp.single y f + mergePairs rest :=
  rfl

/-- Apply a local transition `step : ι → R → List (ι × R)` across all active entries of a
finitely supported state table `Z : ι →₀ R`, merging identical output indices by addition. -/
@[expose] noncomputable def stepDPTable {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (step : ι → R → List (ι × R)) (Z : ι →₀ R) : ι →₀ R :=
  Z.sum fun y f ↦ mergePairs (step y f)

theorem stepDPTable_eq_sum {ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (step : ι → R → List (ι × R)) (Z : ι →₀ R) :
    stepDPTable step Z = Z.sum fun y f ↦ mergePairs (step y f) :=
  rfl

/-- Execute a `CompDPSystem` step by step along a composition order `ord`. -/
@[expose] noncomputable def runCompDP {V ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (sys : CompDPSystem V ι R) (ord : List (CompToken V)) : ι →₀ R :=
  ord.foldl
    (fun Z tok ↦ match tok with
      | .addVertex v => stepDPTable (sys.addVertex v) Z
      | .delVertex v => stepDPTable (sys.delVertex v) Z
      | .addEdge e => stepDPTable (sys.addEdge e) Z)
    sys.init

theorem runCompDP_eq_foldl {V ι R : Type*} [DecidableEq ι] [AddCommMonoid R]
    (sys : CompDPSystem V ι R) (ord : List (CompToken V)) :
    runCompDP sys ord = ord.foldl
      (fun Z tok ↦ match tok with
        | .addVertex v => stepDPTable (sys.addVertex v) Z
        | .delVertex v => stepDPTable (sys.delVertex v) Z
        | .addEdge e => stepDPTable (sys.addEdge e) Z)
      sys.init :=
  rfl

end Papers.arxiv_2509_16816
