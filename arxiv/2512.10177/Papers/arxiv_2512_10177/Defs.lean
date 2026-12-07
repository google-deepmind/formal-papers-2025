module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Partition
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import Mathlib.Data.Multiset.Pairwise
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
public import TauCeti.Combinatorics.Graph.Isomorphism

/-!
# Stable Partitions, Bell Coloring Graphs, and Bell Coloring Multigraphs

This module defines stable `k`-partitions (`StablePartition G k`), responsible-vertex adjacency
(`AdjAt G k v P Q`), Bell coloring graphs (`bellGraph G k`), Bell coloring multigraphs
(`bellMultigraph G k`), universal-vertex reductions (`bellGraphUniversalIso`,
`bellMultigraphUniversalIso`), and the universal-free core equivalence (`UniversalCoreIso G₁ G₂`).
All results are proved under standard Lean axioms.
-/

public section

universe u

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Internal Multiset and `Sym2` Helpers -/

private theorem pairwise_disjoint_cons {α : Type*} [GeneralizedBooleanAlgebra α]
    {a : α} {m : Multiset α} :
    (a ::ₘ m).Pairwise Disjoint ↔ m.Pairwise Disjoint ∧ ∀ b ∈ m, Disjoint a b := by
  constructor
  · rintro ⟨l, hl, hp⟩
    have ha : a ∈ l := Multiset.mem_coe.mp (hl ▸ Multiset.mem_cons_self a m)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    rw [List.pairwise_append] at hp; obtain ⟨hp₁, hp₂, hp₁₂⟩ := hp
    rw [List.pairwise_cons] at hp₂
    have hm : m = ↑(l₁ ++ l₂) := by
      classical
      refine (Multiset.cons_inj_right a).mp ?_
      calc
        a ::ₘ m = ↑(l₁ ++ a :: l₂) := hl
        _ = ↑l₁ + a ::ₘ ↑l₂ := by rw [← Multiset.coe_add, ← Multiset.cons_coe]
        _ = a ::ₘ (↑l₁ + ↑l₂) := Multiset.add_cons a _ _
        _ = a ::ₘ ↑(l₁ ++ l₂) := by rw [Multiset.coe_add]
    subst hm
    refine ⟨⟨l₁ ++ l₂, rfl, List.pairwise_append.mpr ⟨hp₁, hp₂.2,
      fun x hx y hy ↦ hp₁₂ x hx y (List.mem_cons_of_mem a hy)⟩⟩, fun b hb ↦ ?_⟩
    rcases List.mem_append.mp (Multiset.mem_coe.mp hb) with hb | hb
    · exact (hp₁₂ b hb a List.mem_cons_self).symm
    · exact hp₂.1 b hb
  · rintro ⟨⟨l, rfl, hp⟩, hdisj⟩
    exact ⟨a :: l, rfl, List.pairwise_cons.mpr ⟨fun b hb ↦ hdisj b (Multiset.mem_coe.mpr hb), hp⟩⟩

private theorem map_sdiff_singleton_eq_self {V : Type*} {m : Multiset (Set V)} {v : V}
    (hv : ∀ s ∈ m, v ∉ s) : m.map (· \ {v}) = m := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    simp only [Multiset.map_cons, sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr
      (hv a (Multiset.mem_cons_self a s))), ih (fun b hb ↦ hv b (Multiset.mem_cons_of_mem hb))]

private theorem sym2_map_symm_map {α β : Type*} (e : α ≃ β) (p : Sym2 α) :
    (p.map e).map e.symm = p := by
  rw [Sym2.map_map]
  have h : (e.symm ∘ e) = id := funext e.symm_apply_apply
  rw [h]; exact congr_fun Sym2.map_id' p

private theorem sym2_map_equiv_eq_iff {α β : Type*} (e : α ≃ β) (p : Sym2 α) (x y : α) :
    p.map e = s(e x, e y) ↔ p = s(x, y) :=
  ⟨fun h ↦ by simpa [sym2_map_symm_map] using congr_arg (Sym2.map e.symm) h, fun h ↦ h ▸ rfl⟩

/-! ### Stable `k`-partitions -/

/-- A stable `k`-partition of a simple graph `G` is an unordered multiset of `k` (possibly empty)
independent subsets of `V` that partition `V`. -/
@[ext]
structure StablePartition {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- The unordered multiset of `k` (possibly empty) independent parts partitioning `V`. -/
  parts : Multiset (Set V)
  /-- The multiset has exactly `k` parts (counting empty parts with multiplicity). -/
  card_parts : parts.card = k
  /-- Distinct entries in `parts` are disjoint; nonempty parts have multiplicity `1` while `∅`
  may appear with arbitrary multiplicity. -/
  pairwise_disjoint : parts.Pairwise Disjoint
  /-- Every vertex of `G` belongs to some part in `parts`. -/
  exists_mem : ∀ v : V, ∃ s ∈ parts, v ∈ s
  /-- Every part in `parts` is an independent set of `G`. -/
  isIndepSet_of_mem : ∀ ⦃s : Set V⦄, s ∈ parts → G.IsIndepSet s

namespace StablePartition

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- Two stable `k`-partitions are equal if and only if their underlying multisets of parts agree. -/
@[simp]
theorem parts_inj {P Q : StablePartition G k} : P.parts = Q.parts ↔ P = Q :=
  ⟨StablePartition.ext, congr_arg parts⟩

/-- Two entries in `P.parts` that are not equal are disjoint. -/
theorem disjoint_of_mem_of_ne (P : StablePartition G k) {s₁ s₂ : Set V}
    (hs₁ : s₁ ∈ P.parts) (hs₂ : s₂ ∈ P.parts) (hne : s₁ ≠ s₂) : Disjoint s₁ s₂ :=
  P.pairwise_disjoint.forall hs₁ hs₂ hne

/-- Any two parts in `P.parts` sharing a vertex `v` coincide. -/
theorem eq_of_mem_of_mem (P : StablePartition G k) {s₁ s₂ : Set V} {v : V}
    (hs₁ : s₁ ∈ P.parts) (hs₂ : s₂ ∈ P.parts) (hv₁ : v ∈ s₁) (hv₂ : v ∈ s₂) : s₁ = s₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (P.disjoint_of_mem_of_ne hs₁ hs₂ hne) hv₁ hv₂

/-- Two vertices belonging to the same part of a stable partition are nonadjacent in `G`. -/
theorem not_adj_of_mem_same_part (P : StablePartition G k) {s : Set V} (hs : s ∈ P.parts)
    {u v : V} (hu : u ∈ s) (hv : v ∈ s) : ¬ G.Adj u v := by
  by_cases huv : u = v
  · subst huv; exact G.loopless.irrefl u
  · exact P.isIndepSet_of_mem hs hu hv huv

/-- The unique part of `P` containing the vertex `v`. -/
noncomputable def partOf (P : StablePartition G k) (v : V) : Set V := (P.exists_mem v).choose

/-- The part `P.partOf v` belongs to `P.parts`. -/
@[simp]
theorem partOf_mem (P : StablePartition G k) (v : V) : P.partOf v ∈ P.parts :=
  (P.exists_mem v).choose_spec.1

/-- Every vertex belongs to its own part `P.partOf v`. -/
@[simp]
theorem mem_partOf_self (P : StablePartition G k) (v : V) : v ∈ P.partOf v :=
  (P.exists_mem v).choose_spec.2

/-- The part of `P` containing `v` is nonempty. -/
theorem partOf_nonempty (P : StablePartition G k) (v : V) : (P.partOf v).Nonempty :=
  ⟨v, P.mem_partOf_self v⟩

/-- Characterization of `P.partOf v` as the unique part in `P.parts` containing `v`. -/
theorem partOf_eq_of_mem (P : StablePartition G k) {s : Set V} {v : V}
    (hs : s ∈ P.parts) (hv : v ∈ s) : P.partOf v = s :=
  P.eq_of_mem_of_mem (P.partOf_mem v) hs (P.mem_partOf_self v) hv

/-- Vertex `u` belongs to `P.partOf v` if and only if `u` and `v` have the same part in `P`. -/
theorem mem_partOf_iff {P : StablePartition G k} {u v : V} :
    u ∈ P.partOf v ↔ P.partOf u = P.partOf v :=
  ⟨fun h ↦ P.partOf_eq_of_mem (P.partOf_mem v) h, fun h ↦ h ▸ P.mem_partOf_self u⟩

/-- For every vertex `v`, the part `P.partOf v` is an independent set in `G`. -/
theorem isIndepSet_partOf (P : StablePartition G k) (v : V) : G.IsIndepSet (P.partOf v) :=
  P.isIndepSet_of_mem (P.partOf_mem v)

/-- Adjacent vertices in `G` lie in distinct parts of any stable `k`-partition `P`. -/
theorem partOf_ne_of_adj (P : StablePartition G k) {u v : V} (hadj : G.Adj u v) :
    P.partOf u ≠ P.partOf v := fun heq ↦
  P.not_adj_of_mem_same_part (P.partOf_mem v) (heq ▸ P.mem_partOf_self u)
    (P.mem_partOf_self v) hadj

/-- Every nonempty part `s ∈ P.parts` splits off uniquely from `P.parts` with disjoint remainder. -/
theorem exists_cons_of_mem_nonempty (P : StablePartition G k) {s : Set V}
    (hs : s ∈ P.parts) (hne : s.Nonempty) :
    ∃ R : Multiset (Set V), P.parts = s ::ₘ R ∧ s ∉ R ∧ ∀ t ∈ R, Disjoint s t := by
  classical
  have hp : (s ::ₘ P.parts.erase s).Pairwise Disjoint := by
    rw [Multiset.cons_erase hs]; exact P.pairwise_disjoint
  exact ⟨P.parts.erase s, (Multiset.cons_erase hs).symm,
    fun hmem ↦ hne.ne_empty (disjoint_self.mp ((pairwise_disjoint_cons.mp hp).2 s hmem)),
    (pairwise_disjoint_cons.mp hp).2⟩

/-- Splitting `P.parts` at `P.partOf v` yields a remainder multiset `R` whose parts all avoid `v`
and are disjoint from `P.partOf v`. -/
theorem exists_cons_partOf (P : StablePartition G k) (v : V) :
    ∃ R : Multiset (Set V), P.parts = P.partOf v ::ₘ R ∧
      ∀ s ∈ R, v ∉ s ∧ Disjoint (P.partOf v) s := by
  obtain ⟨R, hR, _, hdisj⟩ := P.exists_cons_of_mem_nonempty (P.partOf_mem v) (P.partOf_nonempty v)
  exact ⟨R, hR, fun s hs ↦
    ⟨Set.disjoint_left.mp (hdisj s hs) (P.mem_partOf_self v), hdisj s hs⟩⟩

/-- Every nonempty part of a stable `k`-partition has multiplicity `1`. -/
theorem count_eq_one_of_nonempty (P : StablePartition G k) [DecidableEq (Set V)] {s : Set V}
    (hs : s ∈ P.parts) (hne : s.Nonempty) : P.parts.count s = 1 := by
  obtain ⟨R, hR, hnotmem, _⟩ := P.exists_cons_of_mem_nonempty hs hne
  rw [hR, Multiset.count_cons_self, Multiset.count_eq_zero.mpr hnotmem]

/-- Two stable `k`-partitions of `G` are equal if every vertex has the same part in both. -/
theorem eq_of_forall_partOf_eq {P Q : StablePartition G k}
    (h : ∀ v : V, P.partOf v = Q.partOf v) : P = Q := by
  classical
  ext1
  have hnodup : ∀ S : StablePartition G k, (S.parts.filter Set.Nonempty).Nodup := fun S ↦ by
    rw [Multiset.nodup_iff_count_le_one]; intro s
    by_cases hs : s ∈ S.parts.filter Set.Nonempty
    · rw [Multiset.mem_filter] at hs
      rw [Multiset.count_filter_of_pos hs.2, S.count_eq_one_of_nonempty hs.1 hs.2]
    · simp [Multiset.count_eq_zero.mpr hs]
  have hmem : ∀ (S : StablePartition G k) (s : Set V),
      s ∈ S.parts.filter Set.Nonempty ↔ ∃ v : V, S.partOf v = s := fun S s ↦ by
    rw [Multiset.mem_filter]
    exact ⟨fun ⟨hs, v, hv⟩ ↦ ⟨v, S.partOf_eq_of_mem hs hv⟩,
      fun ⟨v, hv⟩ ↦ hv ▸ ⟨S.partOf_mem v, S.partOf_nonempty v⟩⟩
  have hfilt : P.parts.filter Set.Nonempty = Q.parts.filter Set.Nonempty :=
    (Multiset.Nodup.ext (hnodup P) (hnodup Q)).mpr fun s ↦ by simp only [hmem, h]
  have hempty : ∀ S : StablePartition G k,
      S.parts.filter (fun s : Set V ↦ ¬ s.Nonempty) =
        Multiset.replicate (k - (S.parts.filter Set.Nonempty).card) ∅ := fun S ↦ by
    have hc := congr_arg Multiset.card (Multiset.filter_add_not Set.Nonempty S.parts)
    rw [Multiset.card_add, S.card_parts] at hc
    have hc' : (S.parts.filter (fun s : Set V ↦ ¬ s.Nonempty)).card =
        k - (S.parts.filter Set.Nonempty).card := by omega
    rw [← hc', Multiset.eq_replicate]
    exact ⟨rfl, fun s hs ↦ Set.not_nonempty_iff_eq_empty.mp (Multiset.mem_filter.mp hs).2⟩
  rw [← Multiset.filter_add_not Set.Nonempty P.parts,
    ← Multiset.filter_add_not Set.Nonempty Q.parts, hempty P, hempty Q, hfilt]

/-- Extensionality of stable `k`-partitions via `partOf`. -/
theorem ext_partOf_iff {P Q : StablePartition G k} : P = Q ↔ ∀ v : V, P.partOf v = Q.partOf v :=
  ⟨fun h _ ↦ h ▸ rfl, eq_of_forall_partOf_eq⟩

/-- Stable `k`-partition induced by forgetting the color labels of a proper `k`-coloring of `G`. -/
def ofColoring (c : G.Coloring (Fin k)) : StablePartition G k where
  parts := (List.ofFn fun j : Fin k ↦ ({v : V | c v = j} : Set V))
  card_parts := by simp
  pairwise_disjoint := ⟨_, rfl, List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
    rw [List.getElem_ofFn, List.getElem_ofFn, Set.disjoint_left]
    intro v hv₁ hv₂; exact Nat.ne_of_lt hij (Fin.ext_iff.mp (hv₁.symm.trans hv₂))⟩
  exists_mem v := ⟨{u : V | c u = c v},
    Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨c v, rfl⟩), rfl⟩
  isIndepSet_of_mem := by
    intro s hs; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hs)
    exact fun u hu v hv _ hadj ↦ c.valid hadj (hu.trans hv.symm)

/-- Underlying multiset of parts of `StablePartition.ofColoring c`. -/
@[simp]
theorem parts_ofColoring (c : G.Coloring (Fin k)) :
    (ofColoring c).parts = (List.ofFn fun j : Fin k ↦ ({v : V | c v = j} : Set V)) := by
  simp [ofColoring]

/-- Every stable `k`-partition arises from some proper `k`-coloring `G.Coloring (Fin k)`. -/
theorem exists_ofColoring (P : StablePartition G k) :
    ∃ c : G.Coloring (Fin k), ofColoring c = P := by
  obtain ⟨l, hl, hp⟩ := P.pairwise_disjoint
  have hlen : l.length = k := by
    have hc : (l : Multiset (Set V)).card = k := hl ▸ P.card_parts
    simpa using hc
  have hmem : ∀ v : V, ∃ idx : Fin l.length, v ∈ l[idx] := fun v ↦ by
    obtain ⟨s, hs, hv⟩ := P.exists_mem v
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp (Multiset.mem_coe.mp (hl ▸ hs))
    exact ⟨idx, hv⟩
  let idxOf : V → Fin l.length := fun v ↦ (hmem v).choose
  have hidx_mem : ∀ v : V, v ∈ l[idxOf v] := fun v ↦ (hmem v).choose_spec
  let c : G.Coloring (Fin k) := Coloring.mk (fun v ↦ (idxOf v).cast hlen) fun {u v} hadj heq ↦ by
    have hi : idxOf u = idxOf v := Fin.ext (by simpa using Fin.ext_iff.mp heq)
    have hmemP : l[idxOf v] ∈ P.parts := by
      rw [hl]; exact Multiset.mem_coe.mpr (List.getElem_mem _)
    have hu_mem : u ∈ l[idxOf v] := by
      simpa [hi] using hidx_mem u
    exact P.not_adj_of_mem_same_part hmemP hu_mem (hidx_mem v) hadj
  refine ⟨c, StablePartition.ext ?_⟩
  change ↑(List.ofFn fun j : Fin k ↦ ({v : V | (idxOf v).cast hlen = j} : Set V)) = P.parts
  rw [hl]; congr 1
  refine List.ext_getElem (by simp [hlen]) fun n hn₁ hn₂ ↦ ?_
  rw [List.getElem_ofFn]; ext v; simp only [Set.mem_ofPred_eq, Fin.ext_iff, Fin.val_cast]
  refine ⟨fun hv ↦ hv ▸ hidx_mem v, fun hv ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Set.disjoint_left.mp (List.pairwise_iff_getElem.mp hp _ _ (idxOf v).2 hn₂ hlt)
      (hidx_mem v) hv
  · exact Set.disjoint_left.mp (List.pairwise_iff_getElem.mp hp _ _ hn₂ (idxOf v).2 hgt)
      hv (hidx_mem v)

/-- If `m` vertices lie in pairwise distinct parts of `P`, then `m ≤ k`. -/
theorem le_of_injective_partOf {m : ℕ} (P : StablePartition G k) {f : Fin m → V}
    (hinj : Function.Injective (fun i ↦ P.partOf (f i))) : m ≤ k := by
  classical
  let g : Fin m ↪ {s : Set V // s ∈ P.parts.toFinset} :=
    ⟨fun i ↦ ⟨P.partOf (f i), Multiset.mem_toFinset.mpr (P.partOf_mem (f i))⟩,
      fun _ _ h ↦ hinj (congr_arg Subtype.val h)⟩
  calc
    m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ ≤ Fintype.card {s : Set V // s ∈ P.parts.toFinset} := Fintype.card_le_of_embedding g
    _ = P.parts.toFinset.card := Fintype.card_coe _
    _ ≤ P.parts.card := Multiset.toFinset_card_le P.parts
    _ = k := P.card_parts

/-- Underlying proper `SimpleGraph.Partition` obtained by discarding empty parts from `P`. -/
def toPartition (P : StablePartition G k) : G.Partition where
  parts := {s : Set V | s ∈ P.parts ∧ s.Nonempty}
  isPartition := ⟨fun h ↦ h.2.ne_empty rfl, fun v ↦
    ⟨P.partOf v, ⟨⟨P.partOf_mem v, P.partOf_nonempty v⟩, P.mem_partOf_self v⟩,
      fun _ ⟨⟨hs, _⟩, hv⟩ ↦ (P.partOf_eq_of_mem hs hv).symm⟩⟩
  independent _ hs := P.isIndepSet_of_mem hs.1

/-- The parts of `P.toPartition` are precisely the nonempty parts in `P.parts`. -/
@[simp]
theorem parts_toPartition (P : StablePartition G k) :
    P.toPartition.parts = {s : Set V | s ∈ P.parts ∧ s.Nonempty} := by rfl

/-- The part of `v` in `P.toPartition` agrees with `P.partOf v`. -/
@[simp]
theorem partOfVertex_toPartition (P : StablePartition G k) (v : V) :
    P.toPartition.partOfVertex v = P.partOf v :=
  (P.partOf_eq_of_mem (P.toPartition.partOfVertex_mem v).1
    (P.toPartition.mem_partOfVertex v)).symm

/-- On a finite vertex type `V`, the type of stable `k`-partitions of `G` is finite. -/
instance instFiniteStablePartition [Finite V] (G : SimpleGraph V) (k : ℕ) :
    Finite (StablePartition G k) := by
  classical
  cases nonempty_fintype V
  exact Finite.of_injective (fun P : StablePartition G k ↦ Sym.mk P.parts P.card_parts)
    fun _ _ h ↦ StablePartition.ext (congr_arg Sym.toMultiset h)

private def mapIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (P : StablePartition G₁ k) : StablePartition G₂ k where
  parts := P.parts.map (Set.image e)
  card_parts := by rw [Multiset.card_map, P.card_parts]
  pairwise_disjoint := by
    obtain ⟨l, hl, hp⟩ := P.pairwise_disjoint
    exact ⟨l.map (Set.image e), by simp [hl],
      hp.map (Set.image e) fun _ _ hab ↦ Set.disjoint_image_of_injective e.injective hab⟩
  exists_mem w := by
    obtain ⟨s, hs, hw⟩ := P.exists_mem (e.symm w)
    exact ⟨e '' s, Multiset.mem_map.mpr ⟨s, hs, rfl⟩, e.symm w, hw, e.apply_symm_apply w⟩
  isIndepSet_of_mem := by
    intro s' hs'; obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hs'
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj
    exact P.isIndepSet_of_mem hs ha hb (fun h ↦ hne (congr_arg e h)) (e.map_adj_iff.mp hadj)

/-- Transport a stable `k`-partition along a graph isomorphism `e : G₁ ≃g G₂`. -/
def congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) : StablePartition G₁ k ≃ StablePartition G₂ k where
  toFun := mapIso e
  invFun := mapIso e.symm
  left_inv P := by ext1; simp [mapIso, Multiset.map_map, Set.image_image]
  right_inv Q := by ext1; simp [mapIso, Multiset.map_map, Set.image_image]

/-- Underlying multiset of parts of `StablePartition.congr e k P`. -/
@[simp]
theorem parts_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) (P : StablePartition G₁ k) :
    (congr e k P).parts = P.parts.map (Set.image e) := by rfl

/-- Formula for `partOf` after transporting a stable partition along `e : G₁ ≃g G₂`. -/
@[simp]
theorem partOf_congr_apply {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) (P : StablePartition G₁ k) (w : V₂) :
    (congr e k P).partOf w = e '' P.partOf (e.symm w) :=
  partOf_eq_of_mem _ (by rw [parts_congr]; exact Multiset.mem_map.mpr ⟨_, P.partOf_mem _, rfl⟩)
    ⟨e.symm w, P.mem_partOf_self _, e.apply_symm_apply w⟩

/-- Formula for `partOf (e v)` under `StablePartition.congr e k`. -/
theorem partOf_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) (P : StablePartition G₁ k) (v : V₁) :
    (congr e k P).partOf (e v) = e '' P.partOf v := by
  simp [partOf_congr_apply e k P (e v)]

/-- Symmetry of `StablePartition.congr`. -/
@[simp]
theorem congr_symm {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) : (congr e k).symm = congr e.symm k := by rfl

/-- Identity law for `StablePartition.congr`. -/
@[simp]
theorem congr_refl (G : SimpleGraph V) (k : ℕ) :
    congr (Iso.refl : G ≃g G) k = Equiv.refl (StablePartition G k) := by ext P : 1; ext1; simp

/-- Composition law for `StablePartition.congr`. -/
theorem congr_trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} (e₁ : G₁ ≃g G₂) (e₂ : G₂ ≃g G₃) (k : ℕ) :
    (congr e₁ k).trans (congr e₂ k) = congr (e₁.trans e₂) k := by
  ext P : 1; ext1; simp [Multiset.map_map, Set.image_image]

/-- Multiset of `k` subsets obtained by removing `v` from its part in `P` (`P - v`). -/
def eraseVertex (P : StablePartition G k) (v : V) : Multiset (Set V) := P.parts.map (· \ {v})

/-- Unfolded definition of `eraseVertex`. -/
theorem eraseVertex_def (P : StablePartition G k) (v : V) :
    P.eraseVertex v = P.parts.map (· \ {v}) := by rfl

/-- Removing a vertex from `P` preserves the multiset cardinality `k`. -/
@[simp]
theorem card_eraseVertex (P : StablePartition G k) (v : V) : (P.eraseVertex v).card = k := by
  rw [eraseVertex_def, Multiset.card_map, P.card_parts]

/-- Multiset of `k` subsets obtained by restricting each part of `P` to `W` (`P|_W`). -/
def restrictTo (P : StablePartition G k) (W : Set V) : Multiset (Set V) := P.parts.map (· ∩ W)

/-- Unfolded definition of `restrictTo`. -/
theorem restrictTo_def (P : StablePartition G k) (W : Set V) :
    P.restrictTo W = P.parts.map (· ∩ W) := by rfl

/-- Restricting `P` to `W` preserves the multiset cardinality `k`. -/
@[simp]
theorem card_restrictTo (P : StablePartition G k) (W : Set V) : (P.restrictTo W).card = k := by
  rw [restrictTo_def, Multiset.card_map, P.card_parts]

/-- Restricting `P` to `Set.univ` recovers `P.parts`. -/
@[simp]
theorem restrictTo_univ (P : StablePartition G k) : P.restrictTo Set.univ = P.parts := by
  simp [P.restrictTo_def]

/-- Removing `v` from `P` coincides with restricting `P` to `{v}ᶜ`. -/
theorem eraseVertex_eq_restrictTo_compl (P : StablePartition G k) (v : V) :
    P.eraseVertex v = P.restrictTo ({v}ᶜ) := by
  simp [P.eraseVertex_def, P.restrictTo_def, Set.sdiff_eq]

/-- Iterated restriction of `P` to `W₁` and `W₂` equals restriction to `W₁ ∩ W₂`. -/
theorem restrictTo_inter (P : StablePartition G k) (W₁ W₂ : Set V) :
    (P.restrictTo W₁).map (· ∩ W₂) = P.restrictTo (W₁ ∩ W₂) := by
  simp [P.restrictTo_def, Multiset.map_map, Set.inter_assoc]

/-- If `P` and `Q` agree upon erasing `v`, they agree upon restricting to `W \ {v}`. -/
theorem restrictTo_inter_of_eraseVertex_eq {P Q : StablePartition G k} {v : V} (W : Set V)
    (heq : P.eraseVertex v = Q.eraseVertex v) :
    P.restrictTo (W \ {v}) = Q.restrictTo (W \ {v}) := by
  have h : ∀ S : StablePartition G k, S.restrictTo (W \ {v}) = (S.eraseVertex v).map (· ∩ W) :=
    fun S ↦ by simp [eraseVertex_def, restrictTo_def, Multiset.map_map,
      Set.sdiff_eq, Set.inter_left_comm, Set.inter_comm]
  rw [h P, h Q, heq]

/-- If `P` and `Q` agree upon erasing `v` and `v ∉ W`, then `P` and `Q` have the same restriction
to `W`. -/
theorem restrictTo_eq_of_eraseVertex_eq_of_notMem {P Q : StablePartition G k} {v : V} {W : Set V}
    (hW : v ∉ W) (heq : P.eraseVertex v = Q.eraseVertex v) :
    P.restrictTo W = Q.restrictTo W := by
  have hdiff : W \ {v} = W := sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hW)
  rw [← hdiff]; exact restrictTo_inter_of_eraseVertex_eq W heq

/-- Commutativity of sequential vertex removals from a stable `k`-partition. -/
theorem eraseVertex_comm (P : StablePartition G k) (u v : V) :
    (P.eraseVertex u).map (· \ {v}) = (P.eraseVertex v).map (· \ {u}) := by
  simp only [P.eraseVertex_def, Multiset.map_map, Function.comp_def, sdiff_right_comm]

/-- If `P` and `Q` agree upon erasing `v`, then for every vertex `u ≠ v` the parts of `u` in `P`
and `Q` agree outside `{v}`. -/
theorem partOf_sdiff_singleton_eq_of_eraseVertex_eq {P Q : StablePartition G k} {v u : V}
    (heq : P.eraseVertex v = Q.eraseVertex v) (huv : u ≠ v) :
    P.partOf u \ {v} = Q.partOf u \ {v} := by
  have hmem : P.partOf u \ {v} ∈ Q.eraseVertex v := by
    rw [← heq, eraseVertex_def]; exact Multiset.mem_map.mpr ⟨P.partOf u, P.partOf_mem u, rfl⟩
  obtain ⟨t, ht, hteq⟩ := Multiset.mem_map.mp (Q.eraseVertex_def v ▸ hmem)
  have hu : u ∈ t := by
    have hmem' : u ∈ P.partOf u \ {v} := ⟨P.mem_partOf_self u, Set.mem_singleton_iff.not.mpr huv⟩
    rw [← hteq] at hmem'; exact hmem'.1
  rw [Q.partOf_eq_of_mem ht hu, hteq]

/-- Decomposing `P.parts = P.partOf v ::ₘ T ::ₘ R` whenever `T ∈ P.parts` avoids `v`. -/
theorem exists_cons_partOf_cons (P : StablePartition G k) {v : V} {T : Set V}
    (hT : T ∈ P.parts) (hvT : v ∉ T) :
    ∃ R : Multiset (Set V), P.parts = P.partOf v ::ₘ T ::ₘ R ∧
      Disjoint (P.partOf v) T ∧
      ∀ s ∈ R, v ∉ s ∧ Disjoint (P.partOf v) s ∧ Disjoint T s := by
  classical
  obtain ⟨R₀, hR₀, hdisj₀⟩ := P.exists_cons_partOf v
  have hTR₀ : T ∈ R₀ :=
    (Multiset.mem_cons.mp (hR₀ ▸ hT)).resolve_left fun h ↦ hvT (h ▸ P.mem_partOf_self v)
  refine ⟨R₀.erase T, by rw [Multiset.cons_erase hTR₀]; exact hR₀, (hdisj₀ T hTR₀).2, ?_⟩
  intro s hs
  have hs₀ : s ∈ R₀ := Multiset.mem_of_mem_erase hs
  have hp : (P.partOf v ::ₘ T ::ₘ R₀.erase T).Pairwise Disjoint := by
    rw [Multiset.cons_erase hTR₀, ← hR₀]; exact P.pairwise_disjoint
  exact ⟨(hdisj₀ s hs₀).1, (hdisj₀ s hs₀).2,
    (pairwise_disjoint_cons.mp (pairwise_disjoint_cons.mp hp).1).2 s hs⟩

private noncomputable def moveRem (P : StablePartition G k) {v : V} {T : Set V}
    (hT : T ∈ P.parts) (hvT : v ∉ T) : Multiset (Set V) :=
  (P.exists_cons_partOf_cons hT hvT).choose

private theorem moveRem_spec (P : StablePartition G k) {v : V} {T : Set V}
    (hT : T ∈ P.parts) (hvT : v ∉ T) :
    P.parts = P.partOf v ::ₘ T ::ₘ P.moveRem hT hvT ∧ Disjoint (P.partOf v) T ∧
      ∀ s ∈ P.moveRem hT hvT, v ∉ s ∧ Disjoint (P.partOf v) s ∧ Disjoint T s :=
  (P.exists_cons_partOf_cons hT hvT).choose_spec

/-- Neighbor construction moving vertex `v` from `P.partOf v` into another part `T ∈ P.parts`
with `v ∉ T` when `insert v T` is independent in `G`. -/
noncomputable def moveVertex (P : StablePartition G k) (v : V) (T : Set V)
    (hT : T ∈ P.parts) (hvT : v ∉ T) (hind : G.IsIndepSet (insert v T)) :
    StablePartition G k :=
  have hR := P.moveRem_spec hT hvT
  { parts := (P.partOf v \ {v}) ::ₘ insert v T ::ₘ P.moveRem hT hvT
    card_parts := by
      have hc := congr_arg Multiset.card hR.1
      rw [P.card_parts, Multiset.card_cons, Multiset.card_cons] at hc
      rw [Multiset.card_cons, Multiset.card_cons, ← hc]
    pairwise_disjoint := by
      have hp₀ : (P.partOf v ::ₘ T ::ₘ P.moveRem hT hvT).Pairwise Disjoint :=
        hR.1 ▸ P.pairwise_disjoint
      have hpR := (pairwise_disjoint_cons.mp (pairwise_disjoint_cons.mp hp₀).1).1
      rw [pairwise_disjoint_cons]
      refine ⟨pairwise_disjoint_cons.mpr ⟨hpR, fun s hs ↦
        Set.disjoint_insert_left.mpr ⟨(hR.2.2 s hs).1, (hR.2.2 s hs).2.2⟩⟩, fun s hs ↦ ?_⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · rw [Set.disjoint_left]
        rintro x ⟨hxP, hxv⟩ (rfl | hxT)
        · exact hxv rfl
        · exact Set.disjoint_left.mp hR.2.1 hxP hxT
      · exact Disjoint.mono_left Set.sdiff_subset (hR.2.2 s hs).2.1
    exists_mem := fun u ↦ by
      by_cases huv : u = v
      · rw [huv]; exact ⟨insert v T, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
          Set.mem_insert v T⟩
      · obtain ⟨s, hs, hu⟩ := P.exists_mem u
        rw [hR.1, Multiset.mem_cons, Multiset.mem_cons] at hs
        rcases hs with rfl | hsT | hs
        · exact ⟨P.partOf v \ {v}, Multiset.mem_cons_self _ _, hu, huv⟩
        · exact ⟨insert v T, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
            Set.mem_insert_of_mem v (hsT ▸ hu)⟩
        · exact ⟨s, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs), hu⟩
    isIndepSet_of_mem := fun {s} hs ↦ by
      rw [Multiset.mem_cons, Multiset.mem_cons] at hs
      rcases hs with rfl | rfl | hs
      · exact Set.Pairwise.mono Set.sdiff_subset (P.isIndepSet_partOf v)
      · exact hind
      · exact P.isIndepSet_of_mem (hR.1 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs)) }

/-- Moving `v` into `T` preserves `eraseVertex v`. -/
@[simp]
theorem eraseVertex_moveVertex (P : StablePartition G k) (v : V) (T : Set V)
    (hT : T ∈ P.parts) (hvT : v ∉ T) (hind : G.IsIndepSet (insert v T)) :
    (P.moveVertex v T hT hvT hind).eraseVertex v = P.eraseVertex v := by
  have hR := (P.moveRem_spec hT hvT).1
  have h1 : (P.partOf v \ {v}) \ {v} = P.partOf v \ {v} :=
    sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr fun h ↦ h.2 rfl)
  change ((P.partOf v \ {v}) ::ₘ insert v T ::ₘ P.moveRem hT hvT).map (· \ {v}) =
    P.parts.map (· \ {v})
  conv_rhs => rw [hR]
  simp only [Multiset.map_cons, h1, Set.insert_sdiff_self_of_notMem hvT,
    sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hvT)]

/-- Part of `v` after `P.moveVertex v T hT hvT hind`. -/
@[simp]
theorem partOf_moveVertex_self (P : StablePartition G k) (v : V) (T : Set V)
    (hT : T ∈ P.parts) (hvT : v ∉ T) (hind : G.IsIndepSet (insert v T)) :
    (P.moveVertex v T hT hvT hind).partOf v = insert v T :=
  (P.moveVertex v T hT hvT hind).partOf_eq_of_mem
    (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (Set.mem_insert v T)

/-- Part of a vertex `u ∈ P.partOf v` with `u ≠ v` after moving `v` into `T`. -/
theorem partOf_moveVertex_of_mem_partOf (P : StablePartition G k) (v : V) (T : Set V)
    (hT : T ∈ P.parts) (hvT : v ∉ T) (hind : G.IsIndepSet (insert v T))
    {u : V} (hu : u ∈ P.partOf v) (huv : u ≠ v) :
    (P.moveVertex v T hT hvT hind).partOf u = P.partOf v \ {v} :=
  partOf_eq_of_mem _ (Multiset.mem_cons_self _ _) ⟨hu, huv⟩

/-- Part of a vertex `u ∈ T` after moving `v` into `T`. -/
theorem partOf_moveVertex_of_mem_target (P : StablePartition G k) (v : V) (T : Set V)
    (hT : T ∈ P.parts) (hvT : v ∉ T) (hind : G.IsIndepSet (insert v T))
    {u : V} (hu : u ∈ T) :
    (P.moveVertex v T hT hvT hind).partOf u = insert v T :=
  (P.moveVertex v T hT hvT hind).partOf_eq_of_mem
    (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (Set.mem_insert_of_mem v hu)

/-- Part of a vertex `u` outside `P.partOf v` and `T` after moving `v` into `T`. -/
theorem partOf_moveVertex_of_notMem (P : StablePartition G k) (v : V) (T : Set V)
    (hT : T ∈ P.parts) (hvT : v ∉ T) (hind : G.IsIndepSet (insert v T))
    {u : V} (huP : u ∉ P.partOf v) (huT : u ∉ T) :
    (P.moveVertex v T hT hvT hind).partOf u = P.partOf u := by
  have hmem : P.partOf u ∈ P.partOf v ::ₘ T ::ₘ P.moveRem hT hvT :=
    (P.moveRem_spec hT hvT).1 ▸ P.partOf_mem u
  rcases Multiset.mem_cons.mp hmem with h1 | hmem
  · exact False.elim (huP (h1 ▸ P.mem_partOf_self u))
  · rcases Multiset.mem_cons.mp hmem with h2 | h3
    · exact False.elim (huT (h2 ▸ P.mem_partOf_self u))
    · exact partOf_eq_of_mem _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h3))
        (P.mem_partOf_self u)

end StablePartition

/-! ### Bell `k`-coloring graph and responsible-vertex adjacency -/

/-- Responsible-vertex adjacency `P ~_v Q`: `P` and `Q` are distinct stable `k`-partitions that
agree after removing `v` from its part. -/
def AdjAt {V : Type*} (G : SimpleGraph V) (k : ℕ) (v : V) (P Q : StablePartition G k) : Prop :=
  P ≠ Q ∧ P.eraseVertex v = Q.eraseVertex v

/-- Unfolded propositional equality for `AdjAt`. -/
theorem adjAt_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (v : V) (P Q : StablePartition G k) :
    AdjAt G k v P Q = (P ≠ Q ∧ P.eraseVertex v = Q.eraseVertex v) := by rfl

/-- Characterization of `AdjAt G k v P Q`. -/
@[simp, grind =]
theorem adjAt_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V} {P Q : StablePartition G k} :
    AdjAt G k v P Q ↔ P ≠ Q ∧ P.eraseVertex v = Q.eraseVertex v := Iff.rfl

/-- Distinctness of partitions related by `AdjAt`. -/
theorem AdjAt.ne {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V} {P Q : StablePartition G k}
    (h : AdjAt G k v P Q) : P ≠ Q := h.1

/-- Agreement of `eraseVertex v` for partitions related by `AdjAt`. -/
theorem AdjAt.eraseVertex_eq {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V}
    {P Q : StablePartition G k} (h : AdjAt G k v P Q) :
    P.eraseVertex v = Q.eraseVertex v := h.2

/-- Symmetry of `AdjAt`. -/
@[symm]
theorem AdjAt.symm {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V} {P Q : StablePartition G k}
    (h : AdjAt G k v P Q) : AdjAt G k v Q P := ⟨h.1.symm, h.2.symm⟩

/-- Commutativity of `AdjAt`. -/
theorem adjAt_comm {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V} {P Q : StablePartition G k} :
    AdjAt G k v P Q ↔ AdjAt G k v Q P := ⟨AdjAt.symm, AdjAt.symm⟩

/-- Irreflexivity of `AdjAt`. -/
theorem not_adjAt_self {V : Type*} {G : SimpleGraph V} {k : ℕ} (v : V) (P : StablePartition G k) :
    ¬ AdjAt G k v P P := fun h ↦ h.1 (rfl : P = P)

/-- If `P₁ ~_v P₂` and `P₂ ~_v P₃`, then `P₁` and `P₃` have the same `v`-erasure. -/
theorem AdjAt.eraseVertex_eq_trans {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V}
    {P₁ P₂ P₃ : StablePartition G k} (h₁₂ : AdjAt G k v P₁ P₂) (h₂₃ : AdjAt G k v P₂ P₃) :
    P₁.eraseVertex v = P₃.eraseVertex v := h₁₂.2.trans h₂₃.2

/-- Transitivity of `AdjAt` at a fixed vertex `v` across distinct partitions `P₁ ≠ P₃`. -/
theorem AdjAt.trans_of_ne {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V}
    {P₁ P₂ P₃ : StablePartition G k} (h₁₂ : AdjAt G k v P₁ P₂) (h₂₃ : AdjAt G k v P₂ P₃)
    (hne : P₁ ≠ P₃) : AdjAt G k v P₁ P₃ := ⟨hne, h₁₂.eraseVertex_eq_trans h₂₃⟩

/-- Moving `v` into `T` produces an `AdjAt G k v`-neighbor of `P` if and only if `P.partOf v \ {v}`
is distinct from `T`. -/
theorem StablePartition.adjAt_moveVertex_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : StablePartition G k) (v : V) (T : Set V) (hT : T ∈ P.parts) (hvT : v ∉ T)
    (hind : G.IsIndepSet (insert v T)) :
    AdjAt G k v P (P.moveVertex v T hT hvT hind) ↔ P.partOf v \ {v} ≠ T := by
  rw [adjAt_iff, P.eraseVertex_moveVertex, and_iff_left rfl, ne_eq]
  refine not_iff_not.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hp := congr_arg (fun S : StablePartition G k ↦ S.partOf v) h
    rw [P.partOf_moveVertex_self] at hp
    simpa [Set.insert_sdiff_self_of_notMem hvT] using congr_arg (· \ {v}) hp
  · have hTeq : T = ∅ := by
      rw [← Set.bot_eq_empty, ← disjoint_self]
      exact Disjoint.mono_left (h ▸ Set.sdiff_subset) (P.moveRem_spec hT hvT).2.1
    subst hTeq
    have hpv : P.partOf v = {v} := by
      ext u; simp only [Set.mem_singleton_iff]
      exact ⟨fun hu ↦ by_contra fun huv ↦ (h ▸ ⟨hu, huv⟩ : u ∈ (∅ : Set V)),
        fun hu ↦ hu ▸ P.mem_partOf_self v⟩
    symm; apply StablePartition.eq_of_forall_partOf_eq; intro u
    by_cases huv : u = v
    · simp [huv, hpv]
    · exact P.partOf_moveVertex_of_notMem v ∅ hT hvT hind (hpv ▸ huv) (Set.notMem_empty u)

/-- Explicit multiset decomposition of `P.eraseVertex v = Q.eraseVertex v` for distinct `P ≠ Q`. -/
theorem eraseVertex_eq_iff_exists {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P Q : StablePartition G k} (hne : P ≠ Q) (v : V) :
    P.eraseVertex v = Q.eraseVertex v ↔
      ∃ (V₁ V₂ : Set V) (R : Multiset (Set V)),
        v ∉ V₁ ∧ v ∉ V₂ ∧ P.parts = insert v V₁ ::ₘ V₂ ::ₘ R ∧
        Q.parts = V₁ ::ₘ insert v V₂ ::ₘ R := by
  classical
  constructor
  · intro heq
    obtain ⟨R₁, hP, hR₁⟩ := P.exists_cons_partOf v
    obtain ⟨R₂, hQ, hR₂⟩ := Q.exists_cons_partOf v
    have herP : P.eraseVertex v = (P.partOf v \ {v}) ::ₘ R₁ := by
      rw [StablePartition.eraseVertex_def, hP, Multiset.map_cons,
        map_sdiff_singleton_eq_self (fun s hs ↦ (hR₁ s hs).1)]
    have herQ : Q.eraseVertex v = (Q.partOf v \ {v}) ::ₘ R₂ := by
      rw [StablePartition.eraseVertex_def, hQ, Multiset.map_cons,
        map_sdiff_singleton_eq_self (fun s hs ↦ (hR₂ s hs).1)]
    rw [herP, herQ] at heq
    set V₁ := P.partOf v \ {v}; set V₂ := Q.partOf v \ {v}
    have hinsP : insert v V₁ = P.partOf v :=
      Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem (P.mem_partOf_self v))
    have hinsQ : insert v V₂ = Q.partOf v :=
      Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem (Q.mem_partOf_self v))
    have hV12 : V₁ ≠ V₂ := fun hV ↦ by
      have hheq : V₁ ::ₘ R₁ = V₁ ::ₘ R₂ := by
        calc
          V₁ ::ₘ R₁ = V₁ ::ₘ R₁ := rfl
          _ = V₂ ::ₘ R₂ := heq
          _ = V₁ ::ₘ R₂ := by rw [hV]
      have hR : R₁ = R₂ := (Multiset.cons_inj_right V₁).mp hheq
      exact hne (StablePartition.ext (by rw [hP, hQ, ← hinsP, ← hinsQ, hV, hR]))
    have hV2_mem : V₂ ∈ R₁ :=
      (Multiset.mem_cons.mp (heq ▸ Multiset.mem_cons_self V₂ R₂)).resolve_left hV12.symm
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hV2_mem
    refine ⟨V₁, V₂, R, fun h ↦ h.2 rfl, fun h ↦ h.2 rfl, hinsP ▸ hP, ?_⟩
    have hR₂_eq : R₂ = V₁ ::ₘ R :=
      (Multiset.cons_inj_right V₂).mp (by rw [← heq, Multiset.cons_swap])
    rw [hinsQ, hQ, hR₂_eq, Multiset.cons_swap]
  · rintro ⟨V₁, V₂, R, hv₁, hv₂, hP, hQ⟩
    rw [StablePartition.eraseVertex_def, StablePartition.eraseVertex_def, hP, hQ]
    simp only [Multiset.map_cons, Set.insert_sdiff_self_of_notMem hv₁,
      Set.insert_sdiff_self_of_notMem hv₂,
      sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hv₁),
      sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hv₂), Multiset.cons_swap]

/-- Structural characterization of `AdjAt G k v P Q` via explicit multiset decomposition. -/
theorem adjAt_iff_exists_parts {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V}
    {P Q : StablePartition G k} :
    AdjAt G k v P Q ↔
      ∃ (V₁ V₂ : Set V) (R : Multiset (Set V)),
        V₁ ≠ V₂ ∧ v ∉ V₁ ∧ v ∉ V₂ ∧ P.parts = insert v V₁ ::ₘ V₂ ::ₘ R ∧
        Q.parts = V₁ ::ₘ insert v V₂ ::ₘ R := by
  constructor
  · intro h
    obtain ⟨V₁, V₂, R, hv₁, hv₂, hP, hQ⟩ := (eraseVertex_eq_iff_exists h.1 v).mp h.2
    refine ⟨V₁, V₂, R, fun hV ↦ ?_, hv₁, hv₂, hP, hQ⟩
    subst hV; exact h.1 (StablePartition.ext (by rw [hP, hQ, Multiset.cons_swap]))
  · rintro ⟨V₁, V₂, R, hV12, hv₁, hv₂, hP, hQ⟩
    have hne : P ≠ Q := fun heq ↦ by
      have hpP := P.partOf_eq_of_mem (hP ▸ Multiset.mem_cons_self _ _) (Set.mem_insert v V₁)
      have hpQ := Q.partOf_eq_of_mem
        (hQ ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (Set.mem_insert v V₂)
      have hdiff := congr_arg (· \ {v}) (hpP.symm.trans ((congr_arg (·.partOf v) heq).trans hpQ))
      rw [Set.insert_sdiff_self_of_notMem hv₁, Set.insert_sdiff_self_of_notMem hv₂] at hdiff
      exact hV12 hdiff
    exact ⟨hne, (eraseVertex_eq_iff_exists hne v).mpr ⟨V₁, V₂, R, hv₁, hv₂, hP, hQ⟩⟩

/-- Invariance of `AdjAt` under `StablePartition.congr`. -/
theorem adjAt_congr_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) (v : V₁) (P Q : StablePartition G₁ k) :
    AdjAt G₂ k (e v) (StablePartition.congr e k P) (StablePartition.congr e k Q) ↔
      AdjAt G₁ k v P Q := by
  rw [adjAt_iff, adjAt_iff, (StablePartition.congr e k).injective.ne_iff]
  refine and_congr_right fun _ ↦ ?_
  have himg : ∀ S : StablePartition G₁ k,
      (StablePartition.congr e k S).eraseVertex (e v) =
        (S.eraseVertex v).map (Set.image e) := fun S ↦ by
    simp only [StablePartition.eraseVertex_def, StablePartition.parts_congr, Multiset.map_map,
      Function.comp_def]
    congr 1; funext s; rw [← Set.image_singleton, Set.image_sdiff e.injective]
  rw [himg P, himg Q]
  exact (Multiset.map_injective (Set.image_injective.mpr e.injective)).eq_iff

/-- The Bell `k`-coloring graph of `G`, whose vertices are stable `k`-partitions of `G` and whose
edges join distinct partitions that agree upon removing a single vertex of `G`. -/
def bellGraph {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (StablePartition G k) where
  Adj P Q := ∃ v : V, AdjAt G k v P Q
  symm := ⟨fun _ _ ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩
  loopless := ⟨fun P ⟨v, hv⟩ ↦ not_adjAt_self v P hv⟩

/-- Unfolded definition of `bellGraph`. -/
theorem bellGraph_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    bellGraph G k =
      { Adj := fun P Q ↦ ∃ v : V, AdjAt G k v P Q
        symm := ⟨fun _ _ ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩
        loopless := ⟨fun P ⟨v, hv⟩ ↦ not_adjAt_self v P hv⟩ } := by rfl

/-- Adjacency in `bellGraph G k` holds iff some vertex `v : V` realizes `AdjAt G k v P Q`. -/
@[simp, grind =]
theorem bellGraph_adj {V : Type*} {G : SimpleGraph V} {k : ℕ} {P Q : StablePartition G k} :
    (bellGraph G k).Adj P Q ↔ ∃ v : V, AdjAt G k v P Q := Iff.rfl

/-- Any `AdjAt` relation witnesses adjacency in `bellGraph G k`. -/
theorem AdjAt.adj {V : Type*} {G : SimpleGraph V} {k : ℕ} {v : V} {P Q : StablePartition G k}
    (h : AdjAt G k v P Q) : (bellGraph G k).Adj P Q := ⟨v, h⟩

/-- Isomorphic base graphs induce isomorphic Bell `k`-coloring graphs. -/
def bellGraphCongr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) : bellGraph G₁ k ≃g bellGraph G₂ k where
  toEquiv := StablePartition.congr e k
  map_rel_iff' {P Q} := by
    simp only [bellGraph_adj]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, (adjAt_congr_iff e k (e.symm w) P Q).mp (by simpa using hw)⟩,
      fun ⟨v, hv⟩ ↦ ⟨e v, (adjAt_congr_iff e k v P Q).mpr hv⟩⟩

/-- Vertex action of `bellGraphCongr`. -/
@[simp]
theorem bellGraphCongr_apply {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) (P : StablePartition G₁ k) :
    bellGraphCongr e k P = StablePartition.congr e k P := by rfl

/-- Symmetry of `bellGraphCongr`. -/
@[simp]
theorem bellGraphCongr_symm {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) : (bellGraphCongr e k).symm = bellGraphCongr e.symm k := by rfl

/-- Identity law for `bellGraphCongr`. -/
@[simp]
theorem bellGraphCongr_refl {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    bellGraphCongr (Iso.refl : G ≃g G) k = Iso.refl := by ext P; simp

/-- Composition law for `bellGraphCongr`. -/
theorem bellGraphCongr_trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} (e₁ : G₁ ≃g G₂) (e₂ : G₂ ≃g G₃) (k : ℕ) :
    (bellGraphCongr e₁ k).trans (bellGraphCongr e₂ k) = bellGraphCongr (e₁.trans e₂) k := by
  ext P : 1; simpa using Equiv.congr_fun (StablePartition.congr_trans e₁ e₂ k) P

/-- A simple graph `H` is realizable as a Bell coloring graph if `bellGraph G k ≃g H` for some
base graph `G` and `k : ℕ`. -/
def IsBellRealizable {W : Type u} (H : SimpleGraph W) : Prop :=
  ∃ (V : Type u) (G : SimpleGraph V) (k : ℕ), Nonempty (bellGraph G k ≃g H)

/-- Unfolded propositional equality for `IsBellRealizable`. -/
theorem isBellRealizable_def {W : Type u} (H : SimpleGraph W) :
    IsBellRealizable H =
      ∃ (V : Type u) (G : SimpleGraph V) (k : ℕ), Nonempty (bellGraph G k ≃g H) := by rfl

/-- Characterization of `IsBellRealizable`. -/
@[simp, grind =]
theorem isBellRealizable_iff {W : Type u} {H : SimpleGraph W} :
    IsBellRealizable H ↔
      ∃ (V : Type u) (G : SimpleGraph V) (k : ℕ), Nonempty (bellGraph G k ≃g H) := Iff.rfl

/-- Every Bell coloring graph `bellGraph G k` is Bell-realizable. -/
theorem isBellRealizable_bellGraph {V : Type u} (G : SimpleGraph V) (k : ℕ) :
    IsBellRealizable (bellGraph G k) := ⟨V, G, k, ⟨Iso.refl⟩⟩

/-- Bell-realizability is preserved under graph isomorphism within the same universe. -/
theorem IsBellRealizable.of_iso {W₁ W₂ : Type u} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h : IsBellRealizable H₁) (e : H₁ ≃g H₂) : IsBellRealizable H₂ :=
  let ⟨V, G, k, ⟨iso⟩⟩ := h; ⟨V, G, k, ⟨iso.trans e⟩⟩

/-- Finite-base Bell realizability: `H` is isomorphic to `bellGraph G k` for a finite graph `G` on
`Fin n`. -/
def IsBellRealizableFinite {W : Type u} (H : SimpleGraph W) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ), Nonempty (bellGraph G k ≃g H)

/-- Unfolded propositional equality for `IsBellRealizableFinite`. -/
theorem isBellRealizableFinite_def {W : Type u} (H : SimpleGraph W) :
    IsBellRealizableFinite H =
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ), Nonempty (bellGraph G k ≃g H) := by rfl

/-- Characterization of `IsBellRealizableFinite`. -/
@[simp, grind =]
theorem isBellRealizableFinite_iff {W : Type u} {H : SimpleGraph W} :
    IsBellRealizableFinite H ↔
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ), Nonempty (bellGraph G k ≃g H) := Iff.rfl

/-- Every finite-base Bell-realizable graph is `IsBellRealizable` in its own universe. -/
theorem IsBellRealizableFinite.isBellRealizable {W : Type u} {H : SimpleGraph W}
    (h : IsBellRealizableFinite H) : IsBellRealizable H := by
  obtain ⟨n, G, k, ⟨iso⟩⟩ := h
  exact ⟨ULift.{u} (Fin n), G.comap ULift.down, k,
    ⟨(bellGraphCongr ⟨Equiv.ulift, Iff.rfl⟩ k).trans iso⟩⟩

/-! ### Bell coloring multigraph and universal-vertex reductions -/

/-- Edge identifier type for the Bell `k`-coloring multigraph of `G`: an unordered pair of stable
`k`-partitions together with a responsible vertex of `G`. -/
abbrev BellMultiEdge {V : Type*} (G : SimpleGraph V) (k : ℕ) : Type _ :=
  Sym2 (StablePartition G k) × V

/-- The Bell `k`-coloring multigraph of `G`, having vertex set `Set.univ` on `StablePartition G k`
and one parallel edge `(s(P, Q), v)` for each vertex `v : V` satisfying `AdjAt G k v P Q`. -/
def bellMultigraph {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Graph (StablePartition G k) (BellMultiEdge G k) where
  vertexSet := Set.univ
  IsLink e P Q := e.1 = s(P, Q) ∧ AdjAt G k e.2 P Q
  isLink_symm _ _ := ⟨fun _ _ ⟨he, h⟩ ↦ ⟨he.trans Sym2.eq_swap, h.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ :=
    Sym2.mem_iff.mp ((h₁.1.symm.trans h₂.1) ▸ Sym2.mem_mk_left _ _)
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Every stable `k`-partition belongs to the vertex set of `bellMultigraph G k`. -/
@[simp]
theorem bellMultigraph_vertexSet {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (bellMultigraph G k).vertexSet = Set.univ := by rfl

/-- Membership of any stable `k`-partition in `(bellMultigraph G k).vertexSet`. -/
theorem mem_bellMultigraph_vertexSet {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : StablePartition G k) : P ∈ (bellMultigraph G k).vertexSet := Set.mem_univ P

/-- Link characterization in `bellMultigraph G k`. -/
@[simp]
theorem bellMultigraph_isLink {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {e : BellMultiEdge G k} {P Q : StablePartition G k} :
    (bellMultigraph G k).IsLink e P Q ↔ e.1 = s(P, Q) ∧ AdjAt G k e.2 P Q := Iff.rfl

/-- Membership in the edge set of `bellMultigraph G k`. -/
theorem mem_bellMultigraph_edgeSet_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {e : BellMultiEdge G k} :
    e ∈ (bellMultigraph G k).edgeSet ↔ ∃ P Q, e.1 = s(P, Q) ∧ AdjAt G k e.2 P Q := Iff.rfl

/-- The Bell `k`-coloring multigraph has no loops. -/
instance instLooplessBellMultigraph {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (bellMultigraph G k).Loopless where
  not_isLoopAt e P h := not_adjAt_self e.2 P h.2

/-- Adjacency in `bellMultigraph G k` coincides with adjacency in `bellGraph G k`. -/
@[simp]
theorem bellMultigraph_adj_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P Q : StablePartition G k} :
    (bellMultigraph G k).Adj P Q ↔ (bellGraph G k).Adj P Q :=
  ⟨fun ⟨e, _, hv⟩ ↦ ⟨e.2, hv⟩, fun ⟨v, hv⟩ ↦ ⟨(s(P, Q), v), rfl, hv⟩⟩

/-- Canonical isomorphism between the underlying simple graph of `bellMultigraph G k` and
`bellGraph G k`. -/
def bellMultigraphToSimpleGraphIso {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (bellMultigraph G k).toSimpleGraph ≃g bellGraph G k where
  toEquiv := Equiv.Set.univ (StablePartition G k)
  map_rel_iff' {P Q} := ((bellMultigraph G k).toSimpleGraph_adj_iff P Q).trans
    bellMultigraph_adj_iff |>.symm

/-- Isomorphic base graphs induce isomorphic Bell `k`-coloring multigraphs. -/
def bellMultigraphCongr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (k : ℕ) : (bellMultigraph G₁ k).Iso (bellMultigraph G₂ k) where
  vertexEquiv :=
    (Equiv.Set.univ _).trans ((StablePartition.congr e k).trans (Equiv.Set.univ _).symm)
  edgeEquiv :=
    { toFun x := ⟨(x.1.1.map (StablePartition.congr e k), e x.1.2), by
        obtain ⟨P, Q, hp, hv⟩ := x.2
        exact ⟨StablePartition.congr e k P, StablePartition.congr e k Q,
          hp ▸ rfl, (adjAt_congr_iff e k x.1.2 P Q).mpr hv⟩⟩
      invFun y := ⟨(y.1.1.map (StablePartition.congr e.symm k), e.symm y.1.2), by
        obtain ⟨P, Q, hq, hw⟩ := y.2
        exact ⟨StablePartition.congr e.symm k P, StablePartition.congr e.symm k Q,
          hq ▸ rfl, (adjAt_congr_iff e.symm k y.1.2 P Q).mpr hw⟩⟩
      left_inv x := Subtype.ext (Prod.ext (sym2_map_symm_map (StablePartition.congr e k) x.1.1)
        (e.symm_apply_apply x.1.2))
      right_inv y := Subtype.ext (Prod.ext
        (sym2_map_symm_map (StablePartition.congr e.symm k) y.1.1) (e.apply_symm_apply y.1.2)) }
  map_isLink_iff x P Q := by
    rw [bellMultigraph_isLink, bellMultigraph_isLink]
    change x.1.1.map (StablePartition.congr e k) =
        s(StablePartition.congr e k P.1, StablePartition.congr e k Q.1) ∧
      AdjAt G₂ k (e x.1.2) (StablePartition.congr e k P.1) (StablePartition.congr e k Q.1) ↔
      x.1.1 = s(P.1, Q.1) ∧ AdjAt G₁ k x.1.2 P.1 Q.1
    rw [sym2_map_equiv_eq_iff (StablePartition.congr e k), adjAt_congr_iff]

/-- A multigraph isomorphism between Bell coloring multigraphs induces an isomorphism between the
underlying Bell coloring simple graphs. -/
def bellMultigraphIsoToBellGraphIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {k₁ k₂ : ℕ} (Φ : (bellMultigraph G₁ k₁).Iso (bellMultigraph G₂ k₂)) :
    bellGraph G₁ k₁ ≃g bellGraph G₂ k₂ where
  toEquiv := (Equiv.Set.univ _).symm.trans (Φ.vertexEquiv.trans (Equiv.Set.univ _))
  map_rel_iff' {P Q} := by
    rw [← bellMultigraph_adj_iff, ← bellMultigraph_adj_iff]
    change (bellMultigraph G₂ k₂).Adj (Φ.vertexEquiv ⟨P, Set.mem_univ P⟩).1
        (Φ.vertexEquiv ⟨Q, Set.mem_univ Q⟩).1 ↔ (bellMultigraph G₁ k₁).Adj P Q
    exact ⟨fun ⟨e₂, he₂⟩ ↦
        let e₁ := Φ.edgeEquiv.symm ⟨e₂, _, _, he₂⟩
        ⟨e₁.1, (Φ.map_isLink_iff e₁ ⟨P, Set.mem_univ P⟩ ⟨Q, Set.mem_univ Q⟩).mp
          (by simpa [e₁] using he₂)⟩,
      fun ⟨e₁, he₁⟩ ↦ ⟨(Φ.edgeEquiv ⟨e₁, _, _, he₁⟩).1,
        (Φ.map_isLink_iff ⟨e₁, _, _, he₁⟩ ⟨P, Set.mem_univ P⟩ ⟨Q, Set.mem_univ Q⟩).mpr he₁⟩⟩

/-- Vertex action of `bellMultigraphIsoToBellGraphIso`. -/
@[simp]
theorem bellMultigraphIsoToBellGraphIso_apply {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {k₁ k₂ : ℕ}
    (Φ : (bellMultigraph G₁ k₁).Iso (bellMultigraph G₂ k₂)) (P : StablePartition G₁ k₁) :
    bellMultigraphIsoToBellGraphIso Φ P =
      (Φ.vertexEquiv ⟨P, mem_bellMultigraph_vertexSet P⟩).1 := by rfl

private theorem iso_map_edge_isLink {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {k₁ k₂ : ℕ} (Φ : (bellMultigraph G₁ k₁).Iso (bellMultigraph G₂ k₂))
    {P Q : StablePartition G₁ k₁} {v : V₁} (hv : AdjAt G₁ k₁ v P Q) :
    (bellMultigraph G₂ k₂).IsLink
      (Φ.edgeEquiv ⟨(s(P, Q), v), P, Q, rfl, hv⟩).1
      (bellMultigraphIsoToBellGraphIso Φ P) (bellMultigraphIsoToBellGraphIso Φ Q) := by
  rw [bellMultigraphIsoToBellGraphIso_apply, bellMultigraphIsoToBellGraphIso_apply]
  exact (Φ.map_isLink_iff ⟨(s(P, Q), v), P, Q, rfl, hv⟩
    ⟨P, mem_bellMultigraph_vertexSet P⟩ ⟨Q, mem_bellMultigraph_vertexSet Q⟩).mpr ⟨rfl, hv⟩

private theorem iso_symm_edge_isLink {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {k₁ k₂ : ℕ} (Φ : (bellMultigraph G₁ k₁).Iso (bellMultigraph G₂ k₂))
    {P Q : StablePartition G₁ k₁} {w : V₂}
    (hw : AdjAt G₂ k₂ w (bellMultigraphIsoToBellGraphIso Φ P)
      (bellMultigraphIsoToBellGraphIso Φ Q)) :
    (bellMultigraph G₁ k₁).IsLink
      (Φ.edgeEquiv.symm ⟨(s(bellMultigraphIsoToBellGraphIso Φ P,
        bellMultigraphIsoToBellGraphIso Φ Q), w), _, _, rfl, hw⟩).1 P Q := by
  refine (Φ.map_isLink_iff _ ⟨P, mem_bellMultigraph_vertexSet P⟩
    ⟨Q, mem_bellMultigraph_vertexSet Q⟩).mp ?_
  rw [Equiv.apply_symm_apply, ← bellMultigraphIsoToBellGraphIso_apply,
    ← bellMultigraphIsoToBellGraphIso_apply]
  exact ⟨rfl, hw⟩

/-- Explicit bijection between the responsible vertices for `P` and `Q` and those for their images
under a Bell multigraph isomorphism `Φ`. -/
def bellMultigraphIsoAdjAtEquiv {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {k₁ k₂ : ℕ} (Φ : (bellMultigraph G₁ k₁).Iso (bellMultigraph G₂ k₂))
    (P Q : StablePartition G₁ k₁) :
    {v : V₁ // AdjAt G₁ k₁ v P Q} ≃
      {w : V₂ // AdjAt G₂ k₂ w (bellMultigraphIsoToBellGraphIso Φ P)
        (bellMultigraphIsoToBellGraphIso Φ Q)} where
  toFun v := ⟨_, (iso_map_edge_isLink Φ v.2).2⟩
  invFun w := ⟨_, (iso_symm_edge_isLink Φ w.2).2⟩
  left_inv v := by
    ext
    have hlink := iso_map_edge_isLink Φ v.2
    have harg : (⟨(s(bellMultigraphIsoToBellGraphIso Φ P, bellMultigraphIsoToBellGraphIso Φ Q),
        (Φ.edgeEquiv ⟨(s(P, Q), v.1), P, Q, rfl, v.2⟩).1.2),
        bellMultigraphIsoToBellGraphIso Φ P, bellMultigraphIsoToBellGraphIso Φ Q,
        rfl, hlink.2⟩ : (bellMultigraph G₂ k₂).edgeSet) =
        Φ.edgeEquiv ⟨(s(P, Q), v.1), P, Q, rfl, v.2⟩ := by
      ext1; exact Prod.ext hlink.1.symm rfl
    change (Φ.edgeEquiv.symm ⟨(s(bellMultigraphIsoToBellGraphIso Φ P,
        bellMultigraphIsoToBellGraphIso Φ Q),
        (Φ.edgeEquiv ⟨(s(P, Q), v.1), P, Q, rfl, v.2⟩).1.2),
        bellMultigraphIsoToBellGraphIso Φ P, bellMultigraphIsoToBellGraphIso Φ Q,
        rfl, hlink.2⟩).1.2 = v.1
    rw [harg, Equiv.symm_apply_apply]
  right_inv w := by
    ext
    have hlink := iso_symm_edge_isLink Φ w.2
    have harg : (⟨(s(P, Q), (Φ.edgeEquiv.symm ⟨(s(bellMultigraphIsoToBellGraphIso Φ P,
          bellMultigraphIsoToBellGraphIso Φ Q), w.1),
          bellMultigraphIsoToBellGraphIso Φ P, bellMultigraphIsoToBellGraphIso Φ Q,
          rfl, w.2⟩).1.2), P, Q, rfl, hlink.2⟩ : (bellMultigraph G₁ k₁).edgeSet) =
        Φ.edgeEquiv.symm ⟨(s(bellMultigraphIsoToBellGraphIso Φ P,
          bellMultigraphIsoToBellGraphIso Φ Q), w.1),
          bellMultigraphIsoToBellGraphIso Φ P, bellMultigraphIsoToBellGraphIso Φ Q,
          rfl, w.2⟩ := by
      ext1; exact Prod.ext hlink.1.symm rfl
    change (Φ.edgeEquiv ⟨(s(P, Q), (Φ.edgeEquiv.symm ⟨(s(bellMultigraphIsoToBellGraphIso Φ P,
        bellMultigraphIsoToBellGraphIso Φ Q), w.1),
        bellMultigraphIsoToBellGraphIso Φ P, bellMultigraphIsoToBellGraphIso Φ Q,
        rfl, w.2⟩).1.2), P, Q, rfl, hlink.2⟩).1.2 = w.1
    rw [harg, Equiv.apply_symm_apply]

/-- A Bell multigraph isomorphism preserves extended edge multiplicities (`encard` of responsible
vertices). -/
theorem encard_adjAt_bellMultigraphIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {k₁ k₂ : ℕ} (Φ : (bellMultigraph G₁ k₁).Iso (bellMultigraph G₂ k₂))
    (P Q : StablePartition G₁ k₁) :
    {v : V₁ | AdjAt G₁ k₁ v P Q}.encard =
      {w : V₂ | AdjAt G₂ k₂ w (bellMultigraphIsoToBellGraphIso Φ P)
        (bellMultigraphIsoToBellGraphIso Φ Q)}.encard := by
  rw [Set.encard_ofPred, Set.encard_ofPred]
  exact ENat.card_congr (bellMultigraphIsoAdjAtEquiv Φ P Q)

/-- A Bell multigraph isomorphism preserves natural edge multiplicities (`ncard` of responsible
vertices). -/
theorem ncard_adjAt_bellMultigraphIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {k₁ k₂ : ℕ} (Φ : (bellMultigraph G₁ k₁).Iso (bellMultigraph G₂ k₂))
    (P Q : StablePartition G₁ k₁) :
    {v : V₁ | AdjAt G₁ k₁ v P Q}.ncard =
      {w : V₂ | AdjAt G₂ k₂ w (bellMultigraphIsoToBellGraphIso Φ P)
        (bellMultigraphIsoToBellGraphIso Φ Q)}.ncard := by
  simp only [Set.ncard_def, encard_adjAt_bellMultigraphIso Φ P Q]

/-- Every universal vertex `w` of `G` forms a singleton part `{w}` in any stable `k`-partition. -/
theorem StablePartition.partOf_eq_singleton_of_isUniversal {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {w : V} (hw : G.IsUniversal w) (P : StablePartition G k) :
    P.partOf w = {w} := by
  ext u; simp only [Set.mem_singleton_iff]
  exact ⟨fun hu ↦ by_contra fun hne ↦ P.not_adj_of_mem_same_part (P.partOf_mem w)
    (P.mem_partOf_self w) hu (hw (Ne.symm hne)), fun h ↦ h ▸ P.mem_partOf_self w⟩

/-- A universal vertex `w` can never be responsible for an edge of `bellGraph G k`. -/
theorem not_adjAt_of_isUniversal {V : Type*} {G : SimpleGraph V} {k : ℕ} {w : V}
    (hw : G.IsUniversal w) (P Q : StablePartition G k) : ¬ AdjAt G k w P Q := by
  classical
  rintro ⟨hne, heq⟩
  obtain ⟨R₁, hP, hR₁⟩ := P.exists_cons_partOf w
  obtain ⟨R₂, hQ, hR₂⟩ := Q.exists_cons_partOf w
  rw [P.partOf_eq_singleton_of_isUniversal hw] at hP
  rw [Q.partOf_eq_singleton_of_isUniversal hw] at hQ
  have herP : P.eraseVertex w = ∅ ::ₘ R₁ := by
    rw [StablePartition.eraseVertex_def, hP, Multiset.map_cons, sdiff_self,
      map_sdiff_singleton_eq_self (fun s hs ↦ (hR₁ s hs).1)]; rfl
  have herQ : Q.eraseVertex w = ∅ ::ₘ R₂ := by
    rw [StablePartition.eraseVertex_def, hQ, Multiset.map_cons, sdiff_self,
      map_sdiff_singleton_eq_self (fun s hs ↦ (hR₂ s hs).1)]; rfl
  rw [herP, herQ] at heq
  exact hne (StablePartition.ext (by rw [hP, hQ, (Multiset.cons_inj_right _).mp heq]))

private noncomputable def univRem {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : StablePartition G k) (w : V) : Multiset (Set V) := (P.exists_cons_partOf w).choose

private theorem univRem_spec {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : StablePartition G k) (w : V) :
    P.parts = P.partOf w ::ₘ univRem P w ∧
      ∀ s ∈ univRem P w, w ∉ s ∧ Disjoint (P.partOf w) s :=
  (P.exists_cons_partOf w).choose_spec

private def univLift {V : Type*} {G : SimpleGraph V} {w : V} (k : ℕ)
    (Q : StablePartition (G.induce ({w}ᶜ : Set V)) k) : StablePartition G (k + 1) where
  parts := ({w} : Set V) ::ₘ Q.parts.map (Subtype.val '' ·)
  card_parts := by rw [Multiset.card_cons, Multiset.card_map, Q.card_parts]
  pairwise_disjoint := by
    rw [pairwise_disjoint_cons]
    refine ⟨?_, fun s' hs' ↦ ?_⟩
    · obtain ⟨l, hl, hlp⟩ := Q.pairwise_disjoint
      exact ⟨l.map (Subtype.val '' ·), by simp [hl],
        hlp.map (Subtype.val '' ·) fun _ _ hab ↦
          Set.disjoint_image_of_injective Subtype.val_injective hab⟩
    · obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp hs'
      rw [Set.disjoint_singleton_left]; rintro ⟨⟨u, hu⟩, -, huw⟩; exact hu huw
  exists_mem := fun u ↦ by
    by_cases hu : u = w
    · subst hu; exact ⟨{u}, Multiset.mem_cons_self _ _, rfl⟩
    · obtain ⟨t, ht, hut⟩ := Q.exists_mem ⟨u, hu⟩
      exact ⟨Subtype.val '' t, Multiset.mem_cons_of_mem (Multiset.mem_map.mpr ⟨t, ht, rfl⟩),
        ⟨u, hu⟩, hut, rfl⟩
  isIndepSet_of_mem := by
    intro s hs; rcases Multiset.mem_cons.mp hs with rfl | hs
    · exact fun _ hx _ hy hne ↦ False.elim (hne (hx.trans hy.symm))
    · obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hs
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj
      exact Q.isIndepSet_of_mem ht ha hb (fun h ↦ hne (congr_arg Subtype.val h)) hadj

/-- Natural bijection between stable `(k + 1)`-partitions of `G` and stable `k`-partitions of
`G - w` when `w` is a universal vertex of `G`. -/
noncomputable def stablePartitionUniversalEquiv {V : Type*} {G : SimpleGraph V} {w : V}
    (hw : G.IsUniversal w) (k : ℕ) :
    StablePartition G (k + 1) ≃ StablePartition (G.induce ({w}ᶜ : Set V)) k where
  toFun P :=
    have hR := univRem_spec P w
    { parts := (univRem P w).map (Subtype.val ⁻¹' ·)
      card_parts := by
        have hc := congr_arg Multiset.card hR.1
        rw [P.card_parts, Multiset.card_cons] at hc; rw [Multiset.card_map]; omega
      pairwise_disjoint := by
        obtain ⟨l, hl, hlp⟩ := (pairwise_disjoint_cons.mp (hR.1 ▸ P.pairwise_disjoint)).1
        exact ⟨l.map (Subtype.val ⁻¹' ·), by simp [hl],
          hlp.map (Subtype.val ⁻¹' ·) fun _ _ hab ↦ hab.preimage Subtype.val⟩
      exists_mem := fun ⟨u, hu⟩ ↦ by
        obtain ⟨s, hs, hus⟩ := P.exists_mem u
        have hPparts : P.parts = {w} ::ₘ univRem P w :=
          (P.partOf_eq_singleton_of_isUniversal hw) ▸ hR.1
        rcases Multiset.mem_cons.mp (hPparts ▸ hs) with rfl | hs
        · exact False.elim (hu hus)
        · exact ⟨Subtype.val ⁻¹' s, Multiset.mem_map.mpr ⟨s, hs, rfl⟩, hus⟩
      isIndepSet_of_mem := by
        intro t ht; obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp ht
        rintro ⟨x, hx⟩ hxs ⟨y, hy⟩ hys hne hadj
        exact P.isIndepSet_of_mem (hR.1 ▸ Multiset.mem_cons_of_mem hs) hxs hys
          (fun h ↦ hne (Subtype.ext h)) hadj }
  invFun := univLift k
  left_inv P := by
    ext1; have hR := univRem_spec P w
    have hPparts : P.parts = {w} ::ₘ univRem P w :=
      (P.partOf_eq_singleton_of_isUniversal hw) ▸ hR.1
    change ({w} : Set V) ::ₘ
      ((univRem P w).map (Subtype.val ⁻¹' ·)).map (Subtype.val '' ·) = P.parts
    conv_rhs => rw [hPparts]
    rw [Multiset.map_map]; congr 1
    calc
      (univRem P w).map (fun s : Set V ↦ Subtype.val '' (Subtype.val ⁻¹' s))
        = (univRem P w).map id := Multiset.map_congr rfl fun s hs ↦ by
            rw [Subtype.image_preimage_coe]
            refine Set.inter_eq_self_of_subset_right fun x hx hxw ↦ ?_
            rw [Set.mem_singleton_iff.mp hxw] at hx; exact (hR.2 s hs).1 hx
      _ = univRem P w := Multiset.map_id' _
  right_inv Q := by
    classical
    ext1
    have hEq : univRem (univLift k Q) w = Q.parts.map (Subtype.val '' ·) := by
      apply (Multiset.cons_inj_right ({w} : Set V)).mp
      calc
        ({w} : Set V) ::ₘ univRem (univLift k Q) w =
            (univLift k Q).partOf w ::ₘ univRem (univLift k Q) w := by
          rw [(univLift k Q).partOf_eq_singleton_of_isUniversal hw]
        _ = (univLift k Q).parts := (univRem_spec (univLift k Q) w).1.symm
        _ = ({w} : Set V) ::ₘ Q.parts.map (Subtype.val '' ·) := rfl
    change (univRem (univLift k Q) w).map (Subtype.val ⁻¹' ·) = Q.parts
    have hcomp : (Subtype.val ⁻¹' ·) ∘ (Subtype.val '' · : Set ({w}ᶜ : Set V) → Set V) = id :=
      funext fun t ↦ Set.preimage_image_eq t Subtype.val_injective
    rw [hEq, Multiset.map_map, hcomp, Multiset.map_id]

private theorem adjAt_universal_symm_iff {V : Type*} {G : SimpleGraph V} {w : V}
    (hw : G.IsUniversal w) (k : ℕ) (u : ({w}ᶜ : Set V))
    (P' Q' : StablePartition (G.induce ({w}ᶜ : Set V)) k) :
    AdjAt G (k + 1) u.1 ((stablePartitionUniversalEquiv hw k).symm P')
        ((stablePartitionUniversalEquiv hw k).symm Q') ↔
      AdjAt (G.induce ({w}ᶜ : Set V)) k u P' Q' := by
  classical
  rw [adjAt_iff, adjAt_iff, (stablePartitionUniversalEquiv hw k).symm.injective.ne_iff]
  refine and_congr_right fun _ ↦ ?_
  have her : ∀ S' : StablePartition (G.induce ({w}ᶜ : Set V)) k,
      ((stablePartitionUniversalEquiv hw k).symm S').eraseVertex u.1 =
        ({w} : Set V) ::ₘ (S'.eraseVertex u).map (Set.image Subtype.val) := fun S' ↦ by
    change (({w} : Set V) ::ₘ S'.parts.map (Subtype.val '' ·)).map (· \ {u.1}) =
      ({w} : Set V) ::ₘ (S'.parts.map (· \ {u})).map (Set.image Subtype.val)
    have hwu : ({w} : Set V) \ {u.1} = {w} :=
      sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr fun h ↦
        u.2 (Set.mem_singleton_iff.mpr (Set.mem_singleton_iff.mp h)))
    simp only [Multiset.map_cons, hwu, Multiset.map_map, Function.comp_def]
    congr 2; funext t; rw [← Set.image_singleton, Set.image_sdiff Subtype.val_injective]
  rw [her P', her Q', Multiset.cons_inj_right]
  exact (Multiset.map_injective (Set.image_injective.mpr Subtype.val_injective)).eq_iff

private theorem adjAt_universal_iff {V : Type*} {G : SimpleGraph V} {w : V}
    (hw : G.IsUniversal w) (k : ℕ) (u : ({w}ᶜ : Set V))
    (P Q : StablePartition G (k + 1)) :
    AdjAt (G.induce ({w}ᶜ : Set V)) k u (stablePartitionUniversalEquiv hw k P)
        (stablePartitionUniversalEquiv hw k Q) ↔ AdjAt G (k + 1) u.1 P Q := by
  simpa using (adjAt_universal_symm_iff hw k u (stablePartitionUniversalEquiv hw k P)
    (stablePartitionUniversalEquiv hw k Q)).symm

/-- Removing a universal vertex `w` induces an isomorphism
`bellGraph G (k + 1) ≃g bellGraph (G - w) k`. -/
noncomputable def bellGraphUniversalIso {V : Type*} {G : SimpleGraph V} {w : V}
    (hw : G.IsUniversal w) (k : ℕ) :
    bellGraph G (k + 1) ≃g bellGraph (G.induce ({w}ᶜ : Set V)) k where
  toEquiv := stablePartitionUniversalEquiv hw k
  map_rel_iff' {P Q} := by
    simp only [bellGraph_adj]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.1, (adjAt_universal_iff hw k u P Q).mp hu⟩, fun ⟨v, hv⟩ ↦
      let hvw : v ≠ w := fun h ↦ not_adjAt_of_isUniversal hw P Q (h ▸ hv)
      ⟨⟨v, hvw⟩, (adjAt_universal_iff hw k ⟨v, hvw⟩ P Q).mpr hv⟩⟩

/-- Removing a universal vertex `w` induces a multigraph isomorphism
`(bellMultigraph G (k + 1)).Iso (bellMultigraph (G - w) k)`. -/
noncomputable def bellMultigraphUniversalIso {V : Type*} {G : SimpleGraph V} {w : V}
    (hw : G.IsUniversal w) (k : ℕ) :
    (bellMultigraph G (k + 1)).Iso (bellMultigraph (G.induce ({w}ᶜ : Set V)) k) where
  vertexEquiv :=
    (Equiv.Set.univ _).trans
      ((stablePartitionUniversalEquiv hw k).trans (Equiv.Set.univ _).symm)
  edgeEquiv :=
    { toFun x :=
        have hvw : x.1.2 ≠ w := by
          obtain ⟨P, Q, -, hv⟩ := x.2; exact fun h ↦ not_adjAt_of_isUniversal hw P Q (h ▸ hv)
        ⟨(x.1.1.map (stablePartitionUniversalEquiv hw k), ⟨x.1.2, hvw⟩), by
          obtain ⟨P, Q, hp, hv⟩ := x.2
          exact ⟨stablePartitionUniversalEquiv hw k P, stablePartitionUniversalEquiv hw k Q,
            hp ▸ rfl, (adjAt_universal_iff hw k ⟨x.1.2, hvw⟩ P Q).mpr hv⟩⟩
      invFun y := ⟨(y.1.1.map (stablePartitionUniversalEquiv hw k).symm, y.1.2.1), by
        obtain ⟨P', Q', hq, hu⟩ := y.2
        exact ⟨(stablePartitionUniversalEquiv hw k).symm P',
          (stablePartitionUniversalEquiv hw k).symm Q', hq ▸ rfl,
          (adjAt_universal_symm_iff hw k y.1.2 P' Q').mpr hu⟩⟩
      left_inv x := Subtype.ext (Prod.ext
        (sym2_map_symm_map (stablePartitionUniversalEquiv hw k) x.1.1) rfl)
      right_inv y := Subtype.ext (Prod.ext
        (sym2_map_symm_map (stablePartitionUniversalEquiv hw k).symm y.1.1) (Subtype.ext rfl)) }
  map_isLink_iff x P Q := by
    have hvw : x.1.2 ≠ w := by
      obtain ⟨P₀, Q₀, -, hv⟩ := x.2; exact fun h ↦ not_adjAt_of_isUniversal hw P₀ Q₀ (h ▸ hv)
    rw [bellMultigraph_isLink, bellMultigraph_isLink]
    change x.1.1.map (stablePartitionUniversalEquiv hw k) =
        s(stablePartitionUniversalEquiv hw k P.1, stablePartitionUniversalEquiv hw k Q.1) ∧
      AdjAt (G.induce ({w}ᶜ : Set V)) k ⟨x.1.2, hvw⟩
        (stablePartitionUniversalEquiv hw k P.1) (stablePartitionUniversalEquiv hw k Q.1) ↔
      x.1.1 = s(P.1, Q.1) ∧ AdjAt G (k + 1) x.1.2 P.1 Q.1
    rw [sym2_map_equiv_eq_iff (stablePartitionUniversalEquiv hw k),
      adjAt_universal_iff hw k ⟨x.1.2, hvw⟩ P.1 Q.1]

/-- The universal-free core `G°` of a simple graph `G`, defined as the subgraph induced on the
complement of `G.universalVerts`. -/
abbrev universalCore {V : Type*} (G : SimpleGraph V) :
    SimpleGraph ({v : V // v ∈ G.universalVertsᶜ}) := G.induce G.universalVertsᶜ

/-- Equivalence relation `G₁ ~_uni G₂` stating that the universal-free cores of `G₁` and `G₂` are
isomorphic. -/
def UniversalCoreIso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : Prop :=
  Nonempty (universalCore G₁ ≃g universalCore G₂)

/-- Unfolded propositional equality for `UniversalCoreIso`. -/
theorem universalCoreIso_def {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    UniversalCoreIso G₁ G₂ = Nonempty (universalCore G₁ ≃g universalCore G₂) := by rfl

/-- Characterization of `UniversalCoreIso`. -/
@[simp, grind =]
theorem universalCoreIso_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} :
    UniversalCoreIso G₁ G₂ ↔ Nonempty (universalCore G₁ ≃g universalCore G₂) := Iff.rfl

/-- Reflexivity of `UniversalCoreIso`. -/
theorem UniversalCoreIso.refl {V : Type*} (G : SimpleGraph V) : UniversalCoreIso G G := ⟨Iso.refl⟩

/-- Symmetry of `UniversalCoreIso`. -/
theorem UniversalCoreIso.symm {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h : UniversalCoreIso G₁ G₂) : UniversalCoreIso G₂ G₁ := h.map Iso.symm

/-- Transitivity of `UniversalCoreIso`. -/
theorem UniversalCoreIso.trans {V₁ V₂ V₃ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {G₃ : SimpleGraph V₃} (h₁₂ : UniversalCoreIso G₁ G₂) (h₂₃ : UniversalCoreIso G₂ G₃) :
    UniversalCoreIso G₁ G₃ := ⟨h₁₂.some.trans h₂₃.some⟩

end Papers.arxiv_2512_10177
