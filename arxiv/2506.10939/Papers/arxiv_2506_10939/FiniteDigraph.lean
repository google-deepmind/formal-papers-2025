module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Castro Herrejón, Frédéric Mynard, "On
   connected subsets of a convergence space", arXiv:2506.10939 (v1),
   https://arxiv.org/abs/2506.10939, DOI: https://doi.org/10.3390/ijt2030013. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.UniformSpace.ConvergenceConnectedness

/-!
# Convergences on Finite Sets and Directed Graphs (Section 3)

Formalization of Section 3 (`subsec:convergences-on-finite`) of Bryan Castro Herrejón and
Frédéric Mynard, *On connected subsets of a convergence space* (`arXiv:2506.10939v1`):

* Directed and undirected adjacency relations `digraphAdj` (`y ∈ L (pure x)`) and `undirectedAdj`
  induced by a filter limit operator `L : Filter X → Set X`.
* Finite directed paths as nonempty lists (`IsDirectedPath`, `IsDirectedPathIn`), weak and strong
  digraph connectedness (`IsWeaklyConnectedDigraph`, `IsStronglyConnectedDigraph`), and
  equivalences with reflexive-transitive closures (`exists_isDirectedPath_iff_reflTransGen`,
  `exists_isDirectedPathIn_iff_reflTransGen`).
* Principal-ultrafilter determination and pretopologicality of finitely deep convergences on finite
  types (`eq_biInter_sInter_sets_pure_of_finite_isLimitSpace`,
  `isPretopologicalSpace_of_finite_isLimitSpace`).
* Digraph characterizations of principal adherence (`mem_adherence_iff_exists_digraphAdj`), closed
  sets (`isClosed_iff_digraphAdj`), the topological modification on principal ultrafilters
  (`mem_topologicalModification_pure_iff_reflTransGen`), and clopen sets
  (`isClopen_iff_undirectedAdj`).
* Proposition `prop:finiteconnected` (`isConnected_iff_isWeaklyConnectedDigraph`): a finite
  convergence space is connected if and only if its underlying directed graph is weakly connected.
-/

namespace Papers.arxiv_2506_10939

public section

open Filter Set FilterConvergence

section DigraphRelationsAndPaths

variable {X : Type*}

/-- Directed adjacency `x → y` in the directed graph induced by a filter limit operator `L` on
`X`, defined by `y ∈ L (pure x)`. -/
@[expose] def digraphAdj (L : Filter X → Set X) (x y : X) : Prop :=
  y ∈ L (pure x)

/-- Definitional unfolding of `digraphAdj`. -/
lemma digraphAdj_def (L : Filter X → Set X) (x y : X) :
    digraphAdj L x y = (y ∈ L (pure x)) := rfl

/-- Unfolding characterization of `digraphAdj`. -/
@[simp, grind =]
lemma digraphAdj_iff {L : Filter X → Set X} {x y : X} :
    digraphAdj L x y ↔ y ∈ L (pure x) := Iff.rfl

/-- Every vertex has a self-loop in the digraph of a centered filter limit operator. -/
lemma IsCentered.digraphAdj_refl {L : Filter X → Set X} (hL : IsCentered L) (x : X) :
    digraphAdj L x x :=
  hL x

/-- Undirected adjacency `x ↔ y` in the underlying undirected graph of a filter limit operator `L`,
defined by `digraphAdj L x y ∨ digraphAdj L y x`. -/
@[expose] def undirectedAdj (L : Filter X → Set X) (x y : X) : Prop :=
  digraphAdj L x y ∨ digraphAdj L y x

/-- Definitional unfolding of `undirectedAdj`. -/
lemma undirectedAdj_def (L : Filter X → Set X) (x y : X) :
    undirectedAdj L x y = (digraphAdj L x y ∨ digraphAdj L y x) := rfl

/-- Unfolding characterization of `undirectedAdj`. -/
@[simp, grind =]
lemma undirectedAdj_iff {L : Filter X → Set X} {x y : X} :
    undirectedAdj L x y ↔ digraphAdj L x y ∨ digraphAdj L y x := Iff.rfl

/-- Symmetry of `undirectedAdj`. -/
lemma undirectedAdj_symm (L : Filter X → Set X) : Std.Symm (undirectedAdj L) :=
  ⟨fun _ _ h ↦ h.symm⟩

/-- Commutativity of `undirectedAdj`. -/
lemma undirectedAdj_comm (L : Filter X → Set X) (x y : X) :
    undirectedAdj L x y ↔ undirectedAdj L y x :=
  or_comm

/-- A list `l : List X` is a *directed path* in the digraph of `L` if `l` is nonempty and every
pair of consecutive vertices `x, y` in `l` satisfies `digraphAdj L x y` (`y ∈ L (pure x)`). -/
@[expose] def IsDirectedPath (L : Filter X → Set X) : List X → Prop
  | [] => False
  | [_] => True
  | x :: y :: rest => digraphAdj L x y ∧ IsDirectedPath L (y :: rest)

/-- Simplification of `IsDirectedPath` on the empty list. -/
@[simp]
lemma isDirectedPath_nil (L : Filter X → Set X) : IsDirectedPath L [] ↔ False :=
  Iff.rfl

/-- Simplification of `IsDirectedPath` on a singleton list. -/
@[simp]
lemma isDirectedPath_singleton (L : Filter X → Set X) (x : X) : IsDirectedPath L [x] ↔ True :=
  Iff.rfl

/-- Simplification of `IsDirectedPath` on a list of length at least two. -/
@[simp]
lemma isDirectedPath_cons_cons (L : Filter X → Set X) (x y : X) (rest : List X) :
    IsDirectedPath L (x :: y :: rest) ↔ digraphAdj L x y ∧ IsDirectedPath L (y :: rest) :=
  Iff.rfl

/-- Any list satisfying `IsDirectedPath L` is nonempty. -/
lemma IsDirectedPath.ne_nil {L : Filter X → Set X} {l : List X} (hl : IsDirectedPath L l) :
    l ≠ [] := by
  cases l with
  | nil => exact False.elim hl
  | cons _ _ => exact List.cons_ne_nil _ _

/-- Equivalence between `IsDirectedPath L l` and nonemptiness together with `List.IsChain`. -/
lemma isDirectedPath_iff_ne_nil_and_isChain {L : Filter X → Set X} {l : List X} :
    IsDirectedPath L l ↔ l ≠ [] ∧ List.IsChain (digraphAdj L) l := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y ys =>
      simp only [isDirectedPath_cons_cons, ne_eq, List.cons_ne_nil, not_false_eq_true,
        List.isChain_cons_cons, true_and]
      exact and_congr_right fun _ ↦ by
        simpa only [ne_eq, List.cons_ne_nil, not_false_eq_true, true_and] using ih

/-- A list `l : List X` is a *directed path in `A`* if `IsDirectedPath L l` and every element of
`l` belongs to `A`. -/
@[expose] def IsDirectedPathIn (L : Filter X → Set X) (A : Set X) (l : List X) : Prop :=
  IsDirectedPath L l ∧ ∀ x ∈ l, x ∈ A

/-- Definitional unfolding of `IsDirectedPathIn`. -/
lemma isDirectedPathIn_def (L : Filter X → Set X) (A : Set X) (l : List X) :
    IsDirectedPathIn L A l = (IsDirectedPath L l ∧ ∀ x ∈ l, x ∈ A) := rfl

/-- Unfolding characterization of `IsDirectedPathIn`. -/
@[simp, grind =]
lemma isDirectedPathIn_iff {L : Filter X → Set X} {A : Set X} {l : List X} :
    IsDirectedPathIn L A l ↔ IsDirectedPath L l ∧ ∀ x ∈ l, x ∈ A := Iff.rfl

private lemma isDirectedPath_append_singleton {L : Filter X → Set X} {l : List X} {b c : X}
    (hl : IsDirectedPath L l) (hlast : l.getLast? = some b) (hbc : digraphAdj L b c) :
    IsDirectedPath L (l ++ [c]) := by
  induction l generalizing b with
  | nil => exact False.elim hl
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simpa using hbc
    | cons y ys =>
      simp only [isDirectedPath_cons_cons] at hl
      simp only [List.getLast?_cons_cons] at hlast
      simp only [List.cons_append, isDirectedPath_cons_cons]
      exact ⟨hl.1, ih hl.2 hlast hbc⟩

/-- Existence of a finite directed path from `a` to `b` in `L` is equivalent to membership in the
reflexive-transitive closure `Relation.ReflTransGen (digraphAdj L) a b`. -/
theorem exists_isDirectedPath_iff_reflTransGen {L : Filter X → Set X} {a b : X} :
    (∃ l : List X, IsDirectedPath L l ∧ l.head? = some a ∧ l.getLast? = some b) ↔
      Relation.ReflTransGen (digraphAdj L) a b := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨l, hl, hhead, hlast⟩
    induction l generalizing a with
    | nil => exact False.elim hl
    | cons x rest ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        exact Relation.ReflTransGen.refl
      | cons y ys =>
        simp only [isDirectedPath_cons_cons] at hl
        simp only [List.getLast?_cons_cons] at hlast
        exact Relation.ReflTransGen.head hl.1 (ih hl.2 rfl hlast)
  · induction h with
    | refl => exact ⟨[a], trivial, rfl, rfl⟩
    | @tail u v _ huv ih =>
      obtain ⟨l, hl, hhead, hlast⟩ := ih
      refine ⟨l ++ [v], isDirectedPath_append_singleton hl hlast huv, ?_, ?_⟩
      · cases l with
        | nil => exact False.elim hl
        | cons x rest => simpa using hhead
      · simp

/-- Existence of a finite directed path from `a.1` to `b.1` staying inside `A : Set X` is
equivalent to `Relation.ReflTransGen (fun x y : A ↦ digraphAdj L x.1 y.1) a b`. -/
theorem exists_isDirectedPathIn_iff_reflTransGen {L : Filter X → Set X} {A : Set X} {a b : A} :
    (∃ l : List X, IsDirectedPathIn L A l ∧ l.head? = some a.1 ∧ l.getLast? = some b.1) ↔
      Relation.ReflTransGen (fun x y : A ↦ digraphAdj L x.1 y.1) a b := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨l, ⟨hl, hlA⟩, hhead, hlast⟩
    induction l generalizing a with
    | nil => exact False.elim hl
    | cons x rest ih =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        have hab : a = b := Subtype.ext hlast
        subst hab
        exact Relation.ReflTransGen.refl
      | cons y ys =>
        simp only [isDirectedPath_cons_cons] at hl
        simp only [List.getLast?_cons_cons] at hlast
        have hyA : y ∈ A := hlA y (by simp)
        have hlA' : ∀ z ∈ y :: ys, z ∈ A := fun z hz ↦ hlA z (by simp [hz])
        exact Relation.ReflTransGen.head (b := (⟨y, hyA⟩ : A)) hl.1
          (ih hl.2 hlA' (a := ⟨y, hyA⟩) rfl hlast)
  · induction h with
    | refl =>
      refine ⟨[a.1], ⟨trivial, ?_⟩, rfl, rfl⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      exact hx ▸ a.2
    | @tail u v _ huv ih =>
      obtain ⟨l, ⟨hl, hlA⟩, hhead, hlast⟩ := ih
      refine ⟨l ++ [v.1], ⟨isDirectedPath_append_singleton hl hlast huv, ?_⟩, ?_, ?_⟩
      · intro z hz
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hzl | rfl
        · exact hlA z hzl
        · exact v.2
      · cases l with
        | nil => exact False.elim hl
        | cons x rest => simpa using hhead
      · simp

/-- A filter limit operator `L` on `X` has a *weakly connected* digraph if every pair of vertices
in `X` is joined by an undirected path in `undirectedAdj L`. -/
@[expose] def IsWeaklyConnectedDigraph (L : Filter X → Set X) : Prop :=
  ∀ a b : X, Relation.ReflTransGen (undirectedAdj L) a b

/-- Definitional unfolding of `IsWeaklyConnectedDigraph`. -/
lemma isWeaklyConnectedDigraph_def (L : Filter X → Set X) :
    IsWeaklyConnectedDigraph L = ∀ a b : X, Relation.ReflTransGen (undirectedAdj L) a b := rfl

/-- Unfolding characterization of `IsWeaklyConnectedDigraph`. -/
@[grind =]
lemma isWeaklyConnectedDigraph_iff {L : Filter X → Set X} :
    IsWeaklyConnectedDigraph L ↔ ∀ a b : X, Relation.ReflTransGen (undirectedAdj L) a b := Iff.rfl

/-- A filter limit operator `L` on `X` has a *strongly connected* digraph if every ordered pair of
vertices `(a, b)` in `X` is joined by a directed path in `digraphAdj L`. -/
@[expose] def IsStronglyConnectedDigraph (L : Filter X → Set X) : Prop :=
  ∀ a b : X, Relation.ReflTransGen (digraphAdj L) a b

/-- Definitional unfolding of `IsStronglyConnectedDigraph`. -/
lemma isStronglyConnectedDigraph_def (L : Filter X → Set X) :
    IsStronglyConnectedDigraph L = ∀ a b : X, Relation.ReflTransGen (digraphAdj L) a b := rfl

/-- Unfolding characterization of `IsStronglyConnectedDigraph`. -/
@[grind =]
lemma isStronglyConnectedDigraph_iff {L : Filter X → Set X} :
    IsStronglyConnectedDigraph L ↔ ∀ a b : X, Relation.ReflTransGen (digraphAdj L) a b := Iff.rfl

/-- Every strongly connected digraph is weakly connected. -/
lemma IsStronglyConnectedDigraph.isWeaklyConnectedDigraph {L : Filter X → Set X}
    (h : IsStronglyConnectedDigraph L) : IsWeaklyConnectedDigraph L := by
  intro a b
  induction h a b with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ huv ih => exact ih.tail (Or.inl huv)

end DigraphRelationsAndPaths

section FiniteLimitSpaces

variable {X : Type*}

private lemma sInter_sets_mem_of_finite [Finite X] (F : Filter X) : ⋂₀ F.sets ∈ F := by
  classical
  have hfin : F.sets.Finite := Set.toFinite F.sets
  have hmem : (⋂ S ∈ hfin.toFinset, S) ∈ F :=
    (Filter.biInter_finset_mem hfin.toFinset).mpr fun S hS ↦ hfin.mem_toFinset.mp hS
  have heq : (⋂ S ∈ hfin.toFinset, S) = ⋂₀ F.sets := by
    ext x
    simp [hfin.mem_toFinset]
  exact heq ▸ hmem

private lemma pure_le_of_mem_sInter_sets {F : Filter X} {x : X} (hx : x ∈ ⋂₀ F.sets) :
    pure x ≤ F :=
  fun S hS ↦ Filter.mem_pure.mpr (Set.mem_sInter.mp hx S hS)

private lemma eq_finset_sup_pure_of_finite [Finite X] (F : Filter X) :
    ∃ s : Finset X, (s : Set X) = ⋂₀ F.sets ∧ F = s.sup pure := by
  classical
  have hfin : (⋂₀ F.sets).Finite := Set.toFinite (⋂₀ F.sets)
  refine ⟨hfin.toFinset, hfin.coe_toFinset, le_antisymm ?_ ?_⟩
  · intro S hS
    have hle : hfin.toFinset.sup pure ≤ 𝓟 S := Filter.le_principal_iff.mpr hS
    have hsub : ⋂₀ F.sets ⊆ S := fun x hx ↦ by
      have hxs : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx
      exact Filter.mem_pure.mp ((Finset.sup_le_iff.mp hle x hxs) (Filter.mem_principal_self S))
    exact Filter.mem_of_superset (sInter_sets_mem_of_finite F) hsub
  · refine Finset.sup_le fun x hx ↦ ?_
    exact pure_le_of_mem_sInter_sets (hfin.mem_toFinset.mp hx)

/-- On a finite type `X`, any finitely deep convergence (limit space) `L` is completely determined
by its values on principal ultrafilters via `L F = ⋂ x ∈ ⋂₀ F.sets, L (pure x)`. -/
theorem eq_biInter_sInter_sets_pure_of_finite_isLimitSpace [Finite X] {L : Filter X → Set X}
    (hL : IsLimitSpace L) (F : Filter X) :
    L F = ⋂ x ∈ ⋂₀ F.sets, L (pure x) := by
  ext y
  simp only [Set.mem_iInter]
  refine ⟨fun hy x hx ↦ hL.1.1 (pure_le_of_mem_sInter_sets hx) hy, fun hy ↦ ?_⟩
  obtain ⟨s, hs_eq, hF_eq⟩ := eq_finset_sup_pure_of_finite F
  rw [hF_eq]
  exact hL.finset_sup_mem s pure fun x hx ↦ hy x (hs_eq ▸ Finset.mem_coe.mpr hx)

/-- Finitely deep convergences on finite sets are pretopologies: every limit space `L` on a
`Finite` type `X` satisfies `IsPretopologicalSpace L`. -/
theorem isPretopologicalSpace_of_finite_isLimitSpace [Finite X] {L : Filter X → Set X}
    (hL : IsLimitSpace L) : IsPretopologicalSpace L := by
  refine ⟨hL.1, fun Φ y hy ↦ ?_⟩
  rw [eq_biInter_sInter_sets_pure_of_finite_isLimitSpace hL (sSup Φ)]
  simp only [Set.mem_iInter] at hy ⊢
  intro x hx
  have hx' : ∃ F ∈ Φ, x ∈ ⋂₀ F.sets := by
    by_contra hnot
    push Not at hnot
    have hmem_sSup : ({z : X | z ≠ x} : Set X) ∈ sSup Φ := by
      rw [Filter.mem_sSup]
      intro F hF
      have hxF : x ∉ ⋂₀ F.sets := hnot F hF
      simp only [Set.mem_sInter, Filter.mem_sets, not_forall] at hxF
      obtain ⟨S, hSF, hxS⟩ := hxF
      exact Filter.mem_of_superset hSF fun z hz hzx ↦ hxS (hzx ▸ hz)
    exact Set.mem_sInter.mp hx _ hmem_sSup rfl
  obtain ⟨F, hF, hxF⟩ := hx'
  have hyF : y ∈ L F := hy F hF
  rw [eq_biInter_sInter_sets_pure_of_finite_isLimitSpace hL F] at hyF
  exact Set.mem_iInter₂.mp hyF x hxF

/-- In a finite convergence space `(X, L)`, `y ∈ adherence L A` if and only if there exists
`x ∈ A` with `digraphAdj L x y` (`y ∈ L (pure x)`). -/
theorem mem_adherence_iff_exists_digraphAdj [Finite X] {L : Filter X → Set X}
    (hL : IsKentSpace L) {A : Set X} {y : X} :
    y ∈ adherence L A ↔ ∃ x ∈ A, digraphAdj L x y := by
  refine ⟨fun hy ↦ ?_, fun ⟨x, hxA, hxy⟩ ↦ ?_⟩
  · rw [mem_adherence_iff] at hy
    obtain ⟨F, hAF, hyF⟩ := hy
    have hAc : Aᶜ ∉ F := Filter.mem_grill_iff_compl_notMem.mp hAF
    have hnot_sub : ¬ (⋂₀ F.sets ⊆ Aᶜ) := fun hsub ↦
      hAc (Filter.mem_of_superset (sInter_sets_mem_of_finite F) hsub)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨x, hxF, hxAc⟩ := hnot_sub
    exact ⟨x, Set.notMem_compl_iff.mp hxAc, hL.1 (pure_le_of_mem_sInter_sets hxF) hyF⟩
  · rw [mem_adherence_iff]
    refine ⟨pure x, fun S hS ↦ ⟨x, Filter.mem_pure.mp hS, hxA⟩, hxy⟩

/-- In a finite convergence space `(X, L)`, a subset `A : Set X` is `L`-closed if and only if it
is forward-closed under `digraphAdj L`. -/
theorem isClosed_iff_digraphAdj [Finite X] {L : Filter X → Set X}
    (hL : IsKentSpace L) {A : Set X} :
    FilterConvergence.IsClosed L A ↔ ∀ x ∈ A, ∀ y, digraphAdj L x y → y ∈ A := by
  rw [isClosed_iff_adherence_subset]
  refine ⟨fun h x hxA y hxy ↦ h ((mem_adherence_iff_exists_digraphAdj hL).mpr ⟨x, hxA, hxy⟩),
    fun h y hy ↦ ?_⟩
  obtain ⟨x, hxA, hxy⟩ := (mem_adherence_iff_exists_digraphAdj hL).mp hy
  exact h x hxA y hxy

/-- In a finite convergence space `(X, L)`, the digraph of the topological modification
`topologicalModification L` is the reflexive-transitive closure of the digraph of `L`:
`y ∈ topologicalModification L (pure x) ↔ Relation.ReflTransGen (digraphAdj L) x y`. -/
theorem mem_topologicalModification_pure_iff_reflTransGen [Finite X] {L : Filter X → Set X}
    (hL : IsKentSpace L) {x y : X} :
    y ∈ topologicalModification L (pure x) ↔ Relation.ReflTransGen (digraphAdj L) x y := by
  rw [mem_topologicalModification_iff]
  refine ⟨fun h ↦ ?_, fun h A hAx hA ↦ ?_⟩
  · let R : Set X := {z : X | Relation.ReflTransGen (digraphAdj L) x z}
    have hRx : R ∈ (pure x : Filter X).grill :=
      fun S hS ↦ ⟨x, Filter.mem_pure.mp hS, Relation.ReflTransGen.refl⟩
    have hRclosed : FilterConvergence.IsClosed L R :=
      (isClosed_iff_digraphAdj hL).mpr fun u hu v huv ↦ Relation.ReflTransGen.tail hu huv
    exact h R hRx hRclosed
  · have hxA : x ∈ A := by
      obtain ⟨z, hzx, hzA⟩ := hAx {x} (Filter.mem_pure.mpr rfl)
      exact Set.mem_singleton_iff.mp hzx ▸ hzA
    induction h with
    | refl => exact hxA
    | @tail u v _ huv ih => exact (isClosed_iff_digraphAdj hL).mp hA u ih v huv

/-- In a finite convergence space `(X, L)`, a subset `U : Set X` is `L`-clopen if and only if it
is closed under `undirectedAdj L`. -/
theorem isClopen_iff_undirectedAdj [Finite X] {L : Filter X → Set X}
    (hL : IsKentSpace L) {U : Set X} :
    IsClopen L U ↔ ∀ x ∈ U, ∀ y, undirectedAdj L x y → y ∈ U := by
  rw [isClopen_iff, isOpen_iff_isClosed_compl, isClosed_iff_digraphAdj hL,
    isClosed_iff_digraphAdj hL]
  refine ⟨fun ⟨hcl, hop⟩ x hxU y hxy ↦ ?_, fun h ↦ ⟨fun x hxU y hxy ↦ h x hxU y (Or.inl hxy),
    fun y hyUc x hyx hxU ↦ hyUc (h x hxU y (Or.inr hyx))⟩⟩
  rcases hxy with hxy | hyx
  · exact hcl x hxU y hxy
  · by_contra hyU
    exact hop y hyU x hyx hxU

/-- **Proposition `prop:finiteconnected`**: a finite convergence space `(X, L)` is connected if and
only if its underlying directed graph is weakly connected. -/
theorem isConnected_iff_isWeaklyConnectedDigraph [Finite X] {L : Filter X → Set X}
    (hL : IsKentSpace L) :
    IsConnected L ↔ IsWeaklyConnectedDigraph L := by
  refine ⟨fun hconn a b ↦ ?_, fun hwc U hU ↦ ?_⟩
  · let C : Set X := {z : X | Relation.ReflTransGen (undirectedAdj L) a z}
    have hCclopen : IsClopen L C :=
      (isClopen_iff_undirectedAdj hL).mpr fun x hx y hxy ↦ Relation.ReflTransGen.tail hx hxy
    rcases hconn C hCclopen with hEmpty | hUniv
    · have ha : a ∈ C := Relation.ReflTransGen.refl
      rw [hEmpty] at ha
      exact False.elim ha
    · have hb : b ∈ (Set.univ : Set X) := trivial
      rw [← hUniv] at hb
      exact hb
  · rcases Set.eq_empty_or_nonempty U with hEmpty | ⟨a, haU⟩
    · exact Or.inl hEmpty
    · right
      refine Set.eq_univ_of_forall fun b ↦ ?_
      induction hwc a b with
      | refl => exact haU
      | @tail u v _ huv ih => exact (isClopen_iff_undirectedAdj hL).mp hU u ih v huv

/-- Two finite convergence spaces with the same underlying undirected graph have the same
connectedness. -/
theorem isConnected_iff_of_undirectedAdj_eq [Finite X] {L₁ L₂ : Filter X → Set X}
    (hL₁ : IsKentSpace L₁) (hL₂ : IsKentSpace L₂)
    (hund : undirectedAdj L₁ = undirectedAdj L₂) :
    IsConnected L₁ ↔ IsConnected L₂ := by
  rw [isConnected_iff_isWeaklyConnectedDigraph hL₁, isConnected_iff_isWeaklyConnectedDigraph hL₂,
    isWeaklyConnectedDigraph_iff, isWeaklyConnectedDigraph_iff, hund]

end FiniteLimitSpaces

section FiniteDigraphExamples

/-- The Sierpiński filter limit operator `sierpinskiLimit` on `Bool` is a limit space. -/
lemma isLimitSpace_sierpinskiLimit : IsLimitSpace sierpinskiLimit :=
  ⟨isKentSpace_sierpinskiLimit, fun _ _ _ ⟨hbF, hbG⟩ ↦
    hbF.elim Or.inl fun hF ↦ hbG.elim Or.inl fun hG ↦ Or.inr (Filter.mem_sup.mpr ⟨hF, hG⟩)⟩

/-- In the Sierpiński space `sierpinskiLimit` on `Bool`, there is a directed edge
`true → false`. -/
lemma digraphAdj_sierpinskiLimit_true_false : digraphAdj sierpinskiLimit true false := by
  simp [digraphAdj_iff, sierpinskiLimit_pure_true]

/-- In the Sierpiński space `sierpinskiLimit` on `Bool`, there is no directed edge
`false → true`. -/
lemma not_digraphAdj_sierpinskiLimit_false_true : ¬ digraphAdj sierpinskiLimit false true := by
  simp [digraphAdj_iff, sierpinskiLimit_pure_false]

/-- The digraph of `sierpinskiLimit` on `Bool` is weakly connected. -/
lemma isWeaklyConnectedDigraph_sierpinskiLimit : IsWeaklyConnectedDigraph sierpinskiLimit := by
  intro a b
  cases a <;> cases b
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (Or.inr digraphAdj_sierpinskiLimit_true_false)
  · exact Relation.ReflTransGen.single (Or.inl digraphAdj_sierpinskiLimit_true_false)
  · exact Relation.ReflTransGen.refl

/-- The Sierpiński space `sierpinskiLimit` on `Bool` is connected via Proposition
`prop:finiteconnected`. -/
lemma isConnected_sierpinskiLimit : IsConnected sierpinskiLimit :=
  (isConnected_iff_isWeaklyConnectedDigraph isKentSpace_sierpinskiLimit).mpr
    isWeaklyConnectedDigraph_sierpinskiLimit

private lemma digraphAdj_directedStepLimit_iff {x y : Fin 3} :
    digraphAdj directedStepLimit x y ↔ y ∈ directedStepAdherence {x} := by
  refine ⟨fun h ↦ h {x} fun S hS ↦ ⟨x, Filter.mem_pure.mp hS, rfl⟩, fun hy S hS ↦ ?_⟩
  obtain ⟨z, hzx, hzS⟩ := hS {x} (Filter.mem_pure.mpr rfl)
  have hxS : ({x} : Set (Fin 3)) ⊆ S :=
    Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp hzx ▸ hzS)
  exact ((isCechClosureOp_iff_isAdherenceOp_and_subset.mp
    isCechClosureOp_directedStepAdherence).1.monotone hxS) hy

/-- In the three-point pretopology `directedStepLimit` on `Fin 3`, there is a directed edge
`0 → 1`. -/
lemma digraphAdj_directedStepLimit_zero_one : digraphAdj directedStepLimit 0 1 := by
  rw [digraphAdj_directedStepLimit_iff, mem_directedStepAdherence_iff]
  decide

/-- In the three-point pretopology `directedStepLimit` on `Fin 3`, there is a directed edge
`1 → 2`. -/
lemma digraphAdj_directedStepLimit_one_two : digraphAdj directedStepLimit 1 2 := by
  rw [digraphAdj_directedStepLimit_iff, mem_directedStepAdherence_iff]
  decide

/-- In the three-point pretopology `directedStepLimit` on `Fin 3`, there is no direct edge
`0 → 2`, so `directedStepLimit` is not topological. -/
lemma not_digraphAdj_directedStepLimit_zero_two : ¬ digraphAdj directedStepLimit 0 2 := by
  rw [digraphAdj_directedStepLimit_iff, mem_directedStepAdherence_iff]
  decide

/-- In the topological modification of `directedStepLimit` on `Fin 3`, `2` lies in the limit of
`pure 0` because of the directed path `0 → 1 → 2`. -/
lemma two_mem_topologicalModification_directedStepLimit_pure_zero :
    (2 : Fin 3) ∈ topologicalModification directedStepLimit (pure 0) := by
  rw [mem_topologicalModification_pure_iff_reflTransGen
    isPretopologicalSpace_directedStepLimit.1]
  exact Relation.ReflTransGen.head digraphAdj_directedStepLimit_zero_one
    (Relation.ReflTransGen.single digraphAdj_directedStepLimit_one_two)

/-- The digraph of `directedStepLimit` on `Fin 3` is weakly connected. -/
lemma isWeaklyConnectedDigraph_directedStepLimit :
    IsWeaklyConnectedDigraph directedStepLimit := by
  have h01 : Relation.ReflTransGen (undirectedAdj directedStepLimit) 0 1 :=
    Relation.ReflTransGen.single (Or.inl digraphAdj_directedStepLimit_zero_one)
  have h12 : Relation.ReflTransGen (undirectedAdj directedStepLimit) 1 2 :=
    Relation.ReflTransGen.single (Or.inl digraphAdj_directedStepLimit_one_two)
  have h02 : Relation.ReflTransGen (undirectedAdj directedStepLimit) 0 2 := h01.trans h12
  have h10 : Relation.ReflTransGen (undirectedAdj directedStepLimit) 1 0 :=
    Relation.ReflTransGen.single (Or.inr digraphAdj_directedStepLimit_zero_one)
  have h21 : Relation.ReflTransGen (undirectedAdj directedStepLimit) 2 1 :=
    Relation.ReflTransGen.single (Or.inr digraphAdj_directedStepLimit_one_two)
  have h20 : Relation.ReflTransGen (undirectedAdj directedStepLimit) 2 0 := h21.trans h10
  intro a b
  match a, b with
  | 0, 0 | 1, 1 | 2, 2 => exact Relation.ReflTransGen.refl
  | 0, 1 => exact h01
  | 0, 2 => exact h02
  | 1, 0 => exact h10
  | 1, 2 => exact h12
  | 2, 0 => exact h20
  | 2, 1 => exact h21

end FiniteDigraphExamples

end

end Papers.arxiv_2506_10939
