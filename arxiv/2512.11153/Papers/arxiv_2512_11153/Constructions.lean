module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
"Concerning FAT Colorings of Graphs", arXiv:2512.11153 (v1),
https://arxiv.org/abs/2512.11153. Original paper copyright (c) 2025 Saeed Shaebani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_11153.Prerequisites.Combinatorics.SimpleGraph.FairTolerantColoring
public import PaperLib.Combinatorics.SimpleGraph.HomomorphicEquivalence
public import PaperLib.Combinatorics.SimpleGraph.DisjointCliques
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Graph Homomorphic Equivalence and Regular Graph Constructions

This module formalizes under standard Lean axioms homomorphic equivalence of simple graphs and the
two explicit families of finite regular graphs constructed in Section 2 of Saeed Shaebani,
*Concerning FAT Colorings of Graphs* (`Fat_Alpha_Less_Than.tex`,
`arXiv:2512.11153v1`, lines 292–411):

1. **Homomorphic equivalence (`HomEquiv`)**: recall of `SimpleGraph.HomEquiv`, its equivalence
   relation structure, isomorphism transfer, monotonicity of the clique number under graph
   homomorphisms (`cliqueNum_mono_of_hom`), and invariance of the clique number, chromatic number,
   and `n`-colorability under homomorphic equivalence.
2. **Disjoint unions of complete graphs (`uniformDisjointCliques`)**: recall of
   `SimpleGraph.uniformDisjointCliques` on `Fin k × Fin m` (used for the $\alpha = 0$ case of
   `\label{positive}`), isomorphism with the complement `(completeEquipartiteGraph k m)ᶜ`,
   vertex degrees, `(m - 1)`-regularity, positive-degree regularity for `2 ≤ m`, the `m = 1`
   zero-degree counterexample for `1 < k`, color-class neighbor counts via
   `SimpleGraph.neighborInterCard`, and exact clique number `m` for `0 < k`.
3. **Shaebani's Cartesian product graphs (`shaebaniGraph`)**: defined as the Cartesian product
   `completeEquipartiteGraph k a □ (⊤ : SimpleGraph (Fin ℓ))` on `(Fin k × Fin a) × Fin ℓ` (used
   for the $\alpha > 0$ case of `\label{positive}`), together with its adjacency characterization,
   induced-subgraph isomorphisms on horizontal slices and vertical fibers, disjoint horizontal and
   vertical neighborhood decomposition, `(k - 1) * a + (ℓ - 1)`-regularity, color-class neighbor
   counts via `SimpleGraph.neighborInterCard`, and exact clique number `max k ℓ` (hence `ℓ` when
   `k < ℓ`).

## Main declarations

* `Papers.arxiv_2512_11153.HomEquiv`, `Papers.arxiv_2512_11153.homEquiv_def`,
  `Papers.arxiv_2512_11153.homEquiv_iff`, `Papers.arxiv_2512_11153.HomEquiv.refl`,
  `Papers.arxiv_2512_11153.HomEquiv.symm`, `Papers.arxiv_2512_11153.HomEquiv.trans`,
  `Papers.arxiv_2512_11153.Iso.homEquiv`, `Papers.arxiv_2512_11153.cliqueNum_mono_of_hom`,
  `Papers.arxiv_2512_11153.HomEquiv.cliqueNum_eq`,
  `Papers.arxiv_2512_11153.not_homEquiv_of_cliqueNum_ne`,
  `Papers.arxiv_2512_11153.HomEquiv.chromaticNumber_eq`,
  `Papers.arxiv_2512_11153.HomEquiv.colorable_iff`
* `Papers.arxiv_2512_11153.uniformDisjointCliques`,
  `Papers.arxiv_2512_11153.uniformDisjointCliquesIsoComplCompleteEquipartite`,
  `Papers.arxiv_2512_11153.degree_uniformDisjointCliques`,
  `Papers.arxiv_2512_11153.isRegularOfDegree_uniformDisjointCliques`,
  `Papers.arxiv_2512_11153.exists_pos_isRegularOfDegree_uniformDisjointCliques`,
  `Papers.arxiv_2512_11153.not_exists_pos_isRegularOfDegree_uniformDisjointCliques_one`,
  `Papers.arxiv_2512_11153.neighborInterCard_fst_uniformDisjointCliques_eq`,
  `Papers.arxiv_2512_11153.neighborInterCard_fst_uniformDisjointCliques_of_ne`,
  `Papers.arxiv_2512_11153.cliqueNum_uniformDisjointCliques`
* `Papers.arxiv_2512_11153.shaebaniGraph`, `Papers.arxiv_2512_11153.shaebaniGraph_adj`,
  `Papers.arxiv_2512_11153.shaebaniGraphSliceIso`,
  `Papers.arxiv_2512_11153.shaebaniGraphFiberIso`,
  `Papers.arxiv_2512_11153.neighborSet_shaebaniGraph_eq`,
  `Papers.arxiv_2512_11153.disjoint_horizontal_vertical_shaebaniGraph`,
  `Papers.arxiv_2512_11153.degree_shaebaniGraph`,
  `Papers.arxiv_2512_11153.isRegularOfDegree_shaebaniGraph`,
  `Papers.arxiv_2512_11153.neighborInterCard_fst_shaebaniGraph_eq`,
  `Papers.arxiv_2512_11153.neighborInterCard_fst_shaebaniGraph_of_ne`,
  `Papers.arxiv_2512_11153.cliqueNum_shaebaniGraph`,
  `Papers.arxiv_2512_11153.cliqueNum_shaebaniGraph_of_lt`

## Source correspondence

* Section 2, homomorphic equivalence and invariants (`Fat_Alpha_Less_Than.tex`, lines 292–301):
  `HomEquiv`, `cliqueNum_mono_of_hom`, `HomEquiv.cliqueNum_eq`, `not_homEquiv_of_cliqueNum_ne`,
  `HomEquiv.chromaticNumber_eq`, `HomEquiv.colorable_iff`.
* Section 2, proof of `\label{positive}`, $\alpha = 0$ construction (`Fat_Alpha_Less_Than.tex`,
  lines 318–329): `uniformDisjointCliques`, `uniformDisjointCliquesIsoComplCompleteEquipartite`,
  `degree_uniformDisjointCliques`, `isRegularOfDegree_uniformDisjointCliques`,
  `exists_pos_isRegularOfDegree_uniformDisjointCliques`,
  `not_exists_pos_isRegularOfDegree_uniformDisjointCliques_one`,
  `neighborInterCard_fst_uniformDisjointCliques_eq`,
  `neighborInterCard_fst_uniformDisjointCliques_of_ne`, `cliqueNum_uniformDisjointCliques`.
* Section 2, proof of `\label{positive}`, $\alpha > 0$ construction (`Fat_Alpha_Less_Than.tex`,
  lines 346–411): `shaebaniGraph`, `shaebaniGraph_adj`, `shaebaniGraphSliceIso`,
  `shaebaniGraphFiberIso`, `neighborSet_shaebaniGraph_eq`,
  `disjoint_horizontal_vertical_shaebaniGraph`, `degree_shaebaniGraph`,
  `isRegularOfDegree_shaebaniGraph`, `neighborInterCard_fst_shaebaniGraph_eq`,
  `neighborInterCard_fst_shaebaniGraph_of_ne`, `cliqueNum_shaebaniGraph`,
  `cliqueNum_shaebaniGraph_of_lt`.

## Formalization notes

In the $\alpha = 0$ branch of the proof of `\label{positive}` (`arXiv:2512.11153v1`, lines
318–328), $G_n$ is defined for $n \ge 1$ as the disjoint union of $k$ copies of $K_n$; at $n = 1$,
$G_1 \cong \overline{K}_k$ is $0$-regular rather than of positive degree
(`not_exists_pos_isRegularOfDegree_uniformDisjointCliques_one`), whereas taking $m \ge 2$ yields
positive-degree $(m - 1)$-regular graphs (`exists_pos_isRegularOfDegree_uniformDisjointCliques`).
See `## Formalization Notes` in `Papers/arxiv_2512_11153/README.md`.
-/

public section

namespace Papers.arxiv_2512_11153

open SimpleGraph Function Finset

/-! ### 1. Homomorphic Equivalence -/

section HomEquivSection

/-- Two simple graphs `G` and `H` are homomorphically equivalent (`HomEquiv G H`) if there exist
graph homomorphisms `G →g H` and `H →g G`. -/
abbrev HomEquiv := @SimpleGraph.HomEquiv

/-- Definitional unfolding of `HomEquiv`. -/
theorem homEquiv_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    HomEquiv G H = (Nonempty (G →g H) ∧ Nonempty (H →g G)) :=
  SimpleGraph.homEquiv_def G H

/-- Characterization of `HomEquiv` in terms of mutual graph homomorphisms. -/
theorem homEquiv_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    HomEquiv G H ↔ Nonempty (G →g H) ∧ Nonempty (H →g G) :=
  SimpleGraph.homEquiv_iff G H

/-- Homomorphic equivalence of simple graphs is reflexive. -/
theorem HomEquiv.refl {V : Type*} (G : SimpleGraph V) : HomEquiv G G :=
  SimpleGraph.HomEquiv.refl G

/-- Homomorphic equivalence of simple graphs is symmetric. -/
theorem HomEquiv.symm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : HomEquiv G H) : HomEquiv H G :=
  SimpleGraph.HomEquiv.symm h

/-- Homomorphic equivalence of simple graphs is transitive. -/
theorem HomEquiv.trans {U V W : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    {K : SimpleGraph W} (h₁ : HomEquiv G H) (h₂ : HomEquiv H K) : HomEquiv G K :=
  SimpleGraph.HomEquiv.trans h₁ h₂

/-- Isomorphic simple graphs are homomorphically equivalent. -/
theorem Iso.homEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HomEquiv G H :=
  SimpleGraph.Iso.homEquiv e

/-- A graph homomorphism into a finite simple graph does not decrease the clique number. -/
theorem cliqueNum_mono_of_hom {V W : Type*} [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) : G.cliqueNum ≤ H.cliqueNum :=
  SimpleGraph.cliqueNum_mono_of_hom f

/-- Homomorphically equivalent finite simple graphs have the same clique number. -/
theorem HomEquiv.cliqueNum_eq {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : HomEquiv G H) : G.cliqueNum = H.cliqueNum :=
  SimpleGraph.HomEquiv.cliqueNum_eq h

/-- Finite simple graphs with distinct clique numbers are not homomorphically equivalent. -/
theorem not_homEquiv_of_cliqueNum_ne {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hne : G.cliqueNum ≠ H.cliqueNum) : ¬ HomEquiv G H :=
  SimpleGraph.not_homEquiv_of_cliqueNum_ne hne

/-- Homomorphically equivalent simple graphs have the same chromatic number. -/
theorem HomEquiv.chromaticNumber_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : HomEquiv G H) : G.chromaticNumber = H.chromaticNumber :=
  SimpleGraph.HomEquiv.chromaticNumber_eq h

/-- Homomorphically equivalent simple graphs are `n`-colorable for the exact same `n`. -/
theorem HomEquiv.colorable_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : HomEquiv G H) (n : ℕ) : G.Colorable n ↔ H.Colorable n :=
  SimpleGraph.HomEquiv.colorable_iff h n

end HomEquivSection

/-! ### 2. Disjoint Complete Graphs Construction ($\alpha = 0$) -/

section UniformDisjointCliquesSection

/-- The disjoint union of `k` complete graphs of order `m` on `Fin k × Fin m`. -/
abbrev uniformDisjointCliques := SimpleGraph.uniformDisjointCliques

/-- `uniformDisjointCliques k m` is isomorphic to the complement
`(completeEquipartiteGraph k m)ᶜ` of the complete equipartite graph with `k` parts of size `m`. -/
@[expose]
def uniformDisjointCliquesIsoComplCompleteEquipartite (k m : ℕ) :
    uniformDisjointCliques k m ≃g (completeEquipartiteGraph k m)ᶜ where
  toEquiv := Equiv.refl _
  map_rel_iff' {u v} := by
    rw [Equiv.refl_apply, Equiv.refl_apply, compl_adj, completeEquipartiteGraph_adj,
      SimpleGraph.uniformDisjointCliques_adj, not_not, and_comm]
    refine and_congr_right fun h1 ↦ ?_
    exact not_congr ⟨fun h ↦ congrArg Prod.snd h, fun h ↦ Prod.ext h1 h⟩

@[simp, grind =]
theorem uniformDisjointCliquesIsoComplCompleteEquipartite_apply (k m : ℕ)
    (u : Fin k × Fin m) :
    uniformDisjointCliquesIsoComplCompleteEquipartite k m u = u :=
  rfl

@[simp, grind =]
theorem uniformDisjointCliquesIsoComplCompleteEquipartite_symm_apply (k m : ℕ)
    (u : Fin k × Fin m) :
    (uniformDisjointCliquesIsoComplCompleteEquipartite k m).symm u = u :=
  rfl

/-- Every vertex of `uniformDisjointCliques k m` has degree `m - 1`. -/
theorem degree_uniformDisjointCliques {k m : ℕ} (u : Fin k × Fin m) :
    (uniformDisjointCliques k m).degree u = m - 1 :=
  SimpleGraph.degree_uniformDisjointCliques k m u

/-- `uniformDisjointCliques k m` is regular of degree `m - 1`. -/
theorem isRegularOfDegree_uniformDisjointCliques (k m : ℕ) :
    (uniformDisjointCliques k m).IsRegularOfDegree (m - 1) :=
  fun u ↦ degree_uniformDisjointCliques u

/-- When `2 ≤ m`, `uniformDisjointCliques k m` is regular of positive degree `m - 1`. -/
theorem exists_pos_isRegularOfDegree_uniformDisjointCliques (k : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    ∃ d > 0, (uniformDisjointCliques k m).IsRegularOfDegree d :=
  ⟨m - 1, Nat.sub_pos_of_lt hm, isRegularOfDegree_uniformDisjointCliques k m⟩

/-- At `m = 1` with `1 < k`, `uniformDisjointCliques k 1` has no positive regularity degree because
every vertex is isolated. -/
theorem not_exists_pos_isRegularOfDegree_uniformDisjointCliques_one {k : ℕ} (hk : 1 < k) :
    ¬ ∃ d > 0, (uniformDisjointCliques k 1).IsRegularOfDegree d := by
  rintro ⟨d, hd, hreg⟩
  have hdeg := hreg (⟨0, Nat.zero_lt_of_lt hk⟩, ⟨0, Nat.zero_lt_one⟩)
  rw [degree_uniformDisjointCliques] at hdeg
  omega

/-- Under `Prod.fst`, every vertex `u` of `uniformDisjointCliques k m` has `m - 1` neighbors in its
own color class `{u.1}`. -/
theorem neighborInterCard_fst_uniformDisjointCliques_eq {k m : ℕ} (u : Fin k × Fin m) :
    (uniformDisjointCliques k m).neighborInterCard u (Prod.fst ⁻¹' {u.1}) = m - 1 := by
  have hsub : (uniformDisjointCliques k m).neighborSet u ⊆ Prod.fst ⁻¹' {u.1} := by
    intro v hv
    rw [mem_neighborSet, SimpleGraph.uniformDisjointCliques_adj] at hv
    exact hv.1.symm
  rw [(neighborInterCard_eq_ncard_neighborSet_iff (Set.toFinite _)).mpr hsub,
    ncard_neighborSet, degree_uniformDisjointCliques]

/-- Under `Prod.fst`, every vertex `u` of `uniformDisjointCliques k m` has `0` neighbors in any
distinct color class `{i}`. -/
theorem neighborInterCard_fst_uniformDisjointCliques_of_ne {k m : ℕ} {u : Fin k × Fin m}
    {i : Fin k} (hi : u.1 ≠ i) :
    (uniformDisjointCliques k m).neighborInterCard u (Prod.fst ⁻¹' {i}) = 0 := by
  refine (neighborInterCard_eq_zero_iff (Set.toFinite _)).mpr ?_
  rw [Set.disjoint_left]
  intro v hvi hv
  rw [mem_neighborSet, SimpleGraph.uniformDisjointCliques_adj] at hv
  exact hi (hv.1.trans hvi)

/-- For `0 < k`, the clique number of `uniformDisjointCliques k m` equals `m`. -/
theorem cliqueNum_uniformDisjointCliques {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (uniformDisjointCliques k m).cliqueNum = m :=
  SimpleGraph.cliqueNum_uniformDisjointCliques hk m

end UniformDisjointCliquesSection

/-! ### 3. Cartesian Product Graph Construction ($\alpha > 0$) -/

section ShaebaniGraphSection

/-- Shaebani's regular graph on `(Fin k × Fin a) × Fin ℓ`, defined as the Cartesian product
`completeEquipartiteGraph k a □ (⊤ : SimpleGraph (Fin ℓ))`. -/
abbrev shaebaniGraph (k a ℓ : ℕ) :
    SimpleGraph ((Fin k × Fin a) × Fin ℓ) :=
  completeEquipartiteGraph k a □ (⊤ : SimpleGraph (Fin ℓ))

/-- Adjacency characterization in `shaebaniGraph k a ℓ`: two vertices `u` and `v` are adjacent iff
either `u.2 = v.2` and `u.1.1 ≠ v.1.1`, or `u.2 ≠ v.2` and `u.1 = v.1`. -/
theorem shaebaniGraph_adj {k a ℓ : ℕ} {u v : (Fin k × Fin a) × Fin ℓ} :
    (shaebaniGraph k a ℓ).Adj u v ↔
      (u.2 = v.2 ∧ u.1.1 ≠ v.1.1) ∨ (u.2 ≠ v.2 ∧ u.1 = v.1) := by
  rw [boxProd_adj, completeEquipartiteGraph_adj, top_adj]
  exact or_congr and_comm Iff.rfl

/-- For each fixed `t : Fin ℓ`, the horizontal slice `{u | u.2 = t}` of `shaebaniGraph k a ℓ` is
isomorphic to the complete `k`-partite graph with parts of cardinality `a`. -/
@[expose]
def shaebaniGraphSliceIso (k a : ℕ) {ℓ : ℕ} (t : Fin ℓ) :
    (shaebaniGraph k a ℓ).induce {u : (Fin k × Fin a) × Fin ℓ | u.2 = t} ≃g
      completeMultipartiteGraph (fun _ : Fin k ↦ Fin a) where
  toFun u := ⟨u.1.1.1, u.1.1.2⟩
  invFun p := ⟨((p.1, p.2), t), rfl⟩
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hu⟩ ↦ Subtype.ext (Prod.ext rfl hu.symm)
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_rel_iff' := by
    rintro ⟨⟨⟨r₁, s₁⟩, t₁⟩, h₁⟩ ⟨⟨⟨r₂, s₂⟩, t₂⟩, h₂⟩
    change r₁ ≠ r₂ ↔ (shaebaniGraph k a ℓ).Adj ((r₁, s₁), t₁) ((r₂, s₂), t₂)
    rw [shaebaniGraph_adj]
    have ht : t₁ = t₂ := h₁.trans h₂.symm
    simp [ht]

@[simp, grind =]
theorem shaebaniGraphSliceIso_apply {k a ℓ : ℕ} {t : Fin ℓ}
    (u : {u : (Fin k × Fin a) × Fin ℓ | u.2 = t}) :
    shaebaniGraphSliceIso k a t u = ⟨u.1.1.1, u.1.1.2⟩ :=
  rfl

@[simp, grind =]
theorem shaebaniGraphSliceIso_symm_apply {k a ℓ : ℕ} {t : Fin ℓ}
    (p : Σ _ : Fin k, Fin a) :
    (shaebaniGraphSliceIso k a t).symm p = ⟨((p.1, p.2), t), rfl⟩ :=
  rfl

/-- For each fixed `r : Fin k` and `s : Fin a`, the vertical fiber `{u | u.1 = (r, s)}` of
`shaebaniGraph k a ℓ` is isomorphic to the complete graph `⊤` on `Fin ℓ`. -/
@[expose]
def shaebaniGraphFiberIso {k a : ℕ} (ℓ : ℕ) (r : Fin k) (s : Fin a) :
    (shaebaniGraph k a ℓ).induce {u : (Fin k × Fin a) × Fin ℓ | u.1 = (r, s)} ≃g
      (⊤ : SimpleGraph (Fin ℓ)) where
  toFun u := u.1.2
  invFun t := ⟨((r, s), t), rfl⟩
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hu⟩ ↦ Subtype.ext (Prod.ext hu.symm rfl)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨⟨r₁, s₁⟩, t₁⟩, h₁⟩ ⟨⟨⟨r₂, s₂⟩, t₂⟩, h₂⟩
    change t₁ ≠ t₂ ↔ (shaebaniGraph k a ℓ).Adj ((r₁, s₁), t₁) ((r₂, s₂), t₂)
    rw [shaebaniGraph_adj]
    have hrs : (r₁, s₁) = (r₂, s₂) := h₁.trans h₂.symm
    have hr : r₁ = r₂ := congrArg Prod.fst hrs
    have hs : s₁ = s₂ := congrArg Prod.snd hrs
    simp [hr, hs]

@[simp, grind =]
theorem shaebaniGraphFiberIso_apply {k a ℓ : ℕ} {r : Fin k} {s : Fin a}
    (u : {u : (Fin k × Fin a) × Fin ℓ | u.1 = (r, s)}) :
    shaebaniGraphFiberIso ℓ r s u = u.1.2 :=
  rfl

@[simp, grind =]
theorem shaebaniGraphFiberIso_symm_apply {k a ℓ : ℕ} {r : Fin k} {s : Fin a} (t : Fin ℓ) :
    (shaebaniGraphFiberIso ℓ r s).symm t = ⟨((r, s), t), rfl⟩ :=
  rfl

/-- Neighborhood decomposition `N(r, s, t) = A ∪ B` in `shaebaniGraph k a ℓ` into horizontal
neighbors `({u.1.1}ᶜ ×ˢ Set.univ) ×ˢ {u.2}` and vertical neighbors `{u.1} ×ˢ {u.2}ᶜ`. -/
theorem neighborSet_shaebaniGraph_eq {k a ℓ : ℕ} (u : (Fin k × Fin a) × Fin ℓ) :
    (shaebaniGraph k a ℓ).neighborSet u =
      (({u.1.1}ᶜ ×ˢ (Set.univ : Set (Fin a))) ×ˢ {u.2}) ∪ ({u.1} ×ˢ {u.2}ᶜ) := by
  rw [neighborSet_boxProd, neighborSet_completeEquipartiteGraph, neighborSet_top]

/-- Disjointness `A ∩ B = ∅` of the horizontal and vertical neighbor sets of `u` in
`shaebaniGraph k a ℓ`. -/
theorem disjoint_horizontal_vertical_shaebaniGraph {k a ℓ : ℕ}
    (u : (Fin k × Fin a) × Fin ℓ) :
    Disjoint (({u.1.1}ᶜ ×ˢ (Set.univ : Set (Fin a))) ×ˢ {u.2}) ({u.1} ×ˢ {u.2}ᶜ) := by
  rw [Set.disjoint_left]
  intro v hA hB
  exact hA.1.1 (congrArg Prod.fst hB.1)

/-- Every vertex of `shaebaniGraph k a ℓ` has degree `(k - 1) * a + (ℓ - 1)`. -/
theorem degree_shaebaniGraph {k a ℓ : ℕ} (u : (Fin k × Fin a) × Fin ℓ) :
    (shaebaniGraph k a ℓ).degree u = (k - 1) * a + (ℓ - 1) := by
  rw [degree_boxProd, degree_completeEquipartiteGraph, complete_graph_degree, Fintype.card_fin]

/-- `shaebaniGraph k a ℓ` is regular of degree `(k - 1) * a + (ℓ - 1)`. -/
theorem isRegularOfDegree_shaebaniGraph (k a ℓ : ℕ) :
    (shaebaniGraph k a ℓ).IsRegularOfDegree ((k - 1) * a + (ℓ - 1)) :=
  fun u ↦ degree_shaebaniGraph u

/-- Under `fun x ↦ x.1.1`, every vertex `u` of `shaebaniGraph k a ℓ` has `ℓ - 1` neighbors in its
own color class `{u.1.1}`. -/
theorem neighborInterCard_fst_shaebaniGraph_eq {k a ℓ : ℕ} (u : (Fin k × Fin a) × Fin ℓ) :
    (shaebaniGraph k a ℓ).neighborInterCard u
      ((fun x : (Fin k × Fin a) × Fin ℓ ↦ x.1.1) ⁻¹' {u.1.1}) = ℓ - 1 := by
  classical
  rw [neighborInterCard_eq_card_filter]
  refine (Finset.card_bij (s := univ.erase u.2)
    (fun t _ ↦ (u.1, t)) (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ congrArg Prod.snd h) ?_).symm.trans ?_
  · simp only [mem_erase, mem_univ, and_true] at ht
    rw [mem_filter, mem_neighborFinset, shaebaniGraph_adj]
    exact ⟨Or.inr ⟨ht.symm, rfl⟩, rfl⟩
  · intro v hv
    rw [mem_filter, mem_neighborFinset, shaebaniGraph_adj, Set.mem_preimage,
      Set.mem_singleton_iff] at hv
    rcases hv with ⟨⟨_, hne⟩ | ⟨ht, h1⟩, hv1⟩
    · exact False.elim (hne hv1.symm)
    · refine ⟨v.2, mem_erase.mpr ⟨ht.symm, mem_univ _⟩, ?_⟩
      exact Prod.ext h1 rfl
  · rw [card_erase_of_mem (mem_univ u.2), card_univ, Fintype.card_fin]

/-- Under `fun x ↦ x.1.1`, every vertex `u` of `shaebaniGraph k a ℓ` has `a` neighbors in every
distinct color class `{i}` (`u.1.1 ≠ i`). -/
theorem neighborInterCard_fst_shaebaniGraph_of_ne {k a ℓ : ℕ}
    {u : (Fin k × Fin a) × Fin ℓ} {i : Fin k} (hi : u.1.1 ≠ i) :
    (shaebaniGraph k a ℓ).neighborInterCard u
      ((fun x : (Fin k × Fin a) × Fin ℓ ↦ x.1.1) ⁻¹' {i}) = a := by
  classical
  rw [neighborInterCard_eq_card_filter]
  refine (Finset.card_bij (s := (univ : Finset (Fin a)))
    (fun s _ ↦ ((i, s), u.2)) (fun s _ ↦ ?_)
    (fun s₁ _ s₂ _ h ↦ congrArg (fun p ↦ p.1.2) h) ?_).symm.trans ?_
  · rw [mem_filter, mem_neighborFinset, shaebaniGraph_adj]
    exact ⟨Or.inl ⟨rfl, hi⟩, rfl⟩
  · intro v hv
    rw [mem_filter, mem_neighborFinset, shaebaniGraph_adj, Set.mem_preimage,
      Set.mem_singleton_iff] at hv
    rcases hv with ⟨⟨ht, _⟩ | ⟨_, h1⟩, hv1⟩
    · refine ⟨v.1.2, mem_univ _, ?_⟩
      exact Prod.ext (Prod.ext hv1.symm rfl) ht
    · exact False.elim (hi ((congrArg Prod.fst h1).trans hv1))
  · rw [card_univ, Fintype.card_fin]

/-- For `0 < k`, `0 < a`, and `0 < ℓ`, the clique number of `shaebaniGraph k a ℓ` equals
`max k ℓ`. -/
theorem cliqueNum_shaebaniGraph {k a ℓ : ℕ} (hk : 0 < k) (ha : 0 < a) (hℓ : 0 < ℓ) :
    (shaebaniGraph k a ℓ).cliqueNum = max k ℓ := by
  have : Nonempty (Fin k × Fin a) := ⟨(⟨0, hk⟩, ⟨0, ha⟩)⟩
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  rw [cliqueNum_boxProd, cliqueNum_completeEquipartiteGraph_of_pos k ha, cliqueNum_top,
    Nat.card_fin]

/-- When `0 < k`, `0 < a`, and `k < ℓ`, the clique number of `shaebaniGraph k a ℓ` equals `ℓ`. -/
theorem cliqueNum_shaebaniGraph_of_lt {k a ℓ : ℕ} (hk : 0 < k) (ha : 0 < a) (hkℓ : k < ℓ) :
    (shaebaniGraph k a ℓ).cliqueNum = ℓ := by
  rw [cliqueNum_shaebaniGraph hk ha (hk.trans hkℓ), max_eq_right hkℓ.le]

end ShaebaniGraphSection

end Papers.arxiv_2512_11153
