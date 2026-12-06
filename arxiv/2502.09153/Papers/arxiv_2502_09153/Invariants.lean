module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Anil, Manoj Changat, Tanja Dravec,
   Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, Rishi Ranjan Singh, "On
   the stress transit function", arXiv:2502.09153, https://arxiv.org/abs/2502.09153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09153.Basic
public import Papers.arxiv_2502_09153.Intervals
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Stress Number, Stress Hull Number, Extremal Families, and Order-Attaining Graphs

Formalizes the first part of Section 3 of Arun Anil, Manoj Changat, Tanja Dravec, Jeny Jacob,
Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, and Rishi Ranjan Singh,
*On the stress transit function* (`arXiv:2502.09153`), under standard Lean axioms:

1. **Isomorphism invariance of stress invariants**:
   `Iso.isStressTrivial_iff`, `Iso.isStressSet_image_iff`, `Iso.isStressHullSet_image_iff`,
   `Iso.stressNumber_eq`, and `Iso.stressHullNumber_eq`.
2. **Arbitrary gaps between `|Ext_s|`, `sh`, and `sn` (`graphGnk`, Figure `\ref{e:tn3}`)**:
   constructs `graphGnk n k` and proves `stressExtremeSet_graphGnk` (`|Ext_s(G_{n,k})| = 0`),
   `stressHullNumber_graphGnk` (`sh(G_{n,k}) = k * n`), and `stressNumber_graphGnk`
   (`sn(G_{n,k}) = k * n + n`) for `2 ≤ n` and `3 ≤ k`.
3. **Graphs with stress number or stress hull number `2` (Propositions 16 & 17)**:
   `stressNumber_pathGraph`, `stressHullNumber_pathGraph`, `stressHullNumber_eq_two_iff`, and
   `stressNumber_eq_two_iff`, characterizing connected finite simple graphs with `sh(G) = 2` or
   `sn(G) = 2` as nontrivial paths `pathGraph n` (`2 ≤ n`).
4. **Graphs with stress number equal to order (Theorem 18 & Corollary 19)**:
   `stressNumber_eq_card_tfae`, `stressNumber_eq_card_iff`, and
   `stressHullNumber_eq_card_of_isStressTrivial`, showing equivalence of `sn(G) = |V(G)|`,
   `Ext_s(G) = V(G)`, and `IsStressTrivial G`.

## Source correspondence

- `main.tex`, Section 3 (lines 306–405): graph family `G_{n,k}`
  (line 314, Figure `\ref{e:tn3}`), Proposition 16 (`\label{thm:st=2}`), Proposition 17
  (`\label{sh=2}`), Theorem 18 (`\label{thm:st=n}`), and Corollary 19 (`\label{sn=n}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09153

open SimpleGraph

/-! ### 0. Isomorphism Invariance of Stress Invariants -/

section IsoInvariance

variable {V W : Type*}

/-- Graph isomorphisms preserve `s`-triviality. -/
theorem Iso.isStressTrivial_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsStressTrivial G ↔ IsStressTrivial H := by
  constructor
  · intro hG u v y hy
    rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, ← Iso.stressInterval_image e] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rcases hG (e.symm u) (e.symm v) hx with rfl | rfl <;> simp
  · intro hH u v x hx
    have hx' : e x ∈ stressInterval H (e u) (e v) :=
      Iso.stressInterval_image e u v ▸ Set.mem_image_of_mem e hx
    rcases hH (e u) (e v) hx' with h1 | h2
    · exact Or.inl (e.injective h1)
    · exact Or.inr (e.injective h2)

/-- Graph isomorphisms preserve stress sets. -/
theorem Iso.isStressSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (U : Set V) : IsStressSet H (e '' U) ↔ IsStressSet G U := by
  simp only [isStressSet_iff, Set.mem_image]
  constructor
  · intro hH x
    obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hx⟩ := hH (e x)
    rw [← Iso.stressInterval_image e] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨u, hu, v, hv, e.injective hzx ▸ hz⟩
  · intro hG y
    obtain ⟨u, hu, v, hv, hy⟩ := hG (e.symm y)
    refine ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, ?_⟩
    rw [← Iso.stressInterval_image e]
    exact ⟨e.symm y, hy, e.apply_symm_apply y⟩

/-- Graph isomorphisms preserve stress hull sets. -/
theorem Iso.isStressHullSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (U : Set V) : IsStressHullSet H (e '' U) ↔ IsStressHullSet G U := by
  simp only [isStressHullSet_iff]
  constructor
  · intro hH
    apply Set.eq_univ_of_forall
    intro x
    have hmem : e x ∈ stressHull H (e '' U) := hH ▸ Set.mem_univ (e x)
    have hsub := stressHull_minimal (G := H) (U := e '' U) (C := e '' stressHull G U)
      (Set.image_mono (subset_stressHull G U))
      ((Iso.isStressConvex_image_iff e (stressHull G U)).mpr (isStressConvex_stressHull G U))
    obtain ⟨z, hz, hzx⟩ := hsub hmem
    exact e.injective hzx ▸ hz
  · intro hG
    apply Set.eq_univ_of_forall
    intro y
    have hmem : e.symm y ∈ stressHull G U := hG ▸ Set.mem_univ (e.symm y)
    have hsub := stressHull_minimal (G := G) (U := U)
      (C := e.symm '' stressHull H (e '' U))
      (fun u hu ↦ ⟨e u, subset_stressHull H (e '' U) ⟨u, hu, rfl⟩, e.symm_apply_apply u⟩)
      ((Iso.isStressConvex_image_iff e.symm (stressHull H (e '' U))).mpr
        (isStressConvex_stressHull H (e '' U)))
    obtain ⟨z, hz, hzy⟩ := hsub hmem
    have hyz : z = y := by simpa using congrArg e hzy
    exact hyz ▸ hz

/-- Graph isomorphisms preserve the stress number `sn(G)`. -/
theorem Iso.stressNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : stressNumber G = stressNumber H := by
  classical
  apply le_antisymm
  · obtain ⟨U, hU, hcard⟩ := exists_isStressSet_card_eq_stressNumber H
    rw [← hcard]
    let U' : Finset V := U.image e.symm
    have hU' : IsStressSet G (U' : Set V) := by
      have himg : (e '' (U' : Set V)) = (U : Set W) := by
        ext y; simp only [U', Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hy⟩ ↦ by simpa [← hy] using hw,
          fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
      exact (Iso.isStressSet_image_iff e (U' : Set V)).mp (himg ▸ hU)
    exact (stressNumber_le_card_of_isStressSet hU').trans Finset.card_image_le
  · obtain ⟨U, hU, hcard⟩ := exists_isStressSet_card_eq_stressNumber G
    rw [← hcard]
    let U' : Finset W := U.image e
    have hU' : IsStressSet H (U' : Set W) := by
      have himg : (e '' (U : Set V)) = (U' : Set W) := by ext y; simp [U']
      exact himg ▸ (Iso.isStressSet_image_iff e (U : Set V)).mpr hU
    exact (stressNumber_le_card_of_isStressSet hU').trans Finset.card_image_le

/-- Graph isomorphisms preserve the stress hull number `sh(G)`. -/
theorem Iso.stressHullNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : stressHullNumber G = stressHullNumber H := by
  classical
  apply le_antisymm
  · obtain ⟨U, hU, hcard⟩ := exists_isStressHullSet_card_eq_stressHullNumber H
    rw [← hcard]
    let U' : Finset V := U.image e.symm
    have hU' : IsStressHullSet G (U' : Set V) := by
      have himg : (e '' (U' : Set V)) = (U : Set W) := by
        ext y; simp only [U', Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, hy⟩ ↦ by simpa [← hy] using hw,
          fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
      exact (Iso.isStressHullSet_image_iff e (U' : Set V)).mp (himg ▸ hU)
    exact (stressHullNumber_le_card_of_isStressHullSet hU').trans Finset.card_image_le
  · obtain ⟨U, hU, hcard⟩ := exists_isStressHullSet_card_eq_stressHullNumber G
    rw [← hcard]
    let U' : Finset W := U.image e
    have hU' : IsStressHullSet H (U' : Set W) := by
      have himg : (e '' (U : Set V)) = (U' : Set W) := by ext y; simp [U']
      exact himg ▸ (Iso.isStressHullSet_image_iff e (U : Set V)).mpr hU
    exact (stressHullNumber_le_card_of_isStressHullSet hU').trans Finset.card_image_le

end IsoInvariance

/-! ### 1. Graph Family `G_{n,k}` with Arbitrary Gaps `|Ext_s| < sh < sn` -/

section FamilyGnk

/-- Vertex type of `graphGnk n k`: central vertex `center`, subdivided-star midpoints `mid i`,
outer leaves `leaf i`, and length-3 path interior vertices `pathA i j` and `pathB i j`. -/
inductive GraphGnkVert (n k : ℕ) : Type
  | center
  | mid (i : Fin n)
  | leaf (i : Fin n)
  | pathA (i : Fin n) (j : Fin k)
  | pathB (i : Fin n) (j : Fin k)
  deriving DecidableEq

private def graphGnkVertEquiv (n k : ℕ) :
    GraphGnkVert n k ≃ Unit ⊕ Fin n ⊕ Fin n ⊕ (Fin n × Fin k) ⊕ (Fin n × Fin k) where
  toFun
    | .center => .inl ()
    | .mid i => .inr (.inl i)
    | .leaf i => .inr (.inr (.inl i))
    | .pathA i j => .inr (.inr (.inr (.inl (i, j))))
    | .pathB i j => .inr (.inr (.inr (.inr (i, j))))
  invFun
    | .inl () => .center
    | .inr (.inl i) => .mid i
    | .inr (.inr (.inl i)) => .leaf i
    | .inr (.inr (.inr (.inl (i, j)))) => .pathA i j
    | .inr (.inr (.inr (.inr (i, j)))) => .pathB i j
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨⟩ | i | i | ⟨i, j⟩ | ⟨i, j⟩ <;> rfl

/-- Adjacency predicate for `graphGnk n k`. -/
def GraphGnkAdj (n k : ℕ) : GraphGnkVert n k → GraphGnkVert n k → Prop
  | .center, .mid _ => True
  | .mid _, .center => True
  | .mid i, .leaf i' => i = i'
  | .leaf i, .mid i' => i = i'
  | .center, .pathA _ _ => True
  | .pathA _ _, .center => True
  | .pathA i j, .pathB i' j' => i = i' ∧ j = j'
  | .pathB i j, .pathA i' j' => i = i' ∧ j = j'
  | .pathB i _, .leaf i' => i = i'
  | .leaf i, .pathB i' _ => i = i'
  | _, _ => False

/-- The graph `G_{n,k}` formed from a subdivided star on `n` leaves (`v ~ m_i ~ l_i`) together
with `k` internally disjoint paths `v ~ a_{i,j} ~ b_{i,j} ~ l_i` of length `3` joining `v` and
`l_i` for each `i : Fin n`. -/
def graphGnk (n k : ℕ) : SimpleGraph (GraphGnkVert n k) where
  Adj := GraphGnkAdj n k
  symm := ⟨fun u w ↦ by cases u <;> cases w <;> simp [GraphGnkAdj, eq_comm]⟩
  loopless := ⟨fun u ↦ by cases u <;> simp [GraphGnkAdj]⟩

/-- Definitional expansion of `graphGnk`. -/
lemma graphGnk_def (n k : ℕ) :
    graphGnk n k =
      { Adj := GraphGnkAdj n k
        symm := (graphGnk n k).symm
        loopless := (graphGnk n k).loopless } := rfl

/-- Adjacency characterization of `graphGnk`. -/
@[simp, grind =]
lemma graphGnk_adj {n k : ℕ} {u w : GraphGnkVert n k} :
    (graphGnk n k).Adj u w ↔ GraphGnkAdj n k u w := Iff.rfl

private lemma walk_induce_length {V : Type*} {G : SimpleGraph V} (s : Set V) :
    ∀ {u v : V} (q : G.Walk u v) (hq : ∀ z ∈ q.support, z ∈ s),
      (q.induce s hq).length = q.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ w, hq => by simp [Walk.induce, walk_induce_length s w]

private lemma walk_induce_compl_length_ge_three {V : Type*} {G : SimpleGraph V} {z x y : V}
    (hx : x ≠ z) (hy : y ≠ z) (hxy : x ≠ y) (hnadj : ¬G.Adj x y)
    (hcommon : ∀ a : V, a ≠ z → G.Adj x a → ¬G.Adj a y) :
    ¬(G.induce ({z}ᶜ : Set V)).edist ⟨x, hx⟩ ⟨y, hy⟩ ≤ 2 := by
  intro hed
  have hreach : (G.induce ({z}ᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
    edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) hed)
  obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
  have hdist_le : (G.induce ({z}ᶜ : Set V)).dist ⟨x, hx⟩ ⟨y, hy⟩ ≤ 2 := by
    simpa [SimpleGraph.dist] using ENat.toNat_le_toNat hed (by simp)
  have hw_len : w.length ≤ 2 := hw.le.trans hdist_le
  cases w with
  | nil => exact hxy rfl
  | @cons _ a _ hxa w₁ =>
    cases w₁ with
    | nil => exact hnadj hxa
    | @cons _ b _ hay w₂ =>
      cases w₂ with
      | nil => exact hcommon a.1 a.2 hxa hay
      | cons _ _ => simp at hw_len

private lemma isStressExtreme_imp_edist_le_two {V : Type*} {G : SimpleGraph V} {v : V}
    (hv : IsStressExtreme G v) (x : V) (hx : G.Adj v x) (y : V) (hy : G.Adj v y) :
    (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 := by
  by_contra hgt
  have hv_mem : v ∈ stressInterval G x y := by
    let p₀ : G.Walk x y := Walk.cons hx.symm (Walk.cons hy Walk.nil)
    refine ⟨⟨p₀⟩, fun q hq ↦ ?_⟩
    by_contra hvq
    have hsub : ∀ z ∈ q.support, z ∈ ({v}ᶜ : Set V) := fun z hz hzv ↦ hvq (hzv ▸ hz)
    let q' : (G.induce ({v}ᶜ : Set V)).Walk ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ :=
      q.induce ({v}ᶜ : Set V) hsub
    have hq'_len : q'.length ≤ 2 := by
      have hq_le : q.length ≤ p₀.length := hq.le.trans (dist_le p₀)
      have hlen_eq : q'.length = q.length := walk_induce_length ({v}ᶜ : Set V) q hsub
      simpa [p₀, hlen_eq] using hq_le
    have hed : (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 := by
      calc (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ q'.length := edist_le q'
        _ ≤ 2 := by exact_mod_cast hq'_len
    exact hgt hed
  exact isStressExtreme_iff.mp hv hx.ne' hy.ne' hv_mem rfl

private lemma not_isStressExtreme_of_exists_edist_gt_two {V : Type*} {G : SimpleGraph V} {v : V}
    (hex : ∃ (x : V) (hx : G.Adj v x) (y : V) (hy : G.Adj v y),
      ¬(G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2) :
    ¬IsStressExtreme G v := by
  intro hv
  obtain ⟨x, hx, y, hy, hgt⟩ := hex
  exact hgt (isStressExtreme_imp_edist_le_two hv x hx y hy)

/-- For `2 ≤ n` and `3 ≤ k`, no vertex of `graphGnk n k` is `s`-extreme:
`Ext_s(G_{n,k}) = ∅`. -/
theorem stressExtremeSet_graphGnk {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    stressExtremeSet (graphGnk n k) = ∅ := by
  ext u
  simp only [mem_stressExtremeSet, Set.mem_empty_iff_false, iff_false]
  apply not_isStressExtreme_of_exists_edist_gt_two
  cases u with
  | center =>
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    refine ⟨.mid i₀, trivial, .mid i₁, trivial, ?_⟩
    refine walk_induce_compl_length_ge_three (by simp) (by simp) (by simp [hi01])
      (by simp [GraphGnkAdj]) ?_
    intro a ha hxa hay
    cases a with
    | center => exact absurd rfl ha
    | leaf i' =>
      simp only [graphGnk_adj, GraphGnkAdj] at hxa hay
      exact hi01 (hxa.trans hay)
    | mid _ | pathA _ _ | pathB _ _ => simp [GraphGnkAdj] at hxa
  | mid i =>
    refine ⟨.center, trivial, .leaf i, rfl, ?_⟩
    refine walk_induce_compl_length_ge_three (by simp) (by simp) (by simp)
      (by simp [GraphGnkAdj]) ?_
    intro a ha hxa hay
    cases a with
    | mid i' =>
      simp only [graphGnk_adj, GraphGnkAdj] at hay
      subst hay
      exact absurd rfl ha
    | pathB _ _ => simp [GraphGnkAdj] at hxa
    | center | leaf _ | pathA _ _ => simp [GraphGnkAdj] at hay
  | leaf i =>
    let j₀ : Fin k := ⟨0, by omega⟩
    let j₁ : Fin k := ⟨1, by omega⟩
    have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
    refine ⟨.pathB i j₀, rfl, .pathB i j₁, rfl, ?_⟩
    refine walk_induce_compl_length_ge_three (by simp) (by simp) (by simp [hj01])
      (by simp [GraphGnkAdj]) ?_
    intro a ha hxa hay
    cases a with
    | leaf i' =>
      simp only [graphGnk_adj, GraphGnkAdj] at hxa
      subst hxa
      exact absurd rfl ha
    | pathA i' j' =>
      simp only [graphGnk_adj, GraphGnkAdj] at hxa hay
      exact hj01 (hxa.2.trans hay.2)
    | center | mid _ | pathB _ _ => simp [GraphGnkAdj] at hxa
  | pathA i j =>
    refine ⟨.center, trivial, .pathB i j, ⟨rfl, rfl⟩, ?_⟩
    refine walk_induce_compl_length_ge_three (by simp) (by simp) (by simp)
      (by simp [GraphGnkAdj]) ?_
    intro a ha hxa hay
    cases a with
    | pathA i' j' =>
      simp only [graphGnk_adj, GraphGnkAdj] at hay
      rcases hay with ⟨rfl, rfl⟩
      exact absurd rfl ha
    | leaf _ => simp [GraphGnkAdj] at hxa
    | center | mid _ | pathB _ _ => simp [GraphGnkAdj] at hay
  | pathB i j =>
    refine ⟨.pathA i j, ⟨rfl, rfl⟩, .leaf i, rfl, ?_⟩
    refine walk_induce_compl_length_ge_three (by simp) (by simp) (by simp)
      (by simp [GraphGnkAdj]) ?_
    intro a ha hxa hay
    cases a with
    | center => simp [GraphGnkAdj] at hay
    | pathB i' j' =>
      simp only [graphGnk_adj, GraphGnkAdj] at hxa
      rcases hxa with ⟨rfl, rfl⟩
      exact absurd rfl ha
    | mid _ | leaf _ | pathA _ _ => simp [GraphGnkAdj] at hxa

/-- Corollary of `stressExtremeSet_graphGnk`: `|Ext_s(G_{n,k})| = 0` for `2 ≤ n` and `3 ≤ k`. -/
theorem ncard_stressExtremeSet_graphGnk {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    (stressExtremeSet (graphGnk n k)).ncard = 0 := by
  rw [stressExtremeSet_graphGnk hn hk, Set.ncard_empty]

private def gnkCompIdx {n k : ℕ} : GraphGnkVert n k → Option (Fin n)
  | .center => none
  | .mid i => some i
  | .leaf i => some i
  | .pathA i _ => some i
  | .pathB i _ => some i

private lemma gnk_center_mem_walk_of_compIdx_ne {n k : ℕ} {u w : GraphGnkVert n k}
    (p : (graphGnk n k).Walk u w) (hu : gnkCompIdx u ≠ none) (hw : gnkCompIdx w ≠ none)
    (hne : gnkCompIdx u ≠ gnkCompIdx w) : GraphGnkVert.center ∈ p.support := by
  induction p with
  | nil => exact absurd rfl hne
  | @cons a b c hadj q ih =>
    by_cases hb : b = .center
    · subst hb; simp
    · have hidx_ab : gnkCompIdx a = gnkCompIdx b := by
        cases a <;> cases b <;> simp_all [GraphGnkAdj, gnkCompIdx]
      rw [Walk.support_cons, List.mem_cons]
      refine Or.inr (ih (hidx_ab ▸ hu) hw (hidx_ab ▸ hne))

private lemma gnk_dist_center_leaf {n k : ℕ} (i : Fin n) :
    (graphGnk n k).dist .center (.leaf i) = 2 := by
  have he1 : (graphGnk n k).Adj .center (.mid i) := trivial
  have he2 : (graphGnk n k).Adj (.mid i) (.leaf i) := rfl
  let p : (graphGnk n k).Walk .center (.leaf i) :=
    Walk.cons he1 (Walk.cons he2 Walk.nil)
  apply le_antisymm
  · have hle : (graphGnk n k).dist .center (.leaf i) ≤ p.length := dist_le p
    simpa [p] using hle
  · have hne0 : (graphGnk n k).dist .center (.leaf i) ≠ 0 := fun h ↦ by
      have : (GraphGnkVert.center : GraphGnkVert n k) = .leaf i :=
        (Reachable.dist_eq_zero_iff ⟨p⟩).mp h
      simp at this
    have hne1 : (graphGnk n k).dist .center (.leaf i) ≠ 1 := fun h ↦ by
      have hadj := (graphGnk n k).dist_eq_one_iff_adj.mp h
      simp [GraphGnkAdj] at hadj
    omega

private lemma gnk_center_mem_stressInterval_leaf {n k : ℕ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) :
    GraphGnkVert.center ∈ stressInterval (graphGnk n k) (.leaf i₁) (.leaf i₂) := by
  have he1 : (graphGnk n k).Adj (.leaf i₁) (.mid i₁) := rfl
  have he2 : (graphGnk n k).Adj (.mid i₁) .center := trivial
  have he3 : (graphGnk n k).Adj .center (.mid i₂) := trivial
  have he4 : (graphGnk n k).Adj (.mid i₂) (.leaf i₂) := rfl
  let p₀ : (graphGnk n k).Walk (.leaf i₁) (.leaf i₂) :=
    (Walk.cons he1 (Walk.cons he2 Walk.nil)).append (Walk.cons he3 (Walk.cons he4 Walk.nil))
  refine ⟨⟨p₀⟩, fun p _ ↦ ?_⟩
  exact gnk_center_mem_walk_of_compIdx_ne p (by simp [gnkCompIdx]) (by simp [gnkCompIdx])
    (by simp [gnkCompIdx, hi])

private lemma gnk_mid_mem_stressInterval_center_leaf {n k : ℕ} (i : Fin n) :
    GraphGnkVert.mid i ∈ stressInterval (graphGnk n k) .center (.leaf i) := by
  have he1 : (graphGnk n k).Adj .center (.mid i) := trivial
  have he2 : (graphGnk n k).Adj (.mid i) (.leaf i) := rfl
  let p₀ : (graphGnk n k).Walk .center (.leaf i) :=
    Walk.cons he1 (Walk.cons he2 Walk.nil)
  refine ⟨⟨p₀⟩, fun p hp ↦ ?_⟩
  have hlen : p.length = 2 := hp.trans (gnk_dist_center_leaf i)
  cases p with
  | @cons _ x _ hcx p₁ =>
    cases p₁ with
    | nil => simp at hlen
    | @cons _ y _ hxl p₂ =>
      cases p₂ with
      | cons _ _ => simp at hlen
      | nil =>
        cases x with
        | mid i' =>
          simp only [graphGnk_adj, GraphGnkAdj] at hxl
          subst hxl
          simp
        | center | leaf _ | pathA _ _ | pathB _ _ => simp [GraphGnkAdj] at hcx hxl

private lemma gnk_dist_eq_two_of_walk_two {n k : ℕ} {u w : GraphGnkVert n k}
    (p₀ : (graphGnk n k).Walk u w) (hlen : p₀.length = 2) (hne : u ≠ w)
    (hnadj : ¬(graphGnk n k).Adj u w) : (graphGnk n k).dist u w = 2 := by
  apply le_antisymm
  · exact hlen ▸ dist_le p₀
  · have hne0 : (graphGnk n k).dist u w ≠ 0 := fun h ↦
      hne ((Reachable.dist_eq_zero_iff ⟨p₀⟩).mp h)
    have hne1 : (graphGnk n k).dist u w ≠ 1 := fun h ↦
      hnadj ((graphGnk n k).dist_eq_one_iff_adj.mp h)
    omega

private lemma gnk_mem_stressInterval_of_dist_two {n k : ℕ} {u x w : GraphGnkVert n k}
    (hux : (graphGnk n k).Adj u x) (hxw : (graphGnk n k).Adj x w)
    (hne : u ≠ w) (hnadj : ¬(graphGnk n k).Adj u w)
    (huniq : ∀ y : GraphGnkVert n k, (graphGnk n k).Adj u y → (graphGnk n k).Adj y w → y = x) :
    x ∈ stressInterval (graphGnk n k) u w := by
  let p₀ : (graphGnk n k).Walk u w := Walk.cons hux (Walk.cons hxw Walk.nil)
  have hdist : (graphGnk n k).dist u w = 2 :=
    gnk_dist_eq_two_of_walk_two p₀ rfl hne hnadj
  refine ⟨⟨p₀⟩, fun p hp ↦ ?_⟩
  have hlen : p.length = 2 := hp.trans hdist
  cases p with
  | nil => simp at hlen
  | @cons _ y _ huy p₁ =>
    cases p₁ with
    | nil => simp at hlen
    | @cons _ z _ hyw p₂ =>
      cases p₂ with
      | cons _ _ => simp at hlen
      | nil => simp [huniq y huy hyw]

private lemma gnk_leaf_mem_stressInterval_b {n k : ℕ} (i : Fin n) {j₁ j₂ : Fin k}
    (hj : j₁ ≠ j₂) :
    GraphGnkVert.leaf i ∈ stressInterval (graphGnk n k) (.pathB i j₁) (.pathB i j₂) := by
  refine gnk_mem_stressInterval_of_dist_two rfl rfl (by simp [hj]) (by simp [GraphGnkAdj])
    fun y huy hyw ↦ ?_
  cases y with
  | leaf i' => simp only [graphGnk_adj, GraphGnkAdj] at huy; subst huy; rfl
  | pathA i' j' =>
    simp only [graphGnk_adj, GraphGnkAdj] at huy hyw
    exact absurd (huy.2.trans hyw.2) hj
  | center | mid _ | pathB _ _ => simp [GraphGnkAdj] at huy hyw

private lemma gnk_a_mem_stressInterval_center_b {n k : ℕ} (i : Fin n) (j : Fin k) :
    GraphGnkVert.pathA i j ∈ stressInterval (graphGnk n k) .center (.pathB i j) := by
  refine gnk_mem_stressInterval_of_dist_two trivial ⟨rfl, rfl⟩ (by simp) (by simp [GraphGnkAdj])
    fun y huy hyw ↦ ?_
  cases y with
  | pathA i' j' =>
    simp only [graphGnk_adj, GraphGnkAdj] at hyw; rcases hyw with ⟨rfl, rfl⟩; rfl
  | center | mid _ | leaf _ | pathB _ _ => simp [GraphGnkAdj] at huy hyw

private lemma gnk_b_mem_stressInterval_a_leaf {n k : ℕ} (i : Fin n) (j : Fin k) :
    GraphGnkVert.pathB i j ∈ stressInterval (graphGnk n k) (.pathA i j) (.leaf i) := by
  refine gnk_mem_stressInterval_of_dist_two ⟨rfl, rfl⟩ rfl (by simp) (by simp [GraphGnkAdj])
    fun y huy hyw ↦ ?_
  cases y with
  | pathB i' j' =>
    simp only [graphGnk_adj, GraphGnkAdj] at huy; rcases huy with ⟨rfl, rfl⟩; rfl
  | center | mid _ | leaf _ | pathA _ _ => simp [GraphGnkAdj] at huy hyw

private lemma isStressConvex_compl_gnkPair {n k : ℕ} (i : Fin n) (j : Fin k) :
    IsStressConvex (graphGnk n k)
      ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j}ᶜ : Set (GraphGnkVert n k)) := by
  intro u w hu hw z hz
  obtain ⟨_, hz_all⟩ := mem_stressInterval.mp hz
  by_contra hzin
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu hw hzin
  have hz_pair :
      z ∈ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  obtain ⟨p, hp⟩ := (mem_stressInterval.mp hz).1.exists_walk_length_eq_dist
  have hz_mem : z ∈ p.support := hz_all p hp
  let gate : Set (GraphGnkVert n k) := {.center, .leaf i}
  have hgate_dist : ∀ c₁ ∈ gate, ∀ c₂ ∈ gate, (graphGnk n k).dist c₁ c₂ ≤ 2 := by
    intro c₁ hc₁ c₂ hc₂
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · simp
    · exact le_of_eq (gnk_dist_center_leaf i)
    · rw [SimpleGraph.dist_comm]; exact le_of_eq (gnk_dist_center_leaf i)
    · simp
  have hex_entry : ∀ {x y : GraphGnkVert n k} (q : (graphGnk n k).Walk x y),
      x ∉ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k)) →
      (∃ z' ∈ q.support,
        z' ∈ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k))) →
      ∃ (c v : GraphGnkVert n k) (q₁ : (graphGnk n k).Walk x c),
        c ∈ gate ∧ ((c = .center ∧ v = .pathA i j) ∨ (c = .leaf i ∧ v = .pathB i j)) ∧
        q₁.length + (if y = v then 1 else 2) ≤ q.length := by
    intro x y q
    induction q with
    | nil =>
      rintro hx ⟨z', hz', hzin'⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz'
      exact False.elim (hx (hz' ▸ hzin'))
    | @cons a b c hadj q' ih =>
      intro ha hex
      by_cases hb : b ∈ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k))
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
        rcases hb with rfl | rfl
        · have ha_eq : a = .center := by
            cases a with
            | center => rfl
            | mid _ | leaf _ | pathA _ _ => simp [GraphGnkAdj] at hadj
            | pathB i' j' =>
              simp only [graphGnk_adj, GraphGnkAdj] at hadj
              rcases hadj with ⟨rfl, rfl⟩
              exact False.elim (ha (Or.inr rfl))
          subst ha_eq
          refine ⟨.center, .pathA i j, Walk.nil, Or.inl rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
          split_ifs with hcy
          · simp
          · cases q' with
            | nil => exact absurd rfl hcy
            | cons _ _ => simp
        · have ha_eq : a = .leaf i := by
            cases a with
            | leaf i' =>
              simp only [graphGnk_adj, GraphGnkAdj] at hadj
              subst hadj
              rfl
            | center | mid _ | pathB _ _ => simp [GraphGnkAdj] at hadj
            | pathA i' j' =>
              simp only [graphGnk_adj, GraphGnkAdj] at hadj
              rcases hadj with ⟨rfl, rfl⟩
              exact False.elim (ha (Or.inl rfl))
          subst ha_eq
          refine ⟨.leaf i, .pathB i j, Walk.nil, Or.inr rfl, Or.inr ⟨rfl, rfl⟩, ?_⟩
          split_ifs with hcy
          · simp
          · cases q' with
            | nil => exact absurd rfl hcy
            | cons _ _ => simp
      · have hex' : ∃ z' ∈ q'.support,
            z' ∈ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k)) := by
          obtain ⟨z', hz', hzin'⟩ := hex
          rw [Walk.support_cons, List.mem_cons] at hz'
          rcases hz' with rfl | hz'
          · exact absurd hzin' ha
          · exact ⟨z', hz', hzin'⟩
        obtain ⟨g, v, q₁, hg, hgv, hle⟩ := ih hb hex'
        refine ⟨g, v, Walk.cons hadj q₁, hg, hgv, ?_⟩
        simp only [Walk.length_cons]
        omega
  have hex_exit : ∀ {x y : GraphGnkVert n k} (q : (graphGnk n k).Walk x y),
      y ∉ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k)) →
      (∃ z' ∈ q.support,
        z' ∈ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k))) →
      ∃ (c v : GraphGnkVert n k) (q₂ : (graphGnk n k).Walk c y),
        c ∈ gate ∧ ((c = .center ∧ v = .pathA i j) ∨ (c = .leaf i ∧ v = .pathB i j)) ∧
        q₂.length + (if x = v then 1 else 2) ≤ q.length := by
    intro x y q hy hex
    induction q using Walk.concatRec with
    | Hnil =>
      obtain ⟨z', hz', hzin'⟩ := hex
      simp only [Walk.support_nil, List.mem_singleton] at hz'
      exact False.elim (hy (hz' ▸ hzin'))
    | @Hconcat a b c q' hadj ih =>
      by_cases hb : b ∈ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k))
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
        rcases hb with rfl | rfl
        · have hc_eq : c = .center := by
            cases c with
            | center => rfl
            | mid _ | leaf _ | pathA _ _ => simp [GraphGnkAdj] at hadj
            | pathB i' j' =>
              simp only [graphGnk_adj, GraphGnkAdj] at hadj
              rcases hadj with ⟨rfl, rfl⟩
              exact False.elim (hy (Or.inr rfl))
          subst hc_eq
          refine ⟨.center, .pathA i j, Walk.nil, Or.inl rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
          split_ifs with hxv
          · simp
          · cases q' with
            | nil => exact absurd rfl hxv
            | cons _ _ => simp
        · have hc_eq : c = .leaf i := by
            cases c with
            | leaf i' =>
              simp only [graphGnk_adj, GraphGnkAdj] at hadj
              subst hadj
              rfl
            | center | mid _ | pathB _ _ => simp [GraphGnkAdj] at hadj
            | pathA i' j' =>
              simp only [graphGnk_adj, GraphGnkAdj] at hadj
              rcases hadj with ⟨rfl, rfl⟩
              exact False.elim (hy (Or.inl rfl))
          subst hc_eq
          refine ⟨.leaf i, .pathB i j, Walk.nil, Or.inr rfl, Or.inr ⟨rfl, rfl⟩, ?_⟩
          split_ifs with hxv
          · simp
          · cases q' with
            | nil => exact absurd rfl hxv
            | cons _ _ => simp
      · have hex' : ∃ z' ∈ q'.support,
            z' ∈ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k)) := by
          obtain ⟨z', hz', hzin'⟩ := hex
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz'
          rcases hz' with hz' | rfl
          · exact ⟨z', hz', hzin'⟩
          · exact absurd hzin' hy
        obtain ⟨g, v, q₂, hg, hgv, hle⟩ := ih hb hex'
        refine ⟨g, v, q₂.concat hadj, hg, hgv, ?_⟩
        simp only [Walk.length_concat]
        omega
  have hu' : u ∉ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k)) := by
    simp [hu]
  have hw' : w ∉ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k)) := by
    simp [hw]
  obtain ⟨p₁, p₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp hz_mem
  have hplen_split : p.length = p₁.length + p₂.length := by rw [hp_eq, Walk.length_append]
  have hex₁ : ∃ z' ∈ p₁.support,
      z' ∈ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k)) :=
    ⟨z, Walk.end_mem_support p₁, hz_pair⟩
  have hex₂ : ∃ z' ∈ p₂.support,
      z' ∈ ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j} : Set (GraphGnkVert n k)) :=
    ⟨z, Walk.start_mem_support p₂, hz_pair⟩
  obtain ⟨c₁, v₁, q₁, hc₁, hcv₁, hle₁⟩ := hex_entry p₁ hu' hex₁
  obtain ⟨c₂, v₂, q₂, hc₂, hcv₂, hle₂⟩ := hex_exit p₂ hw' hex₂
  have hreach_c : (graphGnk n k).Reachable c₁ c₂ := ⟨q₁.reverse.append (p.append q₂.reverse)⟩
  obtain ⟨r_mid, hr_mid⟩ := hreach_c.exists_walk_length_eq_dist
  have hp_len : p.length = (graphGnk n k).dist u w := hp
  have h1 : p.length ≤ q₁.length + r_mid.length + q₂.length := by
    rw [hp_len]
    calc (graphGnk n k).dist u w ≤ ((q₁.append r_mid).append q₂).length := dist_le _
      _ = q₁.length + r_mid.length + q₂.length := by simp [Walk.length_append]
  have hrmid_le : r_mid.length ≤ 2 := hr_mid ▸ hgate_dist c₁ hc₁ c₂ hc₂
  rcases hcv₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcv₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [SimpleGraph.dist_self] at hr_mid; split_ifs at hle₁ hle₂ <;> omega
  · split_ifs at hle₁ hle₂ with h1' h2'
    · exact absurd (h1'.symm.trans h2') (by simp)
    · omega
    · omega
    · omega
  · split_ifs at hle₁ hle₂ with h1' h2'
    · exact absurd (h1'.symm.trans h2') (by simp)
    · omega
    · omega
    · omega
  · rw [SimpleGraph.dist_self] at hr_mid; split_ifs at hle₁ hle₂ <;> omega

private lemma gnk_pair_inter_nonempty {n k : ℕ} {T : Finset (GraphGnkVert n k)}
    (hT : IsStressHullSet (graphGnk n k) (T : Set (GraphGnkVert n k))) (i : Fin n) (j : Fin k) :
    (T ∩ ({.pathA i j, .pathB i j} : Finset (GraphGnkVert n k))).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsub : (T : Set (GraphGnkVert n k)) ⊆
      ({GraphGnkVert.pathA i j, GraphGnkVert.pathB i j}ᶜ : Set (GraphGnkVert n k)) := by
    intro x hxT hxin
    have hx_mem : x ∈ T ∩ ({.pathA i j, .pathB i j} : Finset (GraphGnkVert n k)) := by
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hxT, by simpa using hxin⟩
    rw [hemp] at hx_mem; exact Finset.notMem_empty x hx_mem
  have hhull := stressHull_minimal hsub (isStressConvex_compl_gnkPair i j)
  rw [hT] at hhull
  exact hhull (Set.mem_univ (.pathA i j)) (Or.inl rfl)

private lemma gnk_branch_pairs_card_ge {n k : ℕ} {T : Finset (GraphGnkVert n k)}
    (hT : IsStressHullSet (graphGnk n k) (T : Set (GraphGnkVert n k))) (i : Fin n) :
    k ≤ (T ∩ Finset.univ.biUnion
      (fun j : Fin k ↦ ({.pathA i j, .pathB i j} : Finset (GraphGnkVert n k)))).card := by
  have hdisj : ∀ j₁ ∈ (Finset.univ : Finset (Fin k)),
      ∀ j₂ ∈ (Finset.univ : Finset (Fin k)), j₁ ≠ j₂ →
      Disjoint (T ∩ ({.pathA i j₁, .pathB i j₁} : Finset (GraphGnkVert n k)))
        (T ∩ ({.pathA i j₂, .pathB i j₂} : Finset (GraphGnkVert n k))) := by
    intro j₁ _ j₂ _ hj12
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1.2 with rfl | rfl <;> rcases hx2.2 with h | h <;> simp_all
  have hsub : (Finset.univ.biUnion fun j : Fin k ↦
      T ∩ ({.pathA i j, .pathB i j} : Finset (GraphGnkVert n k))) ⊆
      T ∩ Finset.univ.biUnion
        (fun j : Fin k ↦ ({.pathA i j, .pathB i j} : Finset (GraphGnkVert n k))) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨j, _, hx'⟩ := hx
    rw [Finset.mem_inter] at hx' ⊢
    exact ⟨hx'.1, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx'.2⟩⟩
  calc k = ∑ _j : Fin k, 1 := by simp
    _ ≤ ∑ j : Fin k, (T ∩ ({.pathA i j, .pathB i j} : Finset (GraphGnkVert n k))).card :=
        Finset.sum_le_sum fun j _ ↦ Finset.card_pos.mpr (gnk_pair_inter_nonempty hT i j)
    _ = (Finset.univ.biUnion fun j : Fin k ↦
          T ∩ ({.pathA i j, .pathB i j} : Finset (GraphGnkVert n k))).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ _ := Finset.card_le_card hsub

private lemma gnk_hull_card_ge {n k : ℕ} {U : Finset (GraphGnkVert n k)}
    (hU : IsStressHullSet (graphGnk n k) (U : Set (GraphGnkVert n k))) :
    k * n ≤ U.card := by
  let ab : Fin n → Finset (GraphGnkVert n k) := fun i ↦
    Finset.univ.biUnion fun j : Fin k ↦ ({.pathA i j, .pathB i j} : Finset (GraphGnkVert n k))
  have hdisj : ∀ i₁ ∈ (Finset.univ : Finset (Fin n)),
      ∀ i₂ ∈ (Finset.univ : Finset (Fin n)), i₁ ≠ i₂ →
      Disjoint (U ∩ ab i₁) (U ∩ ab i₂) := by
    intro i₁ _ i₂ _ hi12
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [ab, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1.2 with ⟨_, rfl | rfl⟩ <;> rcases hx2.2 with ⟨_, h | h⟩ <;> simp_all
  have hsub : (Finset.univ.biUnion fun i : Fin n ↦ U ∩ ab i) ⊆ U := by
    intro x hx; rw [Finset.mem_biUnion] at hx; obtain ⟨_, _, hx'⟩ := hx
    exact (Finset.mem_inter.mp hx').1
  calc k * n = n * k := Nat.mul_comm k n
    _ = ∑ _i : Fin n, k := by simp
    _ ≤ ∑ i : Fin n, (U ∩ ab i).card :=
        Finset.sum_le_sum fun i _ ↦ gnk_branch_pairs_card_ge hU i
    _ = (Finset.univ.biUnion fun i : Fin n ↦ U ∩ ab i).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card hsub

private def gnkHullWitness (n k : ℕ) : Finset (GraphGnkVert n k) :=
  Finset.univ.image fun p : Fin n × Fin k ↦
    if p.2.val < 2 then .pathB p.1 p.2 else .pathA p.1 p.2

private lemma card_gnkHullWitness (n k : ℕ) :
    (gnkHullWitness n k : Finset (GraphGnkVert n k)).card = k * n := by
  unfold gnkHullWitness
  rw [Finset.card_image_of_injective]
  · simp [Nat.mul_comm]
  · intro p₁ p₂ heq
    dsimp only at heq
    by_cases h1 : p₁.2.val < 2 <;> by_cases h2 : p₂.2.val < 2 <;>
      simp only [h1, h2, ↓reduceIte, GraphGnkVert.pathB.injEq, GraphGnkVert.pathA.injEq,
        reduceCtorEq] at heq
    · exact Prod.ext heq.1 heq.2
    · exact Prod.ext heq.1 heq.2

/-- For `2 ≤ n` and `3 ≤ k`, the stress hull number of `graphGnk n k` equals `k * n`. -/
theorem stressHullNumber_graphGnk {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    stressHullNumber (graphGnk n k) = k * n := by
  have : Finite (GraphGnkVert n k) := Finite.of_equiv _ (graphGnkVertEquiv n k).symm
  apply le_antisymm
  · refine (stressHullNumber_le_card_of_isStressHullSet (U := gnkHullWitness n k) ?_).trans
      (le_of_eq (card_gnkHullWitness n k))
    apply Set.eq_univ_of_forall
    let D : Set (GraphGnkVert n k) := (gnkHullWitness n k : Finset (GraphGnkVert n k))
    have hD_sub : D ⊆ stressHull (graphGnk n k) D := subset_stressHull (graphGnk n k) D
    have hconv : IsStressConvex (graphGnk n k) (stressHull (graphGnk n k) D) :=
      isStressConvex_stressHull (graphGnk n k) D
    have hb_lt : ∀ (i : Fin n) (j : Fin k), j.val < 2 → .pathB i j ∈ D := fun i j hj ↦
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by simp [hj]⟩)
    have ha_ge : ∀ (i : Fin n) (j : Fin k), ¬j.val < 2 → .pathA i j ∈ D := fun i j hj ↦
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by simp [hj]⟩)
    have hleaf : ∀ i : Fin n, .leaf i ∈ stressHull (graphGnk n k) D := fun i ↦
      hconv (hD_sub (hb_lt i ⟨0, by omega⟩ (by simp))) (hD_sub (hb_lt i ⟨1, by omega⟩ (by simp)))
        (gnk_leaf_mem_stressInterval_b i (by simp [Fin.ext_iff]))
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hcenter : .center ∈ stressHull (graphGnk n k) D :=
      hconv (hleaf i₀) (hleaf i₁)
        (gnk_center_mem_stressInterval_leaf (by simp [i₀, i₁, Fin.ext_iff]))
    have hmid : ∀ i : Fin n, .mid i ∈ stressHull (graphGnk n k) D := fun i ↦
      hconv hcenter (hleaf i) (gnk_mid_mem_stressInterval_center_leaf i)
    intro x
    cases x with
    | center => exact hcenter
    | mid i => exact hmid i
    | leaf i => exact hleaf i
    | pathA i j =>
      by_cases hj2 : j.val < 2
      · exact hconv hcenter (hD_sub (hb_lt i j hj2)) (gnk_a_mem_stressInterval_center_b i j)
      · exact hD_sub (ha_ge i j hj2)
    | pathB i j =>
      by_cases hj2 : j.val < 2
      · exact hD_sub (hb_lt i j hj2)
      · exact hconv (hD_sub (ha_ge i j hj2)) (hleaf i) (gnk_b_mem_stressInterval_a_leaf i j)
  · obtain ⟨U, hU, hcard⟩ := exists_isStressHullSet_card_eq_stressHullNumber (graphGnk n k)
    rw [← hcard]
    exact gnk_hull_card_ge hU

private lemma gnk_a_mem_stressInterval_b_leaf {n k : ℕ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    (j : Fin k) :
    GraphGnkVert.pathA i₁ j ∈ stressInterval (graphGnk n k) (.pathB i₁ j) (.leaf i₂) := by
  have he1 : (graphGnk n k).Adj (.pathB i₁ j) (.pathA i₁ j) := ⟨rfl, rfl⟩
  have he2 : (graphGnk n k).Adj (.pathA i₁ j) .center := trivial
  have he3 : (graphGnk n k).Adj .center (.mid i₂) := trivial
  have he4 : (graphGnk n k).Adj (.mid i₂) (.leaf i₂) := rfl
  let p₀ : (graphGnk n k).Walk (.pathB i₁ j) (.leaf i₂) :=
    (Walk.cons he1 (Walk.cons he2 Walk.nil)).append (Walk.cons he3 (Walk.cons he4 Walk.nil))
  refine ⟨⟨p₀⟩, fun p hp ↦ ?_⟩
  have hc_mem : GraphGnkVert.center ∈ p.support :=
    gnk_center_mem_walk_of_compIdx_ne p (by simp [gnkCompIdx]) (by simp [gnkCompIdx])
      (by simp [gnkCompIdx, hi])
  obtain ⟨p₁, p₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp hc_mem
  have hp' : (p₁.append p₂).IsGeodesic := hp_eq ▸ hp
  have hp₁_geo : p₁.IsGeodesic := hp'.of_append_left
  have ha_in_p₁ : GraphGnkVert.pathA i₁ j ∈ p₁.support := by
    have hmem := (mem_stressInterval.mp (gnk_a_mem_stressInterval_center_b i₁ j)).2
      p₁.reverse hp₁_geo.reverse
    simpa [Walk.support_reverse] using hmem
  rw [hp_eq, Walk.mem_support_append_iff]
  exact Or.inl ha_in_p₁

private lemma gnk_mid_mem_stressInterval_leaf_leaf {n k : ℕ} {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂) :
    GraphGnkVert.mid i₁ ∈ stressInterval (graphGnk n k) (.leaf i₁) (.leaf i₂) := by
  obtain ⟨hreach, hall⟩ := mem_stressInterval.mp (gnk_center_mem_stressInterval_leaf (k := k) hi)
  refine ⟨hreach, fun p hp ↦ ?_⟩
  obtain ⟨p₁, p₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp (hall p hp)
  have hp' : (p₁.append p₂).IsGeodesic := hp_eq ▸ hp
  have hp₁_geo : p₁.IsGeodesic := hp'.of_append_left
  have hmid_in_p₁ : GraphGnkVert.mid i₁ ∈ p₁.support := by
    have hmem := (mem_stressInterval.mp (gnk_mid_mem_stressInterval_center_leaf (k := k) i₁)).2
      p₁.reverse hp₁_geo.reverse
    simpa [Walk.support_reverse] using hmem
  rw [hp_eq, Walk.mem_support_append_iff]
  exact Or.inl hmid_in_p₁

private lemma gnk_branch_inter_nonempty {n k : ℕ} {S : Finset (GraphGnkVert n k)}
    (hS : IsStressSet (graphGnk n k) (S : Set (GraphGnkVert n k))) (i : Fin n) :
    (S ∩ ({.mid i, .leaf i} : Finset (GraphGnkVert n k))).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hmid_not : GraphGnkVert.mid i ∉ S := fun hm ↦ by
    have : GraphGnkVert.mid i ∈ S ∩ ({.mid i, .leaf i} : Finset (GraphGnkVert n k)) := by simp [hm]
    rw [hemp] at this; exact Finset.notMem_empty _ this
  have hleaf_not : GraphGnkVert.leaf i ∉ S := fun hl ↦ by
    have : GraphGnkVert.leaf i ∈ S ∩ ({.mid i, .leaf i} : Finset (GraphGnkVert n k)) := by simp [hl]
    rw [hemp] at this; exact Finset.notMem_empty _ this
  obtain ⟨u, huS, w, hwS, hmid⟩ := isStressSet_iff.mp hS (.mid i)
  have hmid_ne_u : (GraphGnkVert.mid i : GraphGnkVert n k) ≠ u := fun h ↦ hmid_not (h ▸ huS)
  have hmid_ne_w : (GraphGnkVert.mid i : GraphGnkVert n k) ≠ w := fun h ↦ hmid_not (h ▸ hwS)
  obtain ⟨hreach, hall⟩ := mem_stressInterval.mp hmid
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  obtain ⟨p₁, p₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp (hall p hp)
  have hp' : (p₁.append p₂).IsGeodesic := hp_eq ▸ hp
  have hadj_lm : (graphGnk n k).Adj (.leaf i) (.mid i) := rfl
  have hnext_center : ∀ {x y z' : GraphGnkVert n k} (q₁' : (graphGnk n k).Walk x (.leaf i))
      (hmz : (graphGnk n k).Adj (.mid i) z') (q₂' : (graphGnk n k).Walk z' y),
      ((q₁'.concat hadj_lm).append (Walk.cons hmz q₂')).IsPath → z' = .center := by
    rintro x y z' q₁' hmz q₂' hpath
    cases z' with
    | center => rfl
    | mid _ | pathA _ _ | pathB _ _ => simp [GraphGnkAdj] at hmz
    | leaf i'' =>
      simp only [graphGnk_adj, GraphGnkAdj] at hmz
      subst hmz
      have hnodup := hpath.support_nodup
      rw [Walk.support_append, Walk.support_concat, List.nodup_append'] at hnodup
      exact False.elim (hnodup.2.2
        (List.mem_append_left _ (Walk.end_mem_support q₁')) (Walk.start_mem_support q₂'))
  have h_one_side : ∀ {x y : GraphGnkVert n k} (q₁ : (graphGnk n k).Walk x (.mid i))
      (q₂ : (graphGnk n k).Walk (.mid i) y),
      x ∈ S → y ∈ S → (q₁.append q₂).IsGeodesic →
      (∃ q₁' : (graphGnk n k).Walk x (.leaf i), q₁ = q₁'.concat hadj_lm) → False := by
    rintro x y q₁ q₂ hxS hyS hgeo ⟨q₁', rfl⟩
    have hq₁_geo : (q₁'.concat hadj_lm).IsGeodesic := hgeo.of_append_left
    have hgeo_path : ((q₁'.concat hadj_lm).append q₂).IsPath := hgeo.isPath
    have hx_comp : gnkCompIdx x = some i := by
      by_contra hxi
      have hc_in_q₁' : GraphGnkVert.center ∈ q₁'.support := by
        by_cases hxc : x = .center
        · subst hxc; simp
        · exact gnk_center_mem_walk_of_compIdx_ne q₁' (by cases x <;> simp_all [gnkCompIdx])
            (by simp [gnkCompIdx]) (by cases x <;> simp_all [gnkCompIdx])
      cases q₂ with
      | nil => exact False.elim (hmid_not hyS)
      | @cons _ z' _ hmz q₂' =>
        have hz_center := hnext_center q₁' hmz q₂' hgeo_path
        subst hz_center
        have hnodup := hgeo_path.support_nodup
        rw [Walk.support_append, Walk.support_concat, List.nodup_append'] at hnodup
        exact hnodup.2.2
          (List.mem_append_left _ hc_in_q₁') (Walk.start_mem_support q₂')
    cases x with
    | center => simp [gnkCompIdx] at hx_comp
    | mid i' =>
      simp only [gnkCompIdx, Option.some.injEq] at hx_comp; subst hx_comp
      exact False.elim (hmid_not hxS)
    | leaf i' =>
      simp only [gnkCompIdx, Option.some.injEq] at hx_comp; subst hx_comp
      exact hleaf_not hxS
    | pathA i' j' =>
      simp only [gnkCompIdx, Option.some.injEq] at hx_comp; subst hx_comp
      have hq₁_len : 2 ≤ (q₁'.concat hadj_lm).length := by
        rw [Walk.length_concat]
        cases q₁' with
        | cons haz q₁'' =>
          cases q₁'' with
          | nil => simp [GraphGnkAdj] at haz
          | cons _ _ => simp
      have ha1 : (graphGnk n k).Adj (.pathA i' j') .center := trivial
      have ha2 : (graphGnk n k).Adj .center (.mid i') := trivial
      have hdist_le1 : (graphGnk n k).dist (.pathA i' j') (.mid i') ≤ 2 := by
        let r : (graphGnk n k).Walk (.pathA i' j') (.mid i') :=
          Walk.cons ha1 (Walk.cons ha2 Walk.nil)
        have hle : (graphGnk n k).dist (.pathA i' j') (.mid i') ≤ r.length := dist_le r
        simpa [r] using hle
      have hq₁_eq2 : (q₁'.concat hadj_lm).length = 2 := by
        have : (q₁'.concat hadj_lm).length =
            (graphGnk n k).dist (.pathA i' j') (.mid i') := hq₁_geo
        omega
      cases q₂ with
      | nil => exact False.elim (hmid_not hyS)
      | @cons _ z' _ hmz q₂' =>
        have hz_center := hnext_center q₁' hmz q₂' hgeo_path
        subst hz_center
        let r_short : (graphGnk n k).Walk (.pathA i' j') y := Walk.cons ha1 q₂'
        have hshort : (graphGnk n k).dist (.pathA i' j') y ≤ 1 + q₂'.length := by
          have hle := dist_le r_short
          simp only [r_short, Walk.length_cons] at hle
          omega
        have hfull : ((q₁'.concat hadj_lm).append (Walk.cons hmz q₂')).length =
            (graphGnk n k).dist (.pathA i' j') y := hgeo
        rw [Walk.length_append, hq₁_eq2, Walk.length_cons] at hfull
        omega
    | pathB i' j' =>
      simp only [gnkCompIdx, Option.some.injEq] at hx_comp; subst hx_comp
      have hq₁_ge2 : 2 ≤ (q₁'.concat hadj_lm).length := by
        rw [Walk.length_concat]
        cases q₁' with
        | cons _ _ => simp
      cases q₂ with
      | nil => exact False.elim (hmid_not hyS)
      | @cons _ z' _ hmz q₂' =>
        have hz_center := hnext_center q₁' hmz q₂' hgeo_path
        subst hz_center
        have hb1 : (graphGnk n k).Adj (.pathB i' j') (.pathA i' j') := ⟨rfl, rfl⟩
        have hb2 : (graphGnk n k).Adj (.pathA i' j') .center := trivial
        let r_short : (graphGnk n k).Walk (.pathB i' j') y :=
          Walk.cons hb1 (Walk.cons hb2 q₂')
        have hshort : (graphGnk n k).dist (.pathB i' j') y ≤ 2 + q₂'.length := by
          have hle := dist_le r_short
          simp only [r_short, Walk.length_cons] at hle
          omega
        have hfull : ((q₁'.concat hadj_lm).append (Walk.cons hmz q₂')).length =
            (graphGnk n k).dist (.pathB i' j') y := hgeo
        rw [Walk.length_append, Walk.length_cons] at hfull
        omega
  have hp'_path : (p₁.append p₂).IsPath := hp'.isPath
  cases hrev₁ : p₁.reverse with
  | nil => exact False.elim (hmid_ne_u rfl)
  | @cons _ x _ hmx q₁_rev =>
    have hp₁_eq : p₁ = q₁_rev.reverse.concat hmx.symm := by
      have h := congrArg Walk.reverse hrev₁
      rwa [Walk.reverse_reverse, Walk.reverse_cons] at h
    cases x with
    | center =>
      cases p₂ with
      | nil => exact False.elim (hmid_ne_w rfl)
      | @cons _ y _ hmy p₂' =>
        have hy_leaf : y = .leaf i := by
          cases y with
          | leaf i' => simp only [graphGnk_adj, GraphGnkAdj] at hmy; subst hmy; rfl
          | mid _ | pathA _ _ | pathB _ _ => simp [GraphGnkAdj] at hmy
          | center =>
            have hnodup := hp'_path.support_nodup
            rw [hp₁_eq, Walk.support_append, Walk.support_concat, List.nodup_append'] at hnodup
            exact False.elim (hnodup.2.2
              (List.mem_append_left _ (Walk.end_mem_support q₁_rev.reverse))
              (Walk.start_mem_support p₂'))
        subst hy_leaf
        have hp_rev_geo : ((Walk.cons hmy p₂').reverse.append p₁.reverse).IsGeodesic := by
          have hrev := Walk.IsGeodesic.reverse hp'
          rwa [Walk.reverse_append] at hrev
        exact h_one_side (Walk.cons hmy p₂').reverse p₁.reverse hwS huS hp_rev_geo
          ⟨p₂'.reverse, by rw [Walk.reverse_cons]; rfl⟩
    | mid i' => simp [GraphGnkAdj] at hmx
    | leaf i' =>
      simp only [graphGnk_adj, GraphGnkAdj] at hmx; subst hmx
      exact h_one_side p₁ p₂ huS hwS hp' ⟨q₁_rev.reverse, hp₁_eq⟩
    | pathA i' j' => simp [GraphGnkAdj] at hmx
    | pathB i' j' => simp [GraphGnkAdj] at hmx

/-- For `2 ≤ n` and `3 ≤ k`, the stress number of `graphGnk n k` equals `k * n + n`. -/
theorem stressNumber_graphGnk {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k) :
    stressNumber (graphGnk n k) = k * n + n := by
  have : Finite (GraphGnkVert n k) := Finite.of_equiv _ (graphGnkVertEquiv n k).symm
  have hk_pos : 0 < k := by omega
  apply le_antisymm
  · let S : Finset (GraphGnkVert n k) :=
      gnkHullWitness n k ∪ Finset.univ.image fun i : Fin n ↦ GraphGnkVert.leaf i
    have hcard : S.card ≤ k * n + n := by
      calc S.card ≤ (gnkHullWitness n k).card +
            (Finset.univ.image fun i : Fin n ↦ GraphGnkVert.leaf i).card :=
          Finset.card_union_le _ _
        _ ≤ k * n + n := by
            rw [card_gnkHullWitness n k]
            exact Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _
    refine (stressNumber_le_card_of_isStressSet (U := S) ?_).trans hcard
    rw [isStressSet_iff]
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hl_mem : ∀ i : Fin n, .leaf i ∈ (S : Set (GraphGnkVert n k)) := fun i ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    have hb_lt : ∀ (i : Fin n) (j : Fin k), j.val < 2 →
        .pathB i j ∈ (S : Set (GraphGnkVert n k)) := fun i j hj ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by simp [hj]⟩))
    have ha_ge : ∀ (i : Fin n) (j : Fin k), ¬j.val < 2 →
        .pathA i j ∈ (S : Set (GraphGnkVert n k)) := fun i j hj ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, by simp [hj]⟩))
    intro x
    cases x with
    | center => exact ⟨.leaf i₀, hl_mem i₀, .leaf i₁, hl_mem i₁,
        gnk_center_mem_stressInterval_leaf hi01⟩
    | mid i =>
      by_cases hi0 : i = i₀
      · subst hi0
        exact ⟨.leaf i₀, hl_mem i₀, .leaf i₁, hl_mem i₁,
          gnk_mid_mem_stressInterval_leaf_leaf hi01⟩
      · exact ⟨.leaf i, hl_mem i, .leaf i₀, hl_mem i₀,
          gnk_mid_mem_stressInterval_leaf_leaf hi0⟩
    | leaf i => exact ⟨.leaf i, hl_mem i, .leaf i, hl_mem i,
        left_mem_stressInterval (Reachable.refl _)⟩
    | pathA i j =>
      by_cases hj2 : j.val < 2
      · by_cases hi0 : i = i₀
        · subst hi0
          exact ⟨.pathB i₀ j, hb_lt i₀ j hj2, .leaf i₁, hl_mem i₁,
            gnk_a_mem_stressInterval_b_leaf hi01 j⟩
        · exact ⟨.pathB i j, hb_lt i j hj2, .leaf i₀, hl_mem i₀,
            gnk_a_mem_stressInterval_b_leaf hi0 j⟩
      · exact ⟨.pathA i j, ha_ge i j hj2, .pathA i j, ha_ge i j hj2,
          left_mem_stressInterval (Reachable.refl _)⟩
    | pathB i j =>
      by_cases hj2 : j.val < 2
      · exact ⟨.pathB i j, hb_lt i j hj2, .pathB i j, hb_lt i j hj2,
          left_mem_stressInterval (Reachable.refl _)⟩
      · exact ⟨.pathA i j, ha_ge i j hj2, .leaf i, hl_mem i,
          gnk_b_mem_stressInterval_a_leaf i j⟩
  · obtain ⟨S, hS, hcard⟩ := exists_isStressSet_card_eq_stressNumber (graphGnk n k)
    rw [← hcard]
    let branch : Fin n → Finset (GraphGnkVert n k) := fun i ↦
      {.mid i, .leaf i} ∪
        Finset.univ.biUnion fun j : Fin k ↦ ({.pathA i j, .pathB i j} : Finset (GraphGnkVert n k))
    have hcomp_branch : ∀ {i : Fin n} {x : GraphGnkVert n k},
        x ∈ branch i → gnkCompIdx x = some i := by
      intro i x hx
      simp only [branch, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      rcases hx with (rfl | rfl) | ⟨j, rfl | rfl⟩ <;> rfl
    have hbranch_disj : ∀ i₁ ∈ (Finset.univ : Finset (Fin n)),
        ∀ i₂ ∈ (Finset.univ : Finset (Fin n)), i₁ ≠ i₂ →
        Disjoint (S ∩ branch i₁) (S ∩ branch i₂) := by
      intro i₁ _ i₂ _ hi12
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hi12 (Option.some.inj ((hcomp_branch (Finset.mem_inter.mp hx1).2).symm.trans
        (hcomp_branch (Finset.mem_inter.mp hx2).2)))
    have hbranch_card : ∀ i : Fin n, k + 1 ≤ (S ∩ branch i).card := by
      intro i
      let ml : Finset (GraphGnkVert n k) := {.mid i, .leaf i}
      let ab : Finset (GraphGnkVert n k) :=
        Finset.univ.biUnion fun j : Fin k ↦ ({.pathA i j, .pathB i j} : Finset (GraphGnkVert n k))
      have hsplit : S ∩ branch i = (S ∩ ml) ∪ (S ∩ ab) := by
        ext x; simp only [branch, ml, ab, Finset.mem_inter, Finset.mem_union]; tauto
      have hdisj_ml_ab : Disjoint (S ∩ ml) (S ∩ ab) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [ml, ab, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at hx1 hx2
        rcases hx1.2 with rfl | rfl <;> rcases hx2.2 with ⟨j, h | h⟩ <;> simp at h
      have hml_ge1 : 1 ≤ (S ∩ ml).card :=
        Finset.card_pos.mpr (gnk_branch_inter_nonempty hS i)
      have hab_gek : k ≤ (S ∩ ab).card := gnk_branch_pairs_card_ge hS.isStressHullSet i
      rw [hsplit, Finset.card_union_of_disjoint hdisj_ml_ab]
      omega
    have hsub_S : (Finset.univ.biUnion fun i : Fin n ↦ S ∩ branch i) ⊆ S := by
      intro x hx; rw [Finset.mem_biUnion] at hx; obtain ⟨_, _, hx'⟩ := hx
      exact (Finset.mem_inter.mp hx').1
    calc k * n + n = n * (k + 1) := by ring
      _ = ∑ _i : Fin n, (k + 1) := by simp
      _ ≤ ∑ i : Fin n, (S ∩ branch i).card := Finset.sum_le_sum fun i _ ↦ hbranch_card i
      _ = (Finset.univ.biUnion fun i : Fin n ↦ S ∩ branch i).card :=
          (Finset.card_biUnion hbranch_disj).symm
      _ ≤ S.card := Finset.card_le_card hsub_S

end FamilyGnk

/-! ### 2. Graphs with Stress Number or Stress Hull Number Equal to `2` -/

section StressTwo

private lemma mem_support_pathGraph_between {n : ℕ} :
    ∀ {a b : Fin n} (p : (pathGraph n).Walk a b) {x : Fin n},
      a ≤ x → x ≤ b → x ∈ p.support
  | a, _, .nil, x, hax, hxb => by
    have hxa : x = a := le_antisymm hxb hax
    subst hxa
    simp
  | u, b, .cons (v := v) hadj q, x, hux, hxb => by
    rw [Walk.support_cons, List.mem_cons]
    by_cases hxu : x = u
    · exact Or.inl hxu
    · refine Or.inr (mem_support_pathGraph_between q ?_ hxb)
      simp only [pathGraph_adj] at hadj
      rw [Fin.le_def] at hux ⊢
      have hne_val : u.val ≠ x.val := fun h ↦ hxu (Fin.ext h.symm)
      omega

/-- Every path graph `pathGraph n` on `n ≥ 2` vertices has stress number `2`. -/
theorem stressNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) : stressNumber (pathGraph n) = 2 := by
  have hnt : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  apply le_antisymm
  · let u₀ : Fin n := ⟨0, by omega⟩
    let u₁ : Fin n := ⟨n - 1, by omega⟩
    let U : Finset (Fin n) := {u₀, u₁}
    have hcard : U.card ≤ 2 := Finset.card_le_two
    refine (stressNumber_le_card_of_isStressSet (U := U) ?_).trans hcard
    rw [isStressSet_iff]
    intro x
    refine ⟨u₀, by simp [U], u₁, by simp [U], preconnected_pathGraph n u₀ u₁, fun p _ ↦ ?_⟩
    exact mem_support_pathGraph_between p
      (by rw [Fin.le_def]; dsimp [u₀]; omega) (by rw [Fin.le_def]; dsimp [u₁]; omega)
  · exact (two_le_stressHullNumber (pathGraph n)).trans (stressHullNumber_le_stressNumber _)

/-- Every path graph `pathGraph n` on `n ≥ 2` vertices has stress hull number `2`. -/
theorem stressHullNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) : stressHullNumber (pathGraph n) = 2 := by
  have hnt : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact le_antisymm
    ((stressHullNumber_le_stressNumber _).trans (le_of_eq (stressNumber_pathGraph hn)))
    (two_le_stressHullNumber (pathGraph n))

private lemma nonempty_iso_pathGraph_of_stressInterval_eq_univ {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) (hreach : G.Reachable x y) (huniv : stressInterval G x y = Set.univ) :
    ∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃g pathGraph n) := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  refine ⟨p.length + 1, ?_, ?_⟩
  · have hlen0 : p.length ≠ 0 := fun h0 ↦ hxy (Walk.eq_of_length_eq_zero h0)
    omega
  · let f : Fin (p.length + 1) → V := fun i ↦ p.getVert i.val
    have hf_dist : ∀ i : Fin (p.length + 1), G.dist x (f i) = i.val := fun i ↦
      dist_getVert_of_isGeodesic p hp (Nat.lt_succ_iff.mp i.isLt)
    have hf_inj : Function.Injective f := by
      intro i j hij
      ext
      rw [← hf_dist i, ← hf_dist j, hij]
    have hf_surj : Function.Surjective f := by
      intro z
      have hz_mem : z ∈ p.support := ((mem_stressInterval.mp (huniv ▸ Set.mem_univ z)).2 p hp)
      have hz_le : G.dist x z ≤ p.length := by
        obtain ⟨q₁, q₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp hz_mem
        have hp_geo' : (q₁.append q₂).IsGeodesic := by
          change (q₁.append q₂).length = G.dist x y; rw [← hp_eq]; exact hp
        have hd : G.dist x z = q₁.length := hp_geo'.of_append_left.symm
        rw [hp_eq, Walk.length_append, hd]
        exact Nat.le_add_right _ _
      exact ⟨⟨G.dist x z, Nat.lt_succ_of_le hz_le⟩, getVert_dist_eq_of_isGeodesic hp hz_mem⟩
    let bij : Fin (p.length + 1) ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hbij : ∀ k : Fin (p.length + 1), bij k = f k := fun _ ↦ rfl
    let eqv : pathGraph (p.length + 1) ≃g G :=
      { bij with
        map_rel_iff' := by
          intro i j
          rw [hbij i, hbij j, pathGraph_adj]
          constructor
          · intro hadj
            have htri : ∀ a b : Fin (p.length + 1), G.Adj (f a) (f b) →
                G.dist x (f b) ≤ G.dist x (f a) + 1 := by
              intro a b hab
              have hr₁_reach : G.Reachable x (f a) := ⟨p.take a.val⟩
              obtain ⟨r₁, hr₁⟩ := hr₁_reach.exists_walk_length_eq_dist
              obtain ⟨r₂, hr₂⟩ := hab.reachable.exists_walk_length_eq_dist
              calc G.dist x (f b) ≤ (r₁.append r₂).length := dist_le _
                _ = G.dist x (f a) + G.dist (f a) (f b) := by rw [Walk.length_append, hr₁, hr₂]
                _ = G.dist x (f a) + 1 := by rw [G.dist_eq_one_iff_adj.mpr hab]
            have htri1 := htri i j hadj
            have htri2 := htri j i hadj.symm
            have hij_ne : i.val ≠ j.val := fun h ↦ hadj.ne (congrArg f (Fin.ext h))
            rw [hf_dist i, hf_dist j] at htri1 htri2
            omega
          · rintro (hij | hji)
            · have hi_lt : i.val < p.length := by omega
              have hadj := p.adj_getVert_succ hi_lt
              have hsucc : p.getVert (i.val + 1) = f j := congrArg p.getVert hij
              rwa [hsucc] at hadj
            · have hj_lt : j.val < p.length := by omega
              have hadj := p.adj_getVert_succ hj_lt
              have hsucc : p.getVert (j.val + 1) = f i := congrArg p.getVert hji
              rw [hsucc] at hadj
              exact hadj.symm }
    exact ⟨eqv.symm⟩

/-- A connected finite simple graph `G` has `sh(G) = 2` if and only if `G` is isomorphic to a
path graph `pathGraph n` with `2 ≤ n`. -/
theorem stressHullNumber_eq_two_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    stressHullNumber G = 2 ↔ ∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃g pathGraph n) := by
  classical
  constructor
  · intro hsh
    obtain ⟨U, hU, hcard⟩ := exists_isStressHullSet_card_eq_stressHullNumber G
    rw [hsh] at hcard
    obtain ⟨x, y, hxy, hU_eq⟩ := Finset.card_eq_two.mp hcard
    rw [hU_eq] at hU
    have hsub : ({x, y} : Set V) ⊆ stressInterval G x y := by
      rintro z (hzx | hzy)
      · rw [hzx]; exact left_mem_stressInterval (hconn x y)
      · rw [hzy]; exact right_mem_stressInterval (hconn x y)
    have huniv : stressInterval G x y = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      have hhull :=
        stressHull_minimal (by simpa using hsub) (isStressConvex_stressInterval G x y)
      rw [isStressHullSet_iff, Finset.coe_pair] at hU
      rwa [hU] at hhull
    exact nonempty_iso_pathGraph_of_stressInterval_eq_univ hxy (hconn x y) huniv
  · rintro ⟨n, hn, ⟨e⟩⟩
    rw [Iso.stressHullNumber_eq e]; exact stressHullNumber_pathGraph hn

/-- A connected finite simple graph `G` has `sn(G) = 2` if and only if `G` is isomorphic to a
path graph `pathGraph n` with `2 ≤ n`. -/
theorem stressNumber_eq_two_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    stressNumber G = 2 ↔ ∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃g pathGraph n) := by
  classical
  constructor
  · intro hsn
    have hsh_le : stressHullNumber G ≤ 2 := hsn ▸ stressHullNumber_le_stressNumber G
    have hnt : Nontrivial V := by
      obtain ⟨U, _, hcard⟩ := exists_isStressSet_card_eq_stressNumber G
      rw [hsn] at hcard
      obtain ⟨x, y, hxy, _⟩ := Finset.card_eq_two.mp hcard
      exact ⟨⟨x, y, hxy⟩⟩
    exact (stressHullNumber_eq_two_iff hconn).mp
      (le_antisymm hsh_le (two_le_stressHullNumber G))
  · rintro ⟨n, hn, ⟨e⟩⟩
    rw [Iso.stressNumber_eq e]; exact stressNumber_pathGraph hn

end StressTwo

/-! ### 3. Graphs with Stress Number Equal to Their Order -/

section StressNumberEqCard

/-- Three-way equivalence for a finite simple graph `G`: `sn(G) = |V(G)|`, every vertex of `G` is
`s`-extreme (`Ext_s(G) = V(G)`), and `G` is `s`-trivial (`IsStressTrivial G`). -/
theorem stressNumber_eq_card_tfae {V : Type*} [Fintype V] (G : SimpleGraph V) :
    List.TFAE [
      stressNumber G = Fintype.card V,
      stressExtremeSet G = Set.univ,
      IsStressTrivial G
    ] := by
  classical
  tfae_have 1 → 3 := by
    intro hsn u v x hx
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    obtain ⟨hxu, hxv⟩ := hnot
    let U : Finset V := Finset.univ.erase x
    have hU : IsStressSet G (U : Set V) := by
      rw [isStressSet_iff]
      intro z
      by_cases hzx : z = x
      · subst hzx; refine ⟨u, by simp [U, Ne.symm hxu], v, by simp [U, Ne.symm hxv], hx⟩
      · refine ⟨z, by simp [U, hzx], z, by simp [U, hzx],
          left_mem_stressInterval (Reachable.refl z)⟩
    have hle := stressNumber_le_card_of_isStressSet hU
    have hcard_lt : U.card < Fintype.card V := by
      simpa [U] using Finset.card_erase_lt_of_mem (Finset.mem_univ x)
    omega
  tfae_have 3 → 2 := by
    intro htriv
    apply Set.eq_univ_of_forall
    intro v
    simp only [mem_stressExtremeSet, isStressExtreme_iff]
    intro a b ha hb z hz hzv
    rcases htriv a b hz with rfl | rfl
    · exact ha hzv
    · exact hb hzv
  tfae_have 2 → 1 := by
    intro hext
    have h1 : Fintype.card V ≤ stressHullNumber G := by
      calc Fintype.card V = (Set.univ : Set V).ncard := by simp
        _ = (stressExtremeSet G).ncard := by rw [hext]
        _ ≤ stressHullNumber G := card_stressExtremeSet_le_stressHullNumber G
    exact le_antisymm (stressNumber_le_card G) (h1.trans (stressHullNumber_le_stressNumber G))
  tfae_finish

/-- A finite simple graph `G` has `sn(G) = |V(G)|` if and only if `G` is `s`-trivial. -/
theorem stressNumber_eq_card_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    stressNumber G = Fintype.card V ↔ IsStressTrivial G :=
  (stressNumber_eq_card_tfae G).out 1 3

/-- Every finite `s`-trivial simple graph `G` satisfies `sh(G) = |V(G)|`. -/
theorem stressHullNumber_eq_card_of_isStressTrivial {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : IsStressTrivial G) : stressHullNumber G = Fintype.card V := by
  have hext : stressExtremeSet G = Set.univ := ((stressNumber_eq_card_tfae G).out 3 2).mp h
  have h1 : Fintype.card V ≤ stressHullNumber G := by
    calc Fintype.card V = (Set.univ : Set V).ncard := by simp
      _ = (stressExtremeSet G).ncard := by rw [hext]
      _ ≤ stressHullNumber G := card_stressExtremeSet_le_stressHullNumber G
  exact le_antisymm ((stressHullNumber_le_stressNumber G).trans (stressNumber_le_card G)) h1

end StressNumberEqCard

end Papers.arxiv_2502_09153
